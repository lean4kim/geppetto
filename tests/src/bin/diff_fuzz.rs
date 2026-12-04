use std::fs;
use std::path::PathBuf;

use geppetto_tests::{
    create_spl_mint, create_spl_token_account, new_funded_account, read_token_amount, send_ix,
    system_program_id, token_program_id,
};
use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

struct Xorshift64(u64);
impl Xorshift64 {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn range(&mut self, lo: u64, hi: u64) -> u64 {
        lo + (self.next() % (hi - lo + 1))
    }
}

struct PoolRig {
    svm: LiteSVM,
    prog_id: Address,
    payer: Keypair,
    pool: Address,
    bump: u8,
    mint_a: Address,
    mint_b: Address,
    lp_mint: Address,
    vault_a: Address,
    vault_b: Address,
    user_ata_a: Address,
    user_ata_b: Address,
    user_lp_ata: Address,
}

impl PoolRig {
    fn new(so_bytes: &[u8]) -> Self {
        let mut svm = LiteSVM::new();
        let prog_id = Address::new_unique();
        svm.add_program(prog_id, so_bytes).unwrap();
        let payer = new_funded_account(&mut svm, 10_000_000_000);
        let mint_a = create_spl_mint(&mut svm, &payer.pubkey(), 6);
        let mint_b = create_spl_mint(&mut svm, &payer.pubkey(), 6);
        let (pool, bump) =
            Address::find_program_address(&[b"pool", mint_a.as_ref(), mint_b.as_ref()], &prog_id);
        let lp_mint = create_spl_mint(&mut svm, &pool, 6);
        let vault_a = create_spl_token_account(&mut svm, &mint_a, &pool, 0);
        let vault_b = create_spl_token_account(&mut svm, &mint_b, &pool, 0);
        let user_ata_a = create_spl_token_account(&mut svm, &mint_a, &payer.pubkey(), 1_000_000_000_000);
        let user_ata_b = create_spl_token_account(&mut svm, &mint_b, &payer.pubkey(), 1_000_000_000_000);
        let user_lp_ata = create_spl_token_account(&mut svm, &lp_mint, &payer.pubkey(), 0);
        Self {
            svm,
            prog_id,
            payer,
            pool,
            bump,
            mint_a,
            mint_b,
            lp_mint,
            vault_a,
            vault_b,
            user_ata_a,
            user_ata_b,
            user_lp_ata,
        }
    }

    fn init(&mut self, fee_bps: u64) -> bool {
        let mut d = vec![0u8];
        d.extend_from_slice(&fee_bps.to_le_bytes());
        d.push(self.bump);
        send_ix(
            &mut self.svm,
            &self.payer,
            &[&self.payer],
            Instruction::new_with_bytes(
                self.prog_id,
                &d,
                vec![
                    AccountMeta::new(self.payer.pubkey(), true),
                    AccountMeta::new(self.pool, false),
                    AccountMeta::new_readonly(self.mint_a, false),
                    AccountMeta::new_readonly(self.mint_b, false),
                    AccountMeta::new_readonly(self.lp_mint, false),
                    AccountMeta::new_readonly(self.vault_a, false),
                    AccountMeta::new_readonly(self.vault_b, false),
                    AccountMeta::new_readonly(system_program_id(), false),
                ],
            ),
        )
        .is_ok()
    }

    fn deposit(&mut self, amt_a: u64, amt_b: u64, min_lp: u64) -> bool {
        let mut d = vec![1u8];
        d.extend_from_slice(&amt_a.to_le_bytes());
        d.extend_from_slice(&amt_b.to_le_bytes());
        d.extend_from_slice(&min_lp.to_le_bytes());
        send_ix(
            &mut self.svm,
            &self.payer,
            &[&self.payer],
            Instruction::new_with_bytes(
                self.prog_id,
                &d,
                vec![
                    AccountMeta::new(self.payer.pubkey(), true),
                    AccountMeta::new_readonly(self.pool, false),
                    AccountMeta::new_readonly(self.mint_a, false),
                    AccountMeta::new_readonly(self.mint_b, false),
                    AccountMeta::new(self.lp_mint, false),
                    AccountMeta::new(self.vault_a, false),
                    AccountMeta::new(self.vault_b, false),
                    AccountMeta::new(self.user_ata_a, false),
                    AccountMeta::new(self.user_ata_b, false),
                    AccountMeta::new(self.user_lp_ata, false),
                    AccountMeta::new_readonly(token_program_id(), false),
                ],
            ),
        )
        .is_ok()
    }

    fn swap(&mut self, amt_in: u64, min_out: u64, a_to_b: u8) -> bool {
        let mut d = vec![2u8];
        d.extend_from_slice(&amt_in.to_le_bytes());
        d.extend_from_slice(&min_out.to_le_bytes());
        d.push(a_to_b);
        send_ix(
            &mut self.svm,
            &self.payer,
            &[&self.payer],
            Instruction::new_with_bytes(
                self.prog_id,
                &d,
                vec![
                    AccountMeta::new(self.payer.pubkey(), true),
                    AccountMeta::new_readonly(self.pool, false),
                    AccountMeta::new_readonly(self.mint_a, false),
                    AccountMeta::new_readonly(self.mint_b, false),
                    AccountMeta::new(self.vault_a, false),
                    AccountMeta::new(self.vault_b, false),
                    AccountMeta::new(self.user_ata_a, false),
                    AccountMeta::new(self.user_ata_b, false),
                    AccountMeta::new_readonly(token_program_id(), false),
                ],
            ),
        )
        .is_ok()
    }

    fn withdraw(&mut self, lp_amt: u64, min_a: u64, min_b: u64) -> bool {
        let mut d = vec![3u8];
        d.extend_from_slice(&lp_amt.to_le_bytes());
        d.extend_from_slice(&min_a.to_le_bytes());
        d.extend_from_slice(&min_b.to_le_bytes());
        send_ix(
            &mut self.svm,
            &self.payer,
            &[&self.payer],
            Instruction::new_with_bytes(
                self.prog_id,
                &d,
                vec![
                    AccountMeta::new(self.payer.pubkey(), true),
                    AccountMeta::new_readonly(self.pool, false),
                    AccountMeta::new_readonly(self.mint_a, false),
                    AccountMeta::new_readonly(self.mint_b, false),
                    AccountMeta::new(self.lp_mint, false),
                    AccountMeta::new(self.vault_a, false),
                    AccountMeta::new(self.vault_b, false),
                    AccountMeta::new(self.user_ata_a, false),
                    AccountMeta::new(self.user_ata_b, false),
                    AccountMeta::new(self.user_lp_ata, false),
                    AccountMeta::new_readonly(token_program_id(), false),
                ],
            ),
        )
        .is_ok()
    }

    fn balances(&self) -> (u64, u64, u64, u64, u64) {
        (
            read_token_amount(&self.svm, &self.vault_a),
            read_token_amount(&self.svm, &self.vault_b),
            read_token_amount(&self.svm, &self.user_ata_a),
            read_token_amount(&self.svm, &self.user_ata_b),
            read_token_amount(&self.svm, &self.user_lp_ata),
        )
    }
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).parent().unwrap().to_path_buf();
    let gep_so = fs::read(root.join("build/amm.so")).expect("build/amm.so missing");
    let pin_so = fs::read(root.join("benches/ref_so/pinocchio_amm.so"))
        .expect("benches/ref_so/pinocchio_amm.so missing (run `make bench-ref`)");

    let mut rng = Xorshift64(0x5EED_CAFE_BABE_1234);
    let mut total_ops = 0usize;

    for episode in 0..40 {
        let mut g = PoolRig::new(&gep_so);
        let mut p = PoolRig::new(&pin_so);

        let fee_bps = if episode % 10 == 0 {
            10_000 // invalid fee edge case
        } else {
            rng.range(0, 500)
        };
        let ok_g = g.init(fee_bps);
        let ok_p = p.init(fee_bps);
        assert_eq!(ok_g, ok_p, "episode {episode}: init mismatch (fee={fee_bps})");
        total_ops += 1;
        if !ok_g {
            continue;
        }

        // Initial deposit within u64 product domain (Pinocchio uses checked_mul; Geppetto uses isqrt128)
        let dep_a = rng.range(100_000, 4_000_000_000);
        let dep_b = rng.range(100_000, 4_000_000_000);
        let ok_g = g.deposit(dep_a, dep_b, 1);
        let ok_p = p.deposit(dep_a, dep_b, 1);
        assert_eq!(ok_g, ok_p, "episode {episode}: initial deposit mismatch");
        assert_eq!(g.balances(), p.balances(), "episode {episode}: post-deposit balance mismatch");
        total_ops += 1;

        for step in 0..8 {
            let op = rng.range(0, 4);
            match op {
                0 => {
                    // Add liquidity
                    let a = rng.range(0, 10_000_000_000);
                    let b = rng.range(0, 10_000_000_000);
                    let min_lp = if step % 5 == 0 { u64::MAX } else { 0 };
                    assert_eq!(g.deposit(a, b, min_lp), p.deposit(a, b, min_lp), "deposit mismatch");
                }
                1 | 2 => {
                    // Swap A->B or B->A (including large 128-bit mulDiv64 cases and slippage failures)
                    let amt = if step % 6 == 0 { 0 } else { rng.range(1, 5_000_000_000) };
                    let a_to_b = (op & 1) as u8;
                    let min_out = if step % 7 == 0 { u64::MAX } else { 0 };
                    assert_eq!(g.swap(amt, min_out, a_to_b), p.swap(amt, min_out, a_to_b), "swap mismatch");
                }
                _ => {
                    // Partial or full withdraw
                    let lp_bal = g.balances().4;
                    let lp_amt = if lp_bal == 0 { 0 } else { rng.range(1, lp_bal) };
                    assert_eq!(g.withdraw(lp_amt, 0, 0), p.withdraw(lp_amt, 0, 0), "withdraw mismatch");
                }
            }
            assert_eq!(
                g.balances(),
                p.balances(),
                "episode {episode} step {step}: balance divergence!"
            );
            total_ops += 1;
        }
    }

    println!("[PASS] AMM differential fuzzing: {total_ops} randomized ops across 40 episodes matched Pinocchio 100%!");
}
