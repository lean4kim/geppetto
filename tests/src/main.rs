use geppetto_tests::*;
use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

fn test_hello_solana() {
    let mut svm = LiteSVM::new();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "hello_solana.so");
    let payer = new_funded_account(&mut svm, 1_000_000_000);
    let ix = Instruction::new_with_bytes(prog_id, &[], vec![]);
    let cu = send_ix(&mut svm, &payer, &[&payer], ix).expect("hello_solana should succeed");
    println!("[PASS] hello_solana ({} CUs)", cu);
}

fn test_checking_accounts() {
    let mut svm = LiteSVM::new();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "checking_accounts.so");
    let payer = new_funded_account(&mut svm, 1_000_000_000);
    let target = Keypair::new();
    set_program_account(&mut svm, target.pubkey(), prog_id, vec![0u8; 8], 1_000_000);

    let ix = Instruction::new_with_bytes(
        prog_id,
        &[],
        vec![
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new(target.pubkey(), false),
        ],
    );
    let cu = send_ix(&mut svm, &payer, &[&payer], ix).expect("checking_accounts should succeed");

    let wrong_owner = Keypair::new();
    set_program_account(
        &mut svm,
        wrong_owner.pubkey(),
        Address::new_unique(),
        vec![0u8; 8],
        1_000_000,
    );
    let bad_ix = Instruction::new_with_bytes(
        prog_id,
        &[],
        vec![
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new(wrong_owner.pubkey(), false),
        ],
    );
    assert!(send_ix(&mut svm, &payer, &[&payer], bad_ix).is_err());

    let bad_len = Keypair::new();
    set_program_account(&mut svm, bad_len.pubkey(), prog_id, vec![0u8; 4], 1_000_000);
    let bad_ix2 = Instruction::new_with_bytes(
        prog_id,
        &[],
        vec![
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new(bad_len.pubkey(), false),
        ],
    );
    assert!(send_ix(&mut svm, &payer, &[&payer], bad_ix2).is_err());
    println!("[PASS] checking_accounts ({} CUs)", cu);
}

fn test_counter() {
    let mut svm = LiteSVM::new();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "counter.so");
    let authority = new_funded_account(&mut svm, 1_000_000_000);
    let intruder = new_funded_account(&mut svm, 1_000_000_000);
    let counter = Keypair::new();
    set_program_account(&mut svm, counter.pubkey(), prog_id, vec![0u8; 40], 1_000_000);

    let mut init_data = vec![0u8];
    init_data.extend_from_slice(&41u64.to_le_bytes());
    let init_ix = Instruction::new_with_bytes(
        prog_id,
        &init_data,
        vec![
            AccountMeta::new(counter.pubkey(), false),
            AccountMeta::new_readonly(authority.pubkey(), true),
        ],
    );
    let cu_init = send_ix(&mut svm, &authority, &[&authority], init_ix).expect("counter init");

    let inc_ix = Instruction::new_with_bytes(
        prog_id,
        &[1u8],
        vec![
            AccountMeta::new(counter.pubkey(), false),
            AccountMeta::new_readonly(authority.pubkey(), true),
        ],
    );
    let cu_inc = send_ix(&mut svm, &authority, &[&authority], inc_ix).expect("counter inc");
    let acc = svm.get_account(&counter.pubkey()).unwrap();
    assert_eq!(u64::from_le_bytes(acc.data[0..8].try_into().unwrap()), 42);

    let bad_inc = Instruction::new_with_bytes(
        prog_id,
        &[1u8],
        vec![
            AccountMeta::new(counter.pubkey(), false),
            AccountMeta::new_readonly(intruder.pubkey(), true),
        ],
    );
    assert!(send_ix(&mut svm, &intruder, &[&intruder], bad_inc).is_err());

    let dec_ix = Instruction::new_with_bytes(
        prog_id,
        &[2u8],
        vec![
            AccountMeta::new(counter.pubkey(), false),
            AccountMeta::new_readonly(authority.pubkey(), true),
        ],
    );
    let cu_dec = send_ix(&mut svm, &authority, &[&authority], dec_ix).expect("counter dec");
    let acc2 = svm.get_account(&counter.pubkey()).unwrap();
    assert_eq!(u64::from_le_bytes(acc2.data[0..8].try_into().unwrap()), 41);

    println!(
        "[PASS] counter (init: {} CUs, inc: {} CUs, dec: {} CUs)",
        cu_init, cu_inc, cu_dec
    );
}

fn test_close_account() {
    let mut svm = LiteSVM::new();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "close_account.so");
    let authority = new_funded_account(&mut svm, 1_000_000_000);
    let recipient = new_funded_account(&mut svm, 1_000_000);
    let target = Keypair::new();

    let mut data = vec![0xAAu8; 64];
    data[0..32].copy_from_slice(authority.pubkey().as_ref());
    set_program_account(&mut svm, target.pubkey(), prog_id, data, 5_000_000);

    // Negative test: self-close (target == recipient) must be rejected
    let self_close_ix = Instruction::new_with_bytes(
        prog_id,
        &[],
        vec![
            AccountMeta::new(target.pubkey(), false),
            AccountMeta::new(target.pubkey(), false),
            AccountMeta::new_readonly(authority.pubkey(), true),
        ],
    );
    assert!(send_ix(&mut svm, &authority, &[&authority], self_close_ix).is_err(), "self-close must fail");

    let rec_before = svm.get_account(&recipient.pubkey()).unwrap().lamports;
    let ix = Instruction::new_with_bytes(
        prog_id,
        &[],
        vec![
            AccountMeta::new(target.pubkey(), false),
            AccountMeta::new(recipient.pubkey(), false),
            AccountMeta::new_readonly(authority.pubkey(), true),
        ],
    );
    let cu = send_ix(&mut svm, &authority, &[&authority], ix).expect("close_account");
    let rec_after = svm.get_account(&recipient.pubkey()).unwrap().lamports;
    assert_eq!(rec_after, rec_before + 5_000_000);
    println!("[PASS] close_account ({} CUs)", cu);
}

fn test_create_account() {
    let mut svm = LiteSVM::new();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "create_account.so");
    let payer = new_funded_account(&mut svm, 1_000_000_000);
    let new_acc = Keypair::new();

    let ix = Instruction::new_with_bytes(
        prog_id,
        &64u64.to_le_bytes(),
        vec![
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new(new_acc.pubkey(), true),
            AccountMeta::new_readonly(system_program_id(), false),
        ],
    );
    let cu = send_ix(&mut svm, &payer, &[&payer, &new_acc], ix).expect("create_account");
    let acc = svm.get_account(&new_acc.pubkey()).unwrap();
    assert_eq!(acc.data.len(), 64);
    assert_eq!(acc.owner, prog_id);
    println!("[PASS] create_account ({} CUs)", cu);
}

fn test_transfer_sol() {
    let mut svm = LiteSVM::new();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "transfer_sol.so");
    let payer = new_funded_account(&mut svm, 1_000_000_000);
    let recipient = new_funded_account(&mut svm, 1_000_000);

    // 1. CPI System transfer (tag 0)
    let mut data0 = vec![0u8];
    data0.extend_from_slice(&2_000_000u64.to_le_bytes());
    let ix0 = Instruction::new_with_bytes(
        prog_id,
        &data0,
        vec![
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new(recipient.pubkey(), false),
            AccountMeta::new_readonly(system_program_id(), false),
        ],
    );
    let cu_cpi = send_ix(&mut svm, &payer, &[&payer], ix0).expect("transfer_sol cpi");
    assert_eq!(svm.get_account(&recipient.pubkey()).unwrap().lamports, 3_000_000);

    // 2. Direct lamport transfer from program-owned account (tag 1)
    let owned = Keypair::new();
    set_program_account(&mut svm, owned.pubkey(), prog_id, vec![0u8; 8], 5_000_000);
    let mut data1 = vec![1u8];
    data1.extend_from_slice(&1_500_000u64.to_le_bytes());
    let ix1 = Instruction::new_with_bytes(
        prog_id,
        &data1,
        vec![
            AccountMeta::new(owned.pubkey(), false),
            AccountMeta::new(recipient.pubkey(), false),
        ],
    );
    let cu_direct = send_ix(&mut svm, &payer, &[&payer], ix1).expect("transfer_sol direct");
    assert_eq!(svm.get_account(&recipient.pubkey()).unwrap().lamports, 4_500_000);
    println!("[PASS] transfer_sol (cpi: {} CUs, direct: {} CUs)", cu_cpi, cu_direct);
}

fn test_pda_rent_payer() {
    let mut svm = LiteSVM::new();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "pda_rent_payer.so");
    let payer = new_funded_account(&mut svm, 1_000_000_000);
    let recipient = Keypair::new().pubkey();

    let (vault_pda, bump) = Address::find_program_address(&[b"rent_vault"], &prog_id);
    set_program_account(&mut svm, vault_pda, system_program_id(), vec![], 10_000_000);

    let mut data = Vec::new();
    data.extend_from_slice(&3_000_000u64.to_le_bytes());
    data.push(bump);
    let ix = Instruction::new_with_bytes(
        prog_id,
        &data,
        vec![
            AccountMeta::new(vault_pda, false),
            AccountMeta::new(recipient, false),
            AccountMeta::new_readonly(system_program_id(), false),
        ],
    );
    let cu = send_ix(&mut svm, &payer, &[&payer], ix).expect("pda_rent_payer");
    assert_eq!(svm.get_account(&recipient).unwrap().lamports, 3_000_000);
    assert_eq!(svm.get_account(&vault_pda).unwrap().lamports, 7_000_000);

    // Wrong bump must fail
    let mut bad_data = Vec::new();
    bad_data.extend_from_slice(&1_000_000u64.to_le_bytes());
    bad_data.push(bump.wrapping_sub(1));
    let bad_ix = Instruction::new_with_bytes(
        prog_id,
        &bad_data,
        vec![
            AccountMeta::new(vault_pda, false),
            AccountMeta::new(recipient, false),
            AccountMeta::new_readonly(system_program_id(), false),
        ],
    );
    assert!(send_ix(&mut svm, &payer, &[&payer], bad_ix).is_err());
    println!("[PASS] pda_rent_payer ({} CUs)", cu);
}

fn test_token_transfer() {
    let mut svm = LiteSVM::new();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "token_transfer.so");
    let authority = new_funded_account(&mut svm, 1_000_000_000);
    let mint = create_spl_mint(&mut svm, &authority.pubkey(), 6);
    let src = create_spl_token_account(&mut svm, &mint, &authority.pubkey(), 1_000_000);
    let dst = create_spl_token_account(&mut svm, &mint, &Address::new_unique(), 0);

    let ix = Instruction::new_with_bytes(
        prog_id,
        &250_000u64.to_le_bytes(),
        vec![
            AccountMeta::new(src, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(dst, false),
            AccountMeta::new_readonly(authority.pubkey(), true),
            AccountMeta::new_readonly(token_program_id(), false),
        ],
    );
    let cu = send_ix(&mut svm, &authority, &[&authority], ix).expect("token_transfer");
    assert_eq!(read_token_amount(&svm, &src), 750_000);
    assert_eq!(read_token_amount(&svm, &dst), 250_000);
    println!("[PASS] token_transfer ({} CUs)", cu);
}

fn test_escrow() {
    let mut svm = LiteSVM::new();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "escrow.so");

    let maker = new_funded_account(&mut svm, 2_000_000_000);
    let taker = new_funded_account(&mut svm, 2_000_000_000);
    let mint_a = create_spl_mint(&mut svm, &maker.pubkey(), 6);
    let mint_b = create_spl_mint(&mut svm, &taker.pubkey(), 6);

    // Scenario A: Make -> Take
    let seed1: u64 = 1;
    let (escrow1, bump1) = Address::find_program_address(
        &[b"escrow", maker.pubkey().as_ref(), &seed1.to_le_bytes()],
        &prog_id,
    );
    let maker_ata_a = create_spl_token_account(&mut svm, &mint_a, &maker.pubkey(), 1_000);
    let maker_ata_b = create_spl_token_account(&mut svm, &mint_b, &maker.pubkey(), 0);
    let taker_ata_a = create_spl_token_account(&mut svm, &mint_a, &taker.pubkey(), 0);
    let taker_ata_b = create_spl_token_account(&mut svm, &mint_b, &taker.pubkey(), 500);
    let vault1 = create_spl_token_account(&mut svm, &mint_a, &escrow1, 0);

    let mut make_data = vec![0u8];
    make_data.extend_from_slice(&seed1.to_le_bytes());
    make_data.extend_from_slice(&500u64.to_le_bytes());
    make_data.extend_from_slice(&1_000u64.to_le_bytes());
    make_data.push(bump1);

    let make_ix = Instruction::new_with_bytes(
        prog_id,
        &make_data,
        vec![
            AccountMeta::new(maker.pubkey(), true),
            AccountMeta::new(escrow1, false),
            AccountMeta::new_readonly(mint_a, false),
            AccountMeta::new_readonly(mint_b, false),
            AccountMeta::new(maker_ata_a, false),
            AccountMeta::new(vault1, false),
            AccountMeta::new_readonly(system_program_id(), false),
            AccountMeta::new_readonly(token_program_id(), false),
        ],
    );
    let cu_make = send_ix(&mut svm, &maker, &[&maker], make_ix).expect("escrow make");
    assert_eq!(read_token_amount(&svm, &vault1), 1_000);
    assert_eq!(read_token_amount(&svm, &maker_ata_a), 0);

    let mut take_data = vec![1u8];
    take_data.extend_from_slice(&500u64.to_le_bytes()); // maxPayment
    take_data.extend_from_slice(&1_000u64.to_le_bytes()); // minReceipt
    let take_ix = Instruction::new_with_bytes(
        prog_id,
        &take_data,
        vec![
            AccountMeta::new(taker.pubkey(), true),
            AccountMeta::new(maker.pubkey(), false),
            AccountMeta::new(escrow1, false),
            AccountMeta::new_readonly(mint_a, false),
            AccountMeta::new_readonly(mint_b, false),
            AccountMeta::new(vault1, false),
            AccountMeta::new(taker_ata_a, false),
            AccountMeta::new(taker_ata_b, false),
            AccountMeta::new(maker_ata_b, false),
            AccountMeta::new_readonly(token_program_id(), false),
        ],
    );
    let cu_take = send_ix(&mut svm, &taker, &[&taker], take_ix).expect("escrow take");
    assert_eq!(read_token_amount(&svm, &taker_ata_a), 1_000);
    assert_eq!(read_token_amount(&svm, &maker_ata_b), 500);
    assert_eq!(read_token_amount(&svm, &taker_ata_b), 0);
    assert!(svm.get_account(&escrow1).is_none() || svm.get_account(&escrow1).unwrap().lamports == 0);

    // Scenario B: Make -> Refund (and reject unauthorized refund)
    let seed2: u64 = 2;
    let (escrow2, bump2) = Address::find_program_address(
        &[b"escrow", maker.pubkey().as_ref(), &seed2.to_le_bytes()],
        &prog_id,
    );
    let maker_ata_a2 = create_spl_token_account(&mut svm, &mint_a, &maker.pubkey(), 750);
    let vault2 = create_spl_token_account(&mut svm, &mint_a, &escrow2, 0);

    let mut make2_data = vec![0u8];
    make2_data.extend_from_slice(&seed2.to_le_bytes());
    make2_data.extend_from_slice(&200u64.to_le_bytes());
    make2_data.extend_from_slice(&750u64.to_le_bytes());
    make2_data.push(bump2);

    let make2_ix = Instruction::new_with_bytes(
        prog_id,
        &make2_data,
        vec![
            AccountMeta::new(maker.pubkey(), true),
            AccountMeta::new(escrow2, false),
            AccountMeta::new_readonly(mint_a, false),
            AccountMeta::new_readonly(mint_b, false),
            AccountMeta::new(maker_ata_a2, false),
            AccountMeta::new(vault2, false),
            AccountMeta::new_readonly(system_program_id(), false),
            AccountMeta::new_readonly(token_program_id(), false),
        ],
    );
    send_ix(&mut svm, &maker, &[&maker], make2_ix).expect("escrow make 2");

    // Unauthorized refund by taker must fail
    let bad_refund = Instruction::new_with_bytes(
        prog_id,
        &[2u8],
        vec![
            AccountMeta::new(taker.pubkey(), true),
            AccountMeta::new(escrow2, false),
            AccountMeta::new_readonly(mint_a, false),
            AccountMeta::new(vault2, false),
            AccountMeta::new(maker_ata_a2, false),
            AccountMeta::new_readonly(token_program_id(), false),
        ],
    );
    assert!(send_ix(&mut svm, &taker, &[&taker], bad_refund).is_err());

    let refund_ix = Instruction::new_with_bytes(
        prog_id,
        &[2u8],
        vec![
            AccountMeta::new(maker.pubkey(), true),
            AccountMeta::new(escrow2, false),
            AccountMeta::new_readonly(mint_a, false),
            AccountMeta::new(vault2, false),
            AccountMeta::new(maker_ata_a2, false),
            AccountMeta::new_readonly(token_program_id(), false),
        ],
    );
    let cu_refund = send_ix(&mut svm, &maker, &[&maker], refund_ix).expect("escrow refund");
    assert_eq!(read_token_amount(&svm, &maker_ata_a2), 750);
    assert!(svm.get_account(&escrow2).is_none() || svm.get_account(&escrow2).unwrap().lamports == 0);

    println!(
        "[PASS] escrow (make: {} CUs, take: {} CUs, refund: {} CUs)",
        cu_make, cu_take, cu_refund
    );
}

fn test_anchor_counter() {
    let mut svm = LiteSVM::new();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "anchor_counter.so");
    let authority = new_funded_account(&mut svm, 1_000_000_000);
    let counter = Keypair::new();
    set_program_account(&mut svm, counter.pubkey(), prog_id, vec![0u8; 48], 1_000_000);

    let ix_init: u64 = 0xed9b980d1f6dafaf;
    let ix_inc: u64 = 0x213bae680968120b;
    let mut init_data = ix_init.to_le_bytes().to_vec();
    init_data.extend_from_slice(&100u64.to_le_bytes());

    let cu_init = send_ix(
        &mut svm,
        &authority,
        &[&authority],
        Instruction::new_with_bytes(
            prog_id,
            &init_data,
            vec![
                AccountMeta::new(counter.pubkey(), false),
                AccountMeta::new_readonly(authority.pubkey(), true),
            ],
        ),
    )
    .expect("anchor_counter init");

    let cu_inc = send_ix(
        &mut svm,
        &authority,
        &[&authority],
        Instruction::new_with_bytes(
            prog_id,
            &ix_inc.to_le_bytes(),
            vec![
                AccountMeta::new(counter.pubkey(), false),
                AccountMeta::new_readonly(authority.pubkey(), true),
            ],
        ),
    )
    .expect("anchor_counter inc");

    let acc = svm.get_account(&counter.pubkey()).unwrap();
    assert_eq!(u64::from_le_bytes(acc.data[8..16].try_into().unwrap()), 101);
    println!("[PASS] anchor_counter (init: {} CUs, inc: {} CUs)", cu_init, cu_inc);
}

fn test_token_vault() {
    let mut svm = LiteSVM::new();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "token_vault.so");

    let owner = new_funded_account(&mut svm, 2_000_000_000);
    let mint = create_spl_mint(&mut svm, &owner.pubkey(), 6);
    let (vault_state, bump) = Address::find_program_address(&[b"vault", owner.pubkey().as_ref()], &prog_id);
    let vault_ata = create_spl_token_account(&mut svm, &mint, &vault_state, 500_000);
    let dest_ata = create_spl_token_account(&mut svm, &mint, &owner.pubkey(), 0);

    // Lock until unix_timestamp = 1000
    let mut init_d = vec![0u8];
    init_d.extend_from_slice(&1000u64.to_le_bytes());
    init_d.push(bump);
    let cu_init = send_ix(
        &mut svm,
        &owner,
        &[&owner],
        Instruction::new_with_bytes(
            prog_id,
            &init_d,
            vec![
                AccountMeta::new(owner.pubkey(), true),
                AccountMeta::new(vault_state, false),
                AccountMeta::new_readonly(system_program_id(), false),
            ],
        ),
    )
    .expect("token_vault init_lock");

    // Withdraw before unlock_ts must fail
    let mut w_d = vec![1u8];
    w_d.extend_from_slice(&200_000u64.to_le_bytes());
    let bad_w = Instruction::new_with_bytes(
        prog_id,
        &w_d,
        vec![
            AccountMeta::new_readonly(owner.pubkey(), true),
            AccountMeta::new_readonly(vault_state, false),
            AccountMeta::new(vault_ata, false),
            AccountMeta::new(dest_ata, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(token_program_id(), false),
        ],
    );
    assert!(send_ix(&mut svm, &owner, &[&owner], bad_w).is_err());

    // Advance Clock sysvar past unlock_ts
    let mut clock = svm.get_sysvar::<solana_clock::Clock>();
    clock.unix_timestamp = 1500;
    svm.set_sysvar(&clock);
    svm.expire_blockhash();

    let ok_w = Instruction::new_with_bytes(
        prog_id,
        &w_d,
        vec![
            AccountMeta::new_readonly(owner.pubkey(), true),
            AccountMeta::new_readonly(vault_state, false),
            AccountMeta::new(vault_ata, false),
            AccountMeta::new(dest_ata, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(token_program_id(), false),
        ],
    );
    let cu_w = send_ix(&mut svm, &owner, &[&owner], ok_w).expect("token_vault withdraw");
    assert_eq!(read_token_amount(&svm, &vault_ata), 300_000);
    assert_eq!(read_token_amount(&svm, &dest_ata), 200_000);
    println!("[PASS] token_vault (init_lock: {} CUs, withdraw: {} CUs)", cu_init, cu_w);
}

fn test_mint_and_burn() {
    let mut svm = LiteSVM::new();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "mint_and_burn.so");

    let auth = new_funded_account(&mut svm, 1_000_000_000);
    let mint = create_spl_mint(&mut svm, &auth.pubkey(), 6);
    let holder = create_spl_token_account(&mut svm, &mint, &auth.pubkey(), 0);

    let mut mint_d = vec![0u8];
    mint_d.extend_from_slice(&1_000_000u64.to_le_bytes());
    let cu_mint = send_ix(
        &mut svm,
        &auth,
        &[&auth],
        Instruction::new_with_bytes(
            prog_id,
            &mint_d,
            vec![
                AccountMeta::new(mint, false),
                AccountMeta::new(holder, false),
                AccountMeta::new_readonly(auth.pubkey(), true),
                AccountMeta::new_readonly(token_program_id(), false),
            ],
        ),
    )
    .expect("mint_to");
    assert_eq!(read_token_amount(&svm, &holder), 1_000_000);

    let mut burn_d = vec![1u8];
    burn_d.extend_from_slice(&400_000u64.to_le_bytes());
    let cu_burn = send_ix(
        &mut svm,
        &auth,
        &[&auth],
        Instruction::new_with_bytes(
            prog_id,
            &burn_d,
            vec![
                AccountMeta::new(holder, false),
                AccountMeta::new(mint, false),
                AccountMeta::new_readonly(auth.pubkey(), true),
                AccountMeta::new_readonly(token_program_id(), false),
            ],
        ),
    )
    .expect("burn");
    assert_eq!(read_token_amount(&svm, &holder), 600_000);
    println!("[PASS] mint_and_burn (mint: {} CUs, burn: {} CUs)", cu_mint, cu_burn);
}

fn test_token_parity() {
    let mut svm = LiteSVM::new();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "mint_and_burn.so");

    let auth = new_funded_account(&mut svm, 1_000_000_000);
    let new_auth = new_funded_account(&mut svm, 1_000_000_000);
    let mint = Keypair::new();
    set_program_account(&mut svm, mint.pubkey(), token_program_id(), vec![0u8; 82], 2_000_000);

    // 1. InitializeMint2 (tag 6, decimals = 6, mintAuth = auth, freezeAuth = new_auth)
    let cu_init = send_ix(
        &mut svm,
        &auth,
        &[&auth],
        Instruction::new_with_bytes(
            prog_id,
            &[6u8, 6u8],
            vec![
                AccountMeta::new(mint.pubkey(), false),
                AccountMeta::new_readonly(auth.pubkey(), false),
                AccountMeta::new_readonly(new_auth.pubkey(), false),
                AccountMeta::new_readonly(token_program_id(), false),
            ],
        ),
    )
    .expect("initialize_mint2");

    let holder = create_spl_token_account(&mut svm, &mint.pubkey(), &auth.pubkey(), 0);

    // 2. MintToChecked (tag 2)
    let mut mint_chk = vec![2u8];
    mint_chk.extend_from_slice(&500_000u64.to_le_bytes());
    mint_chk.push(6u8);
    let cu_mint = send_ix(
        &mut svm,
        &auth,
        &[&auth],
        Instruction::new_with_bytes(
            prog_id,
            &mint_chk,
            vec![
                AccountMeta::new(mint.pubkey(), false),
                AccountMeta::new(holder, false),
                AccountMeta::new_readonly(auth.pubkey(), true),
                AccountMeta::new_readonly(token_program_id(), false),
            ],
        ),
    )
    .expect("mint_to_checked");
    assert_eq!(read_token_amount(&svm, &holder), 500_000);

    // 3. FreezeAccount (tag 4, signed by freezeAuth = new_auth) -> BurnChecked fails while frozen
    send_ix(
        &mut svm,
        &new_auth,
        &[&new_auth],
        Instruction::new_with_bytes(
            prog_id,
            &[4u8],
            vec![
                AccountMeta::new(holder, false),
                AccountMeta::new_readonly(mint.pubkey(), false),
                AccountMeta::new_readonly(new_auth.pubkey(), true),
                AccountMeta::new_readonly(token_program_id(), false),
            ],
        ),
    )
    .expect("freeze_account");

    let mut burn_chk = vec![3u8];
    burn_chk.extend_from_slice(&200_000u64.to_le_bytes());
    burn_chk.push(6u8);
    assert!(send_ix(
        &mut svm,
        &auth,
        &[&auth],
        Instruction::new_with_bytes(
            prog_id,
            &burn_chk,
            vec![
                AccountMeta::new(holder, false),
                AccountMeta::new(mint.pubkey(), false),
                AccountMeta::new_readonly(auth.pubkey(), true),
                AccountMeta::new_readonly(token_program_id(), false),
            ],
        ),
    )
    .is_err());

    // 4. ThawAccount (tag 5, signed by freezeAuth = new_auth) -> BurnChecked succeeds
    send_ix(
        &mut svm,
        &new_auth,
        &[&new_auth],
        Instruction::new_with_bytes(
            prog_id,
            &[5u8],
            vec![
                AccountMeta::new(holder, false),
                AccountMeta::new_readonly(mint.pubkey(), false),
                AccountMeta::new_readonly(new_auth.pubkey(), true),
                AccountMeta::new_readonly(token_program_id(), false),
            ],
        ),
    )
    .expect("thaw_account");

    let mut burn_chk_ok = vec![3u8];
    burn_chk_ok.extend_from_slice(&150_000u64.to_le_bytes());
    burn_chk_ok.push(6u8);
    let cu_burn = send_ix(
        &mut svm,
        &auth,
        &[&auth],
        Instruction::new_with_bytes(
            prog_id,
            &burn_chk_ok,
            vec![
                AccountMeta::new(holder, false),
                AccountMeta::new(mint.pubkey(), false),
                AccountMeta::new_readonly(auth.pubkey(), true),
                AccountMeta::new_readonly(token_program_id(), false),
            ],
        ),
    )
    .expect("burn_checked");
    assert_eq!(read_token_amount(&svm, &holder), 350_000);

    // 5. SetAuthority (tag 7, authType=0 MintTokens -> new_auth)
    send_ix(
        &mut svm,
        &auth,
        &[&auth],
        Instruction::new_with_bytes(
            prog_id,
            &[7u8, 0u8],
            vec![
                AccountMeta::new(mint.pubkey(), false),
                AccountMeta::new_readonly(auth.pubkey(), true),
                AccountMeta::new_readonly(new_auth.pubkey(), false),
                AccountMeta::new_readonly(token_program_id(), false),
            ],
        ),
    )
    .expect("set_authority");

    // Old authority fails, new authority succeeds
    assert!(send_ix(
        &mut svm,
        &auth,
        &[&auth],
        Instruction::new_with_bytes(
            prog_id,
            &mint_chk,
            vec![
                AccountMeta::new(mint.pubkey(), false),
                AccountMeta::new(holder, false),
                AccountMeta::new_readonly(auth.pubkey(), true),
                AccountMeta::new_readonly(token_program_id(), false),
            ],
        ),
    )
    .is_err());

    send_ix(
        &mut svm,
        &new_auth,
        &[&new_auth],
        Instruction::new_with_bytes(
            prog_id,
            &mint_chk,
            vec![
                AccountMeta::new(mint.pubkey(), false),
                AccountMeta::new(holder, false),
                AccountMeta::new_readonly(new_auth.pubkey(), true),
                AccountMeta::new_readonly(token_program_id(), false),
            ],
        ),
    )
    .expect("new_auth mint_to_checked");
    assert_eq!(read_token_amount(&svm, &holder), 850_000);

    println!(
        "[PASS] token_parity (initMint2: {} CUs, mintChecked: {} CUs, burnChecked: {} CUs)",
        cu_init, cu_mint, cu_burn
    );
}

fn test_remaining_and_sysvars() {
    let mut svm = LiteSVM::new().with_sysvars();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "checking_accounts.so");
    let payer = new_funded_account(&mut svm, 1_000_000_000);
    let out = Keypair::new();
    set_program_account(&mut svm, out.pubkey(), prog_id, vec![0u8; 8], 1_000_000);

    // 1. AccountCursor::forEach over variable remaining accounts (3 accounts)
    let r1 = new_funded_account(&mut svm, 1_000_000);
    let r2 = new_funded_account(&mut svm, 2_000_000);
    let r3 = new_funded_account(&mut svm, 3_000_000);
    let cu_cursor = send_ix(
        &mut svm,
        &payer,
        &[&payer],
        Instruction::new_with_bytes(
            prog_id,
            &[1u8],
            vec![
                AccountMeta::new(out.pubkey(), false),
                AccountMeta::new_readonly(r1.pubkey(), false),
                AccountMeta::new_readonly(r2.pubkey(), false),
                AccountMeta::new_readonly(r3.pubkey(), false),
            ],
        ),
    )
    .expect("account_cursor");
    let out_data = svm.get_account(&out.pubkey()).unwrap().data;
    let sum = u64::from_le_bytes(out_data[..8].try_into().unwrap());
    assert_eq!(sum, 6_000_000);

    // Duplicate remaining account must be rejected by AccountCursor.next
    assert!(send_ix(
        &mut svm,
        &payer,
        &[&payer],
        Instruction::new_with_bytes(
            prog_id,
            &[1u8],
            vec![
                AccountMeta::new(out.pubkey(), false),
                AccountMeta::new_readonly(r1.pubkey(), false),
                AccountMeta::new_readonly(r1.pubkey(), false),
            ],
        ),
    )
    .is_err());

    // 2. Zero-copy EpochSchedule + Instructions sysvar account readers
    let epoch_sysvar: Address = "SysvarEpochSched111111111111111111111111111".parse().unwrap();
    let ix_sysvar: Address = "Sysvar1nstructions1111111111111111111111111".parse().unwrap();
    let sysvar_owner = Address::new_unique();
    let mut epoch_data = vec![0u8; 33];
    epoch_data[..8].copy_from_slice(&432_000u64.to_le_bytes());
    set_program_account(&mut svm, epoch_sysvar, sysvar_owner, epoch_data, 1_000_000);
    let cu_sysvar = send_ix(
        &mut svm,
        &payer,
        &[&payer],
        Instruction::new_with_bytes(
            prog_id,
            &[2u8],
            vec![
                AccountMeta::new(out.pubkey(), false),
                AccountMeta::new_readonly(epoch_sysvar, false),
                AccountMeta::new_readonly(ix_sysvar, false),
            ],
        ),
    )
    .expect("sysvar_readers");
    let sys_data = svm.get_account(&out.pubkey()).unwrap().data;
    let packed = u64::from_le_bytes(sys_data[..8].try_into().unwrap());
    // Default LiteSVM EpochSchedule slots_per_epoch = 432000; 1 instruction at index 0 => 432000 + 1000
    assert_eq!(packed, 432_000 + 1_000);

    println!(
        "[PASS] remaining_and_sysvars (cursor: {} CUs, sysvars: {} CUs)",
        cu_cursor, cu_sysvar
    );
}

fn test_native_pda_and_return_data() {
    let mut svm = LiteSVM::new();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "checking_accounts.so");
    let payer = new_funded_account(&mut svm, 1_000_000_000);
    let out = Keypair::new();
    set_program_account(&mut svm, out.pubkey(), prog_id, vec![0u8; 8], 1_000_000);

    // 1. Canonical PDA derivation & verification (sol_try_find_program_address + sol_create_program_address)
    let seed = b"seed";
    let (expected_pda, expected_bump) =
        Address::find_program_address(&[seed, payer.pubkey().as_ref()], &prog_id);
    let mut ix_pda = vec![3u8];
    ix_pda.extend_from_slice(seed);
    let cu_pda = send_ix(
        &mut svm,
        &payer,
        &[&payer],
        Instruction::new_with_bytes(
            prog_id,
            &ix_pda,
            vec![
                AccountMeta::new(out.pubkey(), false),
                AccountMeta::new_readonly(expected_pda, false),
                AccountMeta::new_readonly(payer.pubkey(), false),
            ],
        ),
    )
    .expect("native_pda");
    let out_data = svm.get_account(&out.pubkey()).unwrap().data;
    assert_eq!(u64::from_le_bytes(out_data[..8].try_into().unwrap()), expected_bump as u64);

    // Wrong PDA must fail
    let fake_pda = Address::new_unique();
    assert!(send_ix(
        &mut svm,
        &payer,
        &[&payer],
        Instruction::new_with_bytes(
            prog_id,
            &ix_pda,
            vec![
                AccountMeta::new(out.pubkey(), false),
                AccountMeta::new_readonly(fake_pda, false),
                AccountMeta::new_readonly(payer.pubkey(), false),
            ],
        ),
    )
    .is_err());

    // 2. Return data roundtrip (sol_set_return_data + null size probe + sol_get_return_data)
    let magic: u64 = 0x1122_3344_5566_7788;
    let mut ix_ret = vec![4u8];
    ix_ret.extend_from_slice(&magic.to_le_bytes());
    let cu_ret = send_ix(
        &mut svm,
        &payer,
        &[&payer],
        Instruction::new_with_bytes(
            prog_id,
            &ix_ret,
            vec![AccountMeta::new(out.pubkey(), false)],
        ),
    )
    .expect("return_data_roundtrip");
    let ret_out = svm.get_account(&out.pubkey()).unwrap().data;
    assert_eq!(u64::from_le_bytes(ret_out[..8].try_into().unwrap()), magic);

    println!(
        "[PASS] native_pda_and_return_data (pda: {} CUs, return_data: {} CUs)",
        cu_pda, cu_ret
    );
}

fn test_amm() {
    let mut svm = LiteSVM::new();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "amm.so");

    let payer = new_funded_account(&mut svm, 5_000_000_000);
    let mint_a = create_spl_mint(&mut svm, &payer.pubkey(), 6);
    let mint_b = create_spl_mint(&mut svm, &payer.pubkey(), 6);
    let (pool, bump) = Address::find_program_address(
        &[b"pool", mint_a.as_ref(), mint_b.as_ref()],
        &prog_id,
    );
    let lp_mint = create_spl_mint(&mut svm, &pool, 6);
    let vault_a = create_spl_token_account(&mut svm, &mint_a, &pool, 0);
    let vault_b = create_spl_token_account(&mut svm, &mint_b, &pool, 0);
    let user_ata_a = create_spl_token_account(&mut svm, &mint_a, &payer.pubkey(), 10_000_000);
    let user_ata_b = create_spl_token_account(&mut svm, &mint_b, &payer.pubkey(), 20_000_000);
    let user_lp_ata = create_spl_token_account(&mut svm, &lp_mint, &payer.pubkey(), 0);

    // 1. Initialize (fee = 30 bps = 0.30%)
    let mut init_d = vec![0u8];
    init_d.extend_from_slice(&30u64.to_le_bytes());
    init_d.push(bump);
    let cu_init = send_ix(
        &mut svm,
        &payer,
        &[&payer],
        Instruction::new_with_bytes(
            prog_id,
            &init_d,
            vec![
                AccountMeta::new(payer.pubkey(), true),
                AccountMeta::new(pool, false),
                AccountMeta::new_readonly(mint_a, false),
                AccountMeta::new_readonly(mint_b, false),
                AccountMeta::new_readonly(lp_mint, false),
                AccountMeta::new_readonly(vault_a, false),
                AccountMeta::new_readonly(vault_b, false),
                AccountMeta::new_readonly(system_program_id(), false),
            ],
        ),
    )
    .expect("amm initialize");

    // 2. Deposit (1_000_000 A, 2_000_000 B -> isqrt(2e12) = 1_414_213 LP)
    let mut dep_d = vec![1u8];
    dep_d.extend_from_slice(&1_000_000u64.to_le_bytes());
    dep_d.extend_from_slice(&2_000_000u64.to_le_bytes());
    dep_d.extend_from_slice(&1_400_000u64.to_le_bytes());
    let cu_dep = send_ix(
        &mut svm,
        &payer,
        &[&payer],
        Instruction::new_with_bytes(
            prog_id,
            &dep_d,
            vec![
                AccountMeta::new(payer.pubkey(), true),
                AccountMeta::new(pool, false),
                AccountMeta::new_readonly(mint_a, false),
                AccountMeta::new_readonly(mint_b, false),
                AccountMeta::new(lp_mint, false),
                AccountMeta::new(vault_a, false),
                AccountMeta::new(vault_b, false),
                AccountMeta::new(user_ata_a, false),
                AccountMeta::new(user_ata_b, false),
                AccountMeta::new(user_lp_ata, false),
                AccountMeta::new_readonly(token_program_id(), false),
            ],
        ),
    )
    .expect("amm deposit");
    assert_eq!(read_token_amount(&svm, &vault_a), 1_000_000);
    assert_eq!(read_token_amount(&svm, &vault_b), 2_000_000);
    let lp_bal = read_token_amount(&svm, &user_lp_ata);
    assert_eq!(lp_bal, 1_414_213);

    // Negative test: duplicate vault accounts (vault_a == vault_a) must be rejected by parse_accounts
    let mut dup_swap_d = vec![2u8];
    dup_swap_d.extend_from_slice(&100_000u64.to_le_bytes());
    dup_swap_d.extend_from_slice(&1u64.to_le_bytes());
    dup_swap_d.push(1);
    assert!(send_ix(
        &mut svm,
        &payer,
        &[&payer],
        Instruction::new_with_bytes(
            prog_id,
            &dup_swap_d,
            vec![
                AccountMeta::new(payer.pubkey(), true),
                AccountMeta::new(pool, false),
                AccountMeta::new_readonly(mint_a, false),
                AccountMeta::new_readonly(mint_b, false),
                AccountMeta::new(vault_a, false),
                AccountMeta::new(vault_a, false),
                AccountMeta::new(user_ata_a, false),
                AccountMeta::new(user_ata_b, false),
                AccountMeta::new_readonly(token_program_id(), false),
            ],
        ),
    ).is_err(), "duplicate vault account must fail");

    // 3. Swap A -> B (100_000 A)
    let k_before = (read_token_amount(&svm, &vault_a) as u128) * (read_token_amount(&svm, &vault_b) as u128);
    let mut swap_d = vec![2u8];
    swap_d.extend_from_slice(&100_000u64.to_le_bytes());
    swap_d.extend_from_slice(&180_000u64.to_le_bytes());
    swap_d.push(1);
    let cu_swap = send_ix(
        &mut svm,
        &payer,
        &[&payer],
        Instruction::new_with_bytes(
            prog_id,
            &swap_d,
            vec![
                AccountMeta::new(payer.pubkey(), true),
                AccountMeta::new(pool, false),
                AccountMeta::new_readonly(mint_a, false),
                AccountMeta::new_readonly(mint_b, false),
                AccountMeta::new(vault_a, false),
                AccountMeta::new(vault_b, false),
                AccountMeta::new(user_ata_a, false),
                AccountMeta::new(user_ata_b, false),
                AccountMeta::new_readonly(token_program_id(), false),
            ],
        ),
    )
    .expect("amm swap");
    let k_after = (read_token_amount(&svm, &vault_a) as u128) * (read_token_amount(&svm, &vault_b) as u128);
    assert!(k_after >= k_before, "k invariant must not decrease");

    // 4. Withdraw all LP
    let mut wd_d = vec![3u8];
    wd_d.extend_from_slice(&lp_bal.to_le_bytes());
    wd_d.extend_from_slice(&1u64.to_le_bytes());
    wd_d.extend_from_slice(&1u64.to_le_bytes());
    let cu_wd = send_ix(
        &mut svm,
        &payer,
        &[&payer],
        Instruction::new_with_bytes(
            prog_id,
            &wd_d,
            vec![
                AccountMeta::new(payer.pubkey(), true),
                AccountMeta::new(pool, false),
                AccountMeta::new_readonly(mint_a, false),
                AccountMeta::new_readonly(mint_b, false),
                AccountMeta::new(lp_mint, false),
                AccountMeta::new(vault_a, false),
                AccountMeta::new(vault_b, false),
                AccountMeta::new(user_ata_a, false),
                AccountMeta::new(user_ata_b, false),
                AccountMeta::new(user_lp_ata, false),
                AccountMeta::new_readonly(token_program_id(), false),
            ],
        ),
    )
    .expect("amm withdraw");
    assert_eq!(read_token_amount(&svm, &user_lp_ata), 0);
    assert_eq!(read_token_amount(&svm, &vault_a), 0);
    assert_eq!(read_token_amount(&svm, &vault_b), 0);
    println!(
        "[PASS] amm (init: {} CUs, deposit: {} CUs, swap: {} CUs, withdraw: {} CUs)",
        cu_init, cu_dep, cu_swap, cu_wd
    );
}

fn test_token2022_transfer() {
    let mut svm = LiteSVM::new();
    let prog_id = Address::new_unique();
    load_so(&mut svm, prog_id, "token_transfer.so");

    let auth = new_funded_account(&mut svm, 1_000_000_000);
    let mint = create_token2022_mint(&mut svm, &auth.pubkey(), 6);
    let src = create_token2022_account(&mut svm, &mint, &auth.pubkey(), 500_000);
    let dst = create_token2022_account(&mut svm, &mint, &Address::new_unique(), 0);

    let cu = send_ix(
        &mut svm,
        &auth,
        &[&auth],
        Instruction::new_with_bytes(
            prog_id,
            &125_000u64.to_le_bytes(),
            vec![
                AccountMeta::new(src, false),
                AccountMeta::new_readonly(mint, false),
                AccountMeta::new(dst, false),
                AccountMeta::new_readonly(auth.pubkey(), true),
                AccountMeta::new_readonly(token_2022_program_id(), false),
            ],
        ),
    )
    .expect("token-2022 transfer_checked");
    assert_eq!(read_token_amount(&svm, &src), 375_000);
    assert_eq!(read_token_amount(&svm, &dst), 125_000);
    println!("[PASS] token2022_transfer ({} CUs)", cu);
}

fn test_security_regressions() {
    // 1. H4: AnchorCounter cannot be re-initialized by an attacker
    {
        let mut svm = LiteSVM::new();
        let prog_id = Address::new_unique();
        load_so(&mut svm, prog_id, "anchor_counter.so");
        let auth = new_funded_account(&mut svm, 1_000_000_000);
        let attacker = new_funded_account(&mut svm, 1_000_000_000);
        let counter = Keypair::new();
        set_program_account(&mut svm, counter.pubkey(), prog_id, vec![0u8; 48], 1_000_000);

        let ix_init: u64 = 0xed9b980d1f6dafaf;
        let mut init_data = ix_init.to_le_bytes().to_vec();
        init_data.extend_from_slice(&1u64.to_le_bytes());
        send_ix(
            &mut svm,
            &auth,
            &[&auth],
            Instruction::new_with_bytes(
                prog_id,
                &init_data,
                vec![
                    AccountMeta::new(counter.pubkey(), false),
                    AccountMeta::new_readonly(auth.pubkey(), true),
                ],
            ),
        )
        .expect("initial init");

        // Attacker re-init attempt must fail
        assert!(send_ix(
            &mut svm,
            &attacker,
            &[&attacker],
            Instruction::new_with_bytes(
                prog_id,
                &init_data,
                vec![
                    AccountMeta::new(counter.pubkey(), false),
                    AccountMeta::new_readonly(attacker.pubkey(), true),
                ],
            ),
        )
        .is_err());
    }

    // 2. C1 + H1: AMM rejects fake vaults and external/pre-minted LP mints
    {
        let mut svm = LiteSVM::new();
        let prog_id = Address::new_unique();
        load_so(&mut svm, prog_id, "amm.so");
        let payer = new_funded_account(&mut svm, 5_000_000_000);
        let mint_a = create_spl_mint(&mut svm, &payer.pubkey(), 6);
        let mint_b = create_spl_mint(&mut svm, &payer.pubkey(), 6);
        let (pool, bump) =
            Address::find_program_address(&[b"pool", mint_a.as_ref(), mint_b.as_ref()], &prog_id);
        let vault_a = create_spl_token_account(&mut svm, &mint_a, &pool, 0);
        let vault_b = create_spl_token_account(&mut svm, &mint_b, &pool, 0);

        // H1: LP mint with external authority (payer instead of pool) must fail
        let bad_lp_mint = create_spl_mint(&mut svm, &payer.pubkey(), 6);
        let mut init_d = vec![0u8];
        init_d.extend_from_slice(&30u64.to_le_bytes());
        init_d.push(bump);
        assert!(send_ix(
            &mut svm,
            &payer,
            &[&payer],
            Instruction::new_with_bytes(
                prog_id,
                &init_d,
                vec![
                    AccountMeta::new(payer.pubkey(), true),
                    AccountMeta::new(pool, false),
                    AccountMeta::new_readonly(mint_a, false),
                    AccountMeta::new_readonly(mint_b, false),
                    AccountMeta::new_readonly(bad_lp_mint, false),
                    AccountMeta::new_readonly(vault_a, false),
                    AccountMeta::new_readonly(vault_b, false),
                    AccountMeta::new_readonly(system_program_id(), false),
                ],
            ),
        )
        .is_err());

        // Proper init + deposit
        let lp_mint = create_spl_mint(&mut svm, &pool, 6);
        send_ix(
            &mut svm,
            &payer,
            &[&payer],
            Instruction::new_with_bytes(
                prog_id,
                &init_d,
                vec![
                    AccountMeta::new(payer.pubkey(), true),
                    AccountMeta::new(pool, false),
                    AccountMeta::new_readonly(mint_a, false),
                    AccountMeta::new_readonly(mint_b, false),
                    AccountMeta::new_readonly(lp_mint, false),
                    AccountMeta::new_readonly(vault_a, false),
                    AccountMeta::new_readonly(vault_b, false),
                    AccountMeta::new_readonly(system_program_id(), false),
                ],
            ),
        )
        .expect("amm init");

        let user_ata_a = create_spl_token_account(&mut svm, &mint_a, &payer.pubkey(), 10_000_000);
        let user_ata_b = create_spl_token_account(&mut svm, &mint_b, &payer.pubkey(), 10_000_000);
        let user_lp_ata = create_spl_token_account(&mut svm, &lp_mint, &payer.pubkey(), 0);
        // Swap before bootstrap (bootstrapped == 0) must fail with InvalidAccountData
        let mut pre_swap_d = vec![2u8];
        pre_swap_d.extend_from_slice(&10_000u64.to_le_bytes());
        pre_swap_d.extend_from_slice(&1u64.to_le_bytes());
        pre_swap_d.push(1u8);
        let pre_swap_err = send_ix(
            &mut svm,
            &payer,
            &[&payer],
            Instruction::new_with_bytes(
                prog_id,
                &pre_swap_d,
                vec![
                    AccountMeta::new(payer.pubkey(), true),
                    AccountMeta::new_readonly(pool, false),
                    AccountMeta::new_readonly(mint_a, false),
                    AccountMeta::new_readonly(mint_b, false),
                    AccountMeta::new(vault_a, false),
                    AccountMeta::new(vault_b, false),
                    AccountMeta::new(user_ata_a, false),
                    AccountMeta::new(user_ata_b, false),
                    AccountMeta::new_readonly(token_program_id(), false),
                ],
            ),
        )
        .unwrap_err();
        assert!(
            !pre_swap_err.contains("AlreadyProcessed") && pre_swap_err.contains("InvalidAccountData"),
            "expected InvalidAccountData on pre-bootstrap swap, got: {pre_swap_err}"
        );

        let mut dep_d = vec![1u8];
        dep_d.extend_from_slice(&1_000_000u64.to_le_bytes());
        dep_d.extend_from_slice(&1_000_000u64.to_le_bytes());
        dep_d.extend_from_slice(&1u64.to_le_bytes());
        send_ix(
            &mut svm,
            &payer,
            &[&payer],
            Instruction::new_with_bytes(
                prog_id,
                &dep_d,
                vec![
                    AccountMeta::new(payer.pubkey(), true),
                    AccountMeta::new(pool, false),
                    AccountMeta::new_readonly(mint_a, false),
                    AccountMeta::new_readonly(mint_b, false),
                    AccountMeta::new(lp_mint, false),
                    AccountMeta::new(vault_a, false),
                    AccountMeta::new(vault_b, false),
                    AccountMeta::new(user_ata_a, false),
                    AccountMeta::new(user_ata_b, false),
                    AccountMeta::new(user_lp_ata, false),
                    AccountMeta::new_readonly(token_program_id(), false),
                ],
            ),
        )
        .expect("amm deposit");

        // C1: Swap with fake vault_a (same mint_a, inflated balance) must fail
        let fake_vault_a = create_spl_token_account(&mut svm, &mint_a, &payer.pubkey(), 1_000_000_000);
        let mut swap_d = vec![2u8];
        swap_d.extend_from_slice(&10_000u64.to_le_bytes());
        swap_d.extend_from_slice(&1u64.to_le_bytes());
        swap_d.push(1u8);
        assert!(send_ix(
            &mut svm,
            &payer,
            &[&payer],
            Instruction::new_with_bytes(
                prog_id,
                &swap_d,
                vec![
                    AccountMeta::new(payer.pubkey(), true),
                    AccountMeta::new_readonly(pool, false),
                    AccountMeta::new_readonly(mint_a, false),
                    AccountMeta::new_readonly(mint_b, false),
                    AccountMeta::new(fake_vault_a, false),
                    AccountMeta::new(vault_b, false),
                    AccountMeta::new(user_ata_a, false),
                    AccountMeta::new(user_ata_b, false),
                    AccountMeta::new_readonly(token_program_id(), false),
                ],
            ),
        )
        .is_err());
    }

    // 3. C2 + H3: Escrow rejects spoofed maker_ata_b, fake vault, and violated taker quote bounds
    {
        let mut svm = LiteSVM::new();
        let prog_id = Address::new_unique();
        load_so(&mut svm, prog_id, "escrow.so");
        let maker = new_funded_account(&mut svm, 2_000_000_000);
        let taker = new_funded_account(&mut svm, 2_000_000_000);
        let mint_a = create_spl_mint(&mut svm, &maker.pubkey(), 6);
        let mint_b = create_spl_mint(&mut svm, &taker.pubkey(), 6);
        let seed: u64 = 7;
        let (escrow, bump) = Address::find_program_address(
            &[b"escrow", maker.pubkey().as_ref(), &seed.to_le_bytes()],
            &prog_id,
        );
        let maker_ata_a = create_spl_token_account(&mut svm, &mint_a, &maker.pubkey(), 1_000);
        let maker_ata_b = create_spl_token_account(&mut svm, &mint_b, &maker.pubkey(), 0);
        let taker_ata_a = create_spl_token_account(&mut svm, &mint_a, &taker.pubkey(), 0);
        let taker_ata_b = create_spl_token_account(&mut svm, &mint_b, &taker.pubkey(), 500);
        let vault = create_spl_token_account(&mut svm, &mint_a, &escrow, 0);

        let mut make_d = vec![0u8];
        make_d.extend_from_slice(&seed.to_le_bytes());
        make_d.extend_from_slice(&500u64.to_le_bytes());
        make_d.extend_from_slice(&1_000u64.to_le_bytes());
        make_d.push(bump);
        send_ix(
            &mut svm,
            &maker,
            &[&maker],
            Instruction::new_with_bytes(
                prog_id,
                &make_d,
                vec![
                    AccountMeta::new(maker.pubkey(), true),
                    AccountMeta::new(escrow, false),
                    AccountMeta::new_readonly(mint_a, false),
                    AccountMeta::new_readonly(mint_b, false),
                    AccountMeta::new(maker_ata_a, false),
                    AccountMeta::new(vault, false),
                    AccountMeta::new_readonly(system_program_id(), false),
                    AccountMeta::new_readonly(token_program_id(), false),
                ],
            ),
        )
        .expect("escrow make");

        // C2: Attacker-owned destination for mint_b must fail
        let attacker_ata_b = create_spl_token_account(&mut svm, &mint_b, &taker.pubkey(), 0);
        let mut take_d = vec![1u8];
        take_d.extend_from_slice(&500u64.to_le_bytes());
        take_d.extend_from_slice(&1_000u64.to_le_bytes());
        assert!(send_ix(
            &mut svm,
            &taker,
            &[&taker],
            Instruction::new_with_bytes(
                prog_id,
                &take_d,
                vec![
                    AccountMeta::new(taker.pubkey(), true),
                    AccountMeta::new(maker.pubkey(), false),
                    AccountMeta::new(escrow, false),
                    AccountMeta::new_readonly(mint_a, false),
                    AccountMeta::new_readonly(mint_b, false),
                    AccountMeta::new(vault, false),
                    AccountMeta::new(taker_ata_a, false),
                    AccountMeta::new(taker_ata_b, false),
                    AccountMeta::new(attacker_ata_b, false),
                    AccountMeta::new_readonly(token_program_id(), false),
                ],
            ),
        )
        .is_err());

        // H3: maxPayment < receive must fail
        let mut bad_quote = vec![1u8];
        bad_quote.extend_from_slice(&499u64.to_le_bytes());
        bad_quote.extend_from_slice(&1_000u64.to_le_bytes());
        assert!(send_ix(
            &mut svm,
            &taker,
            &[&taker],
            Instruction::new_with_bytes(
                prog_id,
                &bad_quote,
                vec![
                    AccountMeta::new(taker.pubkey(), true),
                    AccountMeta::new(maker.pubkey(), false),
                    AccountMeta::new(escrow, false),
                    AccountMeta::new_readonly(mint_a, false),
                    AccountMeta::new_readonly(mint_b, false),
                    AccountMeta::new(vault, false),
                    AccountMeta::new(taker_ata_a, false),
                    AccountMeta::new(taker_ata_b, false),
                    AccountMeta::new(maker_ata_b, false),
                    AccountMeta::new_readonly(token_program_id(), false),
                ],
            ),
        )
        .is_err());
    }

    // 4. M5: AMM bootstrap succeeds with dust donation AND >u64 intermediate product (isqrt128)
    {
        let mut svm = LiteSVM::new();
        let prog_id = Address::new_unique();
        load_so(&mut svm, prog_id, "amm.so");
        let payer = new_funded_account(&mut svm, 5_000_000_000);
        let mint_a = create_spl_mint(&mut svm, &payer.pubkey(), 6);
        let mint_b = create_spl_mint(&mut svm, &payer.pubkey(), 6);
        let (pool, bump) =
            Address::find_program_address(&[b"pool", mint_a.as_ref(), mint_b.as_ref()], &prog_id);
        let lp_mint = create_spl_mint(&mut svm, &pool, 6);
        // Large preexisting donations on BOTH vaults (so resA > 0 && resB > 0 before bootstrap):
        // - pre-bootstrap swap must still fail specifically due to `bootstrapped == 0`
        // - first deposit must still succeed without donation DoS
        let vault_a = create_spl_token_account(&mut svm, &mint_a, &pool, 100_000_000_000);
        let vault_b = create_spl_token_account(&mut svm, &mint_b, &pool, 100_000_000_000);

        let mut init_d = vec![0u8];
        init_d.extend_from_slice(&30u64.to_le_bytes());
        init_d.push(bump);
        send_ix(
            &mut svm,
            &payer,
            &[&payer],
            Instruction::new_with_bytes(
                prog_id,
                &init_d,
                vec![
                    AccountMeta::new(payer.pubkey(), true),
                    AccountMeta::new(pool, false),
                    AccountMeta::new_readonly(mint_a, false),
                    AccountMeta::new_readonly(mint_b, false),
                    AccountMeta::new_readonly(lp_mint, false),
                    AccountMeta::new_readonly(vault_a, false),
                    AccountMeta::new_readonly(vault_b, false),
                    AccountMeta::new_readonly(system_program_id(), false),
                ],
            ),
        )
        .expect("amm init with dust");

        let dep_amt: u64 = 50_000_000_000; // 5e10 * 5e10 = 2.5e21 > 2^64
        let user_ata_a = create_spl_token_account(&mut svm, &mint_a, &payer.pubkey(), dep_amt);
        let user_ata_b = create_spl_token_account(&mut svm, &mint_b, &payer.pubkey(), dep_amt);
        let user_lp_ata = create_spl_token_account(&mut svm, &lp_mint, &payer.pubkey(), 0);
        // Swap before bootstrap (bootstrapped == 0) must fail with InvalidAccountData
        let mut pre_swap_d = vec![2u8];
        pre_swap_d.extend_from_slice(&10_000u64.to_le_bytes());
        pre_swap_d.extend_from_slice(&1u64.to_le_bytes());
        pre_swap_d.push(1u8);
        let pre_swap_err = send_ix(
            &mut svm,
            &payer,
            &[&payer],
            Instruction::new_with_bytes(
                prog_id,
                &pre_swap_d,
                vec![
                    AccountMeta::new(payer.pubkey(), true),
                    AccountMeta::new_readonly(pool, false),
                    AccountMeta::new_readonly(mint_a, false),
                    AccountMeta::new_readonly(mint_b, false),
                    AccountMeta::new(vault_a, false),
                    AccountMeta::new(vault_b, false),
                    AccountMeta::new(user_ata_a, false),
                    AccountMeta::new(user_ata_b, false),
                    AccountMeta::new_readonly(token_program_id(), false),
                ],
            ),
        )
        .unwrap_err();
        assert!(
            !pre_swap_err.contains("AlreadyProcessed") && pre_swap_err.contains("InvalidAccountData"),
            "expected InvalidAccountData on pre-bootstrap swap, got: {pre_swap_err}"
        );

        let mut dep_d = vec![1u8];
        dep_d.extend_from_slice(&dep_amt.to_le_bytes());
        dep_d.extend_from_slice(&dep_amt.to_le_bytes());
        dep_d.extend_from_slice(&dep_amt.to_le_bytes());
        send_ix(
            &mut svm,
            &payer,
            &[&payer],
            Instruction::new_with_bytes(
                prog_id,
                &dep_d,
                vec![
                    AccountMeta::new(payer.pubkey(), true),
                    AccountMeta::new(pool, false),
                    AccountMeta::new_readonly(mint_a, false),
                    AccountMeta::new_readonly(mint_b, false),
                    AccountMeta::new(lp_mint, false),
                    AccountMeta::new(vault_a, false),
                    AccountMeta::new(vault_b, false),
                    AccountMeta::new(user_ata_a, false),
                    AccountMeta::new(user_ata_b, false),
                    AccountMeta::new(user_lp_ata, false),
                    AccountMeta::new_readonly(token_program_id(), false),
                ],
            ),
        )
        .expect("amm isqrt128 bootstrap with large donation");
        assert_eq!(read_token_amount(&svm, &user_lp_ata), dep_amt);

        // Withdraw all LP tokens -> lpSupply == 0, but bootstrapped == 1 must block re-bootstrap
        let mut wd_d = vec![3u8];
        wd_d.extend_from_slice(&dep_amt.to_le_bytes());
        wd_d.extend_from_slice(&0u64.to_le_bytes());
        wd_d.extend_from_slice(&0u64.to_le_bytes());
        send_ix(
            &mut svm,
            &payer,
            &[&payer],
            Instruction::new_with_bytes(
                prog_id,
                &wd_d,
                vec![
                    AccountMeta::new(payer.pubkey(), true),
                    AccountMeta::new_readonly(pool, false),
                    AccountMeta::new_readonly(mint_a, false),
                    AccountMeta::new_readonly(mint_b, false),
                    AccountMeta::new(lp_mint, false),
                    AccountMeta::new(vault_a, false),
                    AccountMeta::new(vault_b, false),
                    AccountMeta::new(user_ata_a, false),
                    AccountMeta::new(user_ata_b, false),
                    AccountMeta::new(user_lp_ata, false),
                    AccountMeta::new_readonly(token_program_id(), false),
                ],
            ),
        )
        .expect("full withdraw");

        // Re-bootstrap attempt after full burn/withdraw must fail on-chain (advance blockhash to avoid AlreadyProcessed)
        svm.expire_blockhash();
        let re_err = send_ix(
            &mut svm,
            &payer,
            &[&payer],
            Instruction::new_with_bytes(
                prog_id,
                &dep_d,
                vec![
                    AccountMeta::new(payer.pubkey(), true),
                    AccountMeta::new(pool, false),
                    AccountMeta::new_readonly(mint_a, false),
                    AccountMeta::new_readonly(mint_b, false),
                    AccountMeta::new(lp_mint, false),
                    AccountMeta::new(vault_a, false),
                    AccountMeta::new(vault_b, false),
                    AccountMeta::new(user_ata_a, false),
                    AccountMeta::new(user_ata_b, false),
                    AccountMeta::new(user_lp_ata, false),
                    AccountMeta::new_readonly(token_program_id(), false),
                ],
            ),
        )
        .unwrap_err();
        assert!(
            !re_err.contains("AlreadyProcessed") && re_err.contains("InvalidAccountData"),
            "expected InvalidAccountData on re-bootstrap, got: {re_err}"
        );
    }

    // 5. M4: Prefunded PDA accounts (non-zero lamports, zero data, System-owned) do NOT block AMM init
    {
        let mut svm = LiteSVM::new();
        let prog_id = Address::new_unique();
        load_so(&mut svm, prog_id, "amm.so");
        let payer = new_funded_account(&mut svm, 5_000_000_000);
        let mint_a = create_spl_mint(&mut svm, &payer.pubkey(), 6);
        let mint_b = create_spl_mint(&mut svm, &payer.pubkey(), 6);
        let (pool, bump) =
            Address::find_program_address(&[b"pool", mint_a.as_ref(), mint_b.as_ref()], &prog_id);
        // Griefing attempt: prefund `pool` with 1_000_000 lamports (> 0-byte rent minimum) before init
        svm.airdrop(&pool, 1_000_000).unwrap();
        let lp_mint = create_spl_mint(&mut svm, &pool, 6);
        let vault_a = create_spl_token_account(&mut svm, &mint_a, &pool, 0);
        let vault_b = create_spl_token_account(&mut svm, &mint_b, &pool, 0);

        let mut init_d = vec![0u8];
        init_d.extend_from_slice(&30u64.to_le_bytes());
        init_d.push(bump);
        send_ix(
            &mut svm,
            &payer,
            &[&payer],
            Instruction::new_with_bytes(
                prog_id,
                &init_d,
                vec![
                    AccountMeta::new(payer.pubkey(), true),
                    AccountMeta::new(pool, false),
                    AccountMeta::new_readonly(mint_a, false),
                    AccountMeta::new_readonly(mint_b, false),
                    AccountMeta::new_readonly(lp_mint, false),
                    AccountMeta::new_readonly(vault_a, false),
                    AccountMeta::new_readonly(vault_b, false),
                    AccountMeta::new_readonly(system_program_id(), false),
                ],
            ),
        )
        .expect("prefunded AMM pool init must succeed");
    }

    println!("[PASS] security_regressions (H4 re-init, H1 LP mint, C1 fake vault, C2 fake dest, H3 quote, M5 isqrt128, M4 prefund)");
}

fn main() {
    let filter = std::env::args().nth(1);
    let tests: &[(&str, fn())] = &[
        ("hello_solana", test_hello_solana),
        ("checking_accounts", test_checking_accounts),
        ("counter", test_counter),
        ("close_account", test_close_account),
        ("create_account", test_create_account),
        ("transfer_sol", test_transfer_sol),
        ("pda_rent_payer", test_pda_rent_payer),
        ("token_transfer", test_token_transfer),
        ("escrow", test_escrow),
        ("anchor_counter", test_anchor_counter),
        ("token_vault", test_token_vault),
        ("mint_and_burn", test_mint_and_burn),
        ("token_parity", test_token_parity),
        ("remaining_and_sysvars", test_remaining_and_sysvars),
        ("native_pda_and_return_data", test_native_pda_and_return_data),
        ("amm", test_amm),
        ("token2022_transfer", test_token2022_transfer),
        ("security_regressions", test_security_regressions),
    ];
    let mut ran = 0usize;
    for (name, f) in tests {
        if let Some(ref flt) = filter {
            if !name.contains(flt.as_str()) {
                continue;
            }
        }
        f();
        ran += 1;
    }
    assert!(ran > 0, "no test matched filter {:?}", filter);
    if filter.is_none() {
        println!("All {} geppetto-tests passed!", ran);
    } else {
        println!("Passed {} filtered geppetto-test(s)!", ran);
    }
}
