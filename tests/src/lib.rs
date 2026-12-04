use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::{Message, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use std::path::PathBuf;
use std::str::FromStr;

pub fn system_program_id() -> Address {
    Address::from_str("11111111111111111111111111111111").unwrap()
}

pub fn token_program_id() -> Address {
    Address::from_str("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA").unwrap()
}

pub fn build_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .join("build")
}

pub fn load_so(svm: &mut LiteSVM, program_id: Address, filename: &str) -> usize {
    let path = build_dir().join(filename);
    let bytes = std::fs::read(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {}", path.display(), e));
    let len = bytes.len();
    svm.add_program(program_id, &bytes).unwrap();
    len
}

pub fn send_ix(
    svm: &mut LiteSVM,
    payer: &Keypair,
    signers: &[&Keypair],
    ix: Instruction,
) -> Result<u64, String> {
    let blockhash = svm.latest_blockhash();
    let msg = Message::new_with_blockhash(&[ix], Some(&payer.pubkey()), &blockhash);
    let tx = VersionedTransaction::try_new(VersionedMessage::Legacy(msg), signers).unwrap();
    match svm.send_transaction(tx) {
        Ok(meta) => Ok(meta.compute_units_consumed),
        Err(e) => Err(format!("{:?}", e.err)),
    }
}

pub fn new_funded_account(svm: &mut LiteSVM, lamports: u64) -> Keypair {
    let kp = Keypair::new();
    svm.airdrop(&kp.pubkey(), lamports).unwrap();
    kp
}

pub fn set_program_account(
    svm: &mut LiteSVM,
    addr: Address,
    owner: Address,
    data: Vec<u8>,
    lamports: u64,
) {
    svm.set_account(
        addr,
        Account {
            lamports,
            data,
            owner,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
}

pub fn create_spl_mint(svm: &mut LiteSVM, authority: &Address, decimals: u8) -> Address {
    let mint = Keypair::new().pubkey();
    let mut data = vec![0u8; 82];
    data[0..4].copy_from_slice(&1u32.to_le_bytes());
    data[4..36].copy_from_slice(authority.as_ref());
    data[44] = decimals;
    data[45] = 1; // is_initialized
    set_program_account(svm, mint, token_program_id(), data, 2_000_000);
    mint
}

pub fn create_spl_token_account(
    svm: &mut LiteSVM,
    mint: &Address,
    owner: &Address,
    amount: u64,
) -> Address {
    let acc = Keypair::new().pubkey();
    let mut data = vec![0u8; 165];
    data[0..32].copy_from_slice(mint.as_ref());
    data[32..64].copy_from_slice(owner.as_ref());
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1; // AccountState::Initialized
    set_program_account(svm, acc, token_program_id(), data, 2_500_000);
    acc
}

pub fn read_token_amount(svm: &LiteSVM, acc: &Address) -> u64 {
    let account = svm.get_account(acc).expect("token account missing");
    u64::from_le_bytes(account.data[64..72].try_into().unwrap())
}

pub fn token_2022_program_id() -> Address {
    Address::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb")
}

pub fn create_token2022_mint(svm: &mut LiteSVM, authority: &Address, decimals: u8) -> Address {
    let mint = Keypair::new().pubkey();
    let mut data = vec![0u8; 82];
    data[0..4].copy_from_slice(&1u32.to_le_bytes());
    data[4..36].copy_from_slice(authority.as_ref());
    data[44] = decimals;
    data[45] = 1;
    set_program_account(svm, mint, token_2022_program_id(), data, 2_000_000);
    mint
}

pub fn create_token2022_account(
    svm: &mut LiteSVM,
    mint: &Address,
    owner: &Address,
    amount: u64,
) -> Address {
    let acc = Keypair::new().pubkey();
    let mut data = vec![0u8; 165];
    data[0..32].copy_from_slice(mint.as_ref());
    data[32..64].copy_from_slice(owner.as_ref());
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1;
    set_program_account(svm, acc, token_2022_program_id(), data, 2_500_000);
    acc
}
