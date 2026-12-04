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

    // Happy path
    let ix = Instruction::new_with_bytes(
        prog_id,
        &[],
        vec![
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new(target.pubkey(), false),
        ],
    );
    let cu = send_ix(&mut svm, &payer, &[&payer], ix).expect("checking_accounts should succeed");

    // Wrong owner should fail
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

    // Wrong data len should fail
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

    // 1. Initialize to 41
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

    // 2. Increment -> 42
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
    let count = u64::from_le_bytes(acc.data[0..8].try_into().unwrap());
    assert_eq!(count, 42);
    assert_eq!(&acc.data[8..40], authority.pubkey().as_ref());

    // 3. Unauthorized increment must fail
    let bad_inc = Instruction::new_with_bytes(
        prog_id,
        &[1u8],
        vec![
            AccountMeta::new(counter.pubkey(), false),
            AccountMeta::new_readonly(intruder.pubkey(), true),
        ],
    );
    assert!(send_ix(&mut svm, &intruder, &[&intruder], bad_inc).is_err());

    // 4. Decrement -> 41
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
    assert!(svm.get_account(&target.pubkey()).is_none() || svm.get_account(&target.pubkey()).unwrap().lamports == 0);
    println!("[PASS] close_account ({} CUs)", cu);
}

fn main() {
    test_hello_solana();
    test_checking_accounts();
    test_counter();
    test_close_account();
    println!("All geppetto-tests passed!");
}
