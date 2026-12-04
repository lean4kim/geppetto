#![no_std]

use pinocchio::{
    cpi::{invoke_signed, Seed, Signer},
    instruction::{InstructionAccount, InstructionView},
    default_allocator, nostd_panic_handler, program_entrypoint,
    error::ProgramError,
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::CreateAccount;

program_entrypoint!(process_instruction);
default_allocator!();
nostd_panic_handler!();

const POOL_DISC: u64 = 0x4c4f4f504d4d4101;
const POOL_SIZE: usize = 120;
const OFF_DISC: usize = 0;
const OFF_MINT_A: usize = 8;
const OFF_MINT_B: usize = 40;
const OFF_LP_MINT: usize = 72;
const OFF_FEE_BPS: usize = 104;
const OFF_BUMP: usize = 112;

const TOKEN_ACCOUNT_LEN: usize = 165;
const MINT_LEN: usize = 82;

const TOKEN_PROGRAM_ID: Address = Address::new_from_array([
    0x06, 0xdd, 0xf6, 0xe1, 0xd7, 0x65, 0xa1, 0x93, 0xd9, 0xcb, 0xe1, 0x46, 0xce, 0xeb, 0x79, 0xac,
    0x1c, 0xb4, 0x85, 0xed, 0x5f, 0x5b, 0x37, 0x91, 0x3a, 0x8c, 0xf5, 0x85, 0x7e, 0xff, 0x00, 0xa9,
]);

#[inline(always)]
fn read_u64_le(slice: &[u8], off: usize) -> Result<u64, ProgramError> {
    let bytes: [u8; 8] = slice
        .get(off..off + 8)
        .and_then(|s| s.try_into().ok())
        .ok_or(ProgramError::InvalidInstructionData)?;
    Ok(u64::from_le_bytes(bytes))
}

#[inline(always)]
fn read_u8(slice: &[u8], off: usize) -> Result<u8, ProgramError> {
    slice.get(off).copied().ok_or(ProgramError::InvalidInstructionData)
}

#[inline(always)]
fn check_token_program(tok_prog: &AccountView) -> ProgramResult {
    if tok_prog.address() != &TOKEN_PROGRAM_ID {
        return Err(ProgramError::IncorrectProgramId);
    }
    Ok(())
}

#[inline(always)]
fn mul_div64(a: u64, b: u64, d: u64) -> Result<u64, ProgramError> {
    if d == 0 {
        return Err(ProgramError::ArithmeticOverflow);
    }
    let res = ((a as u128) * (b as u128)) / (d as u128);
    u64::try_from(res).map_err(|_| ProgramError::ArithmeticOverflow)
}

#[inline(always)]
fn isqrt64(n: u64) -> u64 {
    if n == 0 {
        return 0;
    }
    if n < 4 {
        return 1;
    }
    let mut prev = (n >> 1) + 1;
    let mut x = (prev + n / prev) >> 1;
    let mut fuel = 64u32;
    while fuel > 0 && x < prev {
        prev = x;
        x = (x + n / x) >> 1;
        fuel -= 1;
    }
    prev
}

#[inline(always)]
fn token_amount(acc: &AccountView) -> Result<u64, ProgramError> {
    let data = unsafe { acc.borrow_unchecked() };
    let bytes: [u8; 8] = data
        .get(64..72)
        .and_then(|s| s.try_into().ok())
        .ok_or(ProgramError::AccountDataTooSmall)?;
    Ok(u64::from_le_bytes(bytes))
}

#[inline(always)]
fn mint_supply(mint: &AccountView) -> Result<u64, ProgramError> {
    let data = unsafe { mint.borrow_unchecked() };
    let bytes: [u8; 8] = data
        .get(36..44)
        .and_then(|s| s.try_into().ok())
        .ok_or(ProgramError::AccountDataTooSmall)?;
    Ok(u64::from_le_bytes(bytes))
}

#[inline(always)]
fn mint_decimals(mint: &AccountView) -> Result<u8, ProgramError> {
    let data = unsafe { mint.borrow_unchecked() };
    data.get(44).copied().ok_or(ProgramError::AccountDataTooSmall)
}

fn cpi_transfer_checked(
    tok_prog: &AccountView,
    source: &AccountView,
    mint: &AccountView,
    dest: &AccountView,
    authority: &AccountView,
    amount: u64,
    decimals: u8,
    signers: &[Signer],
) -> ProgramResult {
    let mut data = [0u8; 10];
    data[0] = 12;
    data[1..9].copy_from_slice(&amount.to_le_bytes());
    data[9] = decimals;
    let accounts = [
        InstructionAccount::writable(source.address()),
        InstructionAccount::readonly(mint.address()),
        InstructionAccount::writable(dest.address()),
        InstructionAccount::readonly_signer(authority.address()),
    ];
    let ix = InstructionView {
        program_id: tok_prog.address(),
        accounts: &accounts,
        data: &data,
    };
    invoke_signed(&ix, &[source, mint, dest, authority], signers)
}

fn cpi_mint_to(
    tok_prog: &AccountView,
    mint: &AccountView,
    dest: &AccountView,
    authority: &AccountView,
    amount: u64,
    signers: &[Signer],
) -> ProgramResult {
    let mut data = [0u8; 9];
    data[0] = 7;
    data[1..9].copy_from_slice(&amount.to_le_bytes());
    let accounts = [
        InstructionAccount::writable(mint.address()),
        InstructionAccount::writable(dest.address()),
        InstructionAccount::readonly_signer(authority.address()),
    ];
    let ix = InstructionView {
        program_id: tok_prog.address(),
        accounts: &accounts,
        data: &data,
    };
    invoke_signed(&ix, &[mint, dest, authority], signers)
}

fn cpi_burn(
    tok_prog: &AccountView,
    account: &AccountView,
    mint: &AccountView,
    authority: &AccountView,
    amount: u64,
) -> ProgramResult {
    let mut data = [0u8; 9];
    data[0] = 8;
    data[1..9].copy_from_slice(&amount.to_le_bytes());
    let accounts = [
        InstructionAccount::writable(account.address()),
        InstructionAccount::writable(mint.address()),
        InstructionAccount::readonly_signer(authority.address()),
    ];
    let ix = InstructionView {
        program_id: tok_prog.address(),
        accounts: &accounts,
        data: &data,
    };
    invoke_signed(&ix, &[account, mint, authority], &[])
}

fn verify_pool(
    program_id: &Address,
    pool: &AccountView,
    mint_a: &AccountView,
    mint_b: &AccountView,
    lp_mint: Option<&AccountView>,
) -> Result<(u64, u8), ProgramError> {
    if !pool.owned_by(program_id) {
        return Err(ProgramError::IllegalOwner);
    }
    let data = unsafe { pool.borrow_unchecked() };
    if data.len() != POOL_SIZE {
        return Err(ProgramError::AccountDataTooSmall);
    }
    let disc = u64::from_le_bytes(data[OFF_DISC..OFF_DISC + 8].try_into().unwrap());
    if disc != POOL_DISC {
        return Err(ProgramError::InvalidAccountData);
    }
    if &data[OFF_MINT_A..OFF_MINT_A + 32] != mint_a.address().as_ref()
        || &data[OFF_MINT_B..OFF_MINT_B + 32] != mint_b.address().as_ref()
    {
        return Err(ProgramError::InvalidAccountData);
    }
    if let Some(lp) = lp_mint {
        if &data[OFF_LP_MINT..OFF_LP_MINT + 32] != lp.address().as_ref() {
            return Err(ProgramError::InvalidAccountData);
        }
    }
    let fee_bps = u64::from_le_bytes(data[OFF_FEE_BPS..OFF_FEE_BPS + 8].try_into().unwrap());
    let bump = data[OFF_BUMP];
    Ok((fee_bps, bump))
}

fn handle_initialize(program_id: &Address, accounts: &[AccountView], payload: &[u8]) -> ProgramResult {
    if accounts.len() < 8 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let payer = &accounts[0];
    let pool = &accounts[1];
    let mint_a = &accounts[2];
    let mint_b = &accounts[3];
    let lp_mint = &accounts[4];
    let vault_a = &accounts[5];
    let vault_b = &accounts[6];
    let _sys_prog = &accounts[7];

    if !payer.is_signer() || !payer.is_writable() || !pool.is_writable() {
        return Err(ProgramError::InvalidAccountData);
    }
    if pool.data_len() != 0 || pool.lamports() != 0 {
        return Err(ProgramError::AccountAlreadyInitialized);
    }
    if mint_a.data_len() < MINT_LEN
        || mint_b.data_len() < MINT_LEN
        || lp_mint.data_len() < MINT_LEN
        || vault_a.data_len() < TOKEN_ACCOUNT_LEN
        || vault_b.data_len() < TOKEN_ACCOUNT_LEN
    {
        return Err(ProgramError::AccountDataTooSmall);
    }
    if mint_a.address() == mint_b.address() {
        return Err(ProgramError::InvalidAccountData);
    }
    let fee_bps = read_u64_le(payload, 0)?;
    let bump = read_u8(payload, 8)?;
    if fee_bps >= 10000 {
        return Err(ProgramError::InvalidInstructionData);
    }

    let bump_slice = [bump];
    let seeds = [
        Seed::from(b"pool"),
        Seed::from(mint_a.address().as_ref()),
        Seed::from(mint_b.address().as_ref()),
        Seed::from(&bump_slice),
    ];
    let derived = Address::create_program_address(
        &[b"pool", mint_a.address().as_ref(), mint_b.address().as_ref(), &bump_slice],
        program_id,
    )?;
    if &derived != pool.address() {
        return Err(ProgramError::InvalidSeeds);
    }

    let lamports = 1_000_000_000u64.min((POOL_SIZE as u64 + 128) * 6960);
    let signer = Signer::from(&seeds);
    CreateAccount {
        from: payer,
        to: pool,
        lamports,
        space: POOL_SIZE as u64,
        owner: program_id,
    }
    .invoke_signed(&[signer])?;

    let data = unsafe { pool.borrow_unchecked_mut() };
    data[OFF_DISC..OFF_DISC + 8].copy_from_slice(&POOL_DISC.to_le_bytes());
    data[OFF_MINT_A..OFF_MINT_A + 32].copy_from_slice(mint_a.address().as_ref());
    data[OFF_MINT_B..OFF_MINT_B + 32].copy_from_slice(mint_b.address().as_ref());
    data[OFF_LP_MINT..OFF_LP_MINT + 32].copy_from_slice(lp_mint.address().as_ref());
    data[OFF_FEE_BPS..OFF_FEE_BPS + 8].copy_from_slice(&fee_bps.to_le_bytes());
    data[OFF_BUMP] = bump;
    Ok(())
}

fn handle_deposit(program_id: &Address, accounts: &[AccountView], payload: &[u8]) -> ProgramResult {
    if accounts.len() < 11 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let user = &accounts[0];
    let pool = &accounts[1];
    let mint_a = &accounts[2];
    let mint_b = &accounts[3];
    let lp_mint = &accounts[4];
    let vault_a = &accounts[5];
    let vault_b = &accounts[6];
    let user_ata_a = &accounts[7];
    let user_ata_b = &accounts[8];
    let user_lp_ata = &accounts[9];
    let tok_prog = &accounts[10];

    if !user.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    check_token_program(tok_prog)?;
    let (_, bump) = verify_pool(program_id, pool, mint_a, mint_b, Some(lp_mint))?;
    if !lp_mint.is_writable()
        || !vault_a.is_writable()
        || !vault_b.is_writable()
        || !user_ata_a.is_writable()
        || !user_ata_b.is_writable()
        || !user_lp_ata.is_writable()
    {
        return Err(ProgramError::InvalidAccountData);
    }

    let amount_a = read_u64_le(payload, 0)?;
    let amount_b = read_u64_le(payload, 8)?;
    let min_lp = read_u64_le(payload, 16)?;
    if amount_a == 0 || amount_b == 0 {
        return Err(ProgramError::InvalidInstructionData);
    }

    let res_a = token_amount(vault_a)?;
    let res_b = token_amount(vault_b)?;
    let lp_supply = mint_supply(lp_mint)?;
    let lp_to_mint = if lp_supply == 0 {
        let prod = amount_a.checked_mul(amount_b).ok_or(ProgramError::ArithmeticOverflow)?;
        isqrt64(prod)
    } else {
        if res_a == 0 || res_b == 0 {
            return Err(ProgramError::InvalidAccountData);
        }
        let lp_a = mul_div64(amount_a, lp_supply, res_a)?;
        let lp_b = mul_div64(amount_b, lp_supply, res_b)?;
        lp_a.min(lp_b)
    };
    if lp_to_mint < min_lp || lp_to_mint == 0 {
        return Err(ProgramError::Custom(6002));
    }

    let dec_a = mint_decimals(mint_a)?;
    let dec_b = mint_decimals(mint_b)?;
    cpi_transfer_checked(tok_prog, user_ata_a, mint_a, vault_a, user, amount_a, dec_a, &[])?;
    cpi_transfer_checked(tok_prog, user_ata_b, mint_b, vault_b, user, amount_b, dec_b, &[])?;

    let bump_slice = [bump];
    let seeds = [
        Seed::from(b"pool"),
        Seed::from(mint_a.address().as_ref()),
        Seed::from(mint_b.address().as_ref()),
        Seed::from(&bump_slice),
    ];
    let signer = Signer::from(&seeds);
    cpi_mint_to(tok_prog, lp_mint, user_lp_ata, pool, lp_to_mint, &[signer])
}

fn handle_swap(program_id: &Address, accounts: &[AccountView], payload: &[u8]) -> ProgramResult {
    if accounts.len() < 9 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let user = &accounts[0];
    let pool = &accounts[1];
    let mint_a = &accounts[2];
    let mint_b = &accounts[3];
    let vault_a = &accounts[4];
    let vault_b = &accounts[5];
    let user_ata_a = &accounts[6];
    let user_ata_b = &accounts[7];
    let tok_prog = &accounts[8];

    if !user.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    check_token_program(tok_prog)?;
    let (fee_bps, bump) = verify_pool(program_id, pool, mint_a, mint_b, None)?;
    if !vault_a.is_writable()
        || !vault_b.is_writable()
        || !user_ata_a.is_writable()
        || !user_ata_b.is_writable()
    {
        return Err(ProgramError::InvalidAccountData);
    }

    let amount_in = read_u64_le(payload, 0)?;
    let min_out = read_u64_le(payload, 8)?;
    let a_to_b = read_u8(payload, 16)?;
    if amount_in == 0 {
        return Err(ProgramError::InvalidInstructionData);
    }

    let res_a = token_amount(vault_a)?;
    let res_b = token_amount(vault_b)?;
    if res_a == 0 || res_b == 0 {
        return Err(ProgramError::InvalidAccountData);
    }
    let amount_in_net = mul_div64(amount_in, 10000 - fee_bps, 10000)?;
    let dec_a = mint_decimals(mint_a)?;
    let dec_b = mint_decimals(mint_b)?;
    let bump_slice = [bump];
    let seeds = [
        Seed::from(b"pool"),
        Seed::from(mint_a.address().as_ref()),
        Seed::from(mint_b.address().as_ref()),
        Seed::from(&bump_slice),
    ];
    let signer = Signer::from(&seeds);

    if a_to_b != 0 {
        let denom = res_a.checked_add(amount_in_net).ok_or(ProgramError::ArithmeticOverflow)?;
        let amount_out = mul_div64(amount_in_net, res_b, denom)?;
        if amount_out < min_out || amount_out == 0 || amount_out >= res_b {
            return Err(ProgramError::Custom(6003));
        }
        cpi_transfer_checked(tok_prog, user_ata_a, mint_a, vault_a, user, amount_in, dec_a, &[])?;
        cpi_transfer_checked(tok_prog, vault_b, mint_b, user_ata_b, pool, amount_out, dec_b, &[signer])
    } else {
        let denom = res_b.checked_add(amount_in_net).ok_or(ProgramError::ArithmeticOverflow)?;
        let amount_out = mul_div64(amount_in_net, res_a, denom)?;
        if amount_out < min_out || amount_out == 0 || amount_out >= res_a {
            return Err(ProgramError::Custom(6003));
        }
        cpi_transfer_checked(tok_prog, user_ata_b, mint_b, vault_b, user, amount_in, dec_b, &[])?;
        cpi_transfer_checked(tok_prog, vault_a, mint_a, user_ata_a, pool, amount_out, dec_a, &[signer])
    }
}

fn handle_withdraw(program_id: &Address, accounts: &[AccountView], payload: &[u8]) -> ProgramResult {
    if accounts.len() < 11 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let user = &accounts[0];
    let pool = &accounts[1];
    let mint_a = &accounts[2];
    let mint_b = &accounts[3];
    let lp_mint = &accounts[4];
    let vault_a = &accounts[5];
    let vault_b = &accounts[6];
    let user_ata_a = &accounts[7];
    let user_ata_b = &accounts[8];
    let user_lp_ata = &accounts[9];
    let tok_prog = &accounts[10];

    if !user.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    check_token_program(tok_prog)?;
    let (_, bump) = verify_pool(program_id, pool, mint_a, mint_b, Some(lp_mint))?;
    if !lp_mint.is_writable()
        || !vault_a.is_writable()
        || !vault_b.is_writable()
        || !user_ata_a.is_writable()
        || !user_ata_b.is_writable()
        || !user_lp_ata.is_writable()
    {
        return Err(ProgramError::InvalidAccountData);
    }

    let lp_amount = read_u64_le(payload, 0)?;
    let min_a = read_u64_le(payload, 8)?;
    let min_b = read_u64_le(payload, 16)?;
    if lp_amount == 0 {
        return Err(ProgramError::InvalidInstructionData);
    }

    let res_a = token_amount(vault_a)?;
    let res_b = token_amount(vault_b)?;
    let lp_supply = mint_supply(lp_mint)?;
    if lp_supply == 0 || lp_amount > lp_supply {
        return Err(ProgramError::InvalidInstructionData);
    }
    let amount_a = mul_div64(lp_amount, res_a, lp_supply)?;
    let amount_b = mul_div64(lp_amount, res_b, lp_supply)?;
    if amount_a < min_a || amount_b < min_b {
        return Err(ProgramError::Custom(6004));
    }

    cpi_burn(tok_prog, user_lp_ata, lp_mint, user, lp_amount)?;
    let dec_a = mint_decimals(mint_a)?;
    let dec_b = mint_decimals(mint_b)?;
    let bump_slice = [bump];
    let seeds = [
        Seed::from(b"pool"),
        Seed::from(mint_a.address().as_ref()),
        Seed::from(mint_b.address().as_ref()),
        Seed::from(&bump_slice),
    ];
    let signer1 = Signer::from(&seeds);
    let signer2 = Signer::from(&seeds);
    cpi_transfer_checked(tok_prog, vault_a, mint_a, user_ata_a, pool, amount_a, dec_a, &[signer1])?;
    cpi_transfer_checked(tok_prog, vault_b, mint_b, user_ata_b, pool, amount_b, dec_b, &[signer2])
}

pub fn process_instruction(
    program_id: &Address,
    accounts: &[AccountView],
    instruction_data: &[u8],
) -> ProgramResult {
    let (&tag, payload) = instruction_data
        .split_first()
        .ok_or(ProgramError::InvalidInstructionData)?;
    match tag {
        0 => handle_initialize(program_id, accounts, payload),
        1 => handle_deposit(program_id, accounts, payload),
        2 => handle_swap(program_id, accounts, payload),
        3 => handle_withdraw(program_id, accounts, payload),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}
