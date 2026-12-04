#![no_std]

use pinocchio::{
    default_allocator, nostd_panic_handler, program_entrypoint, AccountView, Address,
    error::ProgramError, ProgramResult,
};

program_entrypoint!(process_instruction);
default_allocator!();
nostd_panic_handler!();

pub fn process_instruction(
    program_id: &Address,
    accounts: &[AccountView],
    instruction_data: &[u8],
) -> ProgramResult {
    if accounts.len() < 2 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let counter = &accounts[0];
    let authority = &accounts[1];
    if !counter.is_writable() {
        return Err(ProgramError::InvalidAccountData);
    }
    if unsafe { counter.owner() } != program_id {
        return Err(ProgramError::IllegalOwner);
    }
    if counter.data_len() != 40 {
        return Err(ProgramError::AccountDataTooSmall);
    }
    if !authority.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let tag = *instruction_data.first().ok_or(ProgramError::InvalidInstructionData)?;
    let mut data = counter.try_borrow_mut()?;
    match tag {
        0 => {
            if instruction_data.len() < 9 {
                return Err(ProgramError::InvalidInstructionData);
            }
            data[0..8].copy_from_slice(&instruction_data[1..9]);
            data[8..40].copy_from_slice(authority.address().as_ref());
        }
        1 => {
            if &data[8..40] != authority.address().as_ref() {
                return Err(ProgramError::MissingRequiredSignature);
            }
            let cur = u64::from_le_bytes(data[0..8].try_into().unwrap());
            let next = cur.checked_add(1).ok_or(ProgramError::ArithmeticOverflow)?;
            data[0..8].copy_from_slice(&next.to_le_bytes());
        }
        2 => {
            if &data[8..40] != authority.address().as_ref() {
                return Err(ProgramError::MissingRequiredSignature);
            }
            let cur = u64::from_le_bytes(data[0..8].try_into().unwrap());
            if cur == 0 {
                return Err(ProgramError::ArithmeticOverflow);
            }
            data[0..8].copy_from_slice(&(cur - 1).to_le_bytes());
        }
        _ => return Err(ProgramError::InvalidInstructionData),
    }
    Ok(())
}
