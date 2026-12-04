#![no_std]

use pinocchio::{
    default_allocator, nostd_panic_handler, program_entrypoint, AccountView, Address,
    error::ProgramError, ProgramResult,
};
use pinocchio_system::instructions::Transfer;

program_entrypoint!(process_instruction);
default_allocator!();
nostd_panic_handler!();

pub fn process_instruction(
    _program_id: &Address,
    accounts: &[AccountView],
    instruction_data: &[u8],
) -> ProgramResult {
    if accounts.len() < 3 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if instruction_data.len() < 9 || instruction_data[0] != 0 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let from = &accounts[0];
    let to = &accounts[1];
    if !from.is_signer() || !from.is_writable() || !to.is_writable() {
        return Err(ProgramError::InvalidAccountData);
    }
    let lamports = u64::from_le_bytes(instruction_data[1..9].try_into().unwrap());
    Transfer { from, to, lamports }.invoke()
}
