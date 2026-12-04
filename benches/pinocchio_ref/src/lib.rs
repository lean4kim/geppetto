#![no_std]

use pinocchio::{
    default_allocator, nostd_panic_handler, program_entrypoint, AccountView, Address, ProgramResult,
};
use pinocchio_log::log;

program_entrypoint!(process_instruction);
default_allocator!();
nostd_panic_handler!();

pub fn process_instruction(
    _program_id: &Address,
    _accounts: &[AccountView],
    _instruction_data: &[u8],
) -> ProgramResult {
    log!("Hello, Solana from Pinocchio!");
    Ok(())
}
