import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  Keypair,
  LAMPORTS_PER_SOL,
  PublicKey,
  Transaction,
  TransactionInstruction,
} from "@solana/web3.js";
import { BorshCoder, type Idl } from "@coral-xyz/anchor";
import BN from "bn.js";
import { LiteSVM } from "litesvm";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const SO_PATH = path.resolve(__dirname, "../../build/anchor_counter.so");
const IDL_PATH = path.resolve(__dirname, "../../idl/anchor_counter.json");

type Address = Parameters<LiteSVM["getAccount"]>[0];
type KitTx = Parameters<LiteSVM["sendTransaction"]>[0];

const addr = (pk: PublicKey): Address => pk.toBase58() as Address;

function toKitTx(tx: Transaction): KitTx {
  const messageBytes = new Uint8Array(tx.serializeMessage());
  const signatures: Record<string, Uint8Array> = {};
  for (const sig of tx.signatures) {
    if (!sig.signature) throw new Error(`Missing signature for ${sig.publicKey.toBase58()}`);
    signatures[sig.publicKey.toBase58()] = new Uint8Array(sig.signature);
  }
  return { messageBytes, signatures } as unknown as KitTx;
}

interface IdlJson {
  metadata: { name: string; version: string };
  instructions: Array<{
    name: string;
    discriminator: number[];
    accounts: Array<{ name: string; writable: boolean; signer: boolean }>;
    args: Array<{ name: string; type: string }>;
  }>;
  accounts: Array<{ name: string; discriminator: number[] }>;
}

function buildIxFromIdl(
  idl: IdlJson,
  coder: BorshCoder,
  programId: PublicKey,
  ixName: string,
  accountMap: Record<string, PublicKey>,
  args: Record<string, unknown> = {}
): TransactionInstruction {
  const ixDef = idl.instructions.find((i) => i.name === ixName);
  assert.ok(ixDef, `Instruction ${ixName} not found in IDL`);

  const keys = ixDef.accounts.map((acc) => {
    const pubkey = accountMap[acc.name];
    assert.ok(pubkey, `Missing account ${acc.name} for ${ixName}`);
    return { pubkey, isWritable: acc.writable, isSigner: acc.signer };
  });

  const data = coder.instruction.encode(ixName, args);
  return new TransactionInstruction({ programId, keys, data });
}

function send(svm: LiteSVM, payer: Keypair, signers: Keypair[], ix: TransactionInstruction) {
  const tx = new Transaction();
  tx.recentBlockhash = svm.latestBlockhash();
  tx.feePayer = payer.publicKey;
  tx.add(ix);
  tx.sign(...signers);
  const res = svm.sendTransaction(toKitTx(tx));
  if ("err" in res && typeof res.err === "function") {
    throw new Error(`Transaction failed: ${res.toString()}`);
  }
  return res;
}

function main() {
  const idl: IdlJson = JSON.parse(fs.readFileSync(IDL_PATH, "utf8"));
  assert.equal(idl.metadata.name, "anchor_counter");
  const coder = new BorshCoder(idl as unknown as Idl);

  const svm = new LiteSVM();
  const programId = Keypair.generate().publicKey;
  svm.addProgramFromFile(addr(programId), SO_PATH);

  const authority = Keypair.generate();
  const intruder = Keypair.generate();
  const counter = Keypair.generate();

  svm.airdrop(addr(authority.publicKey), BigInt(2 * LAMPORTS_PER_SOL));
  svm.airdrop(addr(intruder.publicKey), BigInt(2 * LAMPORTS_PER_SOL));
  svm.setAccount({
    address: addr(counter.publicKey),
    lamports: 1_000_000n as never,
    data: new Uint8Array(48),
    executable: false,
    programAddress: addr(programId),
  });

  // 1. Initialize to 41 using @coral-xyz/anchor BorshCoder
  const initIx = buildIxFromIdl(
    idl,
    coder,
    programId,
    "initialize",
    { counter: counter.publicKey, authority: authority.publicKey },
    { initial_count: new BN(41) }
  );
  send(svm, authority, [authority], initIx);

  // Verify account discriminator + BorshCoder decoding
  const acc1 = svm.getAccount(addr(counter.publicKey));
  assert.ok(acc1.exists);
  const expectedDisc = Buffer.from(idl.accounts[0].discriminator);
  assert.deepEqual(Buffer.from(acc1.data.slice(0, 8)), expectedDisc);
  const decoded1 = coder.accounts.decode("Counter", Buffer.from(acc1.data));
  assert.equal(decoded1.count.toNumber(), 41);
  assert.ok(decoded1.authority.equals(authority.publicKey));

  // 2. Increment -> 42
  const incIx = buildIxFromIdl(idl, coder, programId, "increment", {
    counter: counter.publicKey,
    authority: authority.publicKey,
  });
  send(svm, authority, [authority], incIx);
  const acc2 = svm.getAccount(addr(counter.publicKey));
  assert.equal(coder.accounts.decode("Counter", Buffer.from(acc2.data)).count.toNumber(), 42);

  // 3. Unauthorized increment fails
  const badIncIx = buildIxFromIdl(idl, coder, programId, "increment", {
    counter: counter.publicKey,
    authority: intruder.publicKey,
  });
  assert.throws(() => send(svm, intruder, [intruder], badIncIx));

  // 4. Decrement -> 41
  const decIx = buildIxFromIdl(idl, coder, programId, "decrement", {
    counter: counter.publicKey,
    authority: authority.publicKey,
  });
  send(svm, authority, [authority], decIx);
  const acc3 = svm.getAccount(addr(counter.publicKey));
  assert.equal(coder.accounts.decode("Counter", Buffer.from(acc3.data)).count.toNumber(), 41);

  console.log("[PASS] @coral-xyz/anchor BorshCoder IDL client test (initialize -> increment -> auth check -> decrement)");
}

main();
