.PHONY: check check-file build test test-one test-ts proofs audit bench diff-fuzz idl example size new clean localnet-smoke

ELAN_BIN := $(HOME)/.elan/bin
LAKE := $(ELAN_BIN)/lake

EXAMPLES_SO := \
	build/hello_solana.so \
	build/checking_accounts.so \
	build/counter.so \
	build/close_account.so \
	build/create_account.so \
	build/transfer_sol.so \
	build/pda_rent_payer.so \
	build/token_transfer.so \
	build/escrow.so \
	build/anchor_counter.so \
	build/token_vault.so \
	build/mint_and_burn.so \
	build/amm.so

check:
	$(LAKE) build Geppetto GeppettoExamples

build: check $(EXAMPLES_SO)

build/hello_solana.so: GeppettoExamples/HelloSolana.lean Geppetto/*.lean
	mkdir -p build
	$(LAKE) exe lean-svm build GeppettoExamples.HelloSolana GeppettoExamples.HelloSolana.entrypoint -o $@

build/checking_accounts.so: GeppettoExamples/CheckingAccounts.lean Geppetto/*.lean
	mkdir -p build
	$(LAKE) exe lean-svm build GeppettoExamples.CheckingAccounts GeppettoExamples.CheckingAccounts.entrypoint -o $@

build/counter.so: GeppettoExamples/Counter.lean Geppetto/*.lean
	mkdir -p build
	$(LAKE) exe lean-svm build GeppettoExamples.Counter GeppettoExamples.Counter.entrypoint -o $@

build/close_account.so: GeppettoExamples/CloseAccount.lean Geppetto/*.lean
	mkdir -p build
	$(LAKE) exe lean-svm build GeppettoExamples.CloseAccount GeppettoExamples.CloseAccount.entrypoint -o $@

build/create_account.so: GeppettoExamples/CreateAccount.lean Geppetto/*.lean
	mkdir -p build
	$(LAKE) exe lean-svm build GeppettoExamples.CreateAccount GeppettoExamples.CreateAccount.entrypoint -o $@

build/transfer_sol.so: GeppettoExamples/TransferSol.lean Geppetto/*.lean
	mkdir -p build
	$(LAKE) exe lean-svm build GeppettoExamples.TransferSol GeppettoExamples.TransferSol.entrypoint -o $@

build/pda_rent_payer.so: GeppettoExamples/PdaRentPayer.lean Geppetto/*.lean
	mkdir -p build
	$(LAKE) exe lean-svm build GeppettoExamples.PdaRentPayer GeppettoExamples.PdaRentPayer.entrypoint -o $@

build/token_transfer.so: GeppettoExamples/TokenTransfer.lean Geppetto/*.lean
	mkdir -p build
	$(LAKE) exe lean-svm build GeppettoExamples.TokenTransfer GeppettoExamples.TokenTransfer.entrypoint -o $@

build/escrow.so: GeppettoExamples/Escrow.lean Geppetto/*.lean
	mkdir -p build
	$(LAKE) exe lean-svm build GeppettoExamples.Escrow GeppettoExamples.Escrow.entrypoint -o $@

build/anchor_counter.so: GeppettoExamples/AnchorCounter.lean Geppetto/*.lean
	mkdir -p build
	$(LAKE) exe lean-svm build GeppettoExamples.AnchorCounter GeppettoExamples.AnchorCounter.entrypoint -o $@

build/token_vault.so: GeppettoExamples/TokenVault.lean Geppetto/*.lean
	mkdir -p build
	$(LAKE) exe lean-svm build GeppettoExamples.TokenVault GeppettoExamples.TokenVault.entrypoint -o $@

build/mint_and_burn.so: GeppettoExamples/MintAndBurn.lean Geppetto/*.lean
	mkdir -p build
	$(LAKE) exe lean-svm build GeppettoExamples.MintAndBurn GeppettoExamples.MintAndBurn.entrypoint -o $@

build/amm.so: GeppettoExamples/Amm.lean Geppetto/*.lean
	mkdir -p build
	$(LAKE) exe lean-svm build GeppettoExamples.Amm GeppettoExamples.Amm.entrypoint -o $@

test: build
	cargo run --release --manifest-path tests/Cargo.toml --bin geppetto-tests

test-ts: build/anchor_counter.so idl
	npm --prefix tests/ts test

proofs: check
	$(LAKE) env lean scripts/Axioms.lean

audit: check
	LAKE=$(LAKE) bash scripts/audit.sh

bench: build
	cargo run --release --manifest-path tests/Cargo.toml --bin bench

diff-fuzz: build/amm.so
	cargo run --release --manifest-path tests/Cargo.toml --bin diff_fuzz

bench-ref:
	cargo-build-sbf --tools-version v1.52 --manifest-path benches/pinocchio_ref/Cargo.toml --sbf-out-dir benches/ref_so
	cargo-build-sbf --tools-version v1.52 --manifest-path benches/pinocchio_counter/Cargo.toml --sbf-out-dir benches/ref_so
	cargo-build-sbf --tools-version v1.52 --manifest-path benches/pinocchio_transfer/Cargo.toml --sbf-out-dir benches/ref_so
	cargo-build-sbf --tools-version v1.52 --manifest-path benches/pinocchio_amm/Cargo.toml --sbf-out-dir benches/ref_so

idl: check
	$(LAKE) env lean --run scripts/ExportIdl.lean

example:
	@test -n "$(MODULE)" || (echo "Usage: make example MODULE=Counter OUT=counter.so" && exit 1)
	mkdir -p build
	$(LAKE) build GeppettoExamples.$(MODULE)
	$(LAKE) exe lean-svm build GeppettoExamples.$(MODULE) GeppettoExamples.$(MODULE).entrypoint -o build/$(or $(OUT),$(MODULE).so)

new:
	@test -n "$(NAME)" || (echo "Usage: make new NAME=MyProgram" && exit 1)
	bash scripts/new-program.sh $(NAME)

check-file:
	@test -n "$(FILE)" || (echo "Usage: make check-file FILE=GeppettoExamples/Counter.lean" && exit 1)
	$(LAKE) env lean $(FILE)

test-one:
	@test -n "$(NAME)" || (echo "Usage: make test-one NAME=amm" && exit 1)
	cargo run --release --manifest-path tests/Cargo.toml --bin geppetto-tests -- $(NAME)

size:
	@printf "%-28s %10s\n" "Binary" "ELF Bytes"
	@printf "%-28s %10s\n" "----------------------------" "----------"
	@for f in build/*.so; do test -f "$$f" && printf "%-28s %10d\n" "$$(basename "$$f")" "$$(wc -c < "$$f")"; done

clean:
	rm -rf build/

localnet-smoke: build/hello_solana.so build/counter.so
	bash scripts/localnet-smoke.sh
