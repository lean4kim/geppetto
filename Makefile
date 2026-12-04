.PHONY: check build test bench clean

ELAN_BIN := $(HOME)/.elan/bin
LAKE := $(ELAN_BIN)/lake

EXAMPLES_SO := \
	build/hello_solana.so \
	build/checking_accounts.so \
	build/counter.so \
	build/close_account.so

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

test: build
	cargo run --release --manifest-path tests/Cargo.toml --bin geppetto-tests

bench:
	@echo "LiteSVM CU & binary size benchmarks will be wired in Phase 4"

clean:
	rm -rf build/
