.PHONY: check build test bench clean

ELAN_BIN := $(HOME)/.elan/bin
LAKE := $(ELAN_BIN)/lake

check:
	$(LAKE) build Geppetto Examples

build:
	@echo "Example .so build targets will be wired in Phase 1"

test:
	cargo run --release --manifest-path tests/Cargo.toml --bin geppetto-tests

bench:
	@echo "LiteSVM CU & binary size benchmarks will be wired in Phase 4"

clean:
	rm -rf build/
