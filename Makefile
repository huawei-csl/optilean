IMAGE ?= rtlscout:optilean
PREBUILT := ghcr.io/huawei-csl/rtlscout:optilean-v1
ARRAY_SPIRE := cca7de24eb5b8cc149590ff81c02fe5985d7ac13
PYTHON ?= python3
JOBS ?= 1
DESIGN ?= best
MINUTES ?= 10

# Offline jobs see the published inputs only. XDG and EDA scratch files stay in /tmp.
OFFLINE = docker run --rm --pull=never --network none --read-only \
	--tmpfs /tmp:rw,exec,mode=1777 --user "$$(id -u):$$(id -g)" \
	-e HOME=/tmp -e PYTHONDONTWRITEBYTECODE=1 -e LEAN_NUM_THREADS=2 \
	-e OMP_NUM_THREADS=1 -e OPENBLAS_NUM_THREADS=1 -w /work \
	-v "$(CURDIR)/experiments:/work/experiments:ro" \
	-v "$(CURDIR)/results:/work/results:ro"
READ = $(OFFLINE) -v "$(CURDIR)/contracts:/work/contracts:ro"
RUN = $(READ) $(IMAGE) python -m
SELECT = $(if $(CONTRACT),--contract $(CONTRACT)) $(if $(GATE),--gate $(GATE))
REPLAY = $(SELECT) --design $(DESIGN) --jobs $(JOBS)
PREPARE = $(PYTHON) -m experiments.optimize --image "$(IMAGE)" $(SELECT)

.PHONY: help pull image contracts check-contracts check table array-proofs db evaluate verify measure \
	counterexample counterexamples simulator freeze optimize spire-array
help:
	@echo 'make pull               Download the prebuilt OptiLean image'
	@echo 'make image              Build the image from the pinned sources'
	@echo 'make check              Check the archive and generators, reproduce Table IV'
	@echo 'make simulator          Generate the standalone browser simulator in build/simulator/'
	@echo 'make array-proofs       Check the C3 and C4 array theorems'
	@echo 'make spire-array        Prove the complete Spire array and replay it in Verilator'
	@echo 'make db                 Restore the six archived slots into build/db/'
	@echo 'make evaluate           Run spire db verify and cost on the six winners'
	@echo 'make verify             Replay the six winners'
	@echo 'make verify DESIGN=starting  Check current and archived starting designs'
	@echo 'make measure            Measure ASAP7 area and delay on archived RTL'
	@echo 'make counterexample     Reproduce the C1 winner at 953 cycles'
	@echo 'make counterexamples    Replay all 7 C1 and 40 C2 witnesses'
	@echo 'make freeze             Create a new slot offline in build/runs/'
	@echo 'make optimize MODEL=... Start a live optimization from the host'
	@echo 'Options: CONTRACT=c1|c2|c3 GATE=lean|simulation DESIGN=best|starting|all|<id> JOBS=1'

pull:
	docker pull "$(PREBUILT)"
	docker tag "$(PREBUILT)" "$(IMAGE)"

image:
	docker build -f deps/rtlscout/.devcontainer/Dockerfile.optilean -t "$(IMAGE)" deps/rtlscout

contracts:
	$(OFFLINE) -v "$(CURDIR)/contracts:/work/contracts:rw" $(IMAGE) python contracts/generate.py

check-contracts:
	$(READ) $(IMAGE) python contracts/generate.py --check

table:
	@mkdir -p build
	$(READ) -v "$(CURDIR)/build:/work/build:rw" $(IMAGE) python -m experiments.table

simulator:
	@mkdir -p build/simulator
	$(OFFLINE) -v "$(CURDIR)/assets:/work/assets:ro" \
		-v "$(CURDIR)/build/simulator:/work/build/simulator:rw" \
		$(IMAGE) python -m experiments.simulator.build_page

check: check-contracts table
	$(RUN) experiments.check

array-proofs:
	$(RUN) experiments.array_proofs --jobs $(JOBS)

# Only this experiment needs the newer Spire source.
build/spire-$(ARRAY_SPIRE)/.ready:
	git init -q $(@D)
	git -C $(@D) fetch --depth=1 https://github.com/huawei-csl/spire-hdl.git $(ARRAY_SPIRE)
	git -C $(@D) checkout -q --detach $(ARRAY_SPIRE)
	@touch $@

spire-array: build/spire-$(ARRAY_SPIRE)/.ready
	@mkdir -p build/spire-array
	@cd experiments/spire_array && cp *.py *.lean lean-toolchain run.sh ../../build/spire-array/
	$(READ) -v "$(CURDIR)/build/spire-$(ARRAY_SPIRE)/src:/spire:ro" -e PYTHONPATH=/spire \
		-v "$(CURDIR)/build/spire-array:/work/experiments/spire_array:rw" $(IMAGE) experiments/spire_array/run.sh --rtl

db:
	@mkdir -p build/db
	$(OFFLINE) -v "$(CURDIR)/build/db:/work/build/db:rw" $(IMAGE) python -m experiments.db

evaluate: db
	$(OFFLINE) -v "$(CURDIR)/build/db:/work/build/db:ro" -e SPIRE_PROOF_SANDBOX=0 \
		$(IMAGE) python -m experiments.replay evaluate $(REPLAY)

verify:
	$(RUN) experiments.replay verify $(REPLAY)

measure:
	$(RUN) experiments.replay measure $(REPLAY)

counterexample:
	$(RUN) experiments.counterexample

counterexamples:
	$(RUN) experiments.counterexample --all

freeze:
	$(PREPARE) --freeze-only

optimize:
	@test -n "$(MODEL)" || { echo 'Pass MODEL=provider:model for a live run. For offline use, run make freeze.'; exit 2; }
	$(PREPARE) --model "$(MODEL)" --minutes $(MINUTES)
