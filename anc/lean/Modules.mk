# The caller supplies the module dependencies and the library search path.
.DELETE_ON_ERROR:
.PHONY: all
sources := $(wildcard *.lean Burnside/*.lean)
modules := $(patsubst %.lean,.build/%.olean,$(sources))
all: $(modules)
include .build/depends.mk

.build/Audit.olean: Audit.lean $(filter-out .build/Audit.olean,$(modules))
	@echo Checking Audit
	@lean -DwarningAsError=true -o "$@" Audit.lean > .build/axioms.txt || { cat .build/axioms.txt; exit 1; }

.build/%.olean: %.lean
	@echo Checking $*
	@lean -DwarningAsError=true -o "$@" "$<"

ifneq ($(wildcard Burnside.lean),)
.build/Burnside/Concrete.olean: Data/parents.txt Data/actions.txt Data/children.txt
.build/Burnside/Input.olean: Burnside/six.txt
else
.build/OddData.olean: ../data/br4_exact/odd6.txt
.build/BlockData.olean .build/ListsCalc.olean .build/MoreProbes.olean \
.build/PatchData.olean .build/ProbeData.olean .build/TriplesData.olean: $(wildcard certificates/*.txt)
$(modules): ../burnside-6-4/lean/.build/Burnside.olean
endif
