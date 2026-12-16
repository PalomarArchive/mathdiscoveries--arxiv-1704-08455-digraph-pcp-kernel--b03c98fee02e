/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DigraphPCPKernel

/-!
# Axiom Verification (`DigraphPCPKernel.Verify`)

Audits both theorems compared in `comparator.json` via `#print axioms`.
-/

#print axioms DigraphPCPKernel.not_all_cycles_pc_has_pcp_kernel
#print axioms DigraphPCPKernel.ce_counterexample
