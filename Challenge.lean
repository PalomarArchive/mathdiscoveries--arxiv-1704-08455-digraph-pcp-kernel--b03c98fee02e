/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Palomar Challenge: Disproof of Bai–Fujita–Zhang Conjecture 1 (`arXiv:1704.08455v1`)

Self-contained zero-Mathlib Lean 4 specification matching `DigraphPCPKernel/Defs.lean`
and matched by `Solution.lean` via `comparator.json`.

Source: Y. Bai, S. Fujita, and S. Zhang, *Kernels by properly colored paths in arc-colored
digraphs*, arXiv:1704.08455v1 (2017); published in *Discrete Mathematics* **341**(6),
1523–1533 (2018), Section 1–2 and Conjecture 1.
-/

@[expose] public section

namespace DigraphPCPKernel

/-- There exists a properly colored simple directed path of length `≥ 1` from `u` to `v`
in the arc-colored digraph `(adj, col)` on `Fin n`. -/
def HasPCPath {n : Nat} (adj : Fin n → Fin n → Prop) (col : Fin n → Fin n → Nat)
    (u v : Fin n) : Prop :=
  ∃ p : List (Fin n),
    p.Nodup ∧
    2 ≤ p.length ∧
    p.head? = some u ∧
    p.getLast? = some v ∧
    (∀ (i : Nat) (hi : i + 1 < p.length),
      adj (p[i]'(Nat.lt_of_succ_lt hi)) (p[i + 1]'hi)) ∧
    (∀ (i : Nat) (hi : i + 2 < p.length),
      col (p[i]'(Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi))) (p[i + 1]'(Nat.lt_of_succ_lt hi)) ≠
        col (p[i + 1]'(Nat.lt_of_succ_lt hi)) (p[i + 2]'hi))

/-- Every simple directed `k`-cycle (`k ≥ 2`) in `(adj, col)` is properly colored,
including the wrap-around pair of consecutive arcs. -/
def AllCyclesProperlyColored {n : Nat} (adj : Fin n → Fin n → Prop)
    (col : Fin n → Fin n → Nat) : Prop :=
  ∀ (k : Nat) (hk : 2 ≤ k) (f : Fin k → Fin n),
    (∀ a b : Fin k, f a = f b → a = b) →
    (∀ i : Fin k,
      adj (f i)
          (f ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk)⟩)) →
    ∀ i : Fin k,
      col (f i)
          (f ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk)⟩) ≠
        col (f ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk)⟩)
            (f ⟨(i.val + 2) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk)⟩)

/-- A subset `S : Fin n → Prop` is a kernel by properly colored paths (PCP-kernel) of
`(adj, col)`: (i) no two vertices of `S` are joined by a properly colored simple directed path,
and (ii) every vertex outside `S` can reach some vertex of `S` by a properly colored simple
directed path. -/
def IsPCPKernel {n : Nat} (adj : Fin n → Fin n → Prop) (col : Fin n → Fin n → Nat)
    (S : Fin n → Prop) : Prop :=
  (∀ u, S u → ∀ v, S v → ¬ HasPCPath adj col u v) ∧
  (∀ u, ¬ S u → ∃ s, S s ∧ HasPCPath adj col u s)

/-- Adjacency relation of the explicit 7-vertex, 11-arc counterexample digraph:
arcs `0→3, 0→4, 0→5, 1→3, 2→5, 3→0, 3→1, 3→2, 4→0, 5→3, 5→6`. -/
def ceAdj (u v : Fin 7) : Prop :=
  (u.val = 0 ∧ v.val = 3) ∨
  (u.val = 0 ∧ v.val = 4) ∨
  (u.val = 0 ∧ v.val = 5) ∨
  (u.val = 1 ∧ v.val = 3) ∨
  (u.val = 2 ∧ v.val = 5) ∨
  (u.val = 3 ∧ v.val = 0) ∨
  (u.val = 3 ∧ v.val = 1) ∨
  (u.val = 3 ∧ v.val = 2) ∨
  (u.val = 4 ∧ v.val = 0) ∨
  (u.val = 5 ∧ v.val = 3) ∨
  (u.val = 5 ∧ v.val = 6)

/-- 4-coloring (`{0, 1, 2, 3}`) of the arcs of `ceAdj`. -/
def ceCol (u v : Fin 7) : Nat :=
  match u.val, v.val with
  | 0, 3 => 0
  | 0, 4 => 0
  | 0, 5 => 3
  | 1, 3 => 2
  | 2, 5 => 2
  | 3, 0 => 2
  | 3, 1 => 1
  | 3, 2 => 0
  | 4, 0 => 3
  | 5, 3 => 1
  | 5, 6 => 2
  | _, _ => 0

/-- Disproof of Bai–Fujita–Zhang Conjecture 1 (`arXiv:1704.08455v1`):
it is false that every finite simple (loopless) arc-colored digraph in which every
directed cycle is properly colored admits a PCP-kernel. -/
theorem not_all_cycles_pc_has_pcp_kernel :
    ¬ (∀ (n : Nat) (adj : Fin n → Fin n → Prop) (col : Fin n → Fin n → Nat),
        (∀ u : Fin n, ¬ adj u u) →
        AllCyclesProperlyColored adj col →
        ∃ S : Fin n → Prop, IsPCPKernel adj col S) := by
  sorry

/-- The explicit 7-vertex, 11-arc, 4-color digraph `(ceAdj, ceCol)` is loopless, uses
colors in `{0, 1, 2, 3}`, has every directed cycle properly colored, and admits no
PCP-kernel. -/
theorem ce_counterexample :
    (∀ u : Fin 7, ¬ ceAdj u u) ∧
    (∀ u v : Fin 7, ceAdj u v → ceCol u v < 4) ∧
    AllCyclesProperlyColored ceAdj ceCol ∧
    ¬ ∃ S : Fin 7 → Prop, IsPCPKernel ceAdj ceCol S := by
  sorry

end DigraphPCPKernel
