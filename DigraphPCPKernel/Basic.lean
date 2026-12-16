/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DigraphPCPKernel.Defs

/-!
# Pure-Kernel Disproof of Bai–Fujita–Zhang Conjecture 1 (`arXiv:1704.08455v1`)

Zero-Mathlib Lean 4 proofs of the two compared theorems:
1. `ce_counterexample`: the 7-vertex, 11-arc, 4-color digraph `(ceAdj, ceCol)` is loopless,
   uses colors in `{0, 1, 2, 3}`, has every directed cycle properly colored, and admits no
   PCP-kernel.
2. `not_all_cycles_pc_has_pcp_kernel`: Bai–Fujita–Zhang Conjecture 1 is false.
-/

@[expose] public section

namespace DigraphPCPKernel

private def ceAdjB (u v : Fin 7) : Bool :=
  match u.val, v.val with
  | 0, 3 => true
  | 0, 4 => true
  | 0, 5 => true
  | 1, 3 => true
  | 2, 5 => true
  | 3, 0 => true
  | 3, 1 => true
  | 3, 2 => true
  | 4, 0 => true
  | 5, 3 => true
  | 5, 6 => true
  | _, _ => false

private theorem ceAdj_to_bool (u v : Fin 7) (h : ceAdj u v) : ceAdjB u v = true := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [ceAdjB, h1, h2]

private theorem ce_loopless : ∀ u : Fin 7, ¬ ceAdj u u := by
  intro u h
  have hb := ceAdj_to_bool u u h
  have hno : ∀ x : Fin 7, ceAdjB x x = false := by decide
  rw [hno u] at hb
  cases hb

private theorem ce_col_lt_four : ∀ u v : Fin 7, ceAdj u v → ceCol u v < 4 := by
  intro u v h
  have hb := ceAdj_to_bool u v h
  have hall : ∀ x y : Fin 7, ceAdjB x y = true → ceCol x y < 4 := by decide
  exact hall u v hb

/-- A directed `k`-cycle cannot pass through `f i → f (i+1) → f (i+2)` if a predicate `P`
holds at `f (i+2)`, fails at `f i`, and is closed under outgoing arcs avoiding `f (i+1)`. -/
private theorem no_cycle_through_separated {n : Nat} (adj : Fin n → Fin n → Prop)
    (k : Nat) (hk : 2 ≤ k) (f : Fin k → Fin n)
    (hf : ∀ a b : Fin k, f a = f b → a = b)
    (hadj : ∀ i : Fin k, adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (i : Fin k) (P : Fin n → Prop)
    (hstart : P (f ⟨(i.val + 2) % k, Nat.mod_lt _ (by omega)⟩))
    (hend : ¬ P (f i))
    (hclosed : ∀ x y, P x → adj x y →
      y = f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ ∨ P y) :
    False := by
  have hstep : ∀ t : Nat, t ≤ k - 2 →
      P (f ⟨(i.val + 2 + t) % k, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact hstart
    | succ t ih =>
      intro ht
      have hPt : P (f ⟨(i.val + 2 + t) % k, Nat.mod_lt _ (by omega)⟩) := ih (by omega)
      have hnext := hadj ⟨(i.val + 2 + t) % k, Nat.mod_lt _ (by omega)⟩
      have hidx : ((i.val + 2 + t) % k + 1) % k = (i.val + 2 + (t + 1)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hfin_eq :
          (⟨((i.val + 2 + t) % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨(i.val + 2 + (t + 1)) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hidx
      rw [hfin_eq] at hnext
      rcases hclosed _ _ hPt hnext with heq | hPnext
      · exfalso
        have hfin := hf _ _ heq
        have hval : (i.val + 2 + (t + 1)) % k = (i.val + 1) % k := congrArg Fin.val hfin
        have hsum : (i.val + 2 + (t + 1)) % k = ((i.val + 1) % k + (t + 2)) % k := by
          have heq' : i.val + 2 + (t + 1) = (i.val + 1) + (t + 2) := by omega
          rw [heq', Nat.add_mod, Nat.mod_eq_of_lt (show t + 2 < k by omega)]
        rw [hsum] at hval
        let r := (i.val + 1) % k
        have hr : r < k := Nat.mod_lt _ (by omega)
        change (r + (t + 2)) % k = r at hval
        by_cases hlt : r + (t + 2) < k
        · rw [Nat.mod_eq_of_lt hlt] at hval
          omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
          omega
      · exact hPnext
  have hfinal := hstep (k - 2) (Nat.le_refl _)
  have hwrap : (i.val + 2 + (k - 2)) % k = i.val := by
    have heq' : i.val + 2 + (k - 2) = i.val + k := by omega
    rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hfin_wrap : (⟨(i.val + 2 + (k - 2)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i :=
    Fin.ext hwrap
  rw [hfin_wrap] at hfinal
  exact hend hfinal

private theorem ce_mono_corner :
    ∀ u v w : Fin 7, ceAdjB u v = true → ceAdjB v w = true → ceCol u v = ceCol v w →
      (u = 0 ∧ v = 3 ∧ w = 2) ∨
      (u = 5 ∧ v = 3 ∧ w = 1) ∨
      (u = 1 ∧ v = 3 ∧ w = 0) ∨
      (u = 2 ∧ v = 5 ∧ w = 6) ∨
      (u = 4 ∧ v = 0 ∧ w = 5) := by
  decide

private theorem ce_closed_1 :
    ∀ x y : Fin 7, (x = 2 ∨ x = 5 ∨ x = 6) → ceAdjB x y = true →
      y = 3 ∨ (y = 2 ∨ y = 5 ∨ y = 6) := by decide

private theorem ce_closed_2 :
    ∀ x y : Fin 7, x = 1 → ceAdjB x y = true → y = 3 ∨ y = 1 := by decide

private theorem ce_closed_3 :
    ∀ x y : Fin 7, (x = 0 ∨ x = 4 ∨ x = 5 ∨ x = 6) → ceAdjB x y = true →
      y = 3 ∨ (y = 0 ∨ y = 4 ∨ y = 5 ∨ y = 6) := by decide

private theorem ce_closed_4 :
    ∀ x y : Fin 7, x = 6 → ceAdjB x y = true → y = 5 ∨ y = 6 := by decide

private theorem ce_closed_5 :
    ∀ x y : Fin 7, (x ≠ 0 ∧ x ≠ 4) → ceAdjB x y = true →
      y = 0 ∨ (y ≠ 0 ∧ y ≠ 4) := by decide

private theorem ce_all_cycles_pc : AllCyclesProperlyColored ceAdj ceCol := by
  intro k hk f hf hadj i hcol
  have huv : ceAdjB (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) = true :=
    ceAdj_to_bool _ _ (hadj i)
  have hvw_adj : ceAdj (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
      (f ⟨(i.val + 2) % k, Nat.mod_lt _ (by omega)⟩) := by
    have h1 := hadj ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hidx : ((i.val + 1) % k + 1) % k = (i.val + 2) % k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hfin_eq :
        (⟨((i.val + 1) % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
        ⟨(i.val + 2) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hidx
    rw [hfin_eq] at h1
    exact h1
  have hvw : ceAdjB (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
      (f ⟨(i.val + 2) % k, Nat.mod_lt _ (by omega)⟩) = true :=
    ceAdj_to_bool _ _ hvw_adj
  have hcorner := ce_mono_corner _ _ _ huv hvw hcol
  rcases hcorner with ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩
  · exact no_cycle_through_separated ceAdj k hk f hf hadj i
      (fun x => x = 2 ∨ x = 5 ∨ x = 6)
      (by rw [hw]; left; rfl)
      (by rw [hu]; decide)
      (fun x y hx hxy => by rw [hv]; exact ce_closed_1 x y hx (ceAdj_to_bool x y hxy))
  · exact no_cycle_through_separated ceAdj k hk f hf hadj i
      (fun x => x = 1)
      hw
      (by rw [hu]; decide)
      (fun x y hx hxy => by rw [hv]; exact ce_closed_2 x y hx (ceAdj_to_bool x y hxy))
  · exact no_cycle_through_separated ceAdj k hk f hf hadj i
      (fun x => x = 0 ∨ x = 4 ∨ x = 5 ∨ x = 6)
      (by rw [hw]; left; rfl)
      (by rw [hu]; decide)
      (fun x y hx hxy => by rw [hv]; exact ce_closed_3 x y hx (ceAdj_to_bool x y hxy))
  · exact no_cycle_through_separated ceAdj k hk f hf hadj i
      (fun x => x = 6)
      hw
      (by rw [hu]; decide)
      (fun x y hx hxy => by rw [hv]; exact ce_closed_4 x y hx (ceAdj_to_bool x y hxy))
  · exact no_cycle_through_separated ceAdj k hk f hf hadj i
      (fun x => x ≠ 0 ∧ x ≠ 4)
      (by rw [hw]; decide)
      (by rw [hu]; decide)
      (fun x y hx hxy => by rw [hv]; exact ce_closed_5 x y hx (ceAdj_to_bool x y hxy))

/-! ### Positive PC-path witnesses -/

private theorem pc_5_6 : HasPCPath ceAdj ceCol 5 6 := by
  refine ⟨[5, 6], by decide, by decide, rfl, rfl, ?_, ?_⟩
  · intro i hi
    rcases i with _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold ceAdj; decide
    · simp at hi; omega
  · intro i hi; simp at hi; omega

private theorem pc_0_6 : HasPCPath ceAdj ceCol 0 6 := by
  refine ⟨[0, 5, 6], by decide, by decide, rfl, rfl, ?_, ?_⟩
  · intro i hi
    rcases i with _ | _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold ceAdj; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold ceAdj; decide
    · simp at hi; omega
  · intro i hi
    rcases i with _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp at hi; omega

private theorem pc_3_6 : HasPCPath ceAdj ceCol 3 6 := by
  refine ⟨[3, 0, 5, 6], by decide, by decide, rfl, rfl, ?_, ?_⟩
  · intro i hi
    rcases i with _ | _ | _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold ceAdj; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold ceAdj; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold ceAdj; decide
    · simp at hi; omega
  · intro i hi
    rcases i with _ | _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp at hi; omega

private theorem pc_1_2 : HasPCPath ceAdj ceCol 1 2 := by
  refine ⟨[1, 3, 2], by decide, by decide, rfl, rfl, ?_, ?_⟩
  · intro i hi
    rcases i with _ | _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold ceAdj; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold ceAdj; decide
    · simp at hi; omega
  · intro i hi
    rcases i with _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp at hi; omega

private theorem pc_4_1 : HasPCPath ceAdj ceCol 4 1 := by
  refine ⟨[4, 0, 3, 1], by decide, by decide, rfl, rfl, ?_, ?_⟩
  · intro i hi
    rcases i with _ | _ | _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold ceAdj; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold ceAdj; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold ceAdj; decide
    · simp at hi; omega
  · intro i hi
    rcases i with _ | _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp at hi; omega

private theorem pc_2_4 : HasPCPath ceAdj ceCol 2 4 := by
  refine ⟨[2, 5, 3, 0, 4], by decide, by decide, rfl, rfl, ?_, ?_⟩
  · intro i hi
    rcases i with _ | _ | _ | _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold ceAdj; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold ceAdj; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold ceAdj; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold ceAdj; decide
    · simp at hi; omega
  · intro i hi
    rcases i with _ | _ | _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp at hi; omega

/-! ### Step-elimination lemmas (pure kernel `decide` over `Fin 7`) -/

private theorem step_6 : ∀ y : Fin 7, ceAdjB 6 y = true → False := by decide
private theorem step_1 : ∀ y : Fin 7, ceAdjB 1 y = true → y = 3 := by decide
private theorem step_1_3 : ∀ y : Fin 7, ceAdjB 3 y = true → ceCol 1 3 ≠ ceCol 3 y → y ≠ 1 → y = 2 := by decide
private theorem step_2 : ∀ y : Fin 7, ceAdjB 2 y = true → y = 5 := by decide
private theorem step_2_5 : ∀ y : Fin 7, ceAdjB 5 y = true → ceCol 2 5 ≠ ceCol 5 y → y ≠ 3 → False := by decide
private theorem step_4 : ∀ y : Fin 7, ceAdjB 4 y = true → y = 0 := by decide
private theorem step_4_0 : ∀ y : Fin 7, ceAdjB 0 y = true → ceCol 4 0 ≠ ceCol 0 y → y ≠ 4 → y = 3 := by decide
private theorem step_0_3 : ∀ y : Fin 7, ceAdjB 3 y = true → ceCol 0 3 ≠ ceCol 3 y → y ≠ 0 → y = 1 := by decide
private theorem step_1_dead : ∀ y : Fin 7, ceAdjB 1 y = true → y ≠ 3 → False := by decide
private theorem step_2_5_first : ∀ y : Fin 7, ceAdjB 5 y = true → ceCol 2 5 ≠ ceCol 5 y → y = 3 := by decide
private theorem step_5_3 : ∀ y : Fin 7, ceAdjB 3 y = true → ceCol 5 3 ≠ ceCol 3 y → y ≠ 2 → y = 0 := by decide
private theorem step_3_0 : ∀ y : Fin 7, ceAdjB 0 y = true → y ≠ 5 → y ≠ 3 → y = 4 := by decide
private theorem step_4_dead : ∀ y : Fin 7, ceAdjB 4 y = true → y ≠ 0 → False := by decide

/-! ### Non-reachability from 6, 1, 4, 2 -/

private theorem no_pc_from_6 (v : Fin 7) : ¬ HasPCPath ceAdj ceCol 6 v := by
  rintro ⟨p, _, hlen, hhead, _, hadj, _⟩
  rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    exact step_6 b (ceAdj_to_bool _ _ (hadj 0 (by simp)))

private theorem pc_from_1_mem (v : Fin 7) (h : HasPCPath ceAdj ceCol 1 v) :
    v = 3 ∨ v = 2 ∨ v = 5 := by
  rcases h with ⟨p, hnodup, hlen, hhead, hlast, hadj, hcol⟩
  rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hb : b = 3 := step_1 b (ceAdj_to_bool _ _ (hadj 0 (by simp)))
    subst hb
    rcases t with _ | ⟨c, t'⟩
    · left; simp at hlast; exact hlast.symm
    · have hc : c = 2 := step_1_3 c (ceAdj_to_bool _ _ (hadj 1 (by simp))) (hcol 0 (by simp)) (by
        intro heq; apply (List.nodup_cons.1 hnodup).1; simp [heq])
      subst hc
      rcases t' with _ | ⟨d, t''⟩
      · right; left; simp at hlast; exact hlast.symm
      · have hd : d = 5 := step_2 d (ceAdj_to_bool _ _ (hadj 2 (by simp)))
        subst hd
        rcases t'' with _ | ⟨e, t'''⟩
        · right; right; simp at hlast; exact hlast.symm
        · exact False.elim (step_2_5 e (ceAdj_to_bool _ _ (hadj 3 (by simp))) (hcol 2 (by simp)) (by
            have hnd1 := (List.nodup_cons.1 hnodup).2
            intro heq; apply (List.nodup_cons.1 hnd1).1; simp [heq]))

private theorem pc_from_4_mem (v : Fin 7) (h : HasPCPath ceAdj ceCol 4 v) :
    v = 0 ∨ v = 3 ∨ v = 1 := by
  rcases h with ⟨p, hnodup, hlen, hhead, hlast, hadj, hcol⟩
  rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hb : b = 0 := step_4 b (ceAdj_to_bool _ _ (hadj 0 (by simp)))
    subst hb
    rcases t with _ | ⟨c, t'⟩
    · left; simp at hlast; exact hlast.symm
    · have hc : c = 3 := step_4_0 c (ceAdj_to_bool _ _ (hadj 1 (by simp))) (hcol 0 (by simp)) (by
        intro heq; apply (List.nodup_cons.1 hnodup).1; simp [heq])
      subst hc
      rcases t' with _ | ⟨d, t''⟩
      · right; left; simp at hlast; exact hlast.symm
      · have hd : d = 1 := step_0_3 d (ceAdj_to_bool _ _ (hadj 2 (by simp))) (hcol 1 (by simp)) (by
          have hnd1 := (List.nodup_cons.1 hnodup).2
          intro heq; apply (List.nodup_cons.1 hnd1).1; simp [heq])
        subst hd
        rcases t'' with _ | ⟨e, t'''⟩
        · right; right; simp at hlast; exact hlast.symm
        · exact False.elim (step_1_dead e (ceAdj_to_bool _ _ (hadj 3 (by simp))) (by
            have hnd1 := (List.nodup_cons.1 hnodup).2
            have hnd2 := (List.nodup_cons.1 hnd1).2
            intro heq; apply (List.nodup_cons.1 hnd2).1; simp [heq]))

private theorem pc_from_2_mem (v : Fin 7) (h : HasPCPath ceAdj ceCol 2 v) :
    v = 5 ∨ v = 3 ∨ v = 0 ∨ v = 4 := by
  rcases h with ⟨p, hnodup, hlen, hhead, hlast, hadj, hcol⟩
  rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hb : b = 5 := step_2 b (ceAdj_to_bool _ _ (hadj 0 (by simp)))
    subst hb
    rcases t with _ | ⟨c, t'⟩
    · left; simp at hlast; exact hlast.symm
    · have hc : c = 3 := step_2_5_first c (ceAdj_to_bool _ _ (hadj 1 (by simp))) (hcol 0 (by simp))
      subst hc
      rcases t' with _ | ⟨d, t''⟩
      · right; left; simp at hlast; exact hlast.symm
      · have hd : d = 0 := step_5_3 d (ceAdj_to_bool _ _ (hadj 2 (by simp))) (hcol 1 (by simp)) (by
          intro heq; apply (List.nodup_cons.1 hnodup).1; simp [heq])
        subst hd
        rcases t'' with _ | ⟨e, t'''⟩
        · right; right; left; simp at hlast; exact hlast.symm
        · have he : e = 4 := step_3_0 e (ceAdj_to_bool _ _ (hadj 3 (by simp)))
            (by
              have hnd1 := (List.nodup_cons.1 hnodup).2
              intro heq; apply (List.nodup_cons.1 hnd1).1; simp [heq])
            (by
              have hnd1 := (List.nodup_cons.1 hnodup).2
              have hnd2 := (List.nodup_cons.1 hnd1).2
              intro heq; apply (List.nodup_cons.1 hnd2).1; simp [heq])
          subst he
          rcases t''' with _ | ⟨g, t''''⟩
          · right; right; right; simp at hlast; exact hlast.symm
          · exact False.elim (step_4_dead g (ceAdj_to_bool _ _ (hadj 4 (by simp))) (by
              have hnd1 := (List.nodup_cons.1 hnodup).2
              have hnd2 := (List.nodup_cons.1 hnd1).2
              have hnd3 := (List.nodup_cons.1 hnd2).2
              intro heq; apply (List.nodup_cons.1 hnd3).1; simp [heq]))

private theorem ce_no_pcp_kernel : ¬ ∃ S : Fin 7 → Prop, IsPCPKernel ceAdj ceCol S := by
  rintro ⟨S, hind, habs⟩
  have h6 : S 6 := Classical.byContradiction fun h6 => by
    obtain ⟨s, _, hp⟩ := habs 6 h6
    exact no_pc_from_6 s hp
  have h0 : ¬ S 0 := fun h => hind 0 h 6 h6 pc_0_6
  have h3 : ¬ S 3 := fun h => hind 3 h 6 h6 pc_3_6
  have h5 : ¬ S 5 := fun h => hind 5 h 6 h6 pc_5_6
  by_cases h1 : S 1
  · have h2 : ¬ S 2 := fun h => hind 1 h1 2 h pc_1_2
    have h4 : ¬ S 4 := fun h => hind 4 h 1 h1 pc_4_1
    obtain ⟨s, hs, hp⟩ := habs 2 h2
    rcases pc_from_2_mem s hp with rfl | rfl | rfl | rfl
    · exact h5 hs
    · exact h3 hs
    · exact h0 hs
    · exact h4 hs
  · by_cases h2 : S 2
    · have h4 : ¬ S 4 := fun h => hind 2 h2 4 h pc_2_4
      obtain ⟨s, hs, hp⟩ := habs 4 h4
      rcases pc_from_4_mem s hp with rfl | rfl | rfl
      · exact h0 hs
      · exact h3 hs
      · exact h1 hs
    · by_cases h4 : S 4
      · obtain ⟨s, hs, hp⟩ := habs 1 h1
        rcases pc_from_1_mem s hp with rfl | rfl | rfl
        · exact h3 hs
        · exact h2 hs
        · exact h5 hs
      · obtain ⟨s, hs, hp⟩ := habs 1 h1
        rcases pc_from_1_mem s hp with rfl | rfl | rfl
        · exact h3 hs
        · exact h2 hs
        · exact h5 hs

/-! ### Main Compared Theorems -/

/-- The explicit 7-vertex, 11-arc, 4-color digraph `(ceAdj, ceCol)` is loopless, uses
colors in `{0, 1, 2, 3}`, has every directed cycle properly colored, and admits no
PCP-kernel. -/
theorem ce_counterexample :
    (∀ u : Fin 7, ¬ ceAdj u u) ∧
    (∀ u v : Fin 7, ceAdj u v → ceCol u v < 4) ∧
    AllCyclesProperlyColored ceAdj ceCol ∧
    ¬ ∃ S : Fin 7 → Prop, IsPCPKernel ceAdj ceCol S :=
  ⟨ce_loopless, ce_col_lt_four, ce_all_cycles_pc, ce_no_pcp_kernel⟩

/-- Disproof of Bai–Fujita–Zhang Conjecture 1 (`arXiv:1704.08455v1`):
it is false that every finite simple (loopless) arc-colored digraph in which every
directed cycle is properly colored admits a PCP-kernel. -/
theorem not_all_cycles_pc_has_pcp_kernel :
    ¬ (∀ (n : Nat) (adj : Fin n → Fin n → Prop) (col : Fin n → Fin n → Nat),
        (∀ u : Fin n, ¬ adj u u) →
        AllCyclesProperlyColored adj col →
        ∃ S : Fin n → Prop, IsPCPKernel adj col S) := by
  intro hconj
  exact ce_no_pcp_kernel (hconj 7 ceAdj ceCol ce_loopless ce_all_cycles_pc)

end DigraphPCPKernel
