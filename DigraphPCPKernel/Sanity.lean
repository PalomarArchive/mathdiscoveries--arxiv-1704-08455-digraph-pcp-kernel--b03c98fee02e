/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DigraphPCPKernel

/-!
# Sanity Tests (`DigraphPCPKernel.Sanity`)

Affirmative and negative unit tests for every domain definition in `Challenge.lean`
(`HasPCPath`, `AllCyclesProperlyColored`, `IsPCPKernel`, `ceAdj`, `ceCol`), plus baseline
checks matching `arXiv:1704.08455v1` Theorem 4 (properly colored directed 3-cycle admits a
PCP-kernel `{0}`; monochromatic directed 3-cycle has no PCP-kernel; a monochromatic 2-cycle
fails `AllCyclesProperlyColored`), a path-versus-walk discriminator for `HasPCPath`, an
independence-only failure of `IsPCPKernel`, and observed `#print axioms` guards for both
compared theorems.
-/

@[expose] public section

namespace DigraphPCPKernel.Sanity

open DigraphPCPKernel

/-- Directed 3-cycle `0 → 1 → 2 → 0`. -/
def c3Adj (u v : Fin 3) : Prop :=
  (u.val + 1) % 3 = v.val

/-- Proper 3-coloring of `c3Adj`: arc `u → u+1` receives color `u`. -/
def c3ProperCol (u _ : Fin 3) : Nat :=
  u.val

/-- Monochromatic coloring of `c3Adj`: every arc receives color `0`. -/
def c3MonoCol (_ _ : Fin 3) : Nat :=
  0

/-- Directed 2-cycle (digon) `0 ↔ 1`. -/
def c2Adj (u v : Fin 2) : Prop :=
  u ≠ v

/-- Monochromatic coloring of `c2Adj`: both arcs receive color `0`. -/
def c2MonoCol (_ _ : Fin 2) : Nat :=
  0

/-! ### `HasPCPath` affirmative and negative tests -/

theorem not_hasPCPath_self {n : Nat} (adj : Fin n → Fin n → Prop)
    (col : Fin n → Fin n → Nat) (u : Fin n) :
    ¬ HasPCPath adj col u u := by
  rintro ⟨p, hnodup, hlen, hhead, hlast, _, _⟩
  cases p with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b t' =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hmem_last : a ∈ (b :: t') := by
        have hl : (a :: b :: t').getLast (by simp) = a := by
          rw [List.getLast?_eq_some_getLast (by simp)] at hlast
          exact Option.some.inj hlast
        have hl2 : (b :: t').getLast (by simp) = a := by
          simpa using hl
        rw [← hl2]
        exact List.getLast_mem (by simp)
      exact (List.nodup_cons.mp hnodup).1 hmem_last

theorem hasPCPath_c3Proper_1_0 : HasPCPath c3Adj c3ProperCol 1 0 := by
  refine ⟨[(1 : Fin 3), 2, 0], by decide, by decide, rfl, rfl, ?_, ?_⟩
  · intro i hi
    rcases i with _ | _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold c3Adj; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold c3Adj; decide
    · simp at hi; omega
  · intro i hi
    rcases i with _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp at hi; omega

theorem not_hasPCPath_c3Mono_1_0 : ¬ HasPCPath c3Adj c3MonoCol 1 0 := by
  rintro ⟨p, _, hlen, hhead, hlast, hadj, hcol⟩
  have hle2 : p.length ≤ 2 := Classical.byContradiction fun hgt =>
    hcol 0 (by omega) rfl
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    have h0 := hadj 0 (by simp)
    simp [c3Adj] at h0
  · simp at hle2

/-! ### `AllCyclesProperlyColored` affirmative and negative tests -/

theorem allCyclesPC_c3Proper : AllCyclesProperlyColored c3Adj c3ProperCol := by
  intro k hk f hf hadj i hcol
  have h0 := hadj i
  have h1 := hadj ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hidx : ((i.val + 1) % k + 1) % k = (i.val + 2) % k := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hfin : (⟨((i.val + 1) % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
      ⟨(i.val + 2) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hidx
  rw [hfin] at h1
  unfold c3ProperCol at hcol
  have hne : f i ≠ f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
    intro heq
    have hidx' : i = ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := hf _ _ heq
    have hval : i.val = (i.val + 1) % k := congrArg Fin.val hidx'
    have hi := i.isLt
    by_cases hlt : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self] at hval; omega
  exact hne (Fin.ext hcol)

theorem not_allCyclesPC_c3Mono : ¬ AllCyclesProperlyColored c3Adj c3MonoCol := by
  intro h
  have hc := h 3 (by omega) id (fun _ _ h => h) (by
    intro i; unfold c3Adj; simp) ⟨0, by omega⟩
  exact hc rfl

theorem not_allCyclesPC_c2Mono : ¬ AllCyclesProperlyColored c2Adj c2MonoCol := by
  intro h
  have hc := h 2 (by omega) id (fun _ _ h => h) (by
    intro i; unfold c2Adj; intro heq
    have hv : i.val = (i.val + 1) % 2 := congrArg Fin.val heq
    have := i.isLt; omega) ⟨0, by omega⟩
  exact hc rfl

/-! ### `IsPCPKernel` affirmative and negative tests -/

theorem isPCPKernel_c3Proper_singleton :
    IsPCPKernel c3Adj c3ProperCol (fun u : Fin 3 => u = 0) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv
    subst hu; subst hv
    exact not_hasPCPath_self _ _ 0
  · intro u hu
    refine ⟨0, rfl, ?_⟩
    match u with
    | ⟨0, _⟩ => exact False.elim (hu rfl)
    | ⟨1, _⟩ => exact hasPCPath_c3Proper_1_0
    | ⟨2, _⟩ =>
      refine ⟨[(2 : Fin 3), 0], by decide, by decide, rfl, rfl, ?_, ?_⟩
      · intro i hi
        rcases i with _ | i
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold c3Adj; decide
        · simp at hi; omega
      · intro i hi; simp at hi; omega

theorem not_exists_pcpKernel_c3Mono :
    ¬ ∃ S : Fin 3 → Prop, IsPCPKernel c3Adj c3MonoCol S := by
  rintro ⟨S, hind, habs⟩
  have hpc_iff : ∀ u v : Fin 3, HasPCPath c3Adj c3MonoCol u v → c3Adj u v := by
    rintro u v ⟨p, _, hlen, hhead, hlast, hadj, hcol⟩
    have hle2 : p.length ≤ 2 := Classical.byContradiction fun hgt =>
      hcol 0 (by omega) rfl
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhead; subst hlast
      exact hadj 0 (by simp)
    · simp at hle2
  have harc : ∀ u v : Fin 3, c3Adj u v → HasPCPath c3Adj c3MonoCol u v := by
    intro u v huv
    have hne : u ≠ v := by
      intro heq; subst heq; unfold c3Adj at huv; have := u.isLt; omega
    refine ⟨[u, v], by simp [hne], by simp, rfl, rfl, ?_, ?_⟩
    · intro i hi
      rcases i with _ | i
      · exact huv
      · simp at hi; omega
    · intro i hi; simp at hi; omega
  by_cases h0 : S 0
  · have h1 : ¬ S 1 := fun h => hind 0 h0 1 h (harc 0 1 (by unfold c3Adj; decide))
    have h2 : ¬ S 2 := fun h => hind 2 h 0 h0 (harc 2 0 (by unfold c3Adj; decide))
    obtain ⟨s, hs, hp⟩ := habs 1 h1
    have h1s := hpc_iff 1 s hp
    match s with
    | ⟨0, _⟩ => simp [c3Adj] at h1s
    | ⟨1, _⟩ => exact h1 hs
    | ⟨2, _⟩ => exact h2 hs
  · by_cases h1 : S 1
    · have h2 : ¬ S 2 := fun h => hind 1 h1 2 h (harc 1 2 (by unfold c3Adj; decide))
      obtain ⟨s, hs, hp⟩ := habs 2 h2
      have h2s := hpc_iff 2 s hp
      match s with
      | ⟨0, _⟩ => exact h0 hs
      | ⟨1, _⟩ => simp [c3Adj] at h2s
      | ⟨2, _⟩ => exact h2 hs
    · by_cases h2 : S 2
      · obtain ⟨s, hs, hp⟩ := habs 0 h0
        have h0s := hpc_iff 0 s hp
        match s with
        | ⟨0, _⟩ => exact h0 hs
        | ⟨1, _⟩ => exact h1 hs
        | ⟨2, _⟩ => simp [c3Adj] at h0s
      · obtain ⟨s, hs, _⟩ := habs 0 h0
        match s with
        | ⟨0, _⟩ => exact h0 hs
        | ⟨1, _⟩ => exact h1 hs
        | ⟨2, _⟩ => exact h2 hs

/-! ### `ceAdj` and `ceCol` spot checks -/

theorem ceAdj_0_3 : ceAdj 0 3 := Or.inl ⟨rfl, rfl⟩

theorem not_ceAdj_6_0 : ¬ ceAdj 6 0 := by
  unfold ceAdj; decide

theorem ceCol_0_5_eq_3 : ceCol 0 5 = 3 := rfl

theorem ceCol_0_3_ne_3_0 : ceCol 0 3 ≠ ceCol 3 0 := by decide

/-! ### Path versus walk: `HasPCPath` requires a simple path -/

/-- Digraph on `Fin 4` with arcs `0 → 1`, `1 → 2`, `2 → 1`, `1 → 3`. -/
def wAdj (u v : Fin 4) : Prop :=
  (u.val = 0 ∧ v.val = 1) ∨
  (u.val = 1 ∧ v.val = 2) ∨
  (u.val = 2 ∧ v.val = 1) ∨
  (u.val = 1 ∧ v.val = 3)

/-- Colors of `wAdj`: `0 → 1 : 0`, `1 → 2 : 1`, `2 → 1 : 2`, `1 → 3 : 0`. -/
def wCol (u v : Fin 4) : Nat :=
  match u.val, v.val with
  | 1, 2 => 1
  | 2, 1 => 2
  | _, _ => 0

/-- The closed-walk detour `0 → 1 → 2 → 1 → 3` meets every clause of `HasPCPath` except
`Nodup` (colors `0, 1, 2, 0`), yet no properly colored simple path joins `0` to `3`: the only
simple path `0 → 1 → 3` repeats color `0`. A walk reading of `HasPCPath` would accept `0 ⇝ 3`. -/
theorem pcWalk_but_not_hasPCPath_w_0_3 :
    (¬ ([0, 1, 2, 1, 3] : List (Fin 4)).Nodup ∧
      2 ≤ ([0, 1, 2, 1, 3] : List (Fin 4)).length ∧
      ([0, 1, 2, 1, 3] : List (Fin 4)).head? = some 0 ∧
      ([0, 1, 2, 1, 3] : List (Fin 4)).getLast? = some 3 ∧
      (∀ (i : Nat) (hi : i + 1 < ([0, 1, 2, 1, 3] : List (Fin 4)).length),
        wAdj ([0, 1, 2, 1, 3] : List (Fin 4))[i] ([0, 1, 2, 1, 3] : List (Fin 4))[i + 1]) ∧
      (∀ (i : Nat) (hi : i + 2 < ([0, 1, 2, 1, 3] : List (Fin 4)).length),
        wCol ([0, 1, 2, 1, 3] : List (Fin 4))[i] ([0, 1, 2, 1, 3] : List (Fin 4))[i + 1] ≠
          wCol ([0, 1, 2, 1, 3] : List (Fin 4))[i + 1]
            ([0, 1, 2, 1, 3] : List (Fin 4))[i + 2])) ∧
    ¬ HasPCPath wAdj wCol 0 3 := by
  refine ⟨⟨by decide, by decide, rfl, rfl, ?_, ?_⟩, ?_⟩
  · intro i hi
    rcases i with _ | _ | _ | _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold wAdj; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold wAdj; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold wAdj; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold wAdj; decide
    · simp at hi; omega
  · intro i hi
    rcases i with _ | _ | _ | i
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp at hi; omega
  · have step0 : ∀ y : Fin 4, wAdj 0 y → y = 1 := by unfold wAdj; decide
    have step01 : ∀ y : Fin 4, wAdj 1 y → wCol 0 1 ≠ wCol 1 y → y = 2 := by
      unfold wAdj; decide
    have step2 : ∀ y : Fin 4, wAdj 2 y → y = 1 := by unfold wAdj; decide
    rintro ⟨p, hnodup, hlen, hhead, hlast, hadj, hcol⟩
    rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hb : b = 1 := step0 b (hadj 0 (by simp))
      subst hb
      rcases t with _ | ⟨c, t'⟩
      · simp at hlast
      · have hc : c = 2 := step01 c (hadj 1 (by simp)) (hcol 0 (by simp))
        subst hc
        rcases t' with _ | ⟨d, t''⟩
        · simp at hlast
        · have hd : d = 1 := step2 d (hadj 2 (by simp))
          subst hd
          have hnd1 := (List.nodup_cons.1 hnodup).2
          exact (List.nodup_cons.1 hnd1).1 (by simp)

/-! ### Independence alone: one directed PC path inside `S` breaks `IsPCPKernel` -/

/-- Digraph on `Fin 2` with the single arc `0 → 1`. -/
def eAdj (u v : Fin 2) : Prop :=
  u.val = 0 ∧ v.val = 1

/-- Monochromatic coloring of `eAdj`. -/
def eCol (_ _ : Fin 2) : Nat :=
  0

/-- With `S` the full vertex set, absorption holds vacuously and only `1 ⇝ 0` is missing,
yet `S` is not a PCP-kernel: the single directed PC path `0 → 1` inside `S` breaks
independence. A reading that forbids only mutual connections would accept this `S`. -/
theorem not_isPCPKernel_e_full_by_independence_alone :
    (∀ u : Fin 2, ¬ (fun _ : Fin 2 => True) u →
      ∃ s, (fun _ : Fin 2 => True) s ∧ HasPCPath eAdj eCol u s) ∧
    HasPCPath eAdj eCol 0 1 ∧
    ¬ HasPCPath eAdj eCol 1 0 ∧
    ¬ IsPCPKernel eAdj eCol (fun _ : Fin 2 => True) := by
  have h01 : HasPCPath eAdj eCol 0 1 := by
    refine ⟨[(0 : Fin 2), 1], by decide, by decide, rfl, rfl, ?_, ?_⟩
    · intro i hi
      rcases i with _ | i
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; unfold eAdj; decide
      · simp at hi; omega
    · intro i hi; simp at hi; omega
  have h10 : ¬ HasPCPath eAdj eCol 1 0 := by
    have step1 : ∀ y : Fin 2, ¬ eAdj 1 y := by unfold eAdj; decide
    rintro ⟨p, _, hlen, hhead, _, hadj, _⟩
    rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact step1 b (hadj 0 (by simp))
  refine ⟨fun _ hu => False.elim (hu trivial), h01, h10, ?_⟩
  rintro ⟨hind, _⟩
  exact hind 0 trivial 1 trivial h01

/-! ### Observed axioms of both compared theorems -/

/--
info: 'DigraphPCPKernel.not_all_cycles_pc_has_pcp_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DigraphPCPKernel.not_all_cycles_pc_has_pcp_kernel

/--
info: 'DigraphPCPKernel.ce_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DigraphPCPKernel.ce_counterexample

end DigraphPCPKernel.Sanity
