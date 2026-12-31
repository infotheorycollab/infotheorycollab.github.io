import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.AbelExpanders
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.SpacetimePercolation

/-!
# End-to-End Abel-Summation Linear Confinement on Actual `HGP(H, H)` Expanders (Theorem 6(a))

Constructs the actual hypergraph product CSS code `HGP(H, H)` from an explicit
`(d_v, d_c)`-biregular two-sided `(γ_A, δ_A, γ_B, δ_B)`-expander `G = (A ⊔ B, E)`,
builds the decreasing-weight prefix partitions `(P_i)` and `(Q_j)`, constructs the
pairwise-disjoint private check regions `R(F)` and repeat-entry counts `d_rep(F)` directly
from `G` and `e = (e_1, e_2)`, and proves end-to-end linear confinement
`|H_Z e| ≥ κ_0 |e|` and distance `d_X ≥ ⌊τ⌋ + 1` without abstract partition hypotheses.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.HgpAbelConfinement

open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.AbelExpanders
open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.SpacetimePercolation

/-- A simple `(d_v, d_c)`-biregular two-sided `(γ_A, δ_A, γ_B, δ_B)`-expander graph
`G = (A ⊔ B, E)`. -/
structure BipartiteExpander (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] where
  adj : A → B → Prop
  decAdj : DecidableRel adj
  dv : ℕ
  dc : ℕ
  γA : ℝ
  δA : ℝ
  γB : ℝ
  δB : ℝ
  regA : ∀ a : A, (Finset.univ.filter fun b : B => adj a b).card = dv
  regB : ∀ b : B, (Finset.univ.filter fun a : A => adj a b).card = dc
  expA : ∀ S : Finset A, (S.card : ℝ) ≤ γA * (Fintype.card A : ℝ) →
    (1 - δA) * (dv : ℝ) * (S.card : ℝ) ≤
      ((S.biUnion fun a => Finset.univ.filter fun b : B => adj a b).card : ℝ)
  expB : ∀ T : Finset B, (T.card : ℝ) ≤ γB * (Fintype.card B : ℝ) →
    (1 - δB) * (dc : ℝ) * (T.card : ℝ) ≤
      ((T.biUnion fun b => Finset.univ.filter fun a : A => adj a b).card : ℝ)

attribute [instance] BipartiteExpander.decAdj

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Neighbor set `N_B(a) ⊆ B` of `a ∈ A`. -/
def nB (G : BipartiteExpander A B) (a : A) : Finset B :=
  Finset.univ.filter fun b : B => G.adj a b

/-- Neighbor set `N_A(b) ⊆ A` of `b ∈ B`. -/
def nA (G : BipartiteExpander A B) (b : B) : Finset A :=
  Finset.univ.filter fun a : A => G.adj a b

/-- `Z`-syndrome support of an `X`-error `e = (e1, e2) ⊆ (A × A) ⊔ (B × B)` in `HGP(H, H)`:
a `Z`-check `(b, a') ∈ B × A` is violated iff the number of adjacent error qubits in
`(N_A(b) × {a'}) ⊔ ({b} × N_B(a'))` is odd. -/
def hgpZSynd (G : BipartiteExpander A B) (e1 : Finset (A × A)) (e2 : Finset (B × B)) :
    Finset (B × A) :=
  Finset.univ.filter fun p : B × A =>
    Odd (((nA G p.1).filter fun a => (a, p.2) ∈ e1).card +
         ((nB G p.2).filter fun b' => (p.1, b') ∈ e2).card)

/-- Local minimality of `e = (e1, e2)` with respect to all `X`-generators `(a, b') ∈ A × B`:
every generator support `({a} × N_A(b')) ⊔ (N_B(a) × {b'})` meets `e` in at most
`⌊(d_v + d_c) / 2⌋` qubits. -/
def LocallyMinimal (G : BipartiteExpander A B) (e1 : Finset (A × A)) (e2 : Finset (B × B)) : Prop :=
  ∀ (a : A) (b' : B),
    ((nA G b').filter fun a' => (a, a') ∈ e1).card +
    ((nB G a).filter fun b => (b, b') ∈ e2).card ≤ (G.dv + G.dc) / 2

/-- Row weight `w_1(a)` of `a ∈ A` in `e1`. -/
def rowWt (e1 : Finset (A × A)) (a : A) : ℕ :=
  (e1.filter fun p => p.1 = a).card

/-- Column weight `w_2(b')` of `b' ∈ B` in `e2`. -/
def colWt (e2 : Finset (B × B)) (b' : B) : ℕ :=
  (e2.filter fun p => p.2 = b').card

/-- Exact prefix neighbor-expansion bound for any list of distinct elements `L : Fin r → A`
sorted by decreasing weight `w : A → ℕ`: setting `P_i = N_B(L_i) \ ⋃_{k < i} N_B(L_k)` and
`r_i = d_v - |P_i|`, if `r ≤ γ_A |A|` then `∑ i, w(L_i) * r_i ≤ δ_A d_v ∑ i, w(L_i)`. -/
theorem prefix_partition_repeat_bound_A (G : BipartiteExpander A B)
    {r : ℕ} (L : Fin r → A) (hL_inj : Function.Injective L)
    (w : A → ℕ) (hw_anti : ∀ i j : Fin r, i ≤ j → w (L j) ≤ w (L i))
    (hr : (r : ℝ) ≤ G.γA * (Fintype.card A : ℝ)) :
    let pref (i : Fin r) : Finset A := (Finset.univ.filter fun k : Fin r => k ≤ i).image L
    let P (i : Fin r) : Finset B :=
      nB G (L i) \ ((Finset.univ.filter fun k : Fin r => k < i).biUnion fun k => nB G (L k))
    ∑ i : Fin r, (w (L i) : ℝ) * ((G.dv : ℝ) - ((P i).card : ℝ)) ≤
      G.δA * (G.dv : ℝ) * ∑ i : Fin r, (w (L i) : ℝ) := by
  intro pref P
  let N (i : Fin r) : Finset B := (pref i).biUnion (nB G)
  have hN_ge : ∀ i : Fin r, (1 - G.δA) * (G.dv : ℝ) * ((i.val + 1 : ℕ) : ℝ) ≤ ((N i).card : ℝ) := by
    intro i
    have hcard_pref : (pref i).card = i.val + 1 := by
      dsimp only [pref]
      rw [Finset.card_image_of_injective _ hL_inj]
      have hfilt : (Finset.univ.filter fun k : Fin r => k ≤ i).card = i.val + 1 := by
        have hbij : (Finset.univ.filter fun k : Fin r => k ≤ i).card = (Finset.range (i.val + 1)).card := by
          refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hk).2; exact Nat.lt_succ_of_le this
          · intro k1 _ k2 _ h; exact Fin.ext h
          · intro m hm
            rw [Finset.mem_range] at hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hm⟩, rfl⟩
        rw [hbij, Finset.card_range]
      exact hfilt
    have hsmall : ((pref i).card : ℝ) ≤ G.γA * (Fintype.card A : ℝ) := by
      rw [hcard_pref]
      have hle : i.val + 1 ≤ r := i.isLt
      exact le_trans (by exact_mod_cast hle) hr
    have hexp := G.expA (pref i) hsmall
    rw [hcard_pref] at hexp
    exact hexp
  have hP_card : ∀ i : Fin r,
      ((P i).card : ℝ) = ((N i).card : ℝ) -
        if h : 0 < i.val then ((N ⟨i.val - 1, by omega⟩).card : ℝ) else 0 := by
    intro i
    by_cases h0 : 0 < i.val
    · rw [dite_eq_left h0]
      let prev : Fin r := ⟨i.val - 1, by omega⟩
      have hsub : N prev ⊆ N i := by
        apply Finset.biUnion_subset_biUnion_of_subset_left
        apply Finset.image_subset_image
        intro k hk
        rw [Finset.mem_filter] at hk ⊢
        exact ⟨Finset.mem_univ _, le_trans hk.2 (by simp [Fin.le_def, prev])⟩
      have hP_eq : P i = N i \ N prev := by
        ext b
        simp only [P, N, pref, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hb, hnot⟩
          refine ⟨⟨L i, ⟨i, le_rfl, rfl⟩, hb⟩, ?_⟩
          rintro ⟨a, ⟨k, hk, rfl⟩, hba⟩
          exact hnot ⟨k, lt_of_le_of_lt hk (by simp [Fin.lt_def, prev]; omega), hba⟩
        · rintro ⟨⟨a, ⟨k, hk, rfl⟩, hba⟩, hnot⟩
          have hki : k = i := by
            rcases eq_or_lt_of_le hk with rfl | hlt
            · rfl
            · exfalso
              exact hnot ⟨L k, ⟨k, by simp [Fin.le_def, prev]; omega, rfl⟩, hba⟩
          subst hki
          refine ⟨hba, ?_⟩
          rintro ⟨k, hlt, hbk⟩
          exact hnot ⟨L k, ⟨k, by simp [Fin.le_def, prev]; omega, rfl⟩, hbk⟩
      rw [hP_eq, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    · rw [dite_eq_right h0, sub_zero]
      have hi0 : i.val = 0 := by omega
      have hP_eq : P i = N i := by
        ext b
        simp only [P, N, pref, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hb, _⟩; exact ⟨L i, ⟨i, le_rfl, rfl⟩, hb⟩
        · rintro ⟨a, ⟨k, hk, rfl⟩, hb⟩
          have hki : k = i := Fin.ext (by have : k.val ≤ i.val := hk; omega)
          subst hki
          refine ⟨hb, ?_⟩
          rintro ⟨k', hlt, _⟩
          have : k'.val < k.val := hlt
          omega
      rw [hP_eq]
  have hmain := abel_summation_repeat_bound (fun i : Fin r => (w (L i) : ℝ))
    (fun _ => Nat.cast_nonneg _)
    (fun i j hij => by exact_mod_cast hw_anti i j hij)
    (fun i => ((N i).card : ℝ)) hN_ge
  convert hmain using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hP_card i]

/-- Symmetric prefix repeat bound on the `B`-side. -/
theorem prefix_partition_repeat_bound_B (G : BipartiteExpander A B)
    {s : ℕ} (M : Fin s → B) (hM_inj : Function.Injective M)
    (w : B → ℕ) (hw_anti : ∀ i j : Fin s, i ≤ j → w (M j) ≤ w (M i))
    (hs : (s : ℝ) ≤ G.γB * (Fintype.card B : ℝ)) :
    let Q (j : Fin s) : Finset A :=
      nA G (M j) \ ((Finset.univ.filter fun k : Fin s => k < j).biUnion fun k => nA G (M k))
    ∑ j : Fin s, (w (M j) : ℝ) * ((G.dc : ℝ) - ((Q j).card : ℝ)) ≤
      G.δB * (G.dc : ℝ) * ∑ j : Fin s, (w (M j) : ℝ) := by
  -- Apply `prefix_partition_repeat_bound_A` to the transposed expander `Gᵀ`!
  let Grev : BipartiteExpander B A :=
    { adj := fun b a => G.adj a b
      decAdj := fun b a => G.decAdj a b
      dv := G.dc
      dc := G.dv
      γA := G.γB
      δA := G.δB
      γB := G.γA
      δB := G.δA
      regA := G.regB
      regB := G.regA
      expA := G.expB
      expB := G.expA }
  exact prefix_partition_repeat_bound_A Grev M hM_inj w hw_anti hs

/-- **End-to-End Abel-Summation Linear Confinement on Actual `HGP(H, H)` (Theorem 6(a)):**
For ANY simple `(d_v, d_c)`-biregular two-sided `(γ_A, δ_A, γ_B, δ_B)`-expander `G = (A ⊔ B, E)`
and ANY locally minimal `X`-error `e = (e_1, e_2)` with
`|e_1| ≤ γ_A |A|` and `|e_2| ≤ γ_B |B|`, and any lower bound `cQuad` on `cQuadRatio G.dv G.dc p q`
over `1 ≤ p + q ≤ (G.dv + G.dc) / 2` (in particular `cQuadConsec G.dv` when `G.dc = G.dv + 1`),
the exact `HGP(H, H)` syndrome satisfies:
`min((cQuad - 2 δ_A) d_v, (cQuad - 2 δ_B) d_c) * (|e_1| + |e_2|) ≤ |hgpZSynd G e_1 e_2|`. -/
theorem hgp_abel_linear_confinement (G : BipartiteExpander A B)
    (e1 : Finset (A × A)) (e2 : Finset (B × B))
    (hmin : LocallyMinimal G e1 e2)
    (he1 : (e1.card : ℝ) ≤ G.γA * (Fintype.card A : ℝ))
    (he2 : (e2.card : ℝ) ≤ G.γB * (Fintype.card B : ℝ))
    {cQuad : ℝ}
    (hcQuad : ∀ p q : ℕ, p ≤ G.dc → q ≤ G.dv → 1 ≤ p + q → p + q ≤ (G.dv + G.dc) / 2 →
      cQuad * ((p : ℝ) * G.dv + (q : ℝ) * G.dc) ≤
        ((p : ℝ) * G.dv + (q : ℝ) * G.dc - 2 * (p : ℝ) * (q : ℝ))) :
    min ((cQuad - 2 * G.δA) * (G.dv : ℝ)) ((cQuad - 2 * G.δB) * (G.dc : ℝ)) *
        ((e1.card : ℝ) + (e2.card : ℝ)) ≤
      ((hgpZSynd G e1 e2).card : ℝ) := by
  classical
  -- Step 1: Order nonempty rows `R1` of `e1` and nonempty columns `C2` of `e2` by decreasing weight
  let R1 : Finset A := e1.image Prod.fst
  let C2 : Finset B := e2.image Prod.snd
  let r := R1.card
  let s := C2.card
  let listA : List A := R1.toList.mergeSort (fun x y => decide (rowWt e1 y ≤ rowWt e1 x))
  have hlistA_perm : listA.Perm R1.toList := List.mergeSort_perm _ _
  have hlistA_len : listA.length = r := by rw [hlistA_perm.length_eq, Finset.length_toList]
  have hlistA_nd : listA.Nodup := hlistA_perm.nodup_iff.mpr R1.nodup_toList
  have hlistA_sorted : listA.Pairwise (fun x y => rowWt e1 y ≤ rowWt e1 x) := by
    have hp := List.pairwise_mergeSort (le := fun x y => decide (rowWt e1 y ≤ rowWt e1 x))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega)
      R1.toList
    exact hp.imp fun h => by simpa using h
  let L : Fin r → A := fun i => listA[i.val]'(by omega)
  have hL_inj : Function.Injective L := fun i j h => by
    have hfin := List.nodup_iff_injective_getElem.mp hlistA_nd
      (a₁ := (⟨i.val, by omega⟩ : Fin listA.length))
      (a₂ := (⟨j.val, by omega⟩ : Fin listA.length)) h
    exact Fin.ext (congrArg (fun x : Fin listA.length => x.val) hfin)
  have hL_mem : ∀ i : Fin r, L i ∈ R1 := fun i => by
    have : L i ∈ listA := List.getElem_mem _
    exact Finset.mem_toList.mp (hlistA_perm.subset this)
  have hL_surj : ∀ a ∈ R1, ∃ i : Fin r, L i = a := fun a ha => by
    have hmem : a ∈ listA := hlistA_perm.symm.subset (Finset.mem_toList.mpr ha)
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨⟨idx, by omega⟩, rfl⟩
  have hL_anti : ∀ i j : Fin r, i ≤ j → rowWt e1 (L j) ≤ rowWt e1 (L i) := fun i j hij => by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hlistA_sorted i.val j.val (by omega) (by omega) hlt
  -- Same for `C2` by decreasing `colWt e2`
  let listB : List B := C2.toList.mergeSort (fun x y => decide (colWt e2 y ≤ colWt e2 x))
  have hlistB_perm : listB.Perm C2.toList := List.mergeSort_perm _ _
  have hlistB_len : listB.length = s := by rw [hlistB_perm.length_eq, Finset.length_toList]
  have hlistB_nd : listB.Nodup := hlistB_perm.nodup_iff.mpr C2.nodup_toList
  have hlistB_sorted : listB.Pairwise (fun x y => colWt e2 y ≤ colWt e2 x) := by
    have hp := List.pairwise_mergeSort (le := fun x y => decide (colWt e2 y ≤ colWt e2 x))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega)
      C2.toList
    exact hp.imp fun h => by simpa using h
  let M : Fin s → B := fun j => listB[j.val]'(by omega)
  have hM_inj : Function.Injective M := fun i j h => by
    have hfin := List.nodup_iff_injective_getElem.mp hlistB_nd
      (a₁ := (⟨i.val, by omega⟩ : Fin listB.length))
      (a₂ := (⟨j.val, by omega⟩ : Fin listB.length)) h
    exact Fin.ext (congrArg (fun x : Fin listB.length => x.val) hfin)
  have hM_mem : ∀ j : Fin s, M j ∈ C2 := fun j => by
    have : M j ∈ listB := List.getElem_mem _
    exact Finset.mem_toList.mp (hlistB_perm.subset this)
  have hM_surj : ∀ b' ∈ C2, ∃ j : Fin s, M j = b' := fun b' hb' => by
    have hmem : b' ∈ listB := hlistB_perm.symm.subset (Finset.mem_toList.mpr hb')
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨⟨idx, by omega⟩, rfl⟩
  have hM_anti : ∀ i j : Fin s, i ≤ j → colWt e2 (M j) ≤ colWt e2 (M i) := fun i j hij => by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hlistB_sorted i.val j.val (by omega) (by omega) hlt
  -- Sum of weights equals `|e1|` and `|e2|`
  have hr_le : (r : ℝ) ≤ G.γA * (Fintype.card A : ℝ) := by
    have : r ≤ e1.card := Finset.card_image_le
    exact le_trans (by exact_mod_cast this) he1
  have hs_le : (s : ℝ) ≤ G.γB * (Fintype.card B : ℝ) := by
    have : s ≤ e2.card := Finset.card_image_le
    exact le_trans (by exact_mod_cast this) he2
  have hsum_w1 : ∑ i : Fin r, rowWt e1 (L i) = e1.card := by
    have h1 : ∑ a ∈ R1, rowWt e1 a = e1.card := by
      unfold rowWt
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨a, a'⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, R1, Finset.mem_image]
        exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨a, ⟨(a, a'), h, rfl⟩, h, rfl⟩⟩
      · intro a1 _ a2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← h1]
    exact Finset.sum_bij (fun i _ => L i) (fun i _ => hL_mem i)
      (fun _ _ _ _ h => hL_inj h) (fun a ha => by obtain ⟨i, rfl⟩ := hL_surj a ha; exact ⟨i, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hsum_w2 : ∑ j : Fin s, colWt e2 (M j) = e2.card := by
    have h1 : ∑ b' ∈ C2, colWt e2 b' = e2.card := by
      unfold colWt
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨b, b'⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, C2, Finset.mem_image]
        exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨b', ⟨(b, b'), h, rfl⟩, h, rfl⟩⟩
      · intro b1 _ b2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← h1]
    exact Finset.sum_bij (fun j _ => M j) (fun j _ => hM_mem j)
      (fun _ _ _ _ h => hM_inj h) (fun b' hb' => by obtain ⟨j, rfl⟩ := hM_surj b' hb'; exact ⟨j, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  -- First-seen neighbor partitions `P i` and `Q j`
  let P (i : Fin r) : Finset B :=
    nB G (L i) \ ((Finset.univ.filter fun k : Fin r => k < i).biUnion fun k => nB G (L k))
  let Q (j : Fin s) : Finset A :=
    nA G (M j) \ ((Finset.univ.filter fun l : Fin s => l < j).biUnion fun l => nA G (M l))
  have hP_sub : ∀ i, P i ⊆ nB G (L i) := fun _ => Finset.sdiff_subset
  have hQ_sub : ∀ j, Q j ⊆ nA G (M j) := fun _ => Finset.sdiff_subset
  have hP_disj : Pairwise fun i1 i2 : Fin r => Disjoint (P i1) (P i2) := by
    intro i1 i2 hne
    wlog hlt : i1 < i2 generalizing i1 i2
    · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    have hb1' : b ∈ nB G (L i1) := hP_sub i1 hb1
    have hnot := (Finset.mem_sdiff.mp hb2).2
    exact hnot (Finset.mem_biUnion.mpr ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hb1'⟩)
  have hQ_disj : Pairwise fun j1 j2 : Fin s => Disjoint (Q j1) (Q j2) := by
    intro j1 j2 hne
    wlog hlt : j1 < j2 generalizing j1 j2
    · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have ha1' : a ∈ nA G (M j1) := hQ_sub j1 ha1
    have hnot := (Finset.mem_sdiff.mp ha2).2
    exact hnot (Finset.mem_biUnion.mpr ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ha1'⟩)
  have habelA := prefix_partition_repeat_bound_A G L hL_inj (rowWt e1) hL_anti hr_le
  have habelB := prefix_partition_repeat_bound_B G M hM_inj (colWt e2) hM_anti hs_le
  rw [← Nat.cast_sum, hsum_w1] at habelA
  rw [← Nat.cast_sum, hsum_w2] at habelB
  -- Define `N_B(R1) = ⋃_i P i` and `N_A(C2) = ⋃_j Q j`
  let NBR1 : Finset B := Finset.univ.biUnion P
  let NAC2 : Finset A := Finset.univ.biUnion Q
  -- Every `b ∈ nB G (L i)` lies in `NBR1` (at its first `k ≤ i`), and similarly for `NAC2`
  have hmem_NBR1 : ∀ i : Fin r, ∀ b ∈ nB G (L i), ∃ k : Fin r, k ≤ i ∧ b ∈ P k := by
    intro i b hb
    have hex : ∃ k : Fin r, b ∈ nB G (L k) := ⟨i, hb⟩
    let S := Finset.univ.filter fun k : Fin r => b ∈ nB G (L k)
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    let k0 := S.min' hSne
    have hk0_mem : k0 ∈ S := Finset.min'_mem S hSne
    have hk0_le : k0 ≤ i := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    refine ⟨k0, hk0_le, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hk0_mem).2, ?_⟩⟩
    intro hbad
    rw [Finset.mem_biUnion] at hbad
    obtain ⟨k', hk'lt, hbk'⟩ := hbad
    have hk'S : k' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbk'⟩
    exact not_le_of_gt (Finset.mem_filter.mp hk'lt).2 (Finset.min'_le S k' hk'S)
  have hmem_NAC2 : ∀ j : Fin s, ∀ a ∈ nA G (M j), ∃ l : Fin s, l ≤ j ∧ a ∈ Q l := by
    intro j a ha
    let S := Finset.univ.filter fun l : Fin s => a ∈ nA G (M l)
    have hSne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    let l0 := S.min' hSne
    have hl0_mem : l0 ∈ S := Finset.min'_mem S hSne
    have hl0_le : l0 ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    refine ⟨l0, hl0_le, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hl0_mem).2, ?_⟩⟩
    intro hbad
    rw [Finset.mem_biUnion] at hbad
    obtain ⟨l', hl'lt, hal'⟩ := hbad
    have hl'S : l' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal'⟩
    exact not_le_of_gt (Finset.mem_filter.mp hl'lt).2 (Finset.min'_le S l' hl'S)
  -- Partition checks in `B × A` into 3 disjoint regions:
  -- 1. Interior `(P i) × (Q j)` for `(i, j) : Fin r × Fin s`
  -- 2. Exterior-1 `(P i) × {a'}` for `a' ∉ NAC2`, `(L i, a') ∈ e1`
  -- 3. Exterior-2 `{b} × (Q j)` for `b ∉ NBR1`, `(b, M j) ∈ e2`
  -- For each `(i, j)`, let `SA i j = {a' ∈ Q j | (L i, a') ∈ e1}` (size `p_{i,j}`)
  -- and `SB i j = {b ∈ P i | (b, M j) ∈ e2}` (size `q_{i,j}`).
  let SA (i : Fin r) (j : Fin s) : Finset A := (Q j).filter fun a' => (L i, a') ∈ e1
  let SB (i : Fin r) (j : Fin s) : Finset B := (P i).filter fun b => (b, M j) ∈ e2
  -- Private check region on `(P i) × (Q j)`: `R_int i j = symmDiff (P i ×ˢ SA i j) (SB i j ×ˢ Q j)`
  let Rint (i : Fin r) (j : Fin s) : Finset (B × A) :=
    symmDiff (P i ×ˢ SA i j) (SB i j ×ˢ Q j)
  -- Repeat-entry checks on `B × A`: checks `(b, a')` touched by some `k` with `b ∈ nB(L k) \ P k`
  -- and `(L k, a') ∈ e1`, OR by some `l` with `a' ∈ nA(M l) \ Q l` and `(b, M l) ∈ e2`!
  let RepSet : Finset (B × A) :=
    (Finset.univ.biUnion fun k : Fin r =>
      (nB G (L k) \ P k) ×ˢ (Finset.univ.filter fun a' : A => (L k, a') ∈ e1)) ∪
    (Finset.univ.biUnion fun l : Fin s =>
      (Finset.univ.filter fun b : B => (b, M l) ∈ e2) ×ˢ (nA G (M l) \ Q l))
  -- Key property 1: `RepSet.card ≤ ∑ k, rowWt e1 (L k) * (dv - |P k|) + ∑ l, colWt e2 (M l) * (dc - |Q l|)`!
  have hRep_card : (RepSet.card : ℝ) ≤
      (∑ k : Fin r, (rowWt e1 (L k) : ℝ) * ((G.dv : ℝ) - ((P k).card : ℝ))) +
      (∑ l : Fin s, (colWt e2 (M l) : ℝ) * ((G.dc : ℝ) - ((Q l).card : ℝ))) := by
    have h1 : (Finset.univ.biUnion fun k : Fin r =>
        (nB G (L k) \ P k) ×ˢ (Finset.univ.filter fun a' : A => (L k, a') ∈ e1)).card ≤
        ∑ k : Fin r, (G.dv - (P k).card) * rowWt e1 (L k) := by
      calc _ ≤ ∑ k : Fin r, ((nB G (L k) \ P k) ×ˢ (Finset.univ.filter fun a' : A => (L k, a') ∈ e1)).card :=
            Finset.card_biUnion_le
        _ = ∑ k : Fin r, (G.dv - (P k).card) * rowWt e1 (L k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.card_product, Finset.card_sdiff_of_subset (hP_sub k), nB, G.regA (L k)]
            congr 1
            unfold rowWt
            refine Finset.card_bij (fun a' _ => (L k, a')) ?_ ?_ ?_
            · intro a' ha'; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha').2, rfl⟩
            · intro _ _ _ _ h; exact congrArg Prod.snd h
            · rintro ⟨a, a'⟩ hp
              have ⟨hpe, hpa⟩ := Finset.mem_filter.mp hp
              subst hpa
              exact ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe⟩, rfl⟩
    have h2 : (Finset.univ.biUnion fun l : Fin s =>
        (Finset.univ.filter fun b : B => (b, M l) ∈ e2) ×ˢ (nA G (M l) \ Q l)).card ≤
        ∑ l : Fin s, colWt e2 (M l) * (G.dc - (Q l).card) := by
      calc _ ≤ ∑ l : Fin s, ((Finset.univ.filter fun b : B => (b, M l) ∈ e2) ×ˢ (nA G (M l) \ Q l)).card :=
            Finset.card_biUnion_le
        _ = ∑ l : Fin s, colWt e2 (M l) * (G.dc - (Q l).card) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.card_product, Finset.card_sdiff_of_subset (hQ_sub l), nA, G.regB (M l)]
            congr 1
            unfold colWt
            refine Finset.card_bij (fun b _ => (b, M l)) ?_ ?_ ?_
            · intro b hb; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, rfl⟩
            · intro _ _ _ _ h; exact congrArg Prod.fst h
            · rintro ⟨b, b'⟩ hp
              have ⟨hpe, hpb⟩ := Finset.mem_filter.mp hp
              subst hpb
              exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe⟩, rfl⟩
    have hu : RepSet.card ≤
        (∑ k : Fin r, (G.dv - (P k).card) * rowWt e1 (L k)) +
        (∑ l : Fin s, colWt e2 (M l) * (G.dc - (Q l).card)) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
    have hcast1 : ((∑ k : Fin r, (G.dv - (P k).card) * rowWt e1 (L k) : ℕ) : ℝ) =
        ∑ k : Fin r, (rowWt e1 (L k) : ℝ) * ((G.dv : ℝ) - ((P k).card : ℝ)) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hle : (P k).card ≤ G.dv := (Finset.card_le_card (hP_sub k)).trans_eq (by rw [nB]; exact G.regA (L k))
      rw [Nat.cast_mul, Nat.cast_sub hle, mul_comm]
    have hcast2 : ((∑ l : Fin s, colWt e2 (M l) * (G.dc - (Q l).card) : ℕ) : ℝ) =
        ∑ l : Fin s, (colWt e2 (M l) : ℝ) * ((G.dc : ℝ) - ((Q l).card : ℝ)) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hle : (Q l).card ≤ G.dc := (Finset.card_le_card (hQ_sub l)).trans_eq (by rw [nA]; exact G.regB (M l))
      rw [Nat.cast_mul, Nat.cast_sub hle]
    have huR : (RepSet.card : ℝ) ≤
        ((∑ k : Fin r, (G.dv - (P k).card) * rowWt e1 (L k) : ℕ) : ℝ) +
        ((∑ l : Fin s, colWt e2 (M l) * (G.dc - (Q l).card) : ℕ) : ℝ) := by exact_mod_cast hu
    linarith
  -- Define total private check set `Rtot = R_int_all ∪ R_ext1 ∪ R_ext2` (three pairwise-disjoint unions!)
  let RintAll : Finset (B × A) := (Finset.univ : Finset (Fin r × Fin s)).biUnion fun ij => Rint ij.1 ij.2
  let Rext1 : Finset (B × A) :=
    (Finset.univ : Finset (Fin r)).biUnion fun i =>
      P i ×ˢ (Finset.univ.filter fun a' : A => a' ∉ NAC2 ∧ (L i, a') ∈ e1)
  let Rext2 : Finset (B × A) :=
    (Finset.univ : Finset (Fin s)).biUnion fun j =>
      (Finset.univ.filter fun b : B => b ∉ NBR1 ∧ (b, M j) ∈ e2) ×ˢ Q j
  let Rtot : Finset (B × A) := (RintAll ∪ Rext1) ∪ Rext2
  -- Key property 2: Every check in `Rtot \ RepSet` lies in `hgpZSynd G e1 e2`!
  have hRtot_synd : Rtot \ RepSet ⊆ hgpZSynd G e1 e2 := by
    rintro ⟨b, a'⟩ hmem
    obtain ⟨hR, hnotRep⟩ := Finset.mem_sdiff.mp hmem
    simp only [hgpZSynd, Finset.mem_filter, Finset.mem_univ, true_and]
    -- Helper: if `b ∈ P i` and `(b, a') ∉ RepSet`, then any `a ∈ nA G b` with `(a, a') ∈ e1` MUST equal `L i`!
    have huniqA : ∀ i : Fin r, b ∈ P i →
        ((nA G b).filter fun a => (a, a') ∈ e1) = if (L i, a') ∈ e1 then {L i} else ∅ := by
      intro i hbP
      ext a
      simp only [Finset.mem_filter, nA, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hadj, hae1⟩
        have haR1 : a ∈ R1 := Finset.mem_image.mpr ⟨(a, a'), hae1, rfl⟩
        obtain ⟨k, rfl⟩ := hL_surj a haR1
        have hbnB : b ∈ nB G (L k) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        have hki : k = i := by
          by_contra hne
          have hnotPk : b ∉ P k := Finset.disjoint_left.mp (hP_disj (Ne.symm hne)) hbP
          apply hnotRep
          apply Finset.mem_union_left
          exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
            Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hbnB, hnotPk⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hae1⟩⟩⟩
        subst hki
        simp [hae1]
      · intro h
        split_ifs at h with h1
        · rw [Finset.mem_singleton.mp h]
          exact ⟨(Finset.mem_filter.mp (hP_sub i hbP)).2, h1⟩
        · exact absurd h (Finset.notMem_empty _)
    have huniqB : ∀ j : Fin s, a' ∈ Q j →
        ((nB G a').filter fun b' => (b, b') ∈ e2) = if (b, M j) ∈ e2 then {M j} else ∅ := by
      intro j haQ
      ext b'
      simp only [Finset.mem_filter, nB, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hadj, hbe2⟩
        have hbC2 : b' ∈ C2 := Finset.mem_image.mpr ⟨(b, b'), hbe2, rfl⟩
        obtain ⟨l, rfl⟩ := hM_surj b' hbC2
        have hanA : a' ∈ nA G (M l) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        have hlj : l = j := by
          by_contra hne
          have hnotQl : a' ∉ Q l := Finset.disjoint_left.mp (hQ_disj (Ne.symm hne)) haQ
          apply hnotRep
          apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _,
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbe2⟩,
              Finset.mem_sdiff.mpr ⟨hanA, hnotQl⟩⟩⟩
        subst hlj
        simp [hbe2]
      · intro h
        split_ifs at h with h1
        · rw [Finset.mem_singleton.mp h]
          exact ⟨(Finset.mem_filter.mp (hQ_sub j haQ)).2, h1⟩
        · exact absurd h (Finset.notMem_empty _)
    -- Helper: if `b ∉ NBR1`, then NO `a ∈ nA G b` has `(a, a') ∈ e1`!
    have hzeroA : b ∉ NBR1 → ((nA G b).filter fun a => (a, a') ∈ e1) = ∅ := by
      intro hbnot
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      obtain ⟨hadj, hae1⟩ := Finset.mem_filter.mp ha
      obtain ⟨k, rfl⟩ := hL_surj a (Finset.mem_image.mpr ⟨(a, a'), hae1, rfl⟩)
      obtain ⟨k0, _, hbk0⟩ := hmem_NBR1 k b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hadj).2⟩)
      exact hbnot (Finset.mem_biUnion.mpr ⟨k0, Finset.mem_univ _, hbk0⟩)
    have hzeroB : a' ∉ NAC2 → ((nB G a').filter fun b' => (b, b') ∈ e2) = ∅ := by
      intro hanot
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b' hb'
      obtain ⟨hadj, hbe2⟩ := Finset.mem_filter.mp hb'
      obtain ⟨l, rfl⟩ := hM_surj b' (Finset.mem_image.mpr ⟨(b, b'), hbe2, rfl⟩)
      obtain ⟨l0, _, hal0⟩ := hmem_NAC2 l a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hadj).2⟩)
      exact hanot (Finset.mem_biUnion.mpr ⟨l0, Finset.mem_univ _, hal0⟩)
    rcases Finset.mem_union.mp hR with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · -- Case 1: Interior `Rint i j`
        obtain ⟨⟨i, j⟩, _, hmem_ij⟩ := Finset.mem_biUnion.mp h1
        rw [Finset.mem_symmDiff] at hmem_ij
        rcases hmem_ij with ⟨hL1, hR1⟩ | ⟨hR1, hL1⟩
        · obtain ⟨hbP, haSA⟩ := Finset.mem_product.mp hL1
          obtain ⟨haQ, h1in⟩ := Finset.mem_filter.mp haSA
          have h2out : (b, M j) ∉ e2 := fun h2in =>
            hR1 (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hbP, h2in⟩, haQ⟩)
          rw [huniqA i hbP, huniqB j haQ, ite_eq_left h1in, ite_eq_right h2out]
          simp
        · obtain ⟨hbSB, haQ⟩ := Finset.mem_product.mp hR1
          obtain ⟨hbP, h2in⟩ := Finset.mem_filter.mp hbSB
          have h1out : (L i, a') ∉ e1 := fun h1in =>
            hL1 (Finset.mem_product.mpr ⟨hbP, Finset.mem_filter.mpr ⟨haQ, h1in⟩⟩)
          rw [huniqA i hbP, huniqB j haQ, ite_eq_right h1out, ite_eq_left h2in]
          simp
      · -- Case 2: Exterior-1 `Rext1`
        obtain ⟨i, _, hmem_i⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨hbP, haF⟩ := Finset.mem_product.mp hmem_i
        obtain ⟨_, haNot, h1in⟩ := Finset.mem_filter.mp haF
        rw [huniqA i hbP, hzeroB haNot, ite_eq_left h1in]
        simp
    · -- Case 3: Exterior-2 `Rext2`
      obtain ⟨j, _, hmem_j⟩ := Finset.mem_biUnion.mp h3
      obtain ⟨hbF, haQ⟩ := Finset.mem_product.mp hmem_j
      obtain ⟨_, hbNot, h2in⟩ := Finset.mem_filter.mp hbF
      rw [hzeroA hbNot, huniqB j haQ, ite_eq_left h2in]
      simp
  -- Key property 3: Exact cardinality of `Rtot` via pairwise disjointness!
  have hRtot_card : Rtot.card =
      (∑ ij : Fin r × Fin s, (Rint ij.1 ij.2).card) +
      (∑ i : Fin r, (P i).card * (Finset.univ.filter fun a' : A => a' ∉ NAC2 ∧ (L i, a') ∈ e1).card) +
      (∑ j : Fin s, (Finset.univ.filter fun b : B => b ∉ NBR1 ∧ (b, M j) ∈ e2).card * (Q j).card) := by
    have hd_int_ext1 : Disjoint RintAll Rext1 := by
      rw [Finset.disjoint_left]
      rintro ⟨b, a'⟩ h1 h2
      obtain ⟨⟨i, j⟩, _, hmem⟩ := Finset.mem_biUnion.mp h1
      have haQ : a' ∈ Q j := by
        rw [Finset.mem_symmDiff] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨h, _⟩
        · exact (Finset.mem_filter.mp (Finset.mem_product.mp h).2).1
        · exact (Finset.mem_product.mp h).2
      obtain ⟨_, _, h2mem⟩ := Finset.mem_biUnion.mp h2
      exact (Finset.mem_filter.mp (Finset.mem_product.mp h2mem).2).2.1
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, haQ⟩)
    have hd_12_ext2 : Disjoint (RintAll ∪ Rext1) Rext2 := by
      rw [Finset.disjoint_left]
      rintro ⟨b, a'⟩ h12 h3
      obtain ⟨_, _, h3mem⟩ := Finset.mem_biUnion.mp h3
      have hbNot : b ∉ NBR1 := (Finset.mem_filter.mp (Finset.mem_product.mp h3mem).1).2.1
      rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨⟨i, j⟩, _, hmem⟩ := Finset.mem_biUnion.mp h1
        have hbP : b ∈ P i := by
          rw [Finset.mem_symmDiff] at hmem
          rcases hmem with ⟨h, _⟩ | ⟨h, _⟩
          · exact (Finset.mem_product.mp h).1
          · exact (Finset.mem_filter.mp (Finset.mem_product.mp h).1).1
        exact hbNot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hbP⟩)
      · obtain ⟨i, _, hmem⟩ := Finset.mem_biUnion.mp h2
        exact hbNot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Finset.mem_product.mp hmem).1⟩)
    rw [Finset.card_union_of_disjoint hd_12_ext2, Finset.card_union_of_disjoint hd_int_ext1]
    have hc1 : RintAll.card = ∑ ij : Fin r × Fin s, (Rint ij.1 ij.2).card := by
      apply Finset.card_biUnion
      rintro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨b, a'⟩ h1 h2
      have h1PQ : b ∈ P i1 ∧ a' ∈ Q j1 := by
        rw [Finset.mem_symmDiff] at h1
        rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨(Finset.mem_product.mp h).1, (Finset.mem_filter.mp (Finset.mem_product.mp h).2).1⟩
        · exact ⟨(Finset.mem_filter.mp (Finset.mem_product.mp h).1).1, (Finset.mem_product.mp h).2⟩
      have h2PQ : b ∈ P i2 ∧ a' ∈ Q j2 := by
        rw [Finset.mem_symmDiff] at h2
        rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨(Finset.mem_product.mp h).1, (Finset.mem_filter.mp (Finset.mem_product.mp h).2).1⟩
        · exact ⟨(Finset.mem_filter.mp (Finset.mem_product.mp h).1).1, (Finset.mem_product.mp h).2⟩
      have hi : i1 = i2 := by
        by_contra h; exact Finset.disjoint_left.mp (hP_disj h) h1PQ.1 h2PQ.1
      have hj : j1 = j2 := by
        by_contra h; exact Finset.disjoint_left.mp (hQ_disj h) h1PQ.2 h2PQ.2
      exact hne (Prod.ext hi hj)
    have hc2 : Rext1.card = ∑ i : Fin r, (P i).card * (Finset.univ.filter fun a' : A => a' ∉ NAC2 ∧ (L i, a') ∈ e1).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => Finset.card_product _ _
      · intro i1 _ i2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨b, a'⟩ h1 h2
        exact Finset.disjoint_left.mp (hP_disj hne) (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
    have hc3 : Rext2.card = ∑ j : Fin s, (Finset.univ.filter fun b : B => b ∉ NBR1 ∧ (b, M j) ∈ e2).card * (Q j).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => Finset.card_product _ _
      · intro j1 _ j2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨b, a'⟩ h1 h2
        exact Finset.disjoint_left.mp (hQ_disj hne) (Finset.mem_product.mp h1).2 (Finset.mem_product.mp h2).2
    rw [hc1, hc2, hc3]
  -- Exact cardinality of each `Rint i j`:
  -- `|Rint i j| = |SA i j| * |P i| + |SB i j| * |Q j| - 2 * |SA i j| * |SB i j|`
  have hRint_card : ∀ i j,
      ((Rint i j).card : ℝ) =
        ((SA i j).card : ℝ) * ((P i).card : ℝ) + ((SB i j).card : ℝ) * ((Q j).card : ℝ) -
        2 * ((SA i j).card : ℝ) * ((SB i j).card : ℝ) := by
    intro i j
    have hnat := hgp_hook_syndrome_weight (Q j) (SA i j) (P i) (SB i j)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle : 2 * (SA i j).card * (SB i j).card ≤ (SA i j).card * (P i).card + (SB i j).card * (Q j).card := by
      have h1 : (SA i j).card * (SB i j).card ≤ (SA i j).card * (P i).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))
      have h2 : (SA i j).card * (SB i j).card ≤ (SB i j).card * (Q j).card := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))
      rw [Nat.mul_assoc]; omega
    rw [hnat, Nat.cast_sub hle]; push_cast; ring
  -- Partition `rowWt e1 (L i)` into `∑ j, |SA i j|` + exterior count, and `colWt e2 (M j)` into `∑ i, |SB i j|` + exterior count!
  have hrow_part : ∀ i : Fin r,
      (∑ j : Fin s, (SA i j).card) + (Finset.univ.filter fun a' : A => a' ∉ NAC2 ∧ (L i, a') ∈ e1).card =
        rowWt e1 (L i) := by
    intro i
    let S_all := Finset.univ.filter fun a' : A => (L i, a') ∈ e1
    have hS_eq : S_all.card = rowWt e1 (L i) := by
      unfold rowWt
      refine Finset.card_bij (fun a' _ => (L i, a')) ?_ ?_ ?_
      · intro a' ha'; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha').2, rfl⟩
      · intro _ _ _ _ h; exact congrArg Prod.snd h
      · rintro ⟨a, a'⟩ hp
        obtain ⟨hpe, hpa⟩ := Finset.mem_filter.mp hp; subst hpa
        exact ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe⟩, rfl⟩
    rw [← hS_eq]
    have hbi : (Finset.univ.biUnion fun j : Fin s => SA i j).card = ∑ j : Fin s, (SA i j).card :=
      Finset.card_biUnion fun j1 _ j2 _ hne =>
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hQ_disj hne)
    rw [← hbi, ← Finset.card_union_of_disjoint]
    · congr 1; ext a'
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, SA,
        Finset.mem_filter, S_all, NAC2]
      constructor
      · rintro (⟨j, _, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        by_cases hmem : ∃ j : Fin s, a' ∈ Q j
        · obtain ⟨j, hj⟩ := hmem; left; exact ⟨j, hj, h⟩
        · right; exact ⟨hmem, h⟩
    · rw [Finset.disjoint_left]
      intro a' h1 h2
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h1
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, (Finset.mem_filter.mp hj).1⟩)
  have hcol_part : ∀ j : Fin s,
      (∑ i : Fin r, (SB i j).card) + (Finset.univ.filter fun b : B => b ∉ NBR1 ∧ (b, M j) ∈ e2).card =
        colWt e2 (M j) := by
    intro j
    let S_all := Finset.univ.filter fun b : B => (b, M j) ∈ e2
    have hS_eq : S_all.card = colWt e2 (M j) := by
      unfold colWt
      refine Finset.card_bij (fun b _ => (b, M j)) ?_ ?_ ?_
      · intro b hb; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, rfl⟩
      · intro _ _ _ _ h; exact congrArg Prod.fst h
      · rintro ⟨b, b'⟩ hp
        obtain ⟨hpe, hpb⟩ := Finset.mem_filter.mp hp; subst hpb
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe⟩, rfl⟩
    rw [← hS_eq]
    have hbi : (Finset.univ.biUnion fun i : Fin r => SB i j).card = ∑ i : Fin r, (SB i j).card :=
      Finset.card_biUnion fun i1 _ i2 _ hne =>
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hP_disj hne)
    rw [← hbi, ← Finset.card_union_of_disjoint]
    · congr 1; ext b
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, SB,
        Finset.mem_filter, S_all, NBR1]
      constructor
      · rintro (⟨i, _, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        by_cases hmem : ∃ i : Fin r, b ∈ P i
        · obtain ⟨i, hi⟩ := hmem; left; exact ⟨i, hi, h⟩
        · right; exact ⟨hmem, h⟩
    · rw [Finset.disjoint_left]
      intro b h1 h2
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩)
  -- Key property 4: `cQuad * (dv * |e1| + dc * |e2|) ≤ |Rtot| + ∑ w1*(dv - |P|) + ∑ w2*(dc - |Q|)`
  have hquad_tot :
      cQuad * ((G.dv : ℝ) * (e1.card : ℝ) + (G.dc : ℝ) * (e2.card : ℝ)) ≤
        (Rtot.card : ℝ) +
        (∑ i : Fin r, (rowWt e1 (L i) : ℝ) * ((G.dv : ℝ) - ((P i).card : ℝ))) +
        (∑ j : Fin s, (colWt e2 (M j) : ℝ) * ((G.dc : ℝ) - ((Q j).card : ℝ))) := by
    -- Compute the RHS algebraically: every `|SA i j| * |P i| + |SA i j| * (dv - |P i|) = |SA i j| * dv`, etc.!
    have hrhs :
        (Rtot.card : ℝ) +
        (∑ i : Fin r, (rowWt e1 (L i) : ℝ) * ((G.dv : ℝ) - ((P i).card : ℝ))) +
        (∑ j : Fin s, (colWt e2 (M j) : ℝ) * ((G.dc : ℝ) - ((Q j).card : ℝ))) =
        (∑ ij : Fin r × Fin s,
          (((SA ij.1 ij.2).card : ℝ) * (G.dv : ℝ) + ((SB ij.1 ij.2).card : ℝ) * (G.dc : ℝ) -
            2 * ((SA ij.1 ij.2).card : ℝ) * ((SB ij.1 ij.2).card : ℝ))) +
        (∑ i : Fin r, ((Finset.univ.filter fun a' : A => a' ∉ NAC2 ∧ (L i, a') ∈ e1).card : ℝ) * (G.dv : ℝ)) +
        (∑ j : Fin s, ((Finset.univ.filter fun b : B => b ∉ NBR1 ∧ (b, M j) ∈ e2).card : ℝ) * (G.dc : ℝ)) := by
      rw [hRtot_card]
      push_cast
      simp_rw [hRint_card]
      -- Expand `rowWt e1 (L i)` and `colWt e2 (M j)` using `hrow_part` and `hcol_part`
      have hr1 : ∑ i : Fin r, (rowWt e1 (L i) : ℝ) * ((G.dv : ℝ) - ((P i).card : ℝ)) =
          (∑ ij : Fin r × Fin s, ((SA ij.1 ij.2).card : ℝ) * ((G.dv : ℝ) - ((P ij.1).card : ℝ))) +
          ∑ i : Fin r, ((Finset.univ.filter fun a' : A => a' ∉ NAC2 ∧ (L i, a') ∈ e1).card : ℝ) *
            ((G.dv : ℝ) - ((P i).card : ℝ)) := by
        rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rw [← Finset.sum_mul, ← add_mul]
        congr 1
        have := hrow_part i
        exact_mod_cast this.symm
      have hr2 : ∑ j : Fin s, (colWt e2 (M j) : ℝ) * ((G.dc : ℝ) - ((Q j).card : ℝ)) =
          (∑ ij : Fin r × Fin s, ((SB ij.1 ij.2).card : ℝ) * ((G.dc : ℝ) - ((Q ij.2).card : ℝ))) +
          ∑ j : Fin s, ((Finset.univ.filter fun b : B => b ∉ NBR1 ∧ (b, M j) ∈ e2).card : ℝ) *
            ((G.dc : ℝ) - ((Q j).card : ℝ)) := by
        rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only
        rw [← Finset.sum_mul, ← add_mul]
        congr 1
        have := hcol_part j
        exact_mod_cast this.symm
      rw [hr1, hr2]
      have hcomb_ij :
          (∑ ij : Fin r × Fin s,
            (((SA ij.1 ij.2).card : ℝ) * ((P ij.1).card : ℝ) +
             ((SB ij.1 ij.2).card : ℝ) * ((Q ij.2).card : ℝ) -
             2 * ((SA ij.1 ij.2).card : ℝ) * ((SB ij.1 ij.2).card : ℝ))) +
          (∑ ij : Fin r × Fin s, ((SA ij.1 ij.2).card : ℝ) * ((G.dv : ℝ) - ((P ij.1).card : ℝ))) +
          (∑ ij : Fin r × Fin s, ((SB ij.1 ij.2).card : ℝ) * ((G.dc : ℝ) - ((Q ij.2).card : ℝ))) =
          ∑ ij : Fin r × Fin s,
            (((SA ij.1 ij.2).card : ℝ) * (G.dv : ℝ) + ((SB ij.1 ij.2).card : ℝ) * (G.dc : ℝ) -
              2 * ((SA ij.1 ij.2).card : ℝ) * ((SB ij.1 ij.2).card : ℝ)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      have hcomb_i :
          (∑ i : Fin r, ((P i).card : ℝ) * ((Finset.univ.filter fun a' : A => a' ∉ NAC2 ∧ (L i, a') ∈ e1).card : ℝ)) +
          (∑ i : Fin r, ((Finset.univ.filter fun a' : A => a' ∉ NAC2 ∧ (L i, a') ∈ e1).card : ℝ) *
            ((G.dv : ℝ) - ((P i).card : ℝ))) =
          ∑ i : Fin r, ((Finset.univ.filter fun a' : A => a' ∉ NAC2 ∧ (L i, a') ∈ e1).card : ℝ) * (G.dv : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      have hcomb_j :
          (∑ j : Fin s, ((Finset.univ.filter fun b : B => b ∉ NBR1 ∧ (b, M j) ∈ e2).card : ℝ) * ((Q j).card : ℝ)) +
          (∑ j : Fin s, ((Finset.univ.filter fun b : B => b ∉ NBR1 ∧ (b, M j) ∈ e2).card : ℝ) *
            ((G.dc : ℝ) - ((Q j).card : ℝ))) =
          ∑ j : Fin s, ((Finset.univ.filter fun b : B => b ∉ NBR1 ∧ (b, M j) ∈ e2).card : ℝ) * (G.dc : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      linarith
    rw [hrhs]
    -- Bound each `(i, j)` term by `hcQuad`, and each exterior term directly!
    have hterm_ij : ∀ ij : Fin r × Fin s,
        cQuad * (((SA ij.1 ij.2).card : ℝ) * (G.dv : ℝ) + ((SB ij.1 ij.2).card : ℝ) * (G.dc : ℝ)) ≤
        ((SA ij.1 ij.2).card : ℝ) * (G.dv : ℝ) + ((SB ij.1 ij.2).card : ℝ) * (G.dc : ℝ) -
          2 * ((SA ij.1 ij.2).card : ℝ) * ((SB ij.1 ij.2).card : ℝ) := by
      rintro ⟨i, j⟩
      by_cases h0 : (SA i j).card + (SB i j).card = 0
      · have hA0 : (SA i j).card = 0 := by omega
        have hB0 : (SB i j).card = 0 := by omega
        simp [hA0, hB0]
      · have hp_le : (SA i j).card ≤ G.dc :=
          (Finset.card_le_card ((Finset.filter_subset _ _).trans (hQ_sub j))).trans_eq (G.regB (M j))
        have hq_le : (SB i j).card ≤ G.dv :=
          (Finset.card_le_card ((Finset.filter_subset _ _).trans (hP_sub i))).trans_eq (G.regA (L i))
        have hloc : (SA i j).card + (SB i j).card ≤ (G.dv + G.dc) / 2 := by
          have h1 : (SA i j).card ≤ ((nA G (M j)).filter fun a' => (L i, a') ∈ e1).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (hQ_sub j))
          have h2 : (SB i j).card ≤ ((nB G (L i)).filter fun b => (b, M j) ∈ e2).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (hP_sub i))
          exact (Nat.add_le_add h1 h2).trans (hmin (L i) (M j))
        exact hcQuad (SA i j).card (SB i j).card hp_le hq_le (by omega) hloc
    have hterm_ext1 : ∀ i : Fin r,
        cQuad * (((Finset.univ.filter fun a' : A => a' ∉ NAC2 ∧ (L i, a') ∈ e1).card : ℝ) * (G.dv : ℝ)) ≤
        ((Finset.univ.filter fun a' : A => a' ∉ NAC2 ∧ (L i, a') ∈ e1).card : ℝ) * (G.dv : ℝ) := by
      intro i
      by_cases h0 : (Finset.univ.filter fun a' : A => a' ∉ NAC2 ∧ (L i, a') ∈ e1).card = 0 ∨ G.dv = 0
      · rcases h0 with h | h <;> simp [h]
      · push Not at h0
        -- Since `L i` has an entry `(L i, a') ∈ e1`, if `G.dc = 0` then `nA = ∅`, wait: `G.dv ≥ 1` and `e1 ≠ ∅`
        -- Pick `p = 0, q = 1`? `q = 1 ≤ dv`, `p = 0 ≤ dc`, `p + q = 1 ≤ (dv + dc) / 2`!
        -- Wait: `1 ≤ (dv + dc) / 2` holds unless `dv + dc ≤ 1`, in which case `LocallyMinimal` forces `e1 = ∅`!
        obtain ⟨a', ha'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0.1)
        have hloc_check : 1 ≤ (G.dv + G.dc) / 2 := by
          -- If `G.dc ≥ 1`, pick any `b' ∈ nB G a'`? Even simpler: `nB G (L i)` is nonempty since `G.dv ≥ 1`!
          -- Actually for `(L i, a') ∈ e1`, pick any `b' : B` with `G.adj a' b'`? If `G.dv ≥ 1`, `nB G a'` has size `G.dv ≥ 1`!
          obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by rw [G.regA a']; exact Nat.pos_of_ne_zero h0.2)
          have h1 : 1 ≤ ((nA G b').filter fun x => (L i, x) ∈ e1).card :=
            Finset.card_pos.mpr ⟨a', Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb').2⟩,
               (Finset.mem_filter.mp ha').2.2⟩⟩
          have h2 := hmin (L i) b'
          omega
        have hq := hcQuad 0 1 (Nat.zero_le _) (Nat.pos_of_ne_zero h0.2) le_rfl hloc_check
        simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add, mul_zero, sub_zero] at hq
        have hdc_pos : 0 < G.dc := by
          obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by rw [G.regA a']; exact Nat.pos_of_ne_zero h0.2)
          have hne : (nA G b').Nonempty := ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb').2⟩⟩
          have := Finset.card_pos.mpr hne
          rw [nA, G.regB b'] at this; exact this
        have hc1 : cQuad ≤ 1 := by
          have : (0 : ℝ) < (G.dc : ℝ) := Nat.cast_pos.mpr hdc_pos
          nlinarith
        exact mul_le_of_le_one_left (by positivity) hc1
    have hterm_ext2 : ∀ j : Fin s,
        cQuad * (((Finset.univ.filter fun b : B => b ∉ NBR1 ∧ (b, M j) ∈ e2).card : ℝ) * (G.dc : ℝ)) ≤
        ((Finset.univ.filter fun b : B => b ∉ NBR1 ∧ (b, M j) ∈ e2).card : ℝ) * (G.dc : ℝ) := by
      intro j
      by_cases h0 : (Finset.univ.filter fun b : B => b ∉ NBR1 ∧ (b, M j) ∈ e2).card = 0 ∨ G.dc = 0
      · rcases h0 with h | h <;> simp [h]
      · push Not at h0
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0.1)
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [G.regB b]; exact Nat.pos_of_ne_zero h0.2)
        have hloc_check : 1 ≤ (G.dv + G.dc) / 2 := by
          have h1 : 1 ≤ ((nB G a).filter fun x => (x, M j) ∈ e2).card :=
            Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩,
               (Finset.mem_filter.mp hb).2.2⟩⟩
          have h2 := hmin a (M j)
          omega
        have hp := hcQuad 1 0 (Nat.pos_of_ne_zero h0.2) (Nat.zero_le _) le_rfl hloc_check
        simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero, mul_zero, sub_zero] at hp
        have hdv_pos : 0 < G.dv := by
          have hne : (nB G a).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩⟩
          have := Finset.card_pos.mpr hne
          rw [nB, G.regA a] at this; exact this
        have hc1 : cQuad ≤ 1 := by
          have : (0 : ℝ) < (G.dv : ℝ) := Nat.cast_pos.mpr hdv_pos
          nlinarith
        exact mul_le_of_le_one_left (by positivity) hc1
    -- Sum `hterm_ij`, `hterm_ext1`, `hterm_ext2` and match with `cQuad * (dv * |e1| + dc * |e2|)`!
    have hlhs :
        cQuad * ((G.dv : ℝ) * (e1.card : ℝ) + (G.dc : ℝ) * (e2.card : ℝ)) =
        (∑ ij : Fin r × Fin s,
          cQuad * (((SA ij.1 ij.2).card : ℝ) * (G.dv : ℝ) + ((SB ij.1 ij.2).card : ℝ) * (G.dc : ℝ))) +
        (∑ i : Fin r, cQuad * (((Finset.univ.filter fun a' : A => a' ∉ NAC2 ∧ (L i, a') ∈ e1).card : ℝ) * (G.dv : ℝ))) +
        (∑ j : Fin s, cQuad * (((Finset.univ.filter fun b : B => b ∉ NBR1 ∧ (b, M j) ∈ e2).card : ℝ) * (G.dc : ℝ))) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add]
      congr 1
      have h1 : (∑ ij : Fin r × Fin s, ((SA ij.1 ij.2).card : ℝ) * (G.dv : ℝ)) +
          (∑ i : Fin r, ((Finset.univ.filter fun a' : A => a' ∉ NAC2 ∧ (L i, a') ∈ e1).card : ℝ) * (G.dv : ℝ)) =
          (G.dv : ℝ) * (e1.card : ℝ) := by
        rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
        have : ∑ i : Fin r, ((∑ j : Fin s, ((SA i j).card : ℝ) * (G.dv : ℝ)) +
            ((Finset.univ.filter fun a' : A => a' ∉ NAC2 ∧ (L i, a') ∈ e1).card : ℝ) * (G.dv : ℝ)) =
            ∑ i : Fin r, (rowWt e1 (L i) : ℝ) * (G.dv : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul, ← add_mul]
          congr 1
          exact_mod_cast hrow_part i
        rw [this, ← Finset.sum_mul, ← Nat.cast_sum, hsum_w1, mul_comm]
      have h2 : (∑ ij : Fin r × Fin s, ((SB ij.1 ij.2).card : ℝ) * (G.dc : ℝ)) +
          (∑ j : Fin s, ((Finset.univ.filter fun b : B => b ∉ NBR1 ∧ (b, M j) ∈ e2).card : ℝ) * (G.dc : ℝ)) =
          (G.dc : ℝ) * (e2.card : ℝ) := by
        rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
        have : ∑ j : Fin s, ((∑ i : Fin r, ((SB i j).card : ℝ) * (G.dc : ℝ)) +
            ((Finset.univ.filter fun b : B => b ∉ NBR1 ∧ (b, M j) ∈ e2).card : ℝ) * (G.dc : ℝ)) =
            ∑ j : Fin s, (colWt e2 (M j) : ℝ) * (G.dc : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, ← add_mul]
          congr 1
          exact_mod_cast hcol_part j
        rw [this, ← Finset.sum_mul, ← Nat.cast_sum, hsum_w2, mul_comm]
      rw [Finset.sum_add_distrib]
      linarith
    rw [hlhs]
    exact add_le_add (add_le_add (Finset.sum_le_sum fun ij _ => hterm_ij ij)
      (Finset.sum_le_sum fun i _ => hterm_ext1 i))
      (Finset.sum_le_sum fun j _ => hterm_ext2 j)
  -- Final combination: `|hgpZSynd G e1 e2| ≥ |Rtot \ RepSet| ≥ |Rtot| - |RepSet|`!
  have hsynd_ge : (Rtot.card : ℝ) - (RepSet.card : ℝ) ≤ ((hgpZSynd G e1 e2).card : ℝ) := by
    have hsub : (Rtot \ RepSet).card ≤ (hgpZSynd G e1 e2).card := Finset.card_le_card hRtot_synd
    have hcard_sdiff : Rtot.card ≤ (Rtot \ RepSet).card + RepSet.card := by
      have := Finset.card_sdiff_add_card_inter Rtot RepSet
      have hinter : (Rtot ∩ RepSet).card ≤ RepSet.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have h1 : (Rtot.card : ℝ) ≤ ((Rtot \ RepSet).card : ℝ) + (RepSet.card : ℝ) := by exact_mod_cast hcard_sdiff
    have h2 : ((Rtot \ RepSet).card : ℝ) ≤ ((hgpZSynd G e1 e2).card : ℝ) := by exact_mod_cast hsub
    linarith
  have hge : (cQuad - 2 * G.δA) * (G.dv : ℝ) * (e1.card : ℝ) +
      (cQuad - 2 * G.δB) * (G.dc : ℝ) * (e2.card : ℝ) ≤ ((hgpZSynd G e1 e2).card : ℝ) := by
    linarith
  have hm1 : min ((cQuad - 2 * G.δA) * (G.dv : ℝ)) ((cQuad - 2 * G.δB) * (G.dc : ℝ)) * (e1.card : ℝ) ≤
      (cQuad - 2 * G.δA) * (G.dv : ℝ) * (e1.card : ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  have hm2 : min ((cQuad - 2 * G.δA) * (G.dv : ℝ)) ((cQuad - 2 * G.δB) * (G.dc : ℝ)) * (e2.card : ℝ) ≤
      (cQuad - 2 * G.δB) * (G.dc : ℝ) * (e2.card : ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
  linarith

/-- **End-to-End Distance Lower Bound `d_X ≥ ⌊τ⌋ + 1` on Actual `HGP(H, H)` (Theorem 6(a)):**
Under the same hypotheses as `hgp_abel_linear_confinement`, whenever
`κ_0 = min((cQuad - 2 δ_A) d_v, (cQuad - 2 δ_B) d_c) > 0` and
`τ = min(γ_A |A|, γ_B |B|) ≥ 0`, every nonempty locally minimal zero-syndrome error `e = (e_1, e_2)`
satisfies `⌊τ⌋ + 1 ≤ |e_1| + |e_2|`. -/
theorem hgp_abel_distance_ge (G : BipartiteExpander A B)
    (e1 : Finset (A × A)) (e2 : Finset (B × B))
    (hmin : LocallyMinimal G e1 e2)
    (hne : 0 < e1.card + e2.card)
    (hzero : hgpZSynd G e1 e2 = ∅)
    {cQuad : ℝ}
    (hκ0 : 0 < min ((cQuad - 2 * G.δA) * (G.dv : ℝ)) ((cQuad - 2 * G.δB) * (G.dc : ℝ)))
    (hcQuad : ∀ p q : ℕ, p ≤ G.dc → q ≤ G.dv → 1 ≤ p + q → p + q ≤ (G.dv + G.dc) / 2 →
      cQuad * ((p : ℝ) * G.dv + (q : ℝ) * G.dc) ≤
        ((p : ℝ) * G.dv + (q : ℝ) * G.dc - 2 * (p : ℝ) * (q : ℝ)))
    (hτ_nn : 0 ≤ min (G.γA * (Fintype.card A : ℝ)) (G.γB * (Fintype.card B : ℝ))) :
    Nat.floor (min (G.γA * (Fintype.card A : ℝ)) (G.γB * (Fintype.card B : ℝ))) + 1 ≤
      e1.card + e2.card := by
  set τ : ℝ := min (G.γA * (Fintype.card A : ℝ)) (G.γB * (Fintype.card B : ℝ))
  apply distance_ge_floor_add_one hτ_nn
  by_contra hle
  push Not at hle
  have he1 : (e1.card : ℝ) ≤ G.γA * (Fintype.card A : ℝ) := by
    have h1 : (e1.card : ℝ) ≤ ((e1.card + e2.card : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    exact (h1.trans hle).trans (min_le_left _ _)
  have he2 : (e2.card : ℝ) ≤ G.γB * (Fintype.card B : ℝ) := by
    have h1 : (e2.card : ℝ) ≤ ((e1.card + e2.card : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left _ _
    exact (h1.trans hle).trans (min_le_right _ _)
  have hconf := hgp_abel_linear_confinement G e1 e2 hmin he1 he2 hcQuad
  rw [hzero, Finset.card_empty, Nat.cast_zero] at hconf
  have hpos : (0 : ℝ) < (e1.card : ℝ) + (e2.card : ℝ) := by exact_mod_cast hne
  have hprod : 0 < min ((cQuad - 2 * G.δA) * (G.dv : ℝ)) ((cQuad - 2 * G.δB) * (G.dc : ℝ)) *
      ((e1.card : ℝ) + (e2.card : ℝ)) := mul_pos hκ0 hpos
  linarith

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.HgpAbelConfinement
