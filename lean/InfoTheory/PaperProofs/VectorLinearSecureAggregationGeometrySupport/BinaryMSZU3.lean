import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Model
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FoundationsLinear
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Collapse
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryMSZCert
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryMSZ

/-!
# Theorem 2(b) and Theorem 1(b)(v): Universal Binary `(d ≤ 3, N = 1)` Collapse and `K ≤ 6` Collapse

This module formalizes:
1. `u3_facets_mem_P_bin`: exact `AGL_3(𝔽₂)` 26-orbit facet characterization of `P_bin(U_3)` via
   Hahn–Banach separation, pointed-cone extreme-ray reduction in `ℝ^8`, and the exact integer
   certificates in `BinaryMSZCert`.
2. `thm_binary_msz_b_linear` (Theorem 2(b), part 1): every binary `(d ≤ 3, N = 1)` instance
   satisfies `R_lin = P_bin`.
3. `thm_binary_msz_b_le6` (Theorem 2(b), part 2): whenever the rows of `H` use at most `6`
   distinct points of `U_3 = ℙ³(𝔽₂) \ {[1:0:0:0]}`, `R_ind = R_lin = P_bin = P_cut`.
4. `thm_collapse_b_v` (Theorem 1(b)(v)): every reduced binary instance over `𝔽₂` with `K ≤ 6`
   users satisfies `R_ind = R_lin = P_bin`.
-/

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry

set_option maxRecDepth 4000

open scoped BigOperators Matrix
open BinaryMSZCert

/-! ### Section 1: Walsh–Hadamard & `AGL_3(𝔽₂)` Exact Identities -/

private def W4Int (v : Fin 8) (c : Fin 8) : ℤ :=
  (W4.getD v.val []).getD c.val 0

private def HallInt (i : Fin 15) (v : Fin 8) : ℤ :=
  (Hall.getD i.val []).getD v.val 0

private def cwBit (v : Fin 8) (j : Fin 7) : Bool :=
  (pop3 (v.val &&& (j.val + 1)) % 2) == 1

private lemma W4Int_eq_cwBit (u : Fin 8) (k : Fin 7) :
    W4Int u ⟨k.val + 1, by omega⟩ = if cwBit u k then 1 else -1 := by
  revert u k; decide

private lemma Hall_row_len (k : Fin 15) : (Hall.getD k.val []).length = 8 := by
  revert k; decide

private lemma reps26_kind_ok : ∀ r ∈ reps26, r.2.2.1 = 0 ∨ r.2.2.1 = 1 ∨ r.2.2.1 = 2 := by
  decide

private lemma W4Int_eval_cw (v u : Fin 8) :
    W4Int u 0 + ∑ j : Fin 7, W4Int u ⟨j.val + 1, by omega⟩ * (if cwBit v j then (1 : ℤ) else 0) =
      if u = v then 4 else 0 := by
  revert v u; decide

private lemma W4Int_col_sum (c : Fin 8) :
    ∑ v : Fin 8, W4Int v c = if c = 0 then 4 else 0 := by
  revert c; decide

private lemma HallInt_first8 (v u : Fin 8) :
    HallInt ⟨v.val, by omega⟩ u = if v = u then 1 else 0 := by
  revert v u; decide

private lemma HallInt_last7 (j : Fin 7) (v : Fin 8) :
    HallInt ⟨j.val + 8, by omega⟩ v = -W4Int v ⟨j.val + 1, by omega⟩ := by
  revert j v; decide

private def agl3Sgn (m0 m1 m2 t : Nat) (j : Fin 7) : ℤ :=
  if pop3 (t &&& applyATinv m0 m1 m2 (j.val + 1)) % 2 == 0 then 1 else -1

private lemma gl3_basic_ok :
    (List.range 8).all (fun m0 => (List.range 8).all (fun m1 => (List.range 8).all (fun m2 =>
      if isGL3 m0 m1 m2 then
        (List.range 8).all (fun v =>
          let av := applyA m0 m1 m2 v
          av < 8 &&
          (List.range 8).all (fun v' => (applyA m0 m1 m2 v' != av) || (v == v'))) &&
        (List.range 7).all (fun j =>
          let b' := applyATinv m0 m1 m2 (j + 1)
          1 <= b' && b' < 8 &&
          (List.range 7).all (fun j' => (applyATinv m0 m1 m2 (j' + 1) != b') || (j == j')) &&
          (List.range 8).all (fun v =>
            let av := applyA m0 m1 m2 v
            (W4.getD av []).getD b' 0 == (W4.getD v []).getD (j + 1) 0))
      else true))) = true := by decide

private lemma xor_W4_ok :
    (List.range 8).all (fun t => (List.range 8).all (fun u =>
      (u ^^^ t) < 8 &&
      (List.range 8).all (fun u' => ((u' ^^^ t) != (u ^^^ t)) || (u == u')) &&
      (List.range 7).all (fun j =>
        let sgn : ℤ := if pop3 (t &&& (j + 1)) % 2 == 0 then 1 else -1
        (W4.getD (u ^^^ t) []).getD (j + 1) 0 == sgn * (W4.getD u []).getD (j + 1) 0))) = true := by decide

private lemma list_all_range' {n : Nat} {p : Nat → Bool}
    (h : (List.range n).all p = true) (i : Nat) (hi : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

private lemma isGL3_lt {m0 m1 m2 : Nat} (hgl : isGL3 m0 m1 m2 = true) :
    m0 < 8 ∧ m1 < 8 ∧ m2 < 8 := by
  unfold isGL3 at hgl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgl
  exact ⟨hgl.1.1.1.1.1.1.1.1.2, hgl.1.1.1.1.1.1.2, hgl.1.1.1.1.2⟩

private lemma agl3_props {m0 m1 m2 t : Nat} (hgl : isGL3 m0 m1 m2 = true) (ht : t < 8) :
    (∀ v : Fin 8, applyA m0 m1 m2 v.val ^^^ t < 8) ∧
    (∀ v₁ v₂ : Fin 8, applyA m0 m1 m2 v₁.val ^^^ t = applyA m0 m1 m2 v₂.val ^^^ t → v₁ = v₂) ∧
    (∀ j : Fin 7, 1 ≤ applyATinv m0 m1 m2 (j.val + 1) ∧ applyATinv m0 m1 m2 (j.val + 1) < 8) ∧
    (∀ j₁ j₂ : Fin 7, applyATinv m0 m1 m2 (j₁.val + 1) = applyATinv m0 m1 m2 (j₂.val + 1) → j₁ = j₂) ∧
    (∀ (j : Fin 7) (v : Fin 8) (h1 : applyA m0 m1 m2 v.val ^^^ t < 8)
       (h2 : applyATinv m0 m1 m2 (j.val + 1) < 8),
      W4Int ⟨applyA m0 m1 m2 v.val ^^^ t, h1⟩ ⟨applyATinv m0 m1 m2 (j.val + 1), h2⟩ =
        agl3Sgn m0 m1 m2 t j * W4Int v ⟨j.val + 1, by omega⟩) := by
  have hm := isGL3_lt hgl
  have h := list_all_range' (list_all_range' (list_all_range' gl3_basic_ok m0 hm.1) m1 hm.2.1) m2 hm.2.2
  simp only [hgl, ↓reduceIte, Bool.and_eq_true] at h
  have hav_lt : ∀ v : Fin 8, applyA m0 m1 m2 v.val < 8 := fun v => by
    have hv' := list_all_range' h.1 v.val v.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'; exact hv'.1
  have hav_inj : ∀ v₁ v₂ : Fin 8, applyA m0 m1 m2 v₁.val = applyA m0 m1 m2 v₂.val → v₁ = v₂ := fun v₁ v₂ heq => by
    have hv' := list_all_range' h.1 v₁.val v₁.isLt
    simp only [Bool.and_eq_true] at hv'
    have hv'' := list_all_range' hv'.2 v₂.val v₂.isLt
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hv''
    rcases hv'' with hne | hval
    · exact absurd heq.symm hne
    · exact Fin.ext hval
  have hxor_t := list_all_range' xor_W4_ok t ht
  refine ⟨fun v => ?_, fun v₁ v₂ heq => ?_, fun j => ?_, fun j₁ j₂ heq => ?_, fun j v h1 h2 => ?_⟩
  · have hu := list_all_range' hxor_t (applyA m0 m1 m2 v.val) (hav_lt v)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu; exact hu.1.1
  · have hu := list_all_range' hxor_t (applyA m0 m1 m2 v₁.val) (hav_lt v₁)
    simp only [Bool.and_eq_true] at hu
    have hu' := list_all_range' hu.1.2 (applyA m0 m1 m2 v₂.val) (hav_lt v₂)
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hu'
    rcases hu' with hne | hval
    · exact absurd heq.symm hne
    · exact hav_inj v₁ v₂ hval
  · have hj' := list_all_range' h.2 j.val j.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'; exact ⟨hj'.1.1.1, hj'.1.1.2⟩
  · have hj' := list_all_range' h.2 j₁.val j₁.isLt
    simp only [Bool.and_eq_true] at hj'
    have hj'' := list_all_range' hj'.1.2 j₂.val j₂.isLt
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hj''
    rcases hj'' with hne | hval
    · exact absurd heq.symm hne
    · exact Fin.ext hval
  · have hj' := list_all_range' h.2 j.val j.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
    have hb_ge1 : 1 ≤ applyATinv m0 m1 m2 (j.val + 1) := hj'.1.1.1
    have hv_gl := list_all_range' hj'.2 v.val v.isLt
    simp only [beq_iff_eq] at hv_gl
    have hu := list_all_range' hxor_t (applyA m0 m1 m2 v.val) (hav_lt v)
    simp only [Bool.and_eq_true] at hu
    have hj_xor := list_all_range' hu.2 (applyATinv m0 m1 m2 (j.val + 1) - 1) (by omega)
    simp only [beq_iff_eq, Nat.sub_add_cancel hb_ge1] at hj_xor
    dsimp only [W4Int, agl3Sgn]
    have h1' : (W4.getD (applyA m0 m1 m2 v.val ^^^ t) []).getD (applyATinv m0 m1 m2 (j.val + 1)) 0 =
        (if (pop3 (t &&& applyATinv m0 m1 m2 (j.val + 1)) % 2 == 0) = true then (1 : ℤ) else -1) *
          (W4.getD (applyA m0 m1 m2 v.val) []).getD (applyATinv m0 m1 m2 (j.val + 1)) 0 := by
      simpa [beq_iff_eq] using hj_xor
    rw [h1', hv_gl]

private lemma reps26_hamming_ok :
    reps26.all (fun r =>
      let (_, _, kind, y) := r
      if kind != 2 then true else
      let z := (List.range 7).map (fun j =>
        (List.range 8).foldl (fun acc row => acc - (W4.getD row []).getD (j + 1) 0 * y.getD row 0) 0)
      let rhs := z.foldl (fun acc v => acc + if v > 0 then v else 0) 0 -
        (List.range 8).foldl (fun acc row => acc + (W4.getD row []).getD 0 0 * y.getD row 0) 0
      if rhs <= 0 then true else
      let c0 := z.map (fun v => if v < 0 then -v else 0)
      let c1 := z.map (fun v => if v > 0 then v else 0)
      let nz := (c0 ++ c1).filter (· > 0)
      match nz with
      | [] => false
      | g :: _ =>
        if rhs == g then true
        else
          (List.range 8).any (fun v =>
            (List.range 7).all (fun j =>
              if pop3 (v &&& (j + 1)) % 2 == 0 then c1.getD j 0 == g && c0.getD j 0 == 0
              else c0.getD j 0 == g && c1.getD j 0 == 0))) = true := by decide

private lemma checkHamming_extract (y : List ℤ) (rhsInt g : ℤ) (gs : List ℤ)
    (hcheck :
      let z := (List.range 7).map (fun j =>
        (List.range 8).foldl (fun acc row => acc - (W4.getD row []).getD (j + 1) 0 * y.getD row 0) 0)
      let rhs := z.foldl (fun acc v => acc + if v > 0 then v else 0) 0 -
        (List.range 8).foldl (fun acc row => acc + (W4.getD row []).getD 0 0 * y.getD row 0) 0
      (if rhs <= 0 then true else
      let c0 := z.map (fun v => if v < 0 then -v else 0)
      let c1 := z.map (fun v => if v > 0 then v else 0)
      let nz := (c0 ++ c1).filter (· > 0)
      match nz with
      | [] => false
      | g' :: _ =>
        if rhs == g' then true
        else
          (List.range 8).any (fun v =>
            (List.range 7).all (fun j =>
              if pop3 (v &&& (j + 1)) % 2 == 0 then c1.getD j 0 == g' && c0.getD j 0 == 0
              else c0.getD j 0 == g' && c1.getD j 0 == 0))) = true)
    (hrhs_eq :
      let z := (List.range 7).map (fun j =>
        (List.range 8).foldl (fun acc row => acc - (W4.getD row []).getD (j + 1) 0 * y.getD row 0) 0)
      z.foldl (fun acc v => acc + if v > 0 then v else 0) 0 -
        (List.range 8).foldl (fun acc row => acc + (W4.getD row []).getD 0 0 * y.getD row 0) 0 = rhsInt)
    (hrhs_pos : 0 < rhsInt)
    (hnz :
      let z := (List.range 7).map (fun j =>
        (List.range 8).foldl (fun acc row => acc - (W4.getD row []).getD (j + 1) 0 * y.getD row 0) 0)
      let c0 := z.map (fun v => if v < 0 then -v else 0)
      let c1 := z.map (fun v => if v > 0 then v else 0)
      (c0 ++ c1).filter (· > 0) = g :: gs)
    (hne : rhsInt ≠ g) :
    let z := (List.range 7).map (fun j =>
      (List.range 8).foldl (fun acc row => acc - (W4.getD row []).getD (j + 1) 0 * y.getD row 0) 0)
    let c0 := z.map (fun v => if v < 0 then -v else 0)
    let c1 := z.map (fun v => if v > 0 then v else 0)
    ∃ v < 8, ∀ j < 7,
      (pop3 (v &&& (j + 1)) % 2 = 0 → c1.getD j 0 = g ∧ c0.getD j 0 = 0) ∧
      (pop3 (v &&& (j + 1)) % 2 ≠ 0 → c0.getD j 0 = g ∧ c1.getD j 0 = 0) := by
  dsimp only at hcheck hrhs_eq hnz ⊢
  rw [hrhs_eq, if_neg (not_le.mpr hrhs_pos), hnz] at hcheck
  have hne_b : (rhsInt == g) = false := beq_eq_false_iff_ne.mpr hne
  simp only [hne_b, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
    List.all_eq_true] at hcheck
  rcases hcheck with ⟨v, hv, hall⟩
  refine ⟨v, hv, fun j hj => ?_⟩
  have h1 := hall j hj
  constructor
  · intro heq
    have hb : (pop3 (v &&& (j + 1)) % 2 == 0) = true := beq_iff_eq.mpr heq
    rw [hb, if_pos rfl] at h1
    simpa only [Bool.and_eq_true, beq_iff_eq] using h1
  · intro hne0
    have hb : (pop3 (v &&& (j + 1)) % 2 == 0) = false := beq_eq_false_iff_ne.mpr hne0
    rw [hb, if_neg Bool.false_ne_true] at h1
    simpa only [Bool.and_eq_true, beq_iff_eq] using h1

/-! ### Section 2: Pointed-Cone Extreme-Ray Reduction in `ℝ^8` -/

/-- In `ℝ^8`, given `15` linear constraints whose first `8` rows are `I_8`, any nonzero feasible
point `y` with `f y < 0` can be reduced to a feasible extreme ray `y*` with `f y* < 0` whose
active constraint set contains `7` linearly independent rows. -/
private lemma exists_extreme_ray_neg
    (M : Matrix (Fin 15) (Fin 8) ℝ)
    (hI : ∀ v u : Fin 8, M ⟨v.val, by omega⟩ u = if v = u then 1 else 0)
    (f : (Fin 8 → ℝ) →ₗ[ℝ] ℝ)
    (y0 : Fin 8 → ℝ) (hy0_ne : y0 ≠ 0) (hy0_nonneg : ∀ i : Fin 15, 0 ≤ M.mulVec y0 i)
    (hy0_neg : f y0 < 0) :
    ∃ (y : Fin 8 → ℝ) (S : Finset (Fin 15)),
      y ≠ 0 ∧ (∀ i : Fin 15, 0 ≤ M.mulVec y i) ∧ f y < 0 ∧
      S.card = 7 ∧ (∀ i ∈ S, M.mulVec y i = 0) ∧
      LinearIndependent ℝ (fun i : S => M i.1) := by
  classical
  let act (y : Fin 8 → ℝ) : Finset (Fin 15) := Finset.univ.filter fun i => M.mulVec y i = 0
  have hrec : ∀ (n : ℕ) (y : Fin 8 → ℝ),
      15 - (act y).card ≤ n →
      y ≠ 0 → (∀ i : Fin 15, 0 ≤ M.mulVec y i) → f y < 0 →
      ∃ (y' : Fin 8 → ℝ) (S : Finset (Fin 15)),
        y' ≠ 0 ∧ (∀ i : Fin 15, 0 ≤ M.mulVec y' i) ∧ f y' < 0 ∧
        S.card = 7 ∧ (∀ i ∈ S, M.mulVec y' i = 0) ∧
        LinearIndependent ℝ (fun i : S => M i.1) := by
    intro n
    induction n with
    | zero =>
      intro y hcard hy_ne hy_nn _
      have hall : (act y).card = 15 := by
        have hle : (act y).card ≤ 15 := by simpa using Finset.card_le_univ (act y)
        omega
      have huniv : act y = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hall)
      exfalso; apply hy_ne; ext v
      have hmem : (⟨v.val, by omega⟩ : Fin 15) ∈ act y := by rw [huniv]; exact Finset.mem_univ _
      have h0 : M.mulVec y ⟨v.val, by omega⟩ = 0 := (Finset.mem_filter.mp hmem).2
      simpa [Matrix.mulVec, dotProduct, hI] using h0
    | succ n ih =>
      intro y hcard hy_ne hy_nn hy_neg
      let K : Submodule ℝ (Fin 8 → ℝ) :=
        LinearMap.ker ((M.submatrix (fun i : act y => i.1) id).mulVecLin)
      have hy_memK : y ∈ K := by
        rw [LinearMap.mem_ker]
        ext i
        exact (Finset.mem_filter.mp i.2).2
      have hK_ge1 : 1 ≤ Module.finrank ℝ K := by
        have hsub : Submodule.span ℝ {y} ≤ K := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy_memK)
        have h1 : Module.finrank ℝ (Submodule.span ℝ {y}) = 1 := finrank_span_singleton hy_ne
        exact h1 ▸ Submodule.finrank_mono hsub
      by_cases hdim1 : Module.finrank ℝ K ≤ 1
      · have hK_eq1 : Module.finrank ℝ K = 1 := le_antisymm hdim1 hK_ge1
        let A : Matrix (act y) (Fin 8) ℝ := M.submatrix (fun i : act y => i.1) id
        have hrkA : A.rank = 7 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
          rw [Module.finrank_fin_fun] at hrn
          change A.rank + Module.finrank ℝ K = 8 at hrn
          omega
        have hrkAT : Aᵀ.rank = 7 := by rw [Matrix.rank_transpose]; exact hrkA
        have hspan_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : act y => M i.1))) = 7 := by
          have hrange_eq : LinearMap.range Aᵀ.mulVecLin =
              Submodule.span ℝ (Set.range (fun i : act y => M i.1)) := by
            rw [Matrix.range_mulVecLin]; rfl
          rw [← hrange_eq]; exact hrkAT
        obtain ⟨s, hs_sub, hs_span, hs_ind⟩ :=
          exists_linearIndependent ℝ (Set.range (fun i : act y => M i.1))
        have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
        let _ : Fintype s := hs_fin.fintype
        let Svec : Finset (Fin 8 → ℝ) := hs_fin.toFinset
        have hSvec_card : Svec.card = 7 := by
          have hdim_s : Module.finrank ℝ (Submodule.span ℝ s) = 7 := by
            rw [hs_span]; exact hspan_dim
          have hcard_eq : Module.finrank ℝ (Submodule.span ℝ s) = Fintype.card s := by
            have h1 := finrank_span_eq_card hs_ind
            rw [Subtype.range_coe_subtype] at h1
            exact h1
          have hfin_eq : Svec.card = Fintype.card s := Set.Finite.card_toFinset hs_fin
          omega
        have hpick : ∀ w ∈ Svec, ∃ i : act y, M i.1 = w := fun w hw =>
          hs_sub (hs_fin.mem_toFinset.mp hw)
        choose pick hpick_eq using hpick
        let S : Finset (Fin 15) := Svec.attach.image (fun w => (pick w.1 w.2).1)
        have hinj : Function.Injective (fun w : Svec => (pick w.1 w.2).1) := by
          intro w₁ w₂ heq
          dsimp only at heq
          have h1 := hpick_eq w₁.1 w₁.2
          have h2 := hpick_eq w₂.1 w₂.2
          rw [heq] at h1
          exact Subtype.ext (h1.symm.trans h2)
        have hS_card : S.card = 7 := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hSvec_card]
        have hS_zero : ∀ i ∈ S, M.mulVec y i = 0 := by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨w, _, rfl⟩
          exact (Finset.mem_filter.mp (pick w.1 w.2).2).2
        have hS_ind : LinearIndependent ℝ (fun i : S => M i.1) := by
          have hbij : ∃ e : S ≃ s, ∀ i : S, M i.1 = (e i).1 := by
            refine ⟨Equiv.ofBijective (fun i : S => ⟨M i.1, by
                rcases Finset.mem_image.mp i.2 with ⟨w, _, hi_eq⟩
                rw [← hi_eq, hpick_eq w.1 w.2]
                exact hs_fin.mem_toFinset.mp w.2⟩) ⟨?_, ?_⟩, fun _ => rfl⟩
            · intro i₁ i₂ h
              rcases Finset.mem_image.mp i₁.2 with ⟨w₁, _, h₁⟩
              rcases Finset.mem_image.mp i₂.2 with ⟨w₂, _, h₂⟩
              have hval : M i₁.1 = M i₂.1 := congrArg Subtype.val h
              rw [← h₁, hpick_eq w₁.1 w₁.2, ← h₂, hpick_eq w₂.1 w₂.2] at hval
              have hw : w₁ = w₂ := Subtype.ext hval
              exact Subtype.ext (by rw [← h₁, ← h₂, hw])
            · rintro ⟨w, hw⟩
              have hw' : w ∈ Svec := hs_fin.mem_toFinset.mpr hw
              refine ⟨⟨(pick w hw').1, Finset.mem_image.mpr ⟨⟨w, hw'⟩, Finset.mem_attach _ _, rfl⟩⟩, ?_⟩
              exact Subtype.ext (hpick_eq w hw')
          obtain ⟨e, he⟩ := hbij
          have hcomp : (fun i : S => M i.1) = (fun x : s => x.1) ∘ e := funext he
          rw [hcomp]
          exact hs_ind.comp e e.injective
        exact ⟨y, S, hy_ne, hy_nn, hy_neg, hS_card, hS_zero, hS_ind⟩
      · have hnot_le : ¬ (K ≤ Submodule.span ℝ {y}) := by
          intro hle
          have := Submodule.finrank_mono hle
          rw [finrank_span_singleton hy_ne] at this
          omega
        obtain ⟨d₀, hd₀_K, hd₀_not⟩ := SetLike.not_le_iff_exists.mp hnot_le
        have hstep_from_d : ∀ d : Fin 8 → ℝ, d ∈ K → d ∉ Submodule.span ℝ {y} →
            (∀ i : Fin 15, 0 ≤ M.mulVec d i) ∨ ((∃ i, M.mulVec d i < 0) ∧ (∃ j, 0 < M.mulVec d j)) →
            ∃ (y' : Fin 8 → ℝ) (S : Finset (Fin 15)),
              y' ≠ 0 ∧ (∀ i : Fin 15, 0 ≤ M.mulVec y' i) ∧ f y' < 0 ∧
              S.card = 7 ∧ (∀ i ∈ S, M.mulVec y' i = 0) ∧
              LinearIndependent ℝ (fun i : S => M i.1) := by
          intro d hd_K hd_not hcases
          have hd_ne : d ≠ 0 := fun h => hd_not (h ▸ Submodule.zero_mem _)
          have hd_zero_act : ∀ i ∈ act y, M.mulVec d i = 0 := fun i hi =>
            congrFun (LinearMap.mem_ker.mp hd_K) ⟨i, hi⟩
          have hnot_smul_y : ∀ c : ℝ, d ≠ c • y := fun c hc =>
            hd_not (Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)
          have hnot_smul_d : ∀ c : ℝ, y ≠ c • d := by
            intro c hc
            by_cases hc0 : c = 0
            · subst hc0; simp at hc; exact hy_ne hc
            · exact hnot_smul_y c⁻¹ (by rw [hc, inv_smul_smul₀ hc0])
          rcases hcases with hd_nn | ⟨⟨i_neg, hi_neg⟩, ⟨j_pos, hj_pos⟩⟩
          · -- All `M.mulVec d i ≥ 0`: take `y₁ = y - t₁ d` and `y₂ = d - t₂ y`.
            have hex_pos_d : ∃ j : Fin 15, 0 < M.mulVec d j := by
              obtain ⟨v, hv⟩ : ∃ v : Fin 8, d v ≠ 0 := Function.ne_iff.mp hd_ne
              have hnn := hd_nn ⟨v.val, by omega⟩
              have heq : M.mulVec d ⟨v.val, by omega⟩ = d v := by
                simp [Matrix.mulVec, dotProduct, hI]
              exact ⟨⟨v.val, by omega⟩, lt_of_le_of_ne hnn (Ne.symm (by rw [heq]; exact hv))⟩
            have hex_pos_y : ∃ i : Fin 15, 0 < M.mulVec y i := by
              obtain ⟨v, hv⟩ : ∃ v : Fin 8, y v ≠ 0 := Function.ne_iff.mp hy_ne
              have hnn := hy_nn ⟨v.val, by omega⟩
              have heq : M.mulVec y ⟨v.val, by omega⟩ = y v := by
                simp [Matrix.mulVec, dotProduct, hI]
              exact ⟨⟨v.val, by omega⟩, lt_of_le_of_ne hnn (Ne.symm (by rw [heq]; exact hv))⟩
            let posD : Finset (Fin 15) := Finset.univ.filter fun j => 0 < M.mulVec d j
            let posY : Finset (Fin 15) := Finset.univ.filter fun i => 0 < M.mulVec y i
            have hposD : posD.Nonempty := by
              rcases hex_pos_d with ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
            have hposY : posY.Nonempty := by
              rcases hex_pos_y with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
            obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := posD.exists_min_image (fun j => M.mulVec y j / M.mulVec d j) hposD
            obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := posY.exists_min_image (fun i => M.mulVec d i / M.mulVec y i) hposY
            set t₁ := M.mulVec y j₀ / M.mulVec d j₀
            set t₂ := M.mulVec d i₀ / M.mulVec y i₀
            have hj₀_dpos : 0 < M.mulVec d j₀ := (Finset.mem_filter.mp hj₀_mem).2
            have hj₀_ypos : 0 < M.mulVec y j₀ := by
              have hne : M.mulVec y j₀ ≠ 0 := fun h0 => by
                have := hd_zero_act j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩); linarith
              exact lt_of_le_of_ne (hy_nn j₀) hne.symm
            have hi₀_ypos : 0 < M.mulVec y i₀ := (Finset.mem_filter.mp hi₀_mem).2
            have ht₁_pos : 0 < t₁ := div_pos hj₀_ypos hj₀_dpos
            have ht₂_nn : 0 ≤ t₂ := div_nonneg (hd_nn i₀) (le_of_lt hi₀_ypos)
            have ht12_le : t₁ * t₂ ≤ 1 := by
              have hle : t₂ ≤ M.mulVec d j₀ / M.mulVec y j₀ :=
                hi₀_min j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_ypos⟩)
              calc t₁ * t₂ ≤ t₁ * (M.mulVec d j₀ / M.mulVec y j₀) :=
                    mul_le_mul_of_nonneg_left hle (le_of_lt ht₁_pos)
                _ = 1 := by dsimp only [t₁]; field_simp [ne_of_gt hj₀_dpos, ne_of_gt hj₀_ypos]
            have ht12_lt : t₁ * t₂ < 1 := by
              refine lt_of_le_of_ne ht12_le fun heq => hnot_smul_y t₂ ?_
              ext v
              have hMv : ∀ i : Fin 15, M.mulVec d i = t₂ * M.mulVec y i := by
                intro i
                by_cases hyi : M.mulVec y i = 0
                · rw [hyi, mul_zero]; exact hd_zero_act i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩)
                · have hyi_pos : 0 < M.mulVec y i := lt_of_le_of_ne (hy_nn i) (Ne.symm hyi)
                  have hge : t₂ ≤ M.mulVec d i / M.mulVec y i :=
                    hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi_pos⟩)
                  have hdi_pos : 0 < M.mulVec d i := by
                    by_contra hle0
                    have hdi0 : M.mulVec d i = 0 := le_antisymm (not_lt.mp hle0) (hd_nn i)
                    rw [hdi0, zero_div] at hge
                    have ht20 : t₂ = 0 := le_antisymm hge ht₂_nn
                    rw [ht20, mul_zero] at heq; norm_num at heq
                  have hle1 : t₁ ≤ M.mulVec y i / M.mulVec d i :=
                    hj₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi_pos⟩)
                  have h1 : t₁ * M.mulVec d i ≤ M.mulVec y i := (le_div_iff₀ hdi_pos).mp hle1
                  have h2 : t₂ * M.mulVec y i ≤ M.mulVec d i := (le_div_iff₀ hyi_pos).mp hge
                  have h3 : M.mulVec d i ≤ t₂ * M.mulVec y i := by
                    have := mul_le_mul_of_nonneg_left h1 ht₂_nn
                    nlinarith
                  linarith
              have hv := hMv ⟨v.val, by omega⟩
              simpa [Matrix.mulVec, dotProduct, hI, Pi.smul_apply, smul_eq_mul] using hv
            let y₁ := y - t₁ • d
            let y₂ := d - t₂ • y
            have hy₁_ne : y₁ ≠ 0 := fun h => hnot_smul_d t₁ (sub_eq_zero.mp h)
            have hy₂_ne : y₂ ≠ 0 := fun h => hnot_smul_y t₂ (sub_eq_zero.mp h)
            have hy₁_nn : ∀ i, 0 ≤ M.mulVec y₁ i := by
              intro i
              have hlin : M.mulVec y₁ i = M.mulVec y i - t₁ * M.mulVec d i := by
                simp [y₁, Matrix.mulVec_sub, Matrix.mulVec_smul]
              rw [hlin]
              by_cases hdi : 0 < M.mulVec d i
              · have := (le_div_iff₀ hdi).mp (hj₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩))
                linarith
              · have hdi0 : M.mulVec d i = 0 := le_antisymm (not_lt.mp hdi) (hd_nn i)
                rw [hdi0, mul_zero, sub_zero]; exact hy_nn i
            have hy₂_nn : ∀ i, 0 ≤ M.mulVec y₂ i := by
              intro i
              have hlin : M.mulVec y₂ i = M.mulVec d i - t₂ * M.mulVec y i := by
                simp [y₂, Matrix.mulVec_sub, Matrix.mulVec_smul]
              rw [hlin]
              by_cases hyi : 0 < M.mulVec y i
              · have := (le_div_iff₀ hyi).mp (hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩))
                linarith
              · have hyi0 : M.mulVec y i = 0 := le_antisymm (not_lt.mp hyi) (hy_nn i)
                rw [hyi0, mul_zero, sub_zero]; exact hd_nn i
            have hact1 : (act y).card < (act y₁).card := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun i hi => ?_, fun heq => ?_⟩
              · simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                simp [y₁, Matrix.mulVec_sub, Matrix.mulVec_smul, hi, hd_zero_act i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)]
              · have hj₀_in : j₀ ∈ act y₁ := by
                  simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, y₁, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t₁]
                  field_simp [ne_of_gt hj₀_dpos]; ring
                rw [← heq] at hj₀_in
                have := (Finset.mem_filter.mp hj₀_in).2; linarith
            have hact2 : (act y).card < (act y₂).card := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun i hi => ?_, fun heq => ?_⟩
              · simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                simp [y₂, Matrix.mulVec_sub, Matrix.mulVec_smul, hi, hd_zero_act i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)]
              · have hi₀_in : i₀ ∈ act y₂ := by
                  simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, y₂, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t₂]
                  field_simp [ne_of_gt hi₀_ypos]; ring
                rw [← heq] at hi₀_in
                have := (Finset.mem_filter.mp hi₀_in).2; linarith
            have hcomb : (1 - t₁ * t₂) * f y = f y₁ + t₁ * f y₂ := by
              have h1 : f y₁ = f y - t₁ * f d := by simp [y₁, map_sub, map_smul]
              have h2 : f y₂ = f d - t₂ * f y := by simp [y₂, map_sub, map_smul]
              rw [h1, h2]; ring
            by_cases hf1 : f y₁ < 0
            · exact ih y₁ (by omega) hy₁_ne hy₁_nn hf1
            · have hf2 : f y₂ < 0 := by nlinarith
              exact ih y₂ (by omega) hy₂_ne hy₂_nn hf2
          · -- Both positive and negative entries in `M.mulVec d`: take `y₁ = y + t₊ d`, `y₂ = y - t₋ d`.
            let negD : Finset (Fin 15) := Finset.univ.filter fun i => M.mulVec d i < 0
            let posD : Finset (Fin 15) := Finset.univ.filter fun j => 0 < M.mulVec d j
            have hnegD : negD.Nonempty := ⟨i_neg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_neg⟩⟩
            have hposD : posD.Nonempty := ⟨j_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_pos⟩⟩
            obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := negD.exists_min_image (fun i => -M.mulVec y i / M.mulVec d i) hnegD
            obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := posD.exists_min_image (fun j => M.mulVec y j / M.mulVec d j) hposD
            set tP := -M.mulVec y i₀ / M.mulVec d i₀
            set tM := M.mulVec y j₀ / M.mulVec d j₀
            have hi₀_dneg : M.mulVec d i₀ < 0 := (Finset.mem_filter.mp hi₀_mem).2
            have hj₀_dpos : 0 < M.mulVec d j₀ := (Finset.mem_filter.mp hj₀_mem).2
            have hi₀_ypos : 0 < M.mulVec y i₀ := by
              have hne : M.mulVec y i₀ ≠ 0 := fun h0 => by
                have := hd_zero_act i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩); linarith
              exact lt_of_le_of_ne (hy_nn i₀) hne.symm
            have hj₀_ypos : 0 < M.mulVec y j₀ := by
              have hne : M.mulVec y j₀ ≠ 0 := fun h0 => by
                have := hd_zero_act j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩); linarith
              exact lt_of_le_of_ne (hy_nn j₀) hne.symm
            have htP_pos : 0 < tP := div_pos_of_neg_of_neg (by linarith) hi₀_dneg
            have htM_pos : 0 < tM := div_pos hj₀_ypos hj₀_dpos
            let y₁ := y + tP • d
            let y₂ := y - tM • d
            have hy₁_ne : y₁ ≠ 0 := fun h => hnot_smul_d (-tP) (by
              have : y = -(tP • d) := eq_neg_of_add_eq_zero_left h
              simpa [neg_smul] using this)
            have hy₂_ne : y₂ ≠ 0 := fun h => hnot_smul_d tM (sub_eq_zero.mp h)
            have hy₁_nn : ∀ i, 0 ≤ M.mulVec y₁ i := by
              intro i
              have hlin : M.mulVec y₁ i = M.mulVec y i + tP * M.mulVec d i := by
                simp [y₁, Matrix.mulVec_add, Matrix.mulVec_smul]
              rw [hlin]
              by_cases hdi : M.mulVec d i < 0
              · have hle : tP ≤ -M.mulVec y i / M.mulVec d i :=
                  hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩)
                have h1 : tP * (-M.mulVec d i) ≤ M.mulVec y i := by
                  have hle' : tP ≤ M.mulVec y i / (-M.mulVec d i) := by
                    simpa [div_neg, neg_div] using hle
                  exact (le_div_iff₀ (by linarith : 0 < -M.mulVec d i)).mp hle'
                linarith
              · have hdi_nn : 0 ≤ M.mulVec d i := not_lt.mp hdi
                have := hy_nn i; nlinarith
            have hy₂_nn : ∀ i, 0 ≤ M.mulVec y₂ i := by
              intro i
              have hlin : M.mulVec y₂ i = M.mulVec y i - tM * M.mulVec d i := by
                simp [y₂, Matrix.mulVec_sub, Matrix.mulVec_smul]
              rw [hlin]
              by_cases hdi : 0 < M.mulVec d i
              · have := (le_div_iff₀ hdi).mp (hj₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩))
                linarith
              · have hdi_le : M.mulVec d i ≤ 0 := not_lt.mp hdi
                have := hy_nn i; nlinarith
            have hact1 : (act y).card < (act y₁).card := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun i hi => ?_, fun heq => ?_⟩
              · simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                simp [y₁, Matrix.mulVec_add, Matrix.mulVec_smul, hi, hd_zero_act i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)]
              · have hi₀_in : i₀ ∈ act y₁ := by
                  simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, y₁, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tP]
                  field_simp [ne_of_lt hi₀_dneg]; ring
                rw [← heq] at hi₀_in
                have := (Finset.mem_filter.mp hi₀_in).2; linarith
            have hact2 : (act y).card < (act y₂).card := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun i hi => ?_, fun heq => ?_⟩
              · simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                simp [y₂, Matrix.mulVec_sub, Matrix.mulVec_smul, hi, hd_zero_act i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)]
              · have hj₀_in : j₀ ∈ act y₂ := by
                  simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, y₂, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tM]
                  field_simp [ne_of_gt hj₀_dpos]; ring
                rw [← heq] at hj₀_in
                have := (Finset.mem_filter.mp hj₀_in).2; linarith
            have hcomb : (tP + tM) * f y = tM * f y₁ + tP * f y₂ := by
              have h1 : f y₁ = f y + tP * f d := by simp [y₁, map_add, map_smul]
              have h2 : f y₂ = f y - tM * f d := by simp [y₂, map_sub, map_smul]
              rw [h1, h2]; ring
            by_cases hf1 : f y₁ < 0
            · exact ih y₁ (by omega) hy₁_ne hy₁_nn hf1
            · have hf2 : f y₂ < 0 := by nlinarith
              exact ih y₂ (by omega) hy₂_ne hy₂_nn hf2
        by_cases hall_nn : ∀ i : Fin 15, 0 ≤ M.mulVec d₀ i
        · exact hstep_from_d d₀ hd₀_K hd₀_not (Or.inl hall_nn)
        · push_neg at hall_nn
          by_cases hall_np : ∀ i : Fin 15, M.mulVec d₀ i ≤ 0
          · refine hstep_from_d (-d₀) (K.neg_mem hd₀_K) (fun h => hd₀_not ?_) (Or.inl fun i => ?_)
            · simpa using (Submodule.span ℝ {y}).neg_mem h
            · simp only [Matrix.mulVec_neg, Pi.neg_apply, neg_nonneg]; exact hall_np i
          · push_neg at hall_np
            exact hstep_from_d d₀ hd₀_K hd₀_not (Or.inr ⟨hall_nn, hall_np⟩)
  exact hrec 15 y0 (Nat.sub_le _ _) hy0_ne hy0_nonneg hy0_neg

/-! ### Section 3: Exact `U_3` Facet Characterization (`u3_facets_mem_P_bin`) -/

set_option maxHeartbeats 800000 in
/-- **Exact Facet Characterization of `P_bin(U_3)`:**
If `r0, r1 : Fin 7 → ℝ` are nonnegative, satisfy the 7 pair cuts `r0 j + r1 j ≥ 1`,
all hitting-set cuts of the 8 codewords on `U_3`, and all 8 Hamming sum facets
`∑_j r(1 ⊕ (v · b_j), j) ≥ 3`, then `(r0, r1)` dominates a convex combination of the
8 binary codewords on `U_3`. -/
theorem u3_facets_mem_P_bin (r0 r1 : Fin 7 → ℝ)
    (hr_nn : ∀ j : Fin 7, 0 ≤ r0 j ∧ 0 ≤ r1 j)
    (hpair : ∀ j : Fin 7, 1 ≤ r0 j + r1 j)
    (hcut : ∀ (S0 S1 : Finset (Fin 7)),
      (∀ v : Fin 8, (∃ j ∈ S0, cwBit v j = true) ∨ (∃ j ∈ S1, cwBit v j = false)) →
      1 ≤ ∑ j ∈ S0, r0 j + ∑ j ∈ S1, r1 j)
    (hham : ∀ v : Fin 8,
      3 ≤ ∑ j : Fin 7, if cwBit v j then r0 j else r1 j) :
    ∃ w : Fin 8 → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v = 1) ∧
      ∀ j : Fin 7,
        (∑ v : Fin 8, if cwBit v j then w v else 0) ≤ r0 j ∧
        (∑ v : Fin 8, if cwBit v j then 0 else w v) ≤ r1 j := by
  classical
  -- Work in `x ∈ B := ∏_j [1 - r1 j, r0 j]`, `T(x)_v = W4[v, 0] + ∑_j W4[v, j+1] * x_j`.
  let B : Set (Fin 7 → ℝ) := Set.pi Set.univ fun j => Set.Icc (1 - r1 j) (r0 j)
  let T : (Fin 7 → ℝ) → (Fin 8 → ℝ) := fun x v =>
    (W4Int v 0 : ℝ) + ∑ j : Fin 7, (W4Int v ⟨j.val + 1, by omega⟩ : ℝ) * x j
  let Kpos : Set (Fin 8 → ℝ) := {u | ∀ v : Fin 8, 0 ≤ u v}
  by_cases hinter : (T '' B ∩ Kpos).Nonempty
  · rcases hinter with ⟨u, ⟨x, hxB, rfl⟩, huK⟩
    refine ⟨fun v => T x v / 4, fun v => div_nonneg (huK v) (by norm_num), ?_, ?_⟩
    · rw [← Finset.sum_div]
      have hsum : ∑ v : Fin 8, T x v = 4 := by
        simp only [T, Finset.sum_add_distrib]
        have h0 : ∑ v : Fin 8, (W4Int v 0 : ℝ) = 4 := by
          have := W4Int_col_sum 0; simp only [↓reduceIte] at this; exact_mod_cast this
        have h1 : ∑ v : Fin 8, ∑ j : Fin 7, (W4Int v ⟨j.val + 1, by omega⟩ : ℝ) * x j = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [← Finset.sum_mul]
          have hc : ∑ v : Fin 8, (W4Int v ⟨j.val + 1, by omega⟩ : ℝ) = 0 := by
            have := W4Int_col_sum ⟨j.val + 1, by omega⟩
            have hne : (⟨j.val + 1, by omega⟩ : Fin 8) ≠ 0 := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp only [hne, ↓reduceIte] at this; exact_mod_cast this
          rw [hc, zero_mul]
        rw [h0, h1, add_zero]
      rw [hsum]; norm_num
    · intro j
      have hsum_cw : ∑ v : Fin 8, (if cwBit v j then T x v / 4 else 0) = x j := by
        have hcoeff : ∀ c : Fin 8,
            ∑ v : Fin 8, (if cwBit v j then W4Int v c else 0) =
              if c.val = j.val + 1 then 4 else 0 := by
          intro c; revert j c; decide
        have hcalc : ∑ v : Fin 8, (if cwBit v j then T x v else 0) = 4 * x j := by
          simp only [T, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]
          have h0 : ∑ v ∈ Finset.univ.filter (fun v => cwBit v j = true), (W4Int v 0 : ℝ) = 0 := by
            have := hcoeff 0
            simp only [Fin.val_zero] at this
            have hne : ¬ (0 = j.val + 1) := by omega
            simp only [hne, ↓reduceIte] at this
            have hq : ∑ v : Fin 8, (if cwBit v j then (W4Int v 0 : ℝ) else 0) = 0 := by
              exact_mod_cast this
            simpa [Finset.sum_ite] using hq
          have h1 : ∑ v ∈ Finset.univ.filter (fun v => cwBit v j = true),
              ∑ j' : Fin 7, (W4Int v ⟨j'.val + 1, by omega⟩ : ℝ) * x j' = 4 * x j := by
            rw [Finset.sum_comm]
            have hterm : ∀ j' : Fin 7,
                ∑ v ∈ Finset.univ.filter (fun v => cwBit v j = true),
                  (W4Int v ⟨j'.val + 1, by omega⟩ : ℝ) * x j' =
                if j' = j then 4 * x j' else 0 := by
              intro j'
              rw [← Finset.sum_mul]
              have hc := hcoeff ⟨j'.val + 1, by omega⟩
              have hq : ∑ v : Fin 8, (if cwBit v j then (W4Int v ⟨j'.val + 1, by omega⟩ : ℝ) else 0) =
                  if j' = j then 4 else 0 := by
                have hiff : (j'.val + 1 = j.val + 1) ↔ (j' = j) := by
                  constructor
                  · intro h; exact Fin.ext (by omega)
                  · intro h; rw [h]
                simp only [hiff] at hc
                by_cases hjj : j' = j
                · simp only [hjj, ↓reduceIte] at hc ⊢; exact_mod_cast hc
                · simp only [hjj, ↓reduceIte] at hc ⊢; exact_mod_cast hc
              have hq' : ∑ v ∈ Finset.univ.filter (fun v => cwBit v j = true),
                  (W4Int v ⟨j'.val + 1, by omega⟩ : ℝ) = if j' = j then 4 else 0 := by
                simpa [Finset.sum_ite] using hq
              rw [hq']; split_ifs <;> ring
            simp [hterm]
          rw [h0, h1, zero_add]
        have hdiv : ∑ v : Fin 8, (if cwBit v j then T x v / 4 else 0) =
            (∑ v : Fin 8, if cwBit v j then T x v else 0) / 4 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        rw [hdiv, hcalc]; ring
      have hsum_all : ∑ v : Fin 8, T x v / 4 = 1 := by
        rw [← Finset.sum_div]
        have hsum : ∑ v : Fin 8, T x v = 4 := by
          simp only [T, Finset.sum_add_distrib]
          have h0 : ∑ v : Fin 8, (W4Int v 0 : ℝ) = 4 := by
            have := W4Int_col_sum 0; simp only [↓reduceIte] at this; exact_mod_cast this
          have h1 : ∑ v : Fin 8, ∑ j' : Fin 7, (W4Int v ⟨j'.val + 1, by omega⟩ : ℝ) * x j' = 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun j' _ => ?_
            rw [← Finset.sum_mul]
            have hc : ∑ v : Fin 8, (W4Int v ⟨j'.val + 1, by omega⟩ : ℝ) = 0 := by
              have := W4Int_col_sum ⟨j'.val + 1, by omega⟩
              have hne : (⟨j'.val + 1, by omega⟩ : Fin 8) ≠ 0 := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp only [hne, ↓reduceIte] at this; exact_mod_cast this
            rw [hc, zero_mul]
          rw [h0, h1, add_zero]
        rw [hsum]; norm_num
      have hsum_comp : ∑ v : Fin 8, (if cwBit v j then 0 else T x v / 4) = 1 - x j := by
        have hadd : (∑ v : Fin 8, if cwBit v j then T x v / 4 else 0) +
            (∑ v : Fin 8, if cwBit v j then 0 else T x v / 4) = ∑ v : Fin 8, T x v / 4 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        linarith
      have hx_j := hxB j (Set.mem_univ j)
      rw [hsum_cw, hsum_comp]
      exact ⟨hx_j.2, by linarith [hx_j.1]⟩
  · -- Disjointness: apply Hahn–Banach separation between compact convex `T '' B` and closed convex `Kpos`.
    exfalso
    have hdisj : Disjoint (T '' B) Kpos := Set.disjoint_iff_inter_eq_empty.mpr
      (Set.not_nonempty_iff_eq_empty.mp hinter)
    have hB_conv : Convex ℝ B := convex_pi fun j _ => convex_Icc _ _
    have hB_comp : IsCompact B := isCompact_univ_pi fun j => isCompact_Icc
    have hT_cont : Continuous T := continuous_pi fun v => by dsimp only [T]; fun_prop
    have hTB_comp : IsCompact (T '' B) := hB_comp.image hT_cont
    have hTB_conv : Convex ℝ (T '' B) := by
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
      refine ⟨a • x₁ + b • x₂, hB_conv hx₁ hx₂ ha hb hab, ?_⟩
      ext v; simp only [T, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc (W4Int v 0 : ℝ) + ∑ j : Fin 7, (W4Int v ⟨j.val + 1, by omega⟩ : ℝ) * (a * x₁ j + b * x₂ j)
          = (a + b) * (W4Int v 0 : ℝ) +
              (a * ∑ j : Fin 7, (W4Int v ⟨j.val + 1, by omega⟩ : ℝ) * x₁ j +
               b * ∑ j : Fin 7, (W4Int v ⟨j.val + 1, by omega⟩ : ℝ) * x₂ j) := by
            rw [hab, one_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        _ = a * ((W4Int v 0 : ℝ) + ∑ j : Fin 7, (W4Int v ⟨j.val + 1, by omega⟩ : ℝ) * x₁ j) +
            b * ((W4Int v 0 : ℝ) + ∑ j : Fin 7, (W4Int v ⟨j.val + 1, by omega⟩ : ℝ) * x₂ j) := by ring
    have hK_conv : Convex ℝ Kpos := fun u₁ hu₁ u₂ hu₂ a b ha hb _ v =>
      add_nonneg (mul_nonneg ha (hu₁ v)) (mul_nonneg hb (hu₂ v))
    have hK_closed : IsClosed Kpos := by
      have : Kpos = ⋂ v : Fin 8, {u : Fin 8 → ℝ | 0 ≤ u v} := by ext u; simp [Kpos]
      rw [this]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    obtain ⟨L, s, t, hL_TB, hst, hL_K⟩ :=
      geometric_hahn_banach_compact_closed hTB_conv hTB_comp hK_conv hK_closed hdisj
    -- Extract coordinate weights `y₀ v := L (Pi.single v 1)`.
    let y₀ : Fin 8 → ℝ := fun v => L (Pi.single v 1)
    have hL_eq : ∀ u : Fin 8 → ℝ, L u = ∑ v : Fin 8, y₀ v * u v := by
      intro u
      have hu : u = ∑ v : Fin 8, u v • Pi.single v (1 : ℝ) := by
        ext v; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu]
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hy₀_nn : ∀ v : Fin 8, 0 ≤ y₀ v := by
      intro v; by_contra hlt; push_neg at hlt
      have h0K : (0 : Fin 8 → ℝ) ∈ Kpos := fun _ => le_refl 0
      have ht_le0 : t ≤ 0 := by have := hL_K 0 h0K; rw [map_zero] at this; linarith
      let c : ℝ := (|t| + 1) / (-y₀ v)
      have hc_nn : 0 ≤ c := div_nonneg (by positivity) (by linarith)
      have hmem : c • Pi.single v (1 : ℝ) ∈ Kpos := fun w => by
        simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        split_ifs <;> positivity
      have hge := hL_K _ hmem
      rw [map_smul, smul_eq_mul] at hge
      have hval : c * y₀ v = -(|t| + 1) := by
        dsimp only [c]; field_simp [ne_of_lt hlt]
      change t < c * y₀ v at hge
      rw [hval] at hge
      have : -|t| ≤ t := neg_abs_le t
      linarith
    have h0K : (0 : Fin 8 → ℝ) ∈ Kpos := fun _ => le_refl 0
    have hs_neg : s < 0 := by have := hL_K 0 h0K; rw [map_zero] at this; linarith
    -- Define `z(y) j = -∑_v W4[v, j+1] * y v` and show `y₀ ≠ 0`.
    let zOf (y : Fin 8 → ℝ) (j : Fin 7) : ℝ :=
      -∑ v : Fin 8, (W4Int v ⟨j.val + 1, by omega⟩ : ℝ) * y v
    -- Construct the sign vector `σ : Fin 7 → ℝ` matching `zOf y₀`.
    let σ (j : Fin 7) : ℝ := if 0 ≤ zOf y₀ j then 1 else -1
    have hσ_abs : ∀ j, σ j = 1 ∨ σ j = -1 := fun j => by dsimp only [σ]; split_ifs <;> simp
    -- Build the 15 × 8 chamber matrix `M_σ` and the linear functional `f_σ`.
    let Mσ : Matrix (Fin 15) (Fin 8) ℝ := fun i v =>
      if h : i.val < 8 then if i.val = v.val then 1 else 0
      else σ ⟨i.val - 8, by omega⟩ * (-(W4Int v ⟨i.val - 8 + 1, by omega⟩ : ℝ))
    have hMσ_I : ∀ v u : Fin 8, Mσ ⟨v.val, by omega⟩ u = if v = u then 1 else 0 := by
      intro v u; simp [Mσ, v.isLt, Fin.ext_iff]
    have hMσ_last : ∀ (y : Fin 8 → ℝ) (j : Fin 7),
        Mσ.mulVec y ⟨j.val + 8, by omega⟩ = σ j * zOf y j := by
      intro y j
      simp only [Matrix.mulVec, dotProduct, Mσ, zOf]
      have hnot : ¬ (j.val + 8 < 8) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    let fσ : (Fin 8 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y =>
          ∑ v : Fin 8, (W4Int v 0 : ℝ) * y v -
          ∑ j : Fin 7, zOf y j * (if 0 ≤ zOf y₀ j then 1 - r1 j else r0 j)
        map_add' := fun a b => by
          have hz : ∀ j, zOf (a + b) j = zOf a j + zOf b j := fun j => by
            simp only [zOf, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
          simp only [hz, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]; ring
        map_smul' := fun c a => by
          have hz : ∀ j, zOf (c • a) j = c * zOf a j := fun j => by
            simp only [zOf, Pi.smul_apply, smul_eq_mul]
            rw [mul_neg, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun v _ => by ring
          simp only [hz, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun v _ => by ring
          · refine Finset.sum_congr rfl fun j _ => by ring }
    have hx₀_mem : (fun j : Fin 7 => if 0 ≤ zOf y₀ j then 1 - r1 j else r0 j) ∈ B := by
      intro j _
      have hp := hpair j
      dsimp only [Set.mem_Icc]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hy₀_fneg : fσ y₀ < 0 := by
      have hL_val := hL_TB _ ⟨_, hx₀_mem, rfl⟩
      have heq : L (T (fun j => if 0 ≤ zOf y₀ j then 1 - r1 j else r0 j)) = fσ y₀ := by
        rw [hL_eq]
        simp only [T, fσ, LinearMap.coe_mk, AddHom.coe_mk, mul_add, Finset.sum_add_distrib, zOf,
          neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
        congr 1
        · refine Finset.sum_congr rfl fun v _ => mul_comm _ _
        · simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => by ring
      linarith
    have hy₀_ne : y₀ ≠ 0 := fun h0 => by
      have : fσ y₀ = 0 := by rw [h0, map_zero]
      linarith
    have hy₀_Mnn : ∀ i : Fin 15, 0 ≤ Mσ.mulVec y₀ i := by
      intro i
      by_cases hi : i.val < 8
      · have heq : Mσ.mulVec y₀ i = y₀ ⟨i.val, hi⟩ := by
          simp only [Matrix.mulVec, dotProduct, Mσ, hi, ↓reduceDIte]
          have : ∑ v : Fin 8, (if i.val = v.val then (1 : ℝ) else 0) * y₀ v = y₀ ⟨i.val, hi⟩ := by
            rw [Finset.sum_eq_single ⟨i.val, hi⟩]
            · simp
            · intro v _ hv; have hne : i.val ≠ v.val := fun h => hv (Fin.ext h.symm); simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          exact this
        rw [heq]; exact hy₀_nn _
      · let j : Fin 7 := ⟨i.val - 8, by have := i.isLt; omega⟩
        have hidx : i = ⟨j.val + 8, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hidx, hMσ_last y₀ j]
        dsimp only [σ]; split_ifs with h <;> linarith
    -- Reduce `y₀` to an extreme ray `y*` with 7 linearly independent active rows `S ⊆ Fin 15`!
    obtain ⟨y, S, hy_ne, hy_Mnn, hy_fneg, hS_card, hS_zero, hS_ind⟩ :=
      exists_extreme_ray_neg Mσ hMσ_I fσ y₀ hy₀_ne hy₀_Mnn hy₀_fneg
    have hy_nn : ∀ v : Fin 8, 0 ≤ y v := fun v => by
      have := hy_Mnn ⟨v.val, by omega⟩
      simpa [Matrix.mulVec, dotProduct, hMσ_I] using this
    -- Notice `y` is in the same sign chamber `Mσ.mulVec y ≥ 0`, so `fσ y = ∑_v W4[v,0] y v - ∑_j z_j x_j`
    -- equals the exact piecewise-linear dual value `∑_{z_j < 0} (-z_j) r0 j + ∑_{z_j > 0} z_j r1 j - rhs(y)`.
    have hf_exact : fσ y =
        (∑ j : Fin 7, (if zOf y j < 0 then -zOf y j else 0) * r0 j +
         ∑ j : Fin 7, (if 0 < zOf y j then zOf y j else 0) * r1 j) -
        ((∑ j : Fin 7, if 0 < zOf y j then zOf y j else 0) -
         ∑ v : Fin 8, (W4Int v 0 : ℝ) * y v) := by
      have hterm : ∀ j : Fin 7,
          -zOf y j * (if 0 ≤ zOf y₀ j then 1 - r1 j else r0 j) =
          (if zOf y j < 0 then -zOf y j else 0) * r0 j +
          (if 0 < zOf y j then zOf y j else 0) * r1 j -
          (if 0 < zOf y j then zOf y j else 0) := by
        intro j
        have hch := hy_Mnn ⟨j.val + 8, by omega⟩
        rw [hMσ_last y j] at hch
        dsimp only [σ] at hch
        by_cases h0 : 0 ≤ zOf y₀ j
        · rw [if_pos h0] at hch ⊢
          have hge : 0 ≤ zOf y j := by linarith
          have hnotlt : ¬ (zOf y j < 0) := not_lt.mpr hge
          rw [if_neg hnotlt]
          by_cases hpos : 0 < zOf y j
          · rw [if_pos hpos]; ring
          · have hz0 : zOf y j = 0 := le_antisymm (not_lt.mp hpos) hge
            rw [if_neg hpos, hz0]; ring
        · rw [if_neg h0] at hch ⊢
          have hle : zOf y j ≤ 0 := by linarith
          have hnotgt : ¬ (0 < zOf y j) := not_lt.mpr hle
          rw [if_neg hnotgt]
          by_cases hlt : zOf y j < 0
          · rw [if_pos hlt]; ring
          · have hz0 : zOf y j = 0 := le_antisymm hle (not_lt.mp hlt)
            rw [if_neg hlt, hz0]; ring
      simp only [fσ, LinearMap.coe_mk, AddHom.coe_mk]
      have hsum : -∑ j : Fin 7, zOf y j * (if 0 ≤ zOf y₀ j then 1 - r1 j else r0 j) =
          ∑ j : Fin 7, ((if zOf y j < 0 then -zOf y j else 0) * r0 j +
            (if 0 < zOf y j then zOf y j else 0) * r1 j -
            (if 0 < zOf y j then zOf y j else 0)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [← neg_mul]; exact hterm j
      rw [sub_eq_add_neg, hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    -- Define the dual violation functional `dualVal r0 r1 y`.
    let dualVal (a0 a1 : Fin 7 → ℝ) (w : Fin 8 → ℝ) : ℝ :=
      (∑ j : Fin 7, (if zOf w j < 0 then -zOf w j else 0) * a0 j +
       ∑ j : Fin 7, (if 0 < zOf w j then zOf w j else 0) * a1 j) -
      ((∑ j : Fin 7, if 0 < zOf w j then zOf w j else 0) -
       ∑ v : Fin 8, (W4Int v 0 : ℝ) * w v)
    have hdual_cw : ∀ (w : Fin 8 → ℝ) (v : Fin 8),
        dualVal (fun j => if cwBit v j then 1 else 0) (fun j => if cwBit v j then 0 else 1) w = 4 * w v := by
      intro w v
      dsimp only [dualVal]
      have hterm : ∀ j : Fin 7,
          (if zOf w j < 0 then -zOf w j else 0) * (if cwBit v j then (1 : ℝ) else 0) +
          (if 0 < zOf w j then zOf w j else 0) * (if cwBit v j then 0 else 1) -
          (if 0 < zOf w j then zOf w j else 0) =
          -(zOf w j * (if cwBit v j then 1 else 0)) := by
        intro j; by_cases hc : cwBit v j <;> simp only [hc, ↓reduceIte] <;> split_ifs <;> linarith
      have hsum : (∑ j : Fin 7, (if zOf w j < 0 then -zOf w j else 0) * (if cwBit v j then (1 : ℝ) else 0) +
          ∑ j : Fin 7, (if 0 < zOf w j then zOf w j else 0) * (if cwBit v j then 0 else 1)) -
          ∑ j : Fin 7, (if 0 < zOf w j then zOf w j else 0) =
          -∑ j : Fin 7, zOf w j * (if cwBit v j then (1 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => hterm j
      have hlin : ∑ u : Fin 8, (W4Int u 0 : ℝ) * w u -
          ∑ j : Fin 7, zOf w j * (if cwBit v j then (1 : ℝ) else 0) = 4 * w v := by
        simp only [zOf, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
        have hswap : ∑ j : Fin 7, (∑ u : Fin 8, (W4Int u ⟨j.val + 1, by omega⟩ : ℝ) * w u) *
            (if cwBit v j then (1 : ℝ) else 0) =
            ∑ u : Fin 8, (∑ j : Fin 7, (W4Int u ⟨j.val + 1, by omega⟩ : ℝ) *
              (if cwBit v j then (1 : ℝ) else 0)) * w u := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hswap, ← Finset.sum_add_distrib]
        have heval : ∀ u : Fin 8,
            ((W4Int u 0 : ℝ) + ∑ j : Fin 7, (W4Int u ⟨j.val + 1, by omega⟩ : ℝ) *
              (if cwBit v j then (1 : ℝ) else 0)) = if u = v then 4 else 0 := by
          intro u
          have := W4Int_eval_cw v u
          by_cases huv : u = v
          · simp only [huv, ↓reduceIte] at this ⊢; exact_mod_cast this
          · simp only [huv, ↓reduceIte] at this ⊢; exact_mod_cast this
        calc ∑ u : Fin 8, ((W4Int u 0 : ℝ) * w u +
              (∑ j : Fin 7, (W4Int u ⟨j.val + 1, by omega⟩ : ℝ) * (if cwBit v j then (1 : ℝ) else 0)) * w u)
            = ∑ u : Fin 8, ((W4Int u 0 : ℝ) + ∑ j : Fin 7, (W4Int u ⟨j.val + 1, by omega⟩ : ℝ) *
                (if cwBit v j then (1 : ℝ) else 0)) * w u := by
              refine Finset.sum_congr rfl fun u _ => by ring
          _ = ∑ u : Fin 8, (if u = v then (4 : ℝ) else 0) * w u := by
              refine Finset.sum_congr rfl fun u _ => by rw [heval u]
          _ = 4 * w v := by simp
      linarith
    -- Package the Hall-row hypothesis for a tuple `(w, T, a0, a1)` so `AGL_3(𝔽₂)` transports it cleanly.
    let HallR : Matrix (Fin 15) (Fin 8) ℝ := fun i v => (HallInt i v : ℝ)
    let GoodState (w : Fin 8 → ℝ) (T : Finset (Fin 15)) (a0 a1 : Fin 7 → ℝ) : Prop :=
      w ≠ 0 ∧ (∀ v : Fin 8, 0 ≤ w v) ∧
      T.card = 7 ∧ (∀ i ∈ T, HallR.mulVec w i = 0) ∧
      LinearIndependent ℝ (fun i : T => HallR i.1) ∧
      (∀ j : Fin 7, 0 ≤ a0 j ∧ 0 ≤ a1 j) ∧
      (∀ S0 S1 : Finset (Fin 7),
        (∀ v : Fin 8, (∃ j ∈ S0, cwBit v j = true) ∨ (∃ j ∈ S1, cwBit v j = false)) →
        1 ≤ ∑ j ∈ S0, a0 j + ∑ j ∈ S1, a1 j) ∧
      (∀ v : Fin 8, 3 ≤ ∑ j : Fin 7, if cwBit v j then a0 j else a1 j) ∧
      dualVal a0 a1 w < 0
    -- Verify that our initial extreme ray `(y, S, r0, r1)` satisfies `GoodState`.
    have hHall_scale : ∀ i : Fin 15, ∃ c : ℝ, c ≠ 0 ∧ Mσ i = c • HallR i := by
      intro i
      by_cases hi : i.val < 8
      · refine ⟨1, one_ne_zero, ?_⟩
        ext v; simp [Mσ, HallR, hi, HallInt_first8 ⟨i.val, hi⟩ v, Fin.ext_iff]
      · let j : Fin 7 := ⟨i.val - 8, by have := i.isLt; omega⟩
        refine ⟨σ j, by rcases hσ_abs j with h | h <;> rw [h] <;> norm_num, ?_⟩
        ext v
        have hi_eq : i = ⟨j.val + 8, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        conv_lhs => rw [hi_eq]
        conv_rhs => rw [hi_eq]
        simp only [Mσ, HallR, Pi.smul_apply, smul_eq_mul, HallInt_last7 j v, Int.cast_neg]
        have hnot : ¬ (j.val + 8 < 8) := by omega
        simp [hnot, j]
    have hinit : GoodState y S r0 r1 := by
      refine ⟨hy_ne, hy_nn, hS_card, ?_, ?_, hr_nn, hcut, hham, by dsimp only [dualVal]; rw [← hf_exact]; exact hy_fneg⟩
      · intro i hi
        obtain ⟨c, hc, hrow⟩ := hHall_scale i
        have h0 := hS_zero i hi
        have hmul : Mσ.mulVec y i = c * HallR.mulVec y i := by
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by
            have := congrFun hrow v; simp only [Pi.smul_apply, smul_eq_mul] at this; rw [this]; ring
        rw [hmul] at h0
        exact (mul_eq_zero.mp h0).resolve_left hc
      · rw [linearIndependent_iff'] at hS_ind ⊢
        intro s g hsum i hi
        choose cf hcf_ne hcf_eq using hHall_scale
        have hsum' : ∑ k ∈ s, (g k * (cf k.1)⁻¹) • Mσ k.1 = 0 := by
          have : ∑ k ∈ s, (g k * (cf k.1)⁻¹) • Mσ k.1 = ∑ k ∈ s, g k • HallR k.1 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hcf_eq k.1, smul_smul, mul_assoc, inv_mul_cancel₀ (hcf_ne k.1), mul_one]
          rw [this, hsum]
        have h0 := hS_ind s (fun k => g k * (cf k.1)⁻¹) hsum' i hi
        exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (hcf_ne i.1))
    -- Bitmask helpers for `T : Finset (Fin 15)`.
    let maskV (T : Finset (Fin 15)) : Nat :=
      (List.range 8).foldl (fun acc v => if h : v < 8 then if (⟨v, by omega⟩ : Fin 15) ∈ T then acc ||| (1 <<< v) else acc else acc) 0
    let maskB (T : Finset (Fin 15)) : Nat :=
      (List.range 7).foldl (fun acc j => if h : j < 7 then if (⟨j + 8, by omega⟩ : Fin 15) ∈ T then acc ||| (1 <<< j) else acc else acc) 0
    have hbit_or8 : ∀ (acc k y : Nat), k < 8 → y < 8 →
        (((acc ||| (1 <<< k)) >>> y) &&& 1 != 0) = (((acc >>> y) &&& 1 != 0) || (k == y)) := by
      intro acc k y hk hy
      have htb : ∀ n i, (((n >>> i) &&& 1) != 0) = n.testBit i := fun n i => by
        rw [Nat.testBit, Nat.and_one_is_mod]
        by_cases h : (n >>> i) % 2 = 0
        · simp [h]
        · have hlt : (n >>> i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
          have h1 : (n >>> i) % 2 = 1 := by omega
          simp [h1]
      rw [htb, htb, Nat.testBit_or]
      have h1 : ∀ a b : Fin 8, (1 <<< a.val).testBit b.val = (a.val == b.val) := by decide
      rw [h1 ⟨k, hk⟩ ⟨y, hy⟩]
    have hmaskV_bit : ∀ (T : Finset (Fin 15)) (v : Fin 8),
        (((maskV T >>> v.val) &&& 1) != 0) = true ↔ (⟨v.val, by omega⟩ : Fin 15) ∈ T := by
      intro T v
      have hfold : ∀ (l : List Nat) (acc : Nat), (∀ a ∈ l, a < 8) →
          (((l.foldl (fun a x => if h : x < 8 then if (⟨x, by omega⟩ : Fin 15) ∈ T then a ||| (1 <<< x) else a else a) acc >>> v.val) &&& 1 != 0) = true ↔
            (((acc >>> v.val) &&& 1 != 0) = true ∨ (v.val ∈ l ∧ (⟨v.val, by omega⟩ : Fin 15) ∈ T))) := by
        intro l; induction l with
        | nil => intro acc _; simp
        | cons a t ih =>
          intro acc hl
          simp only [List.foldl_cons]
          rw [ih _ (fun x hx => hl x (List.mem_cons_of_mem a hx))]
          have ha : a < 8 := hl a List.mem_cons_self
          rw [dif_pos ha]
          by_cases hmem : (⟨a, by omega⟩ : Fin 15) ∈ T
          · rw [if_pos hmem, hbit_or8 acc a v.val ha v.isLt]
            simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
            constructor
            · rintro ((hacc | rfl) | ⟨hvt, hT⟩)
              · left; exact hacc
              · right; exact ⟨Or.inl rfl, hmem⟩
              · right; exact ⟨Or.inr hvt, hT⟩
            · rintro (hacc | ⟨rfl | hvt, hT⟩)
              · left; left; exact hacc
              · left; right; rfl
              · right; exact ⟨hvt, hT⟩
          · rw [if_neg hmem]; simp only [List.mem_cons]
            constructor
            · rintro (hacc | ⟨hvt, hT⟩)
              · left; exact hacc
              · right; exact ⟨Or.inr hvt, hT⟩
            · rintro (hacc | ⟨rfl | hvt, hT⟩)
              · left; exact hacc
              · exact absurd hT hmem
              · right; exact ⟨hvt, hT⟩
      have := hfold (List.range 8) 0 (fun x hx => List.mem_range.mp hx)
      simpa [maskV, List.mem_range, v.isLt] using this
    have hmaskB_bit : ∀ (T : Finset (Fin 15)) (j : Fin 7),
        (((maskB T >>> j.val) &&& 1) != 0) = true ↔ (⟨j.val + 8, by omega⟩ : Fin 15) ∈ T := by
      intro T j
      have hfold : ∀ (l : List Nat) (acc : Nat), (∀ a ∈ l, a < 7) →
          (((l.foldl (fun a x => if h : x < 7 then if (⟨x + 8, by omega⟩ : Fin 15) ∈ T then a ||| (1 <<< x) else a else a) acc >>> j.val) &&& 1 != 0) = true ↔
            (((acc >>> j.val) &&& 1 != 0) = true ∨ (j.val ∈ l ∧ (⟨j.val + 8, by omega⟩ : Fin 15) ∈ T))) := by
        intro l; induction l with
        | nil => intro acc _; simp
        | cons a t ih =>
          intro acc hl
          simp only [List.foldl_cons]
          rw [ih _ (fun x hx => hl x (List.mem_cons_of_mem a hx))]
          have ha : a < 7 := hl a List.mem_cons_self
          rw [dif_pos ha]
          by_cases hmem : (⟨a + 8, by omega⟩ : Fin 15) ∈ T
          · rw [if_pos hmem, hbit_or8 acc a j.val (by omega) (by omega)]
            simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
            constructor
            · rintro ((hacc | rfl) | ⟨hjt, hT⟩)
              · left; exact hacc
              · right; exact ⟨Or.inl rfl, hmem⟩
              · right; exact ⟨Or.inr hjt, hT⟩
            · rintro (hacc | ⟨rfl | hjt, hT⟩)
              · left; left; exact hacc
              · left; right; rfl
              · right; exact ⟨hjt, hT⟩
          · rw [if_neg hmem]; simp only [List.mem_cons]
            constructor
            · rintro (hacc | ⟨hjt, hT⟩)
              · left; exact hacc
              · right; exact ⟨Or.inr hjt, hT⟩
            · rintro (hacc | ⟨rfl | hjt, hT⟩)
              · left; exact hacc
              · exact absurd hT hmem
              · right; exact ⟨hjt, hT⟩
      have := hfold (List.range 7) 0 (fun x hx => List.mem_range.mp hx)
      simpa [maskB, List.mem_range, j.isLt] using this
    have hmaskV_lt : ∀ T : Finset (Fin 15), maskV T < 256 := by
      intro T
      have hfold : ∀ (l : List Nat) (acc : Nat), acc < 2 ^ 8 → (∀ a ∈ l, a < 8) →
          l.foldl (fun a x => if h : x < 8 then if (⟨x, by omega⟩ : Fin 15) ∈ T then a ||| (1 <<< x) else a else a) acc < 2 ^ 8 := by
        intro l; induction l with
        | nil => intro acc hacc _; exact hacc
        | cons a t ih =>
          intro acc hacc hl
          simp only [List.foldl_cons]
          refine ih _ ?_ (fun x hx => hl x (List.mem_cons_of_mem a hx))
          have ha : a < 8 := hl a List.mem_cons_self
          rw [dif_pos ha]
          split_ifs
          · have hlt : 1 <<< a < 2 ^ 8 := by
              have : ∀ k : Fin 8, 1 <<< k.val < 2 ^ 8 := by decide
              exact this ⟨a, ha⟩
            exact Nat.or_lt_two_pow hacc hlt
          · exact hacc
      exact hfold (List.range 8) 0 (by norm_num) (fun x hx => List.mem_range.mp hx)
    have hmaskB_lt : ∀ T : Finset (Fin 15), maskB T < 128 := by
      intro T
      have hfold : ∀ (l : List Nat) (acc : Nat), acc < 2 ^ 7 → (∀ a ∈ l, a < 7) →
          l.foldl (fun a x => if h : x < 7 then if (⟨x + 8, by omega⟩ : Fin 15) ∈ T then a ||| (1 <<< x) else a else a) acc < 2 ^ 7 := by
        intro l; induction l with
        | nil => intro acc hacc _; exact hacc
        | cons a t ih =>
          intro acc hacc hl
          simp only [List.foldl_cons]
          refine ih _ ?_ (fun x hx => hl x (List.mem_cons_of_mem a hx))
          have ha : a < 7 := hl a List.mem_cons_self
          rw [dif_pos ha]
          split_ifs
          · have hlt : 1 <<< a < 2 ^ 7 := by
              have : ∀ k : Fin 7, 1 <<< k.val < 2 ^ 7 := by decide
              exact this ⟨a, ha⟩
            exact Nat.or_lt_two_pow hacc hlt
          · exact hacc
      exact hfold (List.range 7) 0 (by norm_num) (fun x hx => List.mem_range.mp hx)
    have hnat_eq8 : ∀ m₁ m₂ : Nat, m₁ < 256 → m₂ < 256 →
        (∀ v : Fin 8, ((m₁ >>> v.val) &&& 1 != 0) = ((m₂ >>> v.val) &&& 1 != 0)) → m₁ = m₂ := by
      intro m₁ m₂ h1 h2 hall
      apply Nat.eq_of_testBit_eq; intro i
      have htb : ∀ n k, (((n >>> k) &&& 1) != 0) = n.testBit k := fun n k => by
        rw [Nat.testBit, Nat.and_one_is_mod]
        by_cases h : (n >>> k) % 2 = 0
        · simp [h]
        · have hlt : (n >>> k) % 2 < 2 := Nat.mod_lt _ (by norm_num)
          have h1' : (n >>> k) % 2 = 1 := by omega
          simp [h1']
      by_cases hi : i < 8
      · have := hall ⟨i, hi⟩; rwa [htb, htb] at this
      · have hpow : 256 ≤ 2 ^ i := by
          have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 hpow),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 hpow)]
    have hnat_eq7 : ∀ m₁ m₂ : Nat, m₁ < 128 → m₂ < 128 →
        (∀ j : Fin 7, ((m₁ >>> j.val) &&& 1 != 0) = ((m₂ >>> j.val) &&& 1 != 0)) → m₁ = m₂ := by
      intro m₁ m₂ h1 h2 hall
      apply Nat.eq_of_testBit_eq; intro i
      have htb : ∀ n k, (((n >>> k) &&& 1) != 0) = n.testBit k := fun n k => by
        rw [Nat.testBit, Nat.and_one_is_mod]
        by_cases h : (n >>> k) % 2 = 0
        · simp [h]
        · have hlt : (n >>> k) % 2 < 2 := Nat.mod_lt _ (by norm_num)
          have h1' : (n >>> k) % 2 = 1 := by omega
          simp [h1']
      by_cases hi : i < 7
      · have := hall ⟨i, hi⟩; rwa [htb, htb] at this
      · have hpow : 128 ≤ 2 ^ i := by
          have : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 hpow),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 hpow)]
    -- `AGL_3(𝔽₂)` transport lemma on `GoodState`!
    have htransport : ∀ (m0 m1 m2 t : Nat), isGL3 m0 m1 m2 = true → t < 8 →
        ∀ (w : Fin 8 → ℝ) (T : Finset (Fin 15)) (a0 a1 : Fin 7 → ℝ),
          GoodState w T a0 a1 →
          ∃ (w' : Fin 8 → ℝ) (T' : Finset (Fin 15)) (a0' a1' : Fin 7 → ℝ),
            GoodState w' T' a0' a1' ∧
            maskV T' = actVmask m0 m1 m2 t (maskV T) ∧
            maskB T' = actBmask m0 m1 m2 (maskB T) := by
      intro m0 m1 m2 t hgl ht w T a0 a1 hG
      obtain ⟨hπ_lt, hπ_inj, hσ_bnd, hσ_inj, hW4_eq⟩ := agl3_props hgl ht
      let π : Fin 8 ≃ Fin 8 := Equiv.ofBijective
        (fun v => ⟨applyA m0 m1 m2 v.val ^^^ t, hπ_lt v⟩)
        ⟨fun v₁ v₂ h => hπ_inj v₁ v₂ (congrArg Fin.val h),
         Finite.surjective_of_injective (fun v₁ v₂ h => hπ_inj v₁ v₂ (congrArg Fin.val h))⟩
      let σ : Fin 7 ≃ Fin 7 := Equiv.ofBijective
        (fun j => ⟨applyATinv m0 m1 m2 (j.val + 1) - 1, by have := hσ_bnd j; omega⟩)
        ⟨fun j₁ j₂ h => hσ_inj j₁ j₂ (by
            have h1 := hσ_bnd j₁; have h2 := hσ_bnd j₂
            have hv := congrArg Fin.val h; dsimp at hv; omega),
         Finite.surjective_of_injective fun j₁ j₂ h => hσ_inj j₁ j₂ (by
            have h1 := hσ_bnd j₁; have h2 := hσ_bnd j₂
            have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
      let sgn (j : Fin 7) : ℤ := agl3Sgn m0 m1 m2 t j
      have hsgn_cases : ∀ j, sgn j = 1 ∨ sgn j = -1 := fun j => by
        dsimp only [sgn, agl3Sgn]; split_ifs <;> simp
      let e15 : Fin 15 ≃ Fin 15 :=
        { toFun := fun i =>
            if hi : i.val < 8 then ⟨(π ⟨i.val, hi⟩).val, by omega⟩
            else ⟨(σ ⟨i.val - 8, by have := i.isLt; omega⟩).val + 8, by omega⟩
          invFun := fun i =>
            if hi : i.val < 8 then ⟨(π.symm ⟨i.val, hi⟩).val, by omega⟩
            else ⟨(σ.symm ⟨i.val - 8, by have := i.isLt; omega⟩).val + 8, by omega⟩
          left_inv := fun i => by
            by_cases hi : i.val < 8
            · simp only [hi, ↓reduceDIte, Fin.isLt]
              apply Fin.ext; dsimp only
              exact congrArg Fin.val (π.symm_apply_apply ⟨i.val, hi⟩)
            · simp only [hi, ↓reduceDIte]
              have hnot : ¬ ((σ ⟨i.val - 8, by have := i.isLt; omega⟩).val + 8 < 8) := by omega
              simp only [hnot, ↓reduceDIte]
              apply Fin.ext; dsimp only
              have h1 : (⟨(σ ⟨i.val - 8, by have := i.isLt; omega⟩).val + 8 - 8, by omega⟩ : Fin 7) =
                  σ ⟨i.val - 8, by have := i.isLt; omega⟩ := Fin.ext (Nat.add_sub_cancel _ _)
              have h2 : (σ.symm ⟨(σ ⟨i.val - 8, by have := i.isLt; omega⟩).val + 8 - 8, by omega⟩).val = i.val - 8 := by
                rw [h1, σ.symm_apply_apply]
              omega
          right_inv := fun i => by
            by_cases hi : i.val < 8
            · simp only [hi, ↓reduceDIte, Fin.isLt]
              apply Fin.ext; dsimp only
              exact congrArg Fin.val (π.apply_symm_apply ⟨i.val, hi⟩)
            · simp only [hi, ↓reduceDIte]
              have hnot : ¬ ((σ.symm ⟨i.val - 8, by have := i.isLt; omega⟩).val + 8 < 8) := by omega
              simp only [hnot, ↓reduceDIte]
              apply Fin.ext; dsimp only
              have h1 : (⟨(σ.symm ⟨i.val - 8, by have := i.isLt; omega⟩).val + 8 - 8, by omega⟩ : Fin 7) =
                  σ.symm ⟨i.val - 8, by have := i.isLt; omega⟩ := Fin.ext (Nat.add_sub_cancel _ _)
              have h2 : (σ ⟨(σ.symm ⟨i.val - 8, by have := i.isLt; omega⟩).val + 8 - 8, by omega⟩).val = i.val - 8 := by
                rw [h1, σ.apply_symm_apply]
              omega }
      let w' : Fin 8 → ℝ := fun u => w (π.symm u)
      have he15_lt : ∀ (i : Fin 15) (hi : i.val < 8), e15 i = ⟨(π ⟨i.val, hi⟩).val, by omega⟩ :=
        fun i hi => by change (if h : i.val < 8 then _ else _) = _; rw [dif_pos hi]
      have he15_ge : ∀ (i : Fin 15) (hi : ¬ i.val < 8),
          e15 i = ⟨(σ ⟨i.val - 8, by have := i.isLt; omega⟩).val + 8, by omega⟩ :=
        fun i hi => by change (if h : i.val < 8 then _ else _) = _; rw [dif_neg hi]
      let T' : Finset (Fin 15) := T.map e15.toEmbedding
      let a0' : Fin 7 → ℝ := fun j' => if sgn (σ.symm j') = 1 then a0 (σ.symm j') else a1 (σ.symm j')
      let a1' : Fin 7 → ℝ := fun j' => if sgn (σ.symm j') = 1 then a1 (σ.symm j') else a0 (σ.symm j')
      -- Key equivariance on `zOf`: `zOf w' (σ j) = sgn j * zOf w j`.
      have hz_eq : ∀ j : Fin 7, zOf w' (σ j) = (sgn j : ℝ) * zOf w j := by
        intro j
        dsimp only [zOf, w']
        rw [← Equiv.sum_comp π]
        have hterm : ∀ v : Fin 8,
            (W4Int (π v) ⟨(σ j).val + 1, by omega⟩ : ℝ) * w (π.symm (π v)) =
            (sgn j : ℝ) * ((W4Int v ⟨j.val + 1, by omega⟩ : ℝ) * w v) := by
          intro v
          rw [π.symm_apply_apply]
          have hW := hW4_eq j v (hπ_lt v) (hσ_bnd j).2
          have hσval : (σ j).val = applyATinv m0 m1 m2 (j.val + 1) - 1 := rfl
          have hidx : (⟨(σ j).val + 1, by omega⟩ : Fin 8) = ⟨applyATinv m0 m1 m2 (j.val + 1), (hσ_bnd j).2⟩ := by
            apply Fin.ext; simp only [hσval]; have := (hσ_bnd j).1; omega
          rw [hidx]
          have hW' : (W4Int (π v) ⟨applyATinv m0 m1 m2 (j.val + 1), (hσ_bnd j).2⟩ : ℝ) =
              (sgn j : ℝ) * (W4Int v ⟨j.val + 1, by omega⟩ : ℝ) := by
            exact_mod_cast hW
          rw [hW']; ring
        simp_rw [hterm]
        rw [← Finset.mul_sum]; ring
      -- Equivariance on `cwBit`: `cwBit (π v) (σ j) = (if sgn j = 1 then cwBit v j else !cwBit v j)`.
      have hcw_eq : ∀ (v : Fin 8) (j : Fin 7),
          cwBit (π v) (σ j) = if sgn j = 1 then cwBit v j else !(cwBit v j) := by
        intro v j
        have hW := hW4_eq j v (hπ_lt v) (hσ_bnd j).2
        have hσval : (σ j).val = applyATinv m0 m1 m2 (j.val + 1) - 1 := rfl
        have hidx : (⟨(σ j).val + 1, by omega⟩ : Fin 8) = ⟨applyATinv m0 m1 m2 (j.val + 1), (hσ_bnd j).2⟩ := by
          apply Fin.ext; simp only [hσval]; have := (hσ_bnd j).1; omega
        have h1 := W4Int_eq_cwBit (π v) (σ j)
        have h2 := W4Int_eq_cwBit v j
        rw [hidx] at h1
        have hW' : (if cwBit (π v) (σ j) = true then (1 : ℤ) else -1) =
            sgn j * (if cwBit v j = true then 1 else -1) := by
          rw [← h1, ← h2]; exact hW
        rcases hsgn_cases j with hs | hs
        · rw [hs] at hW' ⊢
          rw [if_pos rfl]
          cases hcv : cwBit v j <;> cases hcp : cwBit (π v) (σ j) <;> simp [hcv, hcp] at hW' ⊢
        · rw [hs] at hW' ⊢
          have hne1 : (-1 : ℤ) ≠ 1 := by omega
          rw [if_neg hne1]
          cases hcv : cwBit v j <;> cases hcp : cwBit (π v) (σ j) <;> simp [hcv, hcp] at hW' ⊢
      -- Key equivariance on `dualVal`: `dualVal a0' a1' w' = dualVal a0 a1 w`!
      have hdual_eq : dualVal a0' a1' w' = dualVal a0 a1 w := by
        -- First show the `r`-linear part is equal for EVERY `(b0, b1)` transported the same way!
        have hlin_part : ∀ (b0 b1 : Fin 7 → ℝ),
            let b0' : Fin 7 → ℝ := fun j' => if sgn (σ.symm j') = 1 then b0 (σ.symm j') else b1 (σ.symm j')
            let b1' : Fin 7 → ℝ := fun j' => if sgn (σ.symm j') = 1 then b1 (σ.symm j') else b0 (σ.symm j')
            ∑ j' : Fin 7, (if zOf w' j' < 0 then -zOf w' j' else 0) * b0' j' +
            ∑ j' : Fin 7, (if 0 < zOf w' j' then zOf w' j' else 0) * b1' j' =
            ∑ j : Fin 7, (if zOf w j < 0 then -zOf w j else 0) * b0 j +
            ∑ j : Fin 7, (if 0 < zOf w j then zOf w j else 0) * b1 j := by
          intro b0 b1 b0' b1'
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Equiv.sum_comp σ]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [b0', b1']
          rw [σ.symm_apply_apply, hz_eq j]
          rcases hsgn_cases j with hs | hs
          · rw [hs]; norm_num
          · rw [hs]; norm_num
            split_ifs <;> linarith
        -- Now evaluate at `b0 = cwBit 0`, `b1 = !cwBit 0` to get `rhs(w') = rhs(w)`!
        have hrhs_eq :
            ((∑ j' : Fin 7, if 0 < zOf w' j' then zOf w' j' else 0) - ∑ u : Fin 8, (W4Int u 0 : ℝ) * w' u) =
            ((∑ j : Fin 7, if 0 < zOf w j then zOf w j else 0) - ∑ v : Fin 8, (W4Int v 0 : ℝ) * w v) := by
          have h1 := hdual_cw w' (π 0)
          have h2 := hdual_cw w 0
          have hw'0 : w' (π 0) = w 0 := by simp [w']
          rw [hw'0] at h1
          have hcw0 : ∀ j' : Fin 7,
              (if cwBit (π 0) j' then (1 : ℝ) else 0) =
                (if sgn (σ.symm j') = 1 then (if cwBit 0 (σ.symm j') then 1 else 0)
                 else (if cwBit 0 (σ.symm j') then 0 else 1)) ∧
              (if cwBit (π 0) j' then (0 : ℝ) else 1) =
                (if sgn (σ.symm j') = 1 then (if cwBit 0 (σ.symm j') then 0 else 1)
                 else (if cwBit 0 (σ.symm j') then 1 else 0)) := by
            intro j'
            have hc := hcw_eq 0 (σ.symm j')
            rw [σ.apply_symm_apply] at hc
            rw [hc]
            rcases hsgn_cases (σ.symm j') with hs | hs <;> rw [hs] <;> cases cwBit 0 (σ.symm j') <;> simp
          have hlin0 := hlin_part (fun j => if cwBit 0 j then 1 else 0) (fun j => if cwBit 0 j then 0 else 1)
          have hconv1 : ∑ j' : Fin 7, (if zOf w' j' < 0 then -zOf w' j' else 0) * (if cwBit (π 0) j' then (1 : ℝ) else 0) +
              ∑ j' : Fin 7, (if 0 < zOf w' j' then zOf w' j' else 0) * (if cwBit (π 0) j' then 0 else 1) =
              ∑ j : Fin 7, (if zOf w j < 0 then -zOf w j else 0) * (if cwBit 0 j then (1 : ℝ) else 0) +
              ∑ j : Fin 7, (if 0 < zOf w j then zOf w j else 0) * (if cwBit 0 j then 0 else 1) := by
            rw [← hlin0]
            congr 1
            · refine Finset.sum_congr rfl fun j' _ => by rw [(hcw0 j').1]
            · refine Finset.sum_congr rfl fun j' _ => by rw [(hcw0 j').2]
          dsimp only [dualVal] at h1 h2
          linarith
        dsimp only [dualVal]
        rw [hlin_part a0 a1, hrhs_eq]
      refine ⟨w', T', a0', a1', ?_, ?_, ?_⟩
      · rcases hG with ⟨hw_ne, hw_nn, hT_card, hT_zero, hT_ind, ha_nn, ha_cut, ha_ham, hdual_neg⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h0; apply hw_ne; ext v
          have := congrFun h0 (π v); simpa [w'] using this
        · intro u; exact hw_nn (π.symm u)
        · simp [T', hT_card]
        · intro i' hi'
          rcases Finset.mem_map.mp hi' with ⟨i, hi, rfl⟩
          simp only [Equiv.coe_toEmbedding]
          by_cases hlt : i.val < 8
          · rw [he15_lt i hlt]
            have hval : HallR.mulVec w' ⟨(π ⟨i.val, hlt⟩).val, by omega⟩ = w ⟨i.val, hlt⟩ := by
              simp [Matrix.mulVec, dotProduct, HallR, HallInt_first8, w']
            have h0 := hT_zero i hi
            have hval0 : HallR.mulVec w i = w ⟨i.val, hlt⟩ := by
              have hH : ∀ v : Fin 8, HallInt i v = if ⟨i.val, hlt⟩ = v then 1 else 0 :=
                fun v => HallInt_first8 ⟨i.val, hlt⟩ v
              simp [Matrix.mulVec, dotProduct, HallR, hH]
            linarith
          · let j : Fin 7 := ⟨i.val - 8, by have := i.isLt; omega⟩
            rw [he15_ge i hlt]
            have hval : HallR.mulVec w' ⟨(σ j).val + 8, by omega⟩ = zOf w' (σ j) := by
              simp [Matrix.mulVec, dotProduct, HallR, HallInt_last7, zOf]
            have hval0 : HallR.mulVec w i = zOf w j := by
              have : i = ⟨j.val + 8, by omega⟩ := Fin.ext (by dsimp [j]; omega)
              rw [this]; simp [Matrix.mulVec, dotProduct, HallR, HallInt_last7, zOf]
            rw [hval, hz_eq j, ← hval0, hT_zero i hi, mul_zero]
        · -- Linear independence of `HallR` on `T'`: each row `HallR (e15 i)` is `± (HallR i ∘ π.symm)`.
          rw [linearIndependent_iff'] at hT_ind ⊢
          intro s g hsum i' hi'
          let s0 : Finset T := s.image fun x => ⟨e15.symm x.1, by
            rcases Finset.mem_map.mp x.2 with ⟨k, hk, heq⟩
            simpa [← heq] using hk⟩
          let scale (i : Fin 15) : ℝ := if hi : i.val < 8 then 1 else (sgn ⟨i.val - 8, by have := i.isLt; omega⟩ : ℝ)
          have hscale_ne : ∀ i : Fin 15, scale i ≠ 0 := fun i => by
            dsimp only [scale]; split_ifs with hi
            · exact one_ne_zero
            · rcases hsgn_cases ⟨i.val - 8, by have := i.isLt; omega⟩ with h | h <;> rw [h] <;> norm_num
          have hrow_eq : ∀ (i : Fin 15) (v : Fin 8), HallR (e15 i) (π v) = scale i * HallR i v := by
            intro i v
            by_cases hi : i.val < 8
            · rw [he15_lt i hi]
              have hsc : scale i = 1 := dif_pos hi
              have hHi : HallInt i v = if ⟨i.val, hi⟩ = v then 1 else 0 := HallInt_first8 ⟨i.val, hi⟩ v
              rw [hsc, one_mul]
              simp only [HallR, HallInt_first8, hHi]
              by_cases hv : ⟨i.val, hi⟩ = v
              · subst hv; simp
              · have hp : π ⟨i.val, hi⟩ ≠ π v := fun h => hv (π.injective h)
                simp [hv, hp]
            · let j : Fin 7 := ⟨i.val - 8, by have := i.isLt; omega⟩
              rw [he15_ge i hi]
              have hsc : scale i = (sgn j : ℝ) := dif_neg hi
              have hi_eq : i = ⟨j.val + 8, by omega⟩ := Fin.ext (by dsimp [j]; omega)
              have hHi : HallInt i v = -W4Int v ⟨j.val + 1, by omega⟩ := by
                have h1 : HallInt ⟨j.val + 8, by omega⟩ v = -W4Int v ⟨j.val + 1, by omega⟩ := HallInt_last7 j v
                rwa [← hi_eq] at h1
              rw [hsc]
              simp only [HallR, HallInt_last7, hHi, Int.cast_neg]
              have hW := hW4_eq j v (hπ_lt v) (hσ_bnd j).2
              have hσval : (σ j).val = applyATinv m0 m1 m2 (j.val + 1) - 1 := rfl
              have hidx : (⟨(σ j).val + 1, by omega⟩ : Fin 8) = ⟨applyATinv m0 m1 m2 (j.val + 1), (hσ_bnd j).2⟩ := by
                apply Fin.ext; simp only [hσval]; have := (hσ_bnd j).1; omega
              rw [hidx]
              have hW' : (W4Int (π v) ⟨applyATinv m0 m1 m2 (j.val + 1), (hσ_bnd j).2⟩ : ℝ) =
                  (sgn j : ℝ) * (W4Int v ⟨j.val + 1, by omega⟩ : ℝ) := by exact_mod_cast hW
              rw [hW']; ring
          let g0 : T → ℝ := fun k =>
            let k' : T' := ⟨e15 k.1, Finset.mem_map.mpr ⟨k.1, k.2, rfl⟩⟩
            g k' * scale k.1
          have hsum0 : ∑ k ∈ s0, g0 k • HallR k.1 = 0 := by
            ext v
            have h0 := congrFun hsum (π v)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
            rw [← h0]
            refine Finset.sum_bij (fun k _ => ⟨e15 k.1, Finset.mem_map.mpr ⟨k.1, k.2, rfl⟩⟩)
              (fun k hk => by
                rcases Finset.mem_image.mp hk with ⟨x, hx, hxk⟩
                have hx_eq : (⟨e15 k.1, Finset.mem_map.mpr ⟨k.1, k.2, rfl⟩⟩ : T') = x := by
                  apply Subtype.ext
                  have hkv : k.1 = e15.symm x.1 := (congrArg Subtype.val hxk).symm
                  dsimp only; rw [hkv, e15.apply_symm_apply]
                rwa [hx_eq])
              (fun k₁ _ k₂ _ heq => Subtype.ext (e15.injective (congrArg Subtype.val heq)))
              (fun x hx => ⟨⟨e15.symm x.1, by
                  rcases Finset.mem_map.mp x.2 with ⟨k, hk, heq⟩; simpa [← heq] using hk⟩,
                Finset.mem_image.mpr ⟨x, hx, rfl⟩,
                Subtype.ext (e15.apply_symm_apply x.1)⟩)
              (fun k _ => by dsimp only [g0]; rw [hrow_eq k.1 v]; ring)
          have hi0_mem : e15.symm i'.1 ∈ T := by
            rcases Finset.mem_map.mp i'.2 with ⟨k, hk, heq⟩; simpa [← heq] using hk
          have hi0 : (⟨e15.symm i'.1, hi0_mem⟩ : T) ∈ s0 :=
            Finset.mem_image.mpr ⟨i', hi', rfl⟩
          have hg0 := hT_ind s0 g0 hsum0 _ hi0
          dsimp only [g0] at hg0
          have heq_i' : (⟨e15 (e15.symm i'.1), Finset.mem_map.mpr ⟨e15.symm i'.1, hi0_mem, rfl⟩⟩ : T') = i' :=
            Subtype.ext (e15.apply_symm_apply i'.1)
          rw [heq_i'] at hg0
          exact (mul_eq_zero.mp hg0).resolve_right (hscale_ne _)
        · intro j'; dsimp only [a0', a1']
          by_cases hs : sgn (σ.symm j') = 1
          · rw [if_pos hs, if_pos hs]; exact ha_nn _
          · rw [if_neg hs, if_neg hs]; exact ⟨(ha_nn _).2, (ha_nn _).1⟩
        · intro S0' S1' hhit'
          let S0 : Finset (Fin 7) :=
            (S0'.filter (fun j' => sgn (σ.symm j') = 1)).image σ.symm ∪
            (S1'.filter (fun j' => sgn (σ.symm j') ≠ 1)).image σ.symm
          let S1 : Finset (Fin 7) :=
            (S1'.filter (fun j' => sgn (σ.symm j') = 1)).image σ.symm ∪
            (S0'.filter (fun j' => sgn (σ.symm j') ≠ 1)).image σ.symm
          have hhit : ∀ v : Fin 8, (∃ j ∈ S0, cwBit v j = true) ∨ (∃ j ∈ S1, cwBit v j = false) := by
            intro v
            rcases hhit' (π v) with ⟨j', hj', hcw⟩ | ⟨j', hj', hcw⟩
            · have heq := hcw_eq v (σ.symm j')
              rw [σ.apply_symm_apply] at heq
              by_cases hs : sgn (σ.symm j') = 1
              · rw [if_pos hs] at heq
                left; exact ⟨σ.symm j', Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j', Finset.mem_filter.mpr ⟨hj', hs⟩, rfl⟩), heq.symm.trans hcw⟩
              · rw [if_neg hs] at heq
                right; refine ⟨σ.symm j', Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j', Finset.mem_filter.mpr ⟨hj', hs⟩, rfl⟩), ?_⟩
                cases hc : cwBit v (σ.symm j')
                · rfl
                · rw [hc, Bool.not_true] at heq; rw [heq] at hcw; exact Bool.noConfusion hcw
            · have heq := hcw_eq v (σ.symm j')
              rw [σ.apply_symm_apply] at heq
              by_cases hs : sgn (σ.symm j') = 1
              · rw [if_pos hs] at heq
                right; exact ⟨σ.symm j', Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j', Finset.mem_filter.mpr ⟨hj', hs⟩, rfl⟩), heq.symm.trans hcw⟩
              · rw [if_neg hs] at heq
                left; refine ⟨σ.symm j', Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j', Finset.mem_filter.mpr ⟨hj', hs⟩, rfl⟩), ?_⟩
                cases hc : cwBit v (σ.symm j')
                · rw [hc, Bool.not_false] at heq; rw [heq] at hcw; exact Bool.noConfusion hcw
                · rfl
          have hge := ha_cut S0 S1 hhit
          have hle_sum : ∑ j ∈ S0, a0 j + ∑ j ∈ S1, a1 j ≤ ∑ j' ∈ S0', a0' j' + ∑ j' ∈ S1', a1' j' := by
            have h0_le : ∑ j ∈ S0, a0 j ≤
                ∑ j ∈ (S0'.filter (fun j' => sgn (σ.symm j') = 1)).image σ.symm, a0 j +
                ∑ j ∈ (S1'.filter (fun j' => sgn (σ.symm j') ≠ 1)).image σ.symm, a0 j := by
              have h1 := Finset.sum_union_inter (s₁ := (S0'.filter (fun j' => sgn (σ.symm j') = 1)).image σ.symm)
                (s₂ := (S1'.filter (fun j' => sgn (σ.symm j') ≠ 1)).image σ.symm) (f := a0)
              have hnn : 0 ≤ ∑ j ∈ ((S0'.filter (fun j' => sgn (σ.symm j') = 1)).image σ.symm) ∩
                  ((S1'.filter (fun j' => sgn (σ.symm j') ≠ 1)).image σ.symm), a0 j :=
                Finset.sum_nonneg fun j _ => (ha_nn j).1
              linarith
            have h1_le : ∑ j ∈ S1, a1 j ≤
                ∑ j ∈ (S1'.filter (fun j' => sgn (σ.symm j') = 1)).image σ.symm, a1 j +
                ∑ j ∈ (S0'.filter (fun j' => sgn (σ.symm j') ≠ 1)).image σ.symm, a1 j := by
              have h1 := Finset.sum_union_inter (s₁ := (S1'.filter (fun j' => sgn (σ.symm j') = 1)).image σ.symm)
                (s₂ := (S0'.filter (fun j' => sgn (σ.symm j') ≠ 1)).image σ.symm) (f := a1)
              have hnn : 0 ≤ ∑ j ∈ ((S1'.filter (fun j' => sgn (σ.symm j') = 1)).image σ.symm) ∩
                  ((S0'.filter (fun j' => sgn (σ.symm j') ≠ 1)).image σ.symm), a1 j :=
                Finset.sum_nonneg fun j _ => (ha_nn j).2
              linarith
            rw [Finset.sum_image (fun x _ y _ h => σ.symm.injective h),
                Finset.sum_image (fun x _ y _ h => σ.symm.injective h)] at h0_le h1_le
            have hS0' : ∑ j' ∈ S0', a0' j' =
                ∑ j' ∈ S0'.filter (fun j' => sgn (σ.symm j') = 1), a0 (σ.symm j') +
                ∑ j' ∈ S0'.filter (fun j' => sgn (σ.symm j') ≠ 1), a1 (σ.symm j') := by
              rw [← Finset.sum_filter_add_sum_filter_not S0' (fun j' => sgn (σ.symm j') = 1)]
              congr 1
              · refine Finset.sum_congr rfl fun j' hj' => by simp [a0', (Finset.mem_filter.mp hj').2]
              · refine Finset.sum_congr rfl fun j' hj' => by simp [a0', (Finset.mem_filter.mp hj').2]
            have hS1' : ∑ j' ∈ S1', a1' j' =
                ∑ j' ∈ S1'.filter (fun j' => sgn (σ.symm j') = 1), a1 (σ.symm j') +
                ∑ j' ∈ S1'.filter (fun j' => sgn (σ.symm j') ≠ 1), a0 (σ.symm j') := by
              rw [← Finset.sum_filter_add_sum_filter_not S1' (fun j' => sgn (σ.symm j') = 1)]
              congr 1
              · refine Finset.sum_congr rfl fun j' hj' => by simp [a1', (Finset.mem_filter.mp hj').2]
              · refine Finset.sum_congr rfl fun j' hj' => by simp [a1', (Finset.mem_filter.mp hj').2]
            linarith
          linarith
        · intro u
          have hge := ha_ham (π.symm u)
          rw [← Equiv.sum_comp σ]
          have hterm : ∀ j : Fin 7,
              (if cwBit u (σ j) then a0' (σ j) else a1' (σ j)) =
              (if cwBit (π.symm u) j then a0 j else a1 j) := by
            intro j
            have hc := hcw_eq (π.symm u) j
            rw [π.apply_symm_apply] at hc
            rw [hc]
            dsimp only [a0', a1']
            rw [σ.symm_apply_apply]
            by_cases hs : sgn j = 1
            · simp [hs]
            · simp only [hs, ↓reduceIte]; cases cwBit (π.symm u) j <;> simp
          simp_rw [hterm]; exact hge
        · rw [hdual_eq]; exact hdual_neg
      · -- `maskV T' = actVmask m0 m1 m2 t (maskV T)`
        have hactV_lt : actVmask m0 m1 m2 t (maskV T) < 256 := by
          unfold actVmask
          have hfold : ∀ (l : List Nat) (acc : Nat), acc < 2 ^ 8 → (∀ v ∈ l, v < 8) →
              l.foldl (fun a v => if (maskV T >>> v) &&& 1 != 0 then a ||| (1 <<< (applyA m0 m1 m2 v ^^^ t)) else a) acc < 2 ^ 8 := by
            intro l; induction l with
            | nil => intro acc hacc _; exact hacc
            | cons a l' ih =>
              intro acc hacc hl
              simp only [List.foldl_cons]
              refine ih _ ?_ (fun x hx => hl x (List.mem_cons_of_mem a hx))
              split_ifs
              · have hlt : 1 <<< (applyA m0 m1 m2 a ^^^ t) < 2 ^ 8 := by
                  have ha := hπ_lt ⟨a, hl a List.mem_cons_self⟩
                  have : ∀ k : Fin 8, 1 <<< k.val < 2 ^ 8 := by decide
                  exact this ⟨_, ha⟩
                exact Nat.or_lt_two_pow hacc hlt
              · exact hacc
          exact hfold (List.range 8) 0 (by norm_num) (fun x hx => List.mem_range.mp hx)
        apply hnat_eq8 _ _ (hmaskV_lt T') hactV_lt
        intro u; rw [Bool.eq_iff_iff, hmaskV_bit T' u]
        have hactV_bit : (((actVmask m0 m1 m2 t (maskV T) >>> u.val) &&& 1) != 0) = true ↔
            ∃ v : Fin 8, (((maskV T >>> v.val) &&& 1) != 0) = true ∧ π v = u := by
          unfold actVmask
          have hfold : ∀ (l : List Nat) (acc : Nat), (∀ v ∈ l, v < 8) →
              (((l.foldl (fun a v => if (maskV T >>> v) &&& 1 != 0 then a ||| (1 <<< (applyA m0 m1 m2 v ^^^ t)) else a) acc >>> u.val) &&& 1 != 0) = true ↔
                (((acc >>> u.val) &&& 1 != 0) = true ∨ ∃ v ∈ l, (((maskV T >>> v) &&& 1) != 0) = true ∧ (applyA m0 m1 m2 v ^^^ t) = u.val)) := by
            intro l; induction l with
            | nil => intro acc _; simp
            | cons a l' ih =>
              intro acc hl
              simp only [List.foldl_cons]
              rw [ih _ (fun x hx => hl x (List.mem_cons_of_mem a hx))]
              have ha : a < 8 := hl a List.mem_cons_self
              by_cases hm : ((maskV T >>> a) &&& 1 != 0) = true
              · rw [if_pos hm, hbit_or8 acc (applyA m0 m1 m2 a ^^^ t) u.val (hπ_lt ⟨a, ha⟩) u.isLt]
                simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
                constructor
                · rintro ((hacc | hfa) | ⟨v, hv, hmv, hfv⟩)
                  · left; exact hacc
                  · right; exact ⟨a, Or.inl rfl, hm, hfa⟩
                  · right; exact ⟨v, Or.inr hv, hmv, hfv⟩
                · rintro (hacc | ⟨v, rfl | hv, hmv, hfv⟩)
                  · left; left; exact hacc
                  · left; right; exact hfv
                  · right; exact ⟨v, hv, hmv, hfv⟩
              · rw [if_neg hm]; simp only [List.mem_cons]
                constructor
                · rintro (hacc | ⟨v, hv, hmv, hfv⟩)
                  · left; exact hacc
                  · right; exact ⟨v, Or.inr hv, hmv, hfv⟩
                · rintro (hacc | ⟨v, rfl | hv, hmv, hfv⟩)
                  · left; exact hacc
                  · exact absurd hmv hm
                  · right; exact ⟨v, hv, hmv, hfv⟩
          rw [hfold (List.range 8) 0 (fun x hx => List.mem_range.mp hx)]
          simp only [Nat.zero_shiftRight, Nat.zero_and, bne_self_eq_false, Bool.false_eq_true, false_or, List.mem_range]
          constructor
          · rintro ⟨v, hv, hmv, hfv⟩; exact ⟨⟨v, hv⟩, hmv, Fin.ext hfv⟩
          · rintro ⟨v, hmv, hfv⟩; exact ⟨v.val, v.isLt, hmv, congrArg Fin.val hfv⟩
        rw [hactV_bit]
        simp only [T', Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨i, hi, heq⟩
          by_cases hlt : i.val < 8
          · refine ⟨⟨i.val, hlt⟩, (hmaskV_bit T ⟨i.val, hlt⟩).mpr hi, ?_⟩
            rw [he15_lt i hlt] at heq; exact Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) heq)
          · rw [he15_ge i hlt] at heq
            have hv := congrArg (Fin.val : Fin 15 → ℕ) heq; dsimp at hv; omega
        · rintro ⟨v, hmv, rfl⟩
          refine ⟨⟨v.val, by omega⟩, (hmaskV_bit T v).mp hmv, ?_⟩
          exact he15_lt ⟨v.val, by omega⟩ v.isLt
      · -- `maskB T' = actBmask m0 m1 m2 (maskB T)`
        have hactB_lt : actBmask m0 m1 m2 (maskB T) < 128 := by
          unfold actBmask
          have hfold : ∀ (l : List Nat) (acc : Nat), acc < 2 ^ 7 → (∀ j ∈ l, j < 7) →
              l.foldl (fun a j => if (maskB T >>> j) &&& 1 != 0 then a ||| (1 <<< (applyATinv m0 m1 m2 (j + 1) - 1)) else a) acc < 2 ^ 7 := by
            intro l; induction l with
            | nil => intro acc hacc _; exact hacc
            | cons a l' ih =>
              intro acc hacc hl
              simp only [List.foldl_cons]
              refine ih _ ?_ (fun x hx => hl x (List.mem_cons_of_mem a hx))
              split_ifs
              · have hlt : 1 <<< (applyATinv m0 m1 m2 (a + 1) - 1) < 2 ^ 7 := by
                  have ha := hσ_bnd ⟨a, hl a List.mem_cons_self⟩
                  dsimp only at ha
                  have : ∀ k : Fin 7, 1 <<< k.val < 2 ^ 7 := by decide
                  exact this ⟨_, by omega⟩
                exact Nat.or_lt_two_pow hacc hlt
              · exact hacc
          exact hfold (List.range 7) 0 (by norm_num) (fun x hx => List.mem_range.mp hx)
        apply hnat_eq7 _ _ (hmaskB_lt T') hactB_lt
        intro j'; rw [Bool.eq_iff_iff, hmaskB_bit T' j']
        have hactB_bit : (((actBmask m0 m1 m2 (maskB T) >>> j'.val) &&& 1) != 0) = true ↔
            ∃ j : Fin 7, (((maskB T >>> j.val) &&& 1) != 0) = true ∧ σ j = j' := by
          unfold actBmask
          have hfold : ∀ (l : List Nat) (acc : Nat), (∀ j ∈ l, j < 7) →
              (((l.foldl (fun a j => if (maskB T >>> j) &&& 1 != 0 then a ||| (1 <<< (applyATinv m0 m1 m2 (j + 1) - 1)) else a) acc >>> j'.val) &&& 1 != 0) = true ↔
                (((acc >>> j'.val) &&& 1 != 0) = true ∨ ∃ j ∈ l, (((maskB T >>> j) &&& 1) != 0) = true ∧ (applyATinv m0 m1 m2 (j + 1) - 1) = j'.val)) := by
            intro l; induction l with
            | nil => intro acc _; simp
            | cons a l' ih =>
              intro acc hl
              simp only [List.foldl_cons]
              rw [ih _ (fun x hx => hl x (List.mem_cons_of_mem a hx))]
              have ha : a < 7 := hl a List.mem_cons_self
              by_cases hm : ((maskB T >>> a) &&& 1 != 0) = true
              · have ha_lt : applyATinv m0 m1 m2 (a + 1) - 1 < 8 := by
                  have h1 := hσ_bnd ⟨a, ha⟩; dsimp only at h1; omega
                rw [if_pos hm, hbit_or8 acc _ j'.val ha_lt (by omega)]
                simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
                constructor
                · rintro ((hacc | hfa) | ⟨j, hj, hmj, hfj⟩)
                  · left; exact hacc
                  · right; exact ⟨a, Or.inl rfl, hm, hfa⟩
                  · right; exact ⟨j, Or.inr hj, hmj, hfj⟩
                · rintro (hacc | ⟨j, rfl | hj, hmj, hfj⟩)
                  · left; left; exact hacc
                  · left; right; exact hfj
                  · right; exact ⟨j, hj, hmj, hfj⟩
              · rw [if_neg hm]; simp only [List.mem_cons]
                constructor
                · rintro (hacc | ⟨j, hj, hmj, hfj⟩)
                  · left; exact hacc
                  · right; exact ⟨j, Or.inr hj, hmj, hfj⟩
                · rintro (hacc | ⟨j, rfl | hj, hmj, hfj⟩)
                  · left; exact hacc
                  · exact absurd hmj hm
                  · right; exact ⟨j, hj, hmj, hfj⟩
          rw [hfold (List.range 7) 0 (fun x hx => List.mem_range.mp hx)]
          simp only [Nat.zero_shiftRight, Nat.zero_and, bne_self_eq_false, Bool.false_eq_true, false_or, List.mem_range]
          constructor
          · rintro ⟨j, hj, hmj, hfj⟩; exact ⟨⟨j, hj⟩, hmj, Fin.ext hfj⟩
          · rintro ⟨j, hmj, hfj⟩; exact ⟨j.val, j.isLt, hmj, congrArg Fin.val hfj⟩
        rw [hactB_bit]
        simp only [T', Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨i, hi, heq⟩
          by_cases hlt : i.val < 8
          · rw [he15_lt i hlt] at heq; have hv := congrArg (Fin.val : Fin 15 → ℕ) heq; dsimp at hv; omega
          · let j : Fin 7 := ⟨i.val - 8, by have := i.isLt; omega⟩
            rw [he15_ge i hlt] at heq
            have hi_eq : (⟨j.val + 8, by omega⟩ : Fin 15) = i := Fin.ext (by dsimp [j]; omega)
            refine ⟨j, (hmaskB_bit T j).mpr (hi_eq.symm ▸ hi), Fin.ext ?_⟩
            have hv := congrArg (Fin.val : Fin 15 → ℕ) heq
            dsimp only [j] at hv ⊢; omega
        · rintro ⟨j, hmj, rfl⟩
          refine ⟨⟨j.val + 8, by omega⟩, (hmaskB_bit T j).mp hmj, ?_⟩
          have hnot : ¬ (j.val + 8 < 8) := by omega
          rw [he15_ge ⟨j.val + 8, by omega⟩ hnot]
          apply Fin.ext; dsimp only; congr 1
    -- Step A: `maskV S < 255` (since `S.card = 7`, it cannot contain all 8 of `0..7`!).
    have hmaskV_lt255 : maskV S < 255 := by
      have hlt256 := hmaskV_lt S
      by_contra hge
      have h255 : maskV S = 255 := by omega
      have hall8 : ∀ v : Fin 8, (⟨v.val, by omega⟩ : Fin 15) ∈ S := fun v => by
        rw [← hmaskV_bit S v, h255]
        have : ∀ k : Fin 8, ((255 >>> k.val) &&& 1 != 0) = true := by decide
        exact this v
      have h8le : 8 ≤ S.card := by
        have hsub : (Finset.univ.image (fun v : Fin 8 => (⟨v.val, by omega⟩ : Fin 15))) ⊆ S := by
          intro i hi; rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩; exact hall8 v
        have hcard8 : (Finset.univ.image (fun v : Fin 8 => (⟨v.val, by omega⟩ : Fin 15))).card = 8 := by
          rw [Finset.card_image_of_injective Finset.univ (f := fun v : Fin 8 => (⟨v.val, by omega⟩ : Fin 15))
            (fun a b h => Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) h))]; simp
        exact hcard8 ▸ Finset.card_le_card hsub
      omega
    -- Apply `vWits[maskV S]` to bring `maskV` into `canonV[ci]`.
    have hvw := vWits_ok
    unfold checkVWits at hvw
    simp only [Bool.and_eq_true, beq_iff_eq] at hvw
    have hv_wit : let (m0, m1, m2, t, ci) := vWits.getD (maskV S) (0, 0, 0, 0, 0)
        isGL3 m0 m1 m2 = true ∧ t < 8 ∧ ci < 9 ∧
        actVmask m0 m1 m2 t (maskV S) = canonV.getD ci 0 := by
      have hzip := List.all_eq_true.mp hvw.2
      have hlt_len : maskV S < vWits.length := by rw [hvw.1]; exact hmaskV_lt255
      have hlen_z : (List.zipWith (fun m w =>
          let (m0, m1, m2, t, ci) := w
          isGL3 m0 m1 m2 && t < 8 && ci < 9 && actVmask m0 m1 m2 t m == canonV.getD ci 0)
          (List.range 255) vWits).length = 255 := by simp [hvw.1]
      have hget := hzip _ (List.getElem_mem (n := maskV S) (by rw [hlen_z]; exact hmaskV_lt255))
      simp only [id_eq, List.getElem_zipWith, List.getElem_range] at hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_len]
      simp only [Option.getD_some, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hget ⊢
      exact ⟨hget.1.1.1, hget.1.1.2, hget.1.2, hget.2⟩
    rcases hv_eq : vWits.getD (maskV S) (0, 0, 0, 0, 0) with ⟨m0, m1, m2, t, ci⟩
    rw [hv_eq] at hv_wit
    obtain ⟨w1, T1, a0_1, a1_1, hG1, hV1, _⟩ := htransport m0 m1 m2 t hv_wit.1 hv_wit.2.1 y S r0 r1 hinit
    rw [hv_wit.2.2.2] at hV1
    -- Step B: Compute `pop7 (maskB T1) = 7 - pop8 (canonV[ci])` and apply `ibWits_ci`!
    let pop8 (x : Nat) : Nat := (List.range 8).foldl (fun acc v => acc + ((x >>> v) &&& 1)) 0
    have hcard_split : pop8 (maskV T1) + pop7 (maskB T1) = T1.card := by
      have hfold_sum : ∀ (n : Nat) (f : Nat → Nat),
          (List.range n).foldl (fun acc x => acc + f x) 0 = ∑ i : Fin n, f i.val := by
        intro n f
        have h1 : ∀ (l : List Nat) (init : Nat), l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
          intro l; induction l with
          | nil => intro init; simp
          | cons a t ih => intro init; simp [ih, add_assoc]
        rw [h1, zero_add]
        induction n with
        | zero => simp
        | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp
      have hp8 : pop8 (maskV T1) = (Finset.univ.filter fun v : Fin 8 => (⟨v.val, by omega⟩ : Fin 15) ∈ T1).card := by
        dsimp only [pop8]; rw [hfold_sum 8]
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hlt2 : (maskV T1 >>> v.val) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by norm_num)
        by_cases hm : (⟨v.val, by omega⟩ : Fin 15) ∈ T1
        · have hb := (hmaskV_bit T1 v).mpr hm; simp only [bne_iff_ne, ne_eq] at hb; simp only [hm, ↓reduceIte]
          generalize (maskV T1 >>> v.val) &&& 1 = b at hlt2 hb ⊢; omega
        · have hb : ((maskV T1 >>> v.val) &&& 1 != 0) ≠ true := mt (hmaskV_bit T1 v).mp hm
          simp only [bne_iff_ne, ne_eq, not_not] at hb; simp only [hm, ↓reduceIte]
          generalize (maskV T1 >>> v.val) &&& 1 = b at hlt2 hb ⊢; omega
      have hp7 : pop7 (maskB T1) = (Finset.univ.filter fun j : Fin 7 => (⟨j.val + 8, by omega⟩ : Fin 15) ∈ T1).card := by
        dsimp only [pop7]; rw [hfold_sum 7]
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlt2 : (maskB T1 >>> j.val) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by norm_num)
        by_cases hm : (⟨j.val + 8, by omega⟩ : Fin 15) ∈ T1
        · have hb := (hmaskB_bit T1 j).mpr hm; simp only [bne_iff_ne, ne_eq] at hb; simp only [hm, ↓reduceIte]
          generalize (maskB T1 >>> j.val) &&& 1 = b at hlt2 hb ⊢; omega
        · have hb : ((maskB T1 >>> j.val) &&& 1 != 0) ≠ true := mt (hmaskB_bit T1 j).mp hm
          simp only [bne_iff_ne, ne_eq, not_not] at hb; simp only [hm, ↓reduceIte]
          generalize (maskB T1 >>> j.val) &&& 1 = b at hlt2 hb ⊢; omega
      rw [hp8, hp7]
      have hdisj : Disjoint (T1.filter fun i : Fin 15 => i.val < 8) (T1.filter fun i : Fin 15 => ¬ i.val < 8) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : T1 = (T1.filter fun i : Fin 15 => i.val < 8) ∪ (T1.filter fun i : Fin 15 => ¬ i.val < 8) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter]; by_cases hi : i.val < 8 <;> tauto
      have hc1 : (Finset.univ.filter fun v : Fin 8 => (⟨v.val, by omega⟩ : Fin 15) ∈ T1).card =
          (T1.filter fun i : Fin 15 => i.val < 8).card := by
        refine Finset.card_bij (fun v _ => ⟨v.val, by omega⟩)
          (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, v.isLt⟩)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) h))
          (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩, Fin.ext rfl⟩)
      have hc2 : (Finset.univ.filter fun j : Fin 7 => (⟨j.val + 8, by omega⟩ : Fin 15) ∈ T1).card =
          (T1.filter fun i : Fin 15 => ¬ i.val < 8).card := by
        refine Finset.card_bij (fun j _ => ⟨j.val + 8, by omega⟩)
          (fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, by dsimp; omega⟩)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun i hi => ⟨⟨i.val - 8, by have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hge := (Finset.mem_filter.mp hi).2
              have heq : (⟨i.val - 8 + 8, by have := i.isLt; omega⟩ : Fin 15) = i := Fin.ext (by dsimp; omega)
              rw [heq]; exact (Finset.mem_filter.mp hi).1⟩,
            Fin.ext (by dsimp; have := (Finset.mem_filter.mp hi).2; omega)⟩)
      rw [hc1, hc2, ← Finset.card_union_of_disjoint hdisj, ← hunion]
    have hib_ex : ∃ (n0 n1 n2 t2 ridx : Nat),
        isGL3 n0 n1 n2 = true ∧ t2 < 8 ∧ ridx < 26 ∧
        actVmask n0 n1 n2 t2 (maskV T1) = (reps26.getD ridx (0, 0, 0, [])).1 ∧
        actBmask n0 n1 n2 (maskB T1) = (reps26.getD ridx (0, 0, 0, [])).2.1 := by
      have hfrom_check : ∀ (k : Nat) (ws : List (Nat × Nat × Nat × Nat × Nat × Nat)),
          checkIBWits ci k ws = true → pop7 (maskB T1) = k →
          ∃ (n0 n1 n2 t2 ridx : Nat),
            isGL3 n0 n1 n2 = true ∧ t2 < 8 ∧ ridx < 26 ∧
            actVmask n0 n1 n2 t2 (maskV T1) = (reps26.getD ridx (0, 0, 0, [])).1 ∧
            actBmask n0 n1 n2 (maskB T1) = (reps26.getD ridx (0, 0, 0, [])).2.1 := by
        intro k ws hchk hk
        unfold checkIBWits at hchk
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        let bms := (List.range 128).filter (fun m => pop7 m == k)
        have hmem_bm : maskB T1 ∈ bms :=
          List.mem_filter.mpr ⟨List.mem_range.mpr (hmaskB_lt T1), beq_iff_eq.mpr hk⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_bm
        have hlen_z : (List.zipWith (fun bm w =>
            let (bm', n0, n1, n2, t2, ridx) := w
            let rep := reps26.getD ridx (0, 0, 0, [])
            bm == bm' && isGL3 n0 n1 n2 && t2 < 8 && ridx < 26 &&
            actVmask n0 n1 n2 t2 (canonV.getD ci 0) == rep.1 &&
            actBmask n0 n1 n2 bm == rep.2.1) bms ws).length = bms.length := by
          rw [List.length_zipWith, ← hchk.1, min_self]
        have hget := List.all_eq_true.mp hchk.2 _
          (List.getElem_mem (n := idx) (by rw [hlen_z]; exact hidx_lt))
        simp only [id_eq, List.getElem_zipWith] at hget
        rcases hw_eq : ws[idx]'(hchk.1 ▸ hidx_lt) with ⟨bm', n0, n1, n2, t2, ridx⟩
        rw [hw_eq, hidx_eq] at hget
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hget
        exact ⟨n0, n1, n2, t2, ridx, hget.1.1.1.1.2, hget.1.1.1.2, hget.1.1.2,
          hV1.symm ▸ hget.1.2, hget.2⟩
      have hci_lt : ci < 9 := hv_wit.2.2.1
      have hT1_card : T1.card = 7 := hG1.2.2.1
      have hpop : pop8 (canonV.getD ci 0) + pop7 (maskB T1) = 7 := by
        rw [← hV1, hcard_split, hT1_card]
      have : ci = 0 ∨ ci = 1 ∨ ci = 2 ∨ ci = 3 ∨ ci = 4 ∨ ci = 5 ∨ ci = 6 ∨ ci = 7 ∨ ci = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hfrom_check 7 ibWits_0 ibWits_0_ok (by have h0 := (by decide : pop8 (canonV.getD 0 0) = 0); omega)
      · exact hfrom_check 6 ibWits_1 ibWits_1_ok (by have h0 := (by decide : pop8 (canonV.getD 1 0) = 1); omega)
      · exact hfrom_check 5 ibWits_2 ibWits_2_ok (by have h0 := (by decide : pop8 (canonV.getD 2 0) = 2); omega)
      · exact hfrom_check 4 ibWits_3 ibWits_3_ok (by have h0 := (by decide : pop8 (canonV.getD 3 0) = 3); omega)
      · exact hfrom_check 3 ibWits_4 ibWits_4_ok (by have h0 := (by decide : pop8 (canonV.getD 4 0) = 4); omega)
      · exact hfrom_check 3 ibWits_5 ibWits_5_ok (by have h0 := (by decide : pop8 (canonV.getD 5 0) = 4); omega)
      · exact hfrom_check 2 ibWits_6 ibWits_6_ok (by have h0 := (by decide : pop8 (canonV.getD 6 0) = 5); omega)
      · exact hfrom_check 1 ibWits_7 ibWits_7_ok (by have h0 := (by decide : pop8 (canonV.getD 7 0) = 6); omega)
      · exact hfrom_check 0 ibWits_8 ibWits_8_ok (by have h0 := (by decide : pop8 (canonV.getD 8 0) = 7); omega)
    obtain ⟨n0, n1, n2, t2, ridx, hn_gl, ht2, hridx, hV2_eq, hB2_eq⟩ := hib_ex
    obtain ⟨w2, T2, a0_2, a1_2, hG2, hV2, hB2⟩ := htransport n0 n1 n2 t2 hn_gl ht2 w1 T1 a0_1 a1_1 hG1
    rw [hV2_eq] at hV2; rw [hB2_eq] at hB2
    rcases hG2 with ⟨hw2_ne, hw2_nn, hT2_card, hT2_zero, hT2_ind, ha2_nn, ha2_cut, ha2_ham, hdual2_neg⟩
    -- Now `(w2, T2)` matches `reps26[ridx] = (cv, bm, kind, vec)`!
    have hrep_len : reps26.length = 26 := by decide
    have hrep_mem : reps26.getD ridx (0, 0, 0, []) ∈ reps26 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem (by omega)
    have hrep_ok := List.all_eq_true.mp reps26_ok _ hrep_mem
    have hrep_ham := List.all_eq_true.mp reps26_hamming_ok _ hrep_mem
    have hrep_kind := reps26_kind_ok _ hrep_mem
    rcases hrep_eq : reps26.getD ridx (0, 0, 0, []) with ⟨cv, bm, kind, vec⟩
    rw [hrep_eq] at hV2 hB2 hrep_ok hrep_ham hrep_kind
    dsimp only at hV2 hB2 hrep_kind
    -- Identify `T2` with `maskToIdxs cv bm`.
    have hidxs_mem : ∀ i : Fin 15, i ∈ T2 ↔ i.val ∈ maskToIdxs cv bm := by
      intro i
      unfold maskToIdxs
      simp only [List.mem_append, List.mem_filter, List.mem_range, List.mem_map]
      by_cases hi : i.val < 8
      · rw [← hmaskV_bit T2 ⟨i.val, hi⟩, hV2]
        constructor
        · intro h; left; exact ⟨hi, h⟩
        · rintro (⟨_, h⟩ | ⟨j, ⟨_, _⟩, hj⟩)
          · exact h
          · omega
      · have hi_eq : (⟨(i.val - 8) + 8, by omega⟩ : Fin 15) = i := Fin.ext (by dsimp; omega)
        rw [← hi_eq, ← hmaskB_bit T2 ⟨i.val - 8, by omega⟩, hB2]
        constructor
        · intro h; right; exact ⟨i.val - 8, ⟨by omega, h⟩, by omega⟩
        · rintro (⟨h1, _⟩ | ⟨j, ⟨hj, h2⟩, hjeq⟩)
          · omega
          · have : j = i.val - 8 := by omega
            subst this; exact h2
    -- Case split on `kind = 0` (dependent rows), `kind = 1` (mixed-sign kernel), `kind = 2` (certified ray)!
    unfold checkRep26 at hrep_ok
    dsimp only at hrep_ok
    have hidxs_len : (maskToIdxs cv bm).length = 7 := by
      by_contra hne
      have : (maskToIdxs cv bm).length != 7 := bne_iff_ne.mpr hne
      simp [this] at hrep_ok
    simp only [hidxs_len, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hrep_ok
    have hidxs_lt15 : ∀ k ∈ maskToIdxs cv bm, k < 15 := by
      intro k hk; unfold maskToIdxs at hk
      simp only [List.mem_append, List.mem_filter, List.mem_range, List.mem_map] at hk
      rcases hk with ⟨h, _⟩ | ⟨j, ⟨h, _⟩, rfl⟩ <;> omega
    have hidxs_nodup : (maskToIdxs cv bm).Nodup := by
      unfold maskToIdxs
      refine List.Nodup.append ((List.nodup_range).filter _)
        (((List.nodup_range).filter _).map (fun a b h => by omega))
        (List.disjoint_iff_ne.mpr fun a ha b hb => by
          simp only [List.mem_filter, List.mem_range] at ha
          simp only [List.mem_map, List.mem_filter, List.mem_range] at hb
          rcases hb with ⟨j, _, rfl⟩; omega)
    -- 1-dimensionality of `ker(T2)`: any `u ∈ ker(T2)` is a scalar multiple of `w2`!
    have hker_1d : ∀ u : Fin 8 → ℝ, (∀ i ∈ T2, HallR.mulVec u i = 0) → ∃ c : ℝ, u = c • w2 := by
      intro u hu
      let A : Matrix T2 (Fin 8) ℝ := HallR.submatrix (fun i : T2 => i.1) id
      have hrkAT : Aᵀ.rank = 7 := by
        have hrange : LinearMap.range Aᵀ.mulVecLin = Submodule.span ℝ (Set.range (fun i : T2 => HallR i.1)) := by
          rw [Matrix.range_mulVecLin]; rfl
        unfold Matrix.rank
        rw [hrange, finrank_span_eq_card hT2_ind]
        simp [hT2_card]
      have hrkA : A.rank = 7 := by rw [← Matrix.rank_transpose]; exact hrkAT
      have hker_dim : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
        rw [Module.finrank_fin_fun] at hrn
        change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 8 at hrn
        omega
      have hw2_ker : w2 ∈ LinearMap.ker A.mulVecLin := by
        rw [LinearMap.mem_ker]; ext i; exact hT2_zero i.1 i.2
      have hu_ker : u ∈ LinearMap.ker A.mulVecLin := by
        rw [LinearMap.mem_ker]; ext i; exact hu i.1 i.2
      have hspan_eq : Submodule.span ℝ {w2} = LinearMap.ker A.mulVecLin :=
        Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw2_ker))
          (by rw [finrank_span_singleton hw2_ne, hker_dim])
      rw [← hspan_eq, Submodule.mem_span_singleton] at hu_ker
      rcases hu_ker with ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
    match kind with
    | 0 =>
      -- `vec` gives a nontrivial linear dependence among the 7 rows of `T2`, contradicting `hT2_ind`!
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, bne_iff_ne] at hrep_ok
      rcases hrep_ok with ⟨⟨hvec_len, ⟨x_nz, hx_mem, hx_ne⟩⟩, hall_c⟩
      obtain ⟨p0, hp0_lt, hp0_eq⟩ := List.mem_iff_getElem.mp hx_mem
      let idxs := maskToIdxs cv bm
      have hidxs_lt : ∀ k : Fin 7, k.val < idxs.length := fun k => by rw [show idxs = maskToIdxs cv bm from rfl, hidxs_len]; exact k.isLt
      let toT2 : Fin 7 → T2 := fun k =>
        ⟨⟨idxs[k.val]'(hidxs_lt k), hidxs_lt15 _ (List.getElem_mem _)⟩,
         (hidxs_mem _).mpr (List.getElem_mem _)⟩
      have htoT2_inj : Function.Injective toT2 := fun a b h => by
        have hv : idxs[a.val]'(hidxs_lt a) = idxs[b.val]'(hidxs_lt b) := congrArg (fun z : T2 => z.1.val) h
        have hfin : (⟨a.val, hidxs_lt a⟩ : Fin idxs.length) = ⟨b.val, hidxs_lt b⟩ :=
          (List.nodup_iff_injective_getElem.mp hidxs_nodup) hv
        exact Fin.ext (congrArg (Fin.val : Fin idxs.length → ℕ) hfin)
      let eIdx : Fin 7 ≃ T2 := Equiv.ofBijective toT2
        ((Fintype.bijective_iff_injective_and_card toT2).mpr ⟨htoT2_inj, by simp [hT2_card]⟩)
      --Wait: `eIdx` maps `Fin 7` bijectively to `T2` since both have cardinality 7!
      -- Use `hT2_ind` with `g (eIdx k) = (vec[k] : ℝ)`.
      have hsum_zero : ∑ i : T2, ((vec.getD (eIdx.symm i).val 0 : ℤ) : ℝ) • HallR i.1 = 0 := by
        ext v
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← Equiv.sum_comp eIdx]
        have hc0 := list_all_range' hall_c v.val v.isLt
        simp only [beq_iff_eq] at hc0
        have hzip_sum : ∀ (l1 : List ℤ) (l2 : List (List ℤ)), l1.length = l2.length →
            (List.zipWith (fun l row => l * row.getD v.val 0) l1 l2).foldl (· + ·) 0 =
            ∑ k : Fin l1.length, l1.getD k.val 0 * (l2.getD k.val []).getD v.val 0 := by
          intro l1 l2 hlen
          have hfold_add : ∀ (l : List ℤ) (init : ℤ), l.foldl (· + ·) init = init + l.sum := by
            intro l; induction l with
            | nil => intro init; simp
            | cons a t ih => intro init; simp [ih, add_assoc]
          rw [hfold_add, zero_add]
          induction l1 generalizing l2 with
          | nil => cases l2 <;> simp at hlen ⊢
          | cons a t ih =>
            cases l2 with
            | nil => simp at hlen
            | cons b u =>
              simp only [List.length_cons, Nat.succ.injEq] at hlen
              simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
                Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
              rw [ih u hlen]
        have hrows_len : (idxs.map fun i => Hall.getD i []).length = 7 := by simp [idxs, hidxs_len]
        have hsum_int : ∑ k : Fin 7, vec.getD k.val 0 * HallInt (eIdx k).1 v = 0 := by
          have hz := hzip_sum vec (idxs.map fun i => Hall.getD i []) (by rw [hvec_len, hrows_len])
          rw [hz] at hc0
          rw [← Equiv.sum_comp (finCongr hvec_len.symm)] at hc0
          calc ∑ k : Fin 7, vec.getD k.val 0 * HallInt (eIdx k).1 v
              = ∑ k : Fin 7, vec.getD (finCongr hvec_len.symm k).val 0 *
                  ((idxs.map fun i => Hall.getD i []).getD (finCongr hvec_len.symm k).val []).getD v.val 0 := by
                refine Finset.sum_congr rfl fun k _ => ?_
                have hget_row : (idxs.map fun i => Hall.getD i []).getD k.val [] = Hall.getD (eIdx k).1.val [] := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hrows_len]; exact k.isLt),
                      Option.getD_some, List.getElem_map]
                  dsimp only [eIdx, toT2, Equiv.ofBijective_apply]
                dsimp only [HallInt, finCongr, Equiv.coe_fn_mk]
                simp only [Fin.val_cast]
                rw [hget_row]
            _ = 0 := hc0
        have hsum_r : ∑ k : Fin 7, ((vec.getD k.val 0 : ℤ) : ℝ) * (HallInt (eIdx k).1 v : ℝ) = 0 := by
          exact_mod_cast hsum_int
        simpa [HallR, eIdx.symm_apply_apply] using hsum_r
      rw [linearIndependent_iff'] at hT2_ind
      have h0 := hT2_ind Finset.univ (fun i => ((vec.getD (eIdx.symm i).val 0 : ℤ) : ℝ)) hsum_zero
        (eIdx ⟨p0, hvec_len ▸ hp0_lt⟩) (Finset.mem_univ _)
      rw [eIdx.symm_apply_apply] at h0
      have hget_p0 : vec.getD p0 0 = x_nz := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp0_lt, Option.getD_some, hp0_eq]
      rw [hget_p0] at h0
      exact hx_ne (Int.cast_eq_zero.mp h0)
    | 1 =>
      -- `vec` is in `ker(T2)` and has both a positive and a negative entry, contradicting `w2 ≥ 0` + `hker_1d`!
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq, List.all_eq_true] at hrep_ok
      rcases hrep_ok with ⟨⟨⟨hvec_len, ⟨x_pos, hx_pmem, hx_pos⟩⟩, ⟨x_neg, hx_nmem, hx_neg⟩⟩, hall_dot⟩
      let u : Fin 8 → ℝ := fun v => (vec.getD v.val 0 : ℝ)
      have hu_ker : ∀ i ∈ T2, HallR.mulVec u i = 0 := by
        intro i hi
        have hi_mem : i.val ∈ maskToIdxs cv bm := (hidxs_mem i).mp hi
        have hdot := hall_dot (Hall.getD i.val []) (List.mem_map.mpr ⟨i.val, hi_mem, rfl⟩)
        have hdot_int : ∑ v : Fin 8, HallInt i v * vec.getD v.val 0 = 0 := by
          have hrow_len : (Hall.getD i.val []).length = 8 := Hall_row_len i
          have hfold_add : ∀ (l : List ℤ) (init : ℤ), l.foldl (· + ·) init = init + l.sum := by
            intro l; induction l with
            | nil => intro init; simp
            | cons a t ih => intro init; simp [ih, add_assoc]
          have hzip_sum : ∀ (l1 l2 : List ℤ), l1.length = l2.length →
              (List.zipWith (· * ·) l1 l2).foldl (· + ·) 0 =
              ∑ k : Fin l1.length, l1.getD k.val 0 * l2.getD k.val 0 := by
            intro l1 l2 hlen
            rw [hfold_add, zero_add]
            induction l1 generalizing l2 with
            | nil => cases l2 <;> simp at hlen ⊢
            | cons a t ih =>
              cases l2 with
              | nil => simp at hlen
              | cons b u' =>
                simp only [List.length_cons, Nat.succ.injEq] at hlen
                simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
                  Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
                rw [ih u' hlen]
          unfold dot8 at hdot
          rw [hzip_sum _ _ (by rw [hrow_len, hvec_len])] at hdot
          rw [← Equiv.sum_comp (finCongr hrow_len.symm)] at hdot
          simpa [HallInt, finCongr] using hdot
        have hdot_r : ∑ v : Fin 8, (HallInt i v : ℝ) * (vec.getD v.val 0 : ℝ) = 0 := by exact_mod_cast hdot_int
        exact hdot_r
      obtain ⟨c, hc⟩ := hker_1d u hu_ker
      obtain ⟨vp, hvp_lt, hvp_eq⟩ := List.mem_iff_getElem.mp hx_pmem
      obtain ⟨vn, hvn_lt, hvn_eq⟩ := List.mem_iff_getElem.mp hx_nmem
      have hup : 0 < u ⟨vp, hvec_len ▸ hvp_lt⟩ := by
        dsimp only [u]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvp_lt, Option.getD_some, hvp_eq]
        exact_mod_cast hx_pos
      have hun : u ⟨vn, hvec_len ▸ hvn_lt⟩ < 0 := by
        dsimp only [u]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvn_lt, Option.getD_some, hvn_eq]
        exact_mod_cast hx_neg
      have hcp : u ⟨vp, hvec_len ▸ hvp_lt⟩ = c * w2 ⟨vp, hvec_len ▸ hvp_lt⟩ := by rw [hc]; rfl
      have hcn : u ⟨vn, hvec_len ▸ hvn_lt⟩ = c * w2 ⟨vn, hvec_len ▸ hvn_lt⟩ := by rw [hc]; rfl
      have hwp := hw2_nn ⟨vp, hvec_len ▸ hvp_lt⟩
      have hwn := hw2_nn ⟨vn, hvec_len ▸ hvn_lt⟩
      by_cases hc0 : 0 ≤ c <;> nlinarith
    | k + 2 =>
      -- `kind = 2`: `vec ∈ ker(T2)`, `vec ≥ 0`, `vec ≠ 0`, `checkRayFacet vec = true`!
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrep_ok
      rcases hrep_ok with ⟨⟨hvec_len, hall_dot⟩, hray⟩
      let u : Fin 8 → ℝ := fun v => (vec.getD v.val 0 : ℝ)
      have hu_ker : ∀ i ∈ T2, HallR.mulVec u i = 0 := by
        intro i hi
        have hi_mem : i.val ∈ maskToIdxs cv bm := (hidxs_mem i).mp hi
        have hdot := hall_dot (Hall.getD i.val []) (List.mem_map.mpr ⟨i.val, hi_mem, rfl⟩)
        have hdot_int : ∑ v : Fin 8, HallInt i v * vec.getD v.val 0 = 0 := by
          have hrow_len : (Hall.getD i.val []).length = 8 := Hall_row_len i
          have hfold_add : ∀ (l : List ℤ) (init : ℤ), l.foldl (· + ·) init = init + l.sum := by
            intro l; induction l with
            | nil => intro init; simp
            | cons a t ih => intro init; simp [ih, add_assoc]
          have hzip_sum : ∀ (l1 l2 : List ℤ), l1.length = l2.length →
              (List.zipWith (· * ·) l1 l2).foldl (· + ·) 0 =
              ∑ k : Fin l1.length, l1.getD k.val 0 * l2.getD k.val 0 := by
            intro l1 l2 hlen
            rw [hfold_add, zero_add]
            induction l1 generalizing l2 with
            | nil => cases l2 <;> simp at hlen ⊢
            | cons a t ih =>
              cases l2 with
              | nil => simp at hlen
              | cons b u' =>
                simp only [List.length_cons, Nat.succ.injEq] at hlen
                simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
                  Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
                rw [ih u' hlen]
          unfold dot8 at hdot
          rw [hzip_sum _ _ (by rw [hrow_len, hvec_len])] at hdot
          rw [← Equiv.sum_comp (finCongr hrow_len.symm)] at hdot
          simpa [HallInt, finCongr] using hdot
        have hdot_r : ∑ v : Fin 8, (HallInt i v : ℝ) * (vec.getD v.val 0 : ℝ) = 0 := by exact_mod_cast hdot_int
        exact hdot_r
      unfold checkRayFacet at hray
      have hvec_nn : ∀ v : Fin 8, 0 ≤ vec.getD v.val 0 := by
        by_contra hnot; push_neg at hnot; rcases hnot with ⟨v, hv⟩
        have hvlt : v.val < vec.length := by rw [hvec_len]; exact v.isLt
        have hmem : vec.getD v.val 0 ∈ vec := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvlt, Option.getD_some]
          exact List.getElem_mem hvlt
        have hall_f : vec.all (· ≥ 0) = false := by
          rw [List.all_eq_false]
          refine ⟨vec.getD v.val 0, hmem, ?_⟩
          simp only [ge_iff_le, decide_eq_true_eq, not_le]
          exact hv
        simp [hvec_len, hall_f] at hray
      have hvec_pos : ∃ v : Fin 8, 0 < vec.getD v.val 0 := by
        by_contra hnot; push_neg at hnot
        have hany_f : vec.any (· > 0) = false := by
          rw [List.any_eq_false]; intro x hx
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
          have hk8 : k < 8 := by rw [← hvec_len]; exact hk
          have hle := hnot ⟨k, hk8⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hle
          simp; omega
        simp [hvec_len, hany_f] at hray
      obtain ⟨c, hc⟩ := hker_1d u hu_ker
      have hc_pos : 0 < c := by
        rcases hvec_pos with ⟨v, hv⟩
        have huv : 0 < u v := by dsimp only [u]; exact_mod_cast hv
        have heq : u v = c * w2 v := by rw [hc]; rfl
        have hwv : 0 ≤ w2 v := hw2_nn v
        nlinarith
      -- Therefore `dualVal a0_2 a1_2 u = c * dualVal a0_2 a1_2 w2 < 0`!
      have hdual_u_neg : dualVal a0_2 a1_2 u < 0 := by
        have hscale : dualVal a0_2 a1_2 (c • w2) = c * dualVal a0_2 a1_2 w2 := by
          have hz_c : ∀ j : Fin 7, zOf (c • w2) j = c * zOf w2 j := fun j => by
            simp only [zOf, Pi.smul_apply, smul_eq_mul]
            rw [mul_neg, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun v _ => by ring
          dsimp only [dualVal]
          simp_rw [hz_c]
          have h1 : ∀ j : Fin 7, (if c * zOf w2 j < 0 then -(c * zOf w2 j) else 0) =
              c * (if zOf w2 j < 0 then -zOf w2 j else 0) := fun j => by
            by_cases h : zOf w2 j < 0
            · rw [if_pos (mul_neg_of_pos_of_neg hc_pos h), if_pos h]; ring
            · rw [if_neg (not_lt.mpr (mul_nonneg (le_of_lt hc_pos) (not_lt.mp h))), if_neg h]; ring
          have h2 : ∀ j : Fin 7, (if 0 < c * zOf w2 j then c * zOf w2 j else 0) =
              c * (if 0 < zOf w2 j then zOf w2 j else 0) := fun j => by
            by_cases h : 0 < zOf w2 j
            · rw [if_pos (mul_pos hc_pos h), if_pos h]
            · rw [if_neg (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc_pos) (not_lt.mp h))), if_neg h]; ring
          simp_rw [h1, h2]
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [mul_sub, mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
          · congr 1; refine Finset.sum_congr rfl fun v _ => by ring
        rw [hc, hscale]; exact mul_neg_of_pos_of_neg hc_pos hdual2_neg
      -- Connect `zOf u j` and `rhs` to the integer `zList` and `rhsInt` in `checkRayFacet`.
      let zInt (j : Fin 7) : ℤ := -∑ v : Fin 8, W4Int v ⟨j.val + 1, by omega⟩ * vec.getD v.val 0
      let rhsInt : ℤ := (∑ j : Fin 7, if 0 < zInt j then zInt j else 0) -
        ∑ v : Fin 8, W4Int v 0 * vec.getD v.val 0
      have hz_cast : ∀ j : Fin 7, zOf u j = (zInt j : ℝ) := fun j => by
        dsimp only [zOf, zInt, u]; push_cast; rfl
      have hfold_int : ∀ (n : Nat) (f : Nat → ℤ),
          (List.range n).foldl (fun acc k => acc + f k) 0 = ∑ k : Fin n, f k.val := by
        intro n f
        have h1 : ∀ (l : List Nat) (init : ℤ), l.foldl (fun acc k => acc + f k) init = init + (l.map f).sum := by
          intro l; induction l with
          | nil => intro init; simp
          | cons a t ih => intro init; simp [ih, add_assoc]
        rw [h1, zero_add]
        induction n with
        | zero => simp
        | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp
      have hfold_sub_int : ∀ (n : Nat) (f : Nat → ℤ),
          (List.range n).foldl (fun acc k => acc - f k) 0 = -∑ k : Fin n, f k.val := by
        intro n f
        have h1 : ∀ (l : List Nat) (init : ℤ), l.foldl (fun acc k => acc - f k) init = init - (l.map f).sum := by
          intro l; induction l with
          | nil => intro init; simp
          | cons a t ih => intro init; simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring
        rw [h1, zero_sub]
        congr 1
        induction n with
        | zero => simp
        | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp
      let zList := (List.range 7).map (fun j =>
        (List.range 8).foldl (fun acc r => acc - (W4.getD r []).getD (j + 1) 0 * vec.getD r 0) 0)
      have hzList_get : ∀ j : Fin 7, zList.getD j.val 0 = zInt j := fun j => by
        dsimp only [zList, zInt]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
            List.getElem_map, List.getElem_range]
        exact hfold_sub_int 8 (fun r => (W4.getD r []).getD (j.val + 1) 0 * vec.getD r 0)
      have hrhs_eq :
          (zList.foldl (fun acc v => acc + if v > 0 then v else 0) 0 -
           (List.range 8).foldl (fun acc r => acc + (W4.getD r []).getD 0 0 * vec.getD r 0) 0) = rhsInt := by
        dsimp only [rhsInt]
        congr 1
        · have h1 : ∀ (l : List ℤ) (init : ℤ), l.foldl (fun acc v => acc + if v > 0 then v else 0) init =
              init + (l.map fun v => if v > 0 then v else 0).sum := by
            intro l; induction l with
            | nil => intro init; simp
            | cons a t ih => intro init; simp [ih, add_assoc]
          rw [h1, zero_add]
          have hlen : zList.length = 7 := by simp [zList]
          have h2 : ∀ (l : List ℤ), (l.map fun v => if v > 0 then v else 0).sum =
              ∑ k : Fin l.length, if 0 < l.getD k.val 0 then l.getD k.val 0 else 0 := by
            intro l; induction l with
            | nil => simp
            | cons a t ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
                Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, ih, gt_iff_lt]
          rw [h2 zList, ← Equiv.sum_comp (finCongr hlen)]
          refine Finset.sum_congr rfl fun j _ => ?_
          change (if 0 < zList.getD j.val 0 then zList.getD j.val 0 else 0) =
            if 0 < zInt j then zInt j else 0
          rw [hzList_get j]
        · exact hfold_int 8 (fun r => (W4.getD r []).getD 0 0 * vec.getD r 0)
      by_cases hrhs0 : rhsInt ≤ 0
      · -- `rhsInt ≤ 0` contradicts `dualVal a0_2 a1_2 u < 0` since `a0_2, a1_2 ≥ 0`!
        have hnn1 : 0 ≤ ∑ j : Fin 7, (if zOf u j < 0 then -zOf u j else 0) * a0_2 j :=
          Finset.sum_nonneg fun j _ => mul_nonneg (by split_ifs <;> linarith) (ha2_nn j).1
        have hnn2 : 0 ≤ ∑ j : Fin 7, (if 0 < zOf u j then zOf u j else 0) * a1_2 j :=
          Finset.sum_nonneg fun j _ => mul_nonneg (by split_ifs <;> linarith) (ha2_nn j).2
        have hrhs_le0 : ((∑ j : Fin 7, if 0 < zOf u j then zOf u j else 0) -
            ∑ v : Fin 8, (W4Int v 0 : ℝ) * u v) ≤ 0 := by
          have heq : ((∑ j : Fin 7, if 0 < zOf u j then zOf u j else 0) -
              ∑ v : Fin 8, (W4Int v 0 : ℝ) * u v) = (rhsInt : ℝ) := by
            dsimp only [rhsInt, u]; push_cast
            congr 1; refine Finset.sum_congr rfl fun j _ => by
              rw [hz_cast j]; by_cases hj : 0 < zInt j
              · rw [if_pos (Int.cast_pos.mpr hj), if_pos hj]
              · rw [if_neg (fun h => hj (Int.cast_pos.mp h)), if_neg hj]
          rw [heq]; exact_mod_cast hrhs0
        dsimp only [dualVal] at hdual_u_neg
        linarith
      · -- `rhsInt > 0`: extract common positive coefficient `g > 0` from `checkRayFacet`!
        push_neg at hrhs0
        have hpre : (vec.length != 8 || !vec.all (· ≥ 0) || !vec.any (· > 0)) = false := by
          have h1 : vec.all (· ≥ 0) = true := List.all_eq_true.mpr fun x hx => by
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
            have hk8 : k < 8 := by rw [← hvec_len]; exact hk
            have hnn := hvec_nn ⟨k, hk8⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hnn
            simp; omega
          have h2 : vec.any (· > 0) = true := List.any_eq_true.mpr (by
            rcases hvec_pos with ⟨v, hv⟩
            have hvlt : v.val < vec.length := by rw [hvec_len]; exact v.isLt
            refine ⟨vec.getD v.val 0, ?_, decide_eq_true hv⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvlt, Option.getD_some]
            exact List.getElem_mem hvlt)
          simp [hvec_len, h1, h2]
        simp only [hpre, Bool.false_eq_true, ↓reduceIte] at hray
        let c0 := zList.map fun v => if v < 0 then -v else 0
        let c1 := zList.map fun v => if v > 0 then v else 0
        let nz := (c0 ++ c1).filter (· > 0)
        have hray' : (if rhsInt ≤ 0 then true
          else match nz with
               | [] => false
               | g :: _ => nz.all (· == g) &&
                 ((rhsInt == g && (nz.length == 3 || nz.length == 4)) ||
                  (rhsInt == 3 * g && nz.length == 7))) = true := by
          rw [← hrhs_eq]; exact hray
        rw [if_neg (not_le.mpr hrhs0)] at hray'
        have hray := hray'
        cases hnz : nz with
        | nil => simp [hnz] at hray
        | cons g gs =>
          have hg_pos : 0 < g := by
            have hg_mem : g ∈ nz := by rw [hnz]; exact List.mem_cons_self
            exact of_decide_eq_true (List.mem_filter.mp hg_mem).2
          simp only [hnz, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hray
          have hall_g : ∀ x ∈ (c0 ++ c1), 0 < x → x = g := fun x hx hxp => by
            have hmem : x ∈ g :: gs := by rw [← hnz]; exact List.mem_filter.mpr ⟨hx, decide_eq_true hxp⟩
            exact beq_iff_eq.mp (List.all_eq_true.mp hray.1 x hmem)
          have hz_vals : ∀ j : Fin 7,
              (zInt j < 0 → -zInt j = g) ∧ (0 < zInt j → zInt j = g) := by
            intro j
            constructor
            · intro hlt
              have hm : -zInt j ∈ c0 := by
                rw [← hzList_get j]
                have hmem_z : zList.getD j.val 0 ∈ zList := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [zList]), Option.getD_some]
                  exact List.getElem_mem (by simp [zList])
                have hlt' : zList.getD j.val 0 < 0 := by rw [hzList_get j]; exact hlt
                exact List.mem_map.mpr ⟨zList.getD j.val 0, hmem_z, if_pos hlt'⟩
              exact hall_g _ (List.mem_append_left c1 hm) (by omega)
            · intro hgt
              have hm : zInt j ∈ c1 := by
                rw [← hzList_get j]
                have hmem_z : zList.getD j.val 0 ∈ zList := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [zList]), Option.getD_some]
                  exact List.getElem_mem (by simp [zList])
                have hgt' : 0 < zList.getD j.val 0 := by rw [hzList_get j]; exact hgt
                exact List.mem_map.mpr ⟨zList.getD j.val 0, hmem_z, if_pos hgt'⟩
              exact hall_g _ (List.mem_append_right c0 hm) hgt
          rcases hray.2 with ⟨hrhs_g, _⟩ | ⟨hrhs_3g, _⟩
          · -- Case `rhsInt = g`: hitting-set cut `S0 = {j | zInt j < 0}`, `S1 = {j | 0 < zInt j}`!
            let S0 : Finset (Fin 7) := Finset.univ.filter fun j => zInt j < 0
            let S1 : Finset (Fin 7) := Finset.univ.filter fun j => 0 < zInt j
            have hhit : ∀ v : Fin 8, (∃ j ∈ S0, cwBit v j = true) ∨ (∃ j ∈ S1, cwBit v j = false) := by
              intro v
              by_contra hno; push_neg at hno
              have h4 := hdual_cw u v
              have h4_nn : 0 ≤ 4 * u v := mul_nonneg (by norm_num) (by dsimp only [u]; exact_mod_cast hvec_nn v)
              dsimp only [dualVal] at h4
              have hs0 : ∑ j : Fin 7, (if zOf u j < 0 then -zOf u j else 0) * (if cwBit v j then (1 : ℝ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun j _ => ?_
                by_cases hlt : zInt j < 0
                · have hcf := hno.1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
                  have hcf' : cwBit v j = false := Bool.eq_false_iff.mpr hcf
                  simp [hcf']
                · rw [hz_cast j, if_neg (fun h => hlt (Int.cast_lt_zero.mp h)), zero_mul]
              have hs1 : ∑ j : Fin 7, (if 0 < zOf u j then zOf u j else 0) * (if cwBit v j then (0 : ℝ) else 1) = 0 := by
                refine Finset.sum_eq_zero fun j _ => ?_
                by_cases hgt : 0 < zInt j
                · have hct := hno.2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
                  have hct' : cwBit v j = true := Bool.eq_true_of_not_eq_false hct
                  simp [hct']
                · rw [hz_cast j, if_neg (fun h => hgt (Int.cast_pos.mp h)), zero_mul]
              have hrhs_r : ((∑ j : Fin 7, if 0 < zOf u j then zOf u j else 0) -
                  ∑ w : Fin 8, (W4Int w 0 : ℝ) * u w) = (g : ℝ) := by
                have : ((∑ j : Fin 7, if 0 < zOf u j then zOf u j else 0) -
                    ∑ w : Fin 8, (W4Int w 0 : ℝ) * u w) = (rhsInt : ℝ) := by
                  dsimp only [rhsInt, u]; push_cast
                  congr 1; refine Finset.sum_congr rfl fun j _ => by
                    rw [hz_cast j]; by_cases hj : 0 < zInt j
                    · rw [if_pos (Int.cast_pos.mpr hj), if_pos hj]
                    · rw [if_neg (fun h => hj (Int.cast_pos.mp h)), if_neg hj]
                rw [this, hrhs_g]
              have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
              linarith
            have hcut_ge := ha2_cut S0 S1 hhit
            have hdual_calc : dualVal a0_2 a1_2 u = (g : ℝ) * ((∑ j ∈ S0, a0_2 j + ∑ j ∈ S1, a1_2 j) - 1) := by
              dsimp only [dualVal]
              have hA : ∑ j : Fin 7, (if zOf u j < 0 then -zOf u j else 0) * a0_2 j = (g : ℝ) * ∑ j ∈ S0, a0_2 j := by
                rw [Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hz_cast j]
                by_cases hlt : zInt j < 0
                · have hlt' : (zInt j : ℝ) < 0 := by exact_mod_cast hlt
                  rw [if_pos hlt', if_pos hlt]; have := (hz_vals j).1 hlt; have : -(zInt j : ℝ) = (g : ℝ) := by exact_mod_cast this
                  rw [this]
                · have hlt' : ¬ ((zInt j : ℝ) < 0) := fun h => hlt (Int.cast_lt.mp h)
                  rw [if_neg hlt', if_neg hlt]; ring
              have hB : ∑ j : Fin 7, (if 0 < zOf u j then zOf u j else 0) * a1_2 j = (g : ℝ) * ∑ j ∈ S1, a1_2 j := by
                rw [Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hz_cast j]
                by_cases hgt : 0 < zInt j
                · have hgt' : 0 < (zInt j : ℝ) := by exact_mod_cast hgt
                  rw [if_pos hgt', if_pos hgt]; have := (hz_vals j).2 hgt; have : (zInt j : ℝ) = (g : ℝ) := by exact_mod_cast this
                  rw [this]
                · have hgt' : ¬ (0 < (zInt j : ℝ)) := fun h => hgt (Int.cast_pos.mp h)
                  rw [if_neg hgt', if_neg hgt]; ring
              have hrhs_r : ((∑ j : Fin 7, if 0 < zOf u j then zOf u j else 0) -
                  ∑ w : Fin 8, (W4Int w 0 : ℝ) * u w) = (g : ℝ) := by
                have : ((∑ j : Fin 7, if 0 < zOf u j then zOf u j else 0) -
                    ∑ w : Fin 8, (W4Int w 0 : ℝ) * u w) = (rhsInt : ℝ) := by
                  dsimp only [rhsInt, u]; push_cast
                  congr 1; refine Finset.sum_congr rfl fun j _ => by
                    rw [hz_cast j]; by_cases hj : 0 < zInt j
                    · rw [if_pos (Int.cast_pos.mpr hj), if_pos hj]
                    · rw [if_neg (fun h => hj (Int.cast_pos.mp h)), if_neg hj]
                rw [this, hrhs_g]
              rw [hA, hB, hrhs_r]; ring
            have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
            nlinarith
          · -- Case `rhsInt = 3 * g`: Hamming sum facet certified by `reps26_hamming_ok`!
            have hkind_eq2 : (k + 2 != 2) = false := by
              rcases hrep_kind with h | h | h
              · omega
              · omega
              · rw [h]; decide
            dsimp only at hrep_ham
            rw [hkind_eq2, if_neg Bool.false_ne_true] at hrep_ham
            obtain ⟨v_nat, hv_lt, hv_all⟩ := checkHamming_extract vec rhsInt g gs hrep_ham hrhs_eq hrhs0 hnz (by omega)
            let v : Fin 8 := ⟨v_nat, hv_lt⟩
            have hham_ge := ha2_ham v
            have hdual_calc : dualVal a0_2 a1_2 u =
                (g : ℝ) * ((∑ j : Fin 7, if cwBit v j then a0_2 j else a1_2 j) - 3) := by
              dsimp only [dualVal]
              have hAB : (∑ j : Fin 7, (if zOf u j < 0 then -zOf u j else 0) * a0_2 j +
                  ∑ j : Fin 7, (if 0 < zOf u j then zOf u j else 0) * a1_2 j) =
                  (g : ℝ) * ∑ j : Fin 7, if cwBit v j then a0_2 j else a1_2 j := by
                rw [← Finset.sum_add_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                have hj := hv_all j.val j.isLt
                have hc0_get : c0.getD j.val 0 = if zInt j < 0 then -zInt j else 0 := by
                  dsimp only [c0]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [zList]),
                      Option.getD_some, List.getElem_map]
                  have hz_el : zList[j.val]'(by simp [zList]) = zInt j := by
                    have := hzList_get j
                    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [zList]), Option.getD_some] at this
                  rw [hz_el]
                have hc1_get : c1.getD j.val 0 = if 0 < zInt j then zInt j else 0 := by
                  dsimp only [c1]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [zList]),
                      Option.getD_some, List.getElem_map]
                  have hz_el : zList[j.val]'(by simp [zList]) = zInt j := by
                    have := hzList_get j
                    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [zList]), Option.getD_some] at this
                  rw [hz_el]
                rw [hz_cast j]
                by_cases hcb : cwBit v j = true
                · have hmod_ne : pop3 (v_nat &&& (j.val + 1)) % 2 ≠ 0 := by
                    dsimp only [cwBit, v] at hcb; rw [beq_iff_eq] at hcb; omega
                  have hpair := hj.2 hmod_ne
                  rw [hc0_get, hc1_get] at hpair
                  rw [if_pos hcb]
                  have hlt : zInt j < 0 := by
                    by_contra hge; rw [if_neg hge] at hpair; omega
                  have hlt' : (zInt j : ℝ) < 0 := by exact_mod_cast hlt
                  have hnotgt' : ¬ (0 < (zInt j : ℝ)) := by linarith
                  rw [if_pos hlt] at hpair
                  rw [if_pos hlt', if_neg hnotgt']
                  have hg' : -(zInt j : ℝ) = (g : ℝ) := by exact_mod_cast hpair.1
                  rw [hg']; ring
                · have hcb_f : cwBit v j = false := Bool.eq_false_iff.mpr hcb
                  have hmod_eq : pop3 (v_nat &&& (j.val + 1)) % 2 = 0 := by
                    dsimp only [cwBit, v] at hcb_f; rw [beq_eq_false_iff_ne] at hcb_f
                    have : pop3 (v_nat &&& (j.val + 1)) % 2 < 2 := Nat.mod_lt _ (by norm_num)
                    omega
                  have hpair := hj.1 hmod_eq
                  rw [hc0_get, hc1_get] at hpair
                  rw [if_neg hcb]
                  have hgt : 0 < zInt j := by
                    by_contra hle; rw [if_neg hle] at hpair; omega
                  have hgt' : 0 < (zInt j : ℝ) := by exact_mod_cast hgt
                  have hnotlt' : ¬ ((zInt j : ℝ) < 0) := by linarith
                  rw [if_pos hgt] at hpair
                  rw [if_neg hnotlt', if_pos hgt']
                  have hg' : (zInt j : ℝ) = (g : ℝ) := by exact_mod_cast hpair.1
                  rw [hg']; ring
              have hrhs_r : ((∑ j : Fin 7, if 0 < zOf u j then zOf u j else 0) -
                  ∑ w : Fin 8, (W4Int w 0 : ℝ) * u w) = 3 * (g : ℝ) := by
                have : ((∑ j : Fin 7, if 0 < zOf u j then zOf u j else 0) -
                    ∑ w : Fin 8, (W4Int w 0 : ℝ) * u w) = (rhsInt : ℝ) := by
                  dsimp only [rhsInt, u]; push_cast
                  congr 1; refine Finset.sum_congr rfl fun j _ => by
                    rw [hz_cast j]; by_cases hj : 0 < zInt j
                    · rw [if_pos (Int.cast_pos.mpr hj), if_pos hj]
                    · rw [if_neg (fun h => hj (Int.cast_pos.mp h)), if_neg hj]
                rw [this, hrhs_3g]; push_cast; ring
              rw [hAB, hrhs_r]; ring
            have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
            nlinarith

/-! ### Section 4: Theorem 2(b) and Theorem 1(b)(v) -/

private def natToVec3 (n : Nat) : Fin 3 → ZMod 2 :=
  fun i => match i.val with
    | 0 => if (n &&& 1) != 0 then 1 else 0
    | 1 => if (n &&& 2) != 0 then 1 else 0
    | _ => if (n &&& 4) != 0 then 1 else 0

private def vec3ToNat (v : Fin 3 → ZMod 2) : Nat :=
  (v 0).val + 2 * (v 1).val + 4 * (v 2).val

private lemma vec3ToNat_lt (v : Fin 3 → ZMod 2) : vec3ToNat v < 8 := by
  unfold vec3ToNat
  have h0 := ZMod.val_lt (v 0); have h1 := ZMod.val_lt (v 1); have h2 := ZMod.val_lt (v 2); omega

private lemma natToVec3_vec3ToNat (v : Fin 3 → ZMod 2) : natToVec3 (vec3ToNat v) = v := by
  revert v; decide

private lemma vec3ToNat_natToVec3 (n : Fin 8) : vec3ToNat (natToVec3 n.val) = n.val := by
  revert n; decide

private lemma cwBit_eq_dot (v : Fin 8) (j : Fin 7) :
    (∑ i : Fin 3, natToVec3 v.val i * natToVec3 (j.val + 1) i = (1 : ZMod 2)) ↔ cwBit v j = true := by
  revert v j; decide

private lemma vec3ToNat_eq_zero_iff (v : Fin 3 → ZMod 2) : vec3ToNat v = 0 ↔ v = 0 := by
  revert v; decide

/-- Push a `w ∈ Δ_8` on `U_3` down to `inst.P_bin` for any binary `(d = 3, N = 1)` instance. -/
private lemma mem_P_bin_of_u3_weights {M K : ℕ} (inst : VLSAInstance (ZMod 2) M 1 K)
    (H : AdaptedBasis inst 3) (R : Fin K → ℝ)
    (hR_nn : ∀ k, 0 ≤ R k)
    (hR_star : ∀ k, H.H1 k 0 = 1 → H.H2 k = 0 → 1 ≤ R k)
    (w : Fin 8 → ℝ) (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : ∑ v, w v = 1)
    (hdom : ∀ k : Fin K, ∀ hk : H.H2 k ≠ 0,
      let j : Fin 7 := ⟨vec3ToNat (H.H2 k) - 1, by
        have hlt := vec3ToNat_lt (H.H2 k)
        have hne : vec3ToNat (H.H2 k) ≠ 0 := mt (vec3ToNat_eq_zero_iff _).mp hk
        omega⟩
      (if H.H1 k 0 = 0 then ∑ v : Fin 8, if cwBit v j then w v else 0
       else ∑ v : Fin 8, if cwBit v j then 0 else w v) ≤ R k) :
    R ∈ inst.P_bin := by
  classical
  let cw (v : Fin 8) : Fin K → ZMod 2 :=
    H.H1.mulVec (fun _ => 1) + H.H2.mulVec (natToVec3 v.val)
  let supp (v : Fin 8) : Finset (Fin K) := Finset.univ.filter fun k => cw v k ≠ 0
  have hrho : ∀ v : Fin 8, inst.rho (supp v) = 1 := by
    intro v
    let Hc : Matrix (Fin K) (Fin 1) (ZMod 2) := fun k _ => cw v k
    have hcF : inst.F.mulVec (cw v) = 0 := by
      dsimp only [cw]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, H.FH1, H.FH2,
        Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero]
    have hcG : inst.G.mulVec (cw v) = fun _ => 1 := by
      dsimp only [cw]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, H.GH1, H.GH2,
        Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
    exact rho_eq_N_of_supported_right_inv inst (supp v) Hc
      (by ext i j; fin_cases j; change (inst.F.mulVec (cw v)) i = 0; rw [hcF]; rfl)
      (by ext i j; fin_cases i; fin_cases j; change (inst.G.mulVec (cw v)) 0 = 1; rw [hcG])
      (fun k hk _ => by change cw v k = 0; simpa [supp] using hk)
  refine ⟨∑ v : Fin 8, w v • VLSAInstance.indicatorVec (supp v),
    (convex_convexHull ℝ _).sum_mem (fun v _ => hw_nn v) hw_sum
      (fun v _ => subset_convexHull ℝ _ ⟨supp v, hrho v, rfl⟩),
    fun k => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, VLSAInstance.indicatorVec]
  by_cases hH2 : H.H2 k = 0
  · by_cases hH1 : H.H1 k 0 = 0
    · have hzero : ∀ v : Fin 8, cw v k = 0 := fun v => by
        simp [cw, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hH1, hH2]
      have hsum0 : ∑ v : Fin 8, w v * (if k ∈ supp v then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun v _ => by simp [supp, hzero v]
      rw [hsum0]; exact hR_nn k
    · have h1 : H.H1 k 0 = 1 := by
        have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
        exact this _ hH1
      have hle1 : ∑ v : Fin 8, w v * (if k ∈ supp v then (1 : ℝ) else 0) ≤ 1 := by
        calc ∑ v : Fin 8, w v * (if k ∈ supp v then (1 : ℝ) else 0)
            ≤ ∑ v : Fin 8, w v := Finset.sum_le_sum fun v _ => by split_ifs <;> linarith [hw_nn v]
          _ = 1 := hw_sum
      exact hle1.trans (hR_star k h1 hH2)
  · have hne0 : vec3ToNat (H.H2 k) ≠ 0 := mt (vec3ToNat_eq_zero_iff _).mp hH2
    let j : Fin 7 := ⟨vec3ToNat (H.H2 k) - 1, by have := vec3ToNat_lt (H.H2 k); omega⟩
    have hj_vec : natToVec3 (j.val + 1) = H.H2 k := by
      have : j.val + 1 = vec3ToNat (H.H2 k) := by dsimp [j]; omega
      rw [this, natToVec3_vec3ToNat]
    have hcw_val : ∀ v : Fin 8, cw v k = H.H1 k 0 + (if cwBit v j then (1 : ZMod 2) else 0) := by
      intro v
      have hdot : ∑ i : Fin 3, H.H2 k i * natToVec3 v.val i = if cwBit v j then 1 else 0 := by
        rw [← hj_vec]
        have hcomm : ∑ i : Fin 3, natToVec3 (j.val + 1) i * natToVec3 v.val i =
            ∑ i : Fin 3, natToVec3 v.val i * natToVec3 (j.val + 1) i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hcomm]
        by_cases hcb : cwBit v j = true
        · rw [if_pos hcb]; exact (cwBit_eq_dot v j).mpr hcb
        · rw [if_neg hcb]
          have hne1 : ∑ i : Fin 3, natToVec3 v.val i * natToVec3 (j.val + 1) i ≠ 1 :=
            mt (cwBit_eq_dot v j).mp hcb
          have : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
          exact this _ hne1
      simp only [cw, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, mul_one, hdot]
    have hdom_k := hdom k hH2
    by_cases hH1 : H.H1 k 0 = 0
    · simp only [hH1, ↓reduceIte] at hdom_k
      have heq : ∑ v : Fin 8, w v * (if k ∈ supp v then (1 : ℝ) else 0) =
          ∑ v : Fin 8, if cwBit v j then w v else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, hcw_val v, hH1, zero_add]
        by_cases hcb : cwBit v j = true <;> simp [hcb]
      rw [heq]; exact hdom_k
    · have h1 : H.H1 k 0 = 1 := by
        have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
        exact this _ hH1
      simp only [hH1, ↓reduceIte] at hdom_k
      have heq : ∑ v : Fin 8, w v * (if k ∈ supp v then (1 : ℝ) else 0) =
          ∑ v : Fin 8, if cwBit v j then 0 else w v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, hcw_val v, h1]
        by_cases hcb : cwBit v j = true
        · simp only [hcb, ↓reduceIte]; rw [CharTwo.add_self_eq_zero]; simp
        · simp [hcb]
      rw [heq]; exact hdom_k

/-- **Theorem 2(b), Part 1 — Universal Binary `(d ≤ 3, N = 1)` Linear Collapse:**
For every binary instance `(F, G)` over `𝔽₂` with `N = 1` and codimension `d ≤ 3`,
`R_lin(F, G) = P_bin(F, G)`. -/
theorem thm_binary_msz_b_linear {M K d : ℕ} (hd : d ≤ 3)
    (inst : VLSAInstance (ZMod 2) M 1 K) (H : AdaptedBasis inst d) :
    inst.R_lin = inst.P_bin := by
  classical
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl
  · exact (thm_collapse_d0 inst H).2.1
  · exact (thm_collapse_a_ii_d1 inst H).1
  · exact (thm_collapse_b_iv_N1 inst H).2.1
  · apply Set.Subset.antisymm _ (P_bin_sub_R_lin inst)
    rw [prop_foundations_d_pencil inst H]
    refine closure_minimal ?_ (P_bin_isClosed_and_convex inst).1
    rintro R ⟨h, ⟨L, hL, A, hh⟩, hle⟩
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    let A' : Fin 3 → Matrix (Fin L) (Fin L) (ZMod 2) := fun i l l' => A i l (0, l')
    let M0 (j : Fin 7) : Matrix (Fin L) (Fin L) (ZMod 2) :=
      ∑ i : Fin 3, natToVec3 (j.val + 1) i • A' i
    let M1 (j : Fin 7) : Matrix (Fin L) (Fin L) (ZMod 2) :=
      (1 : Matrix (Fin L) (Fin L) (ZMod 2)) + M0 j
    let r0 (j : Fin 7) : ℝ := ((M0 j).rank : ℝ) / (L : ℝ)
    let r1 (j : Fin 7) : ℝ := ((M1 j).rank : ℝ) / (L : ℝ)
    have hrk_add : ∀ P Q : Matrix (Fin L) (Fin L) (ZMod 2), (P + Q).rank ≤ P.rank + Q.rank := by
      intro P Q
      have hsub : LinearMap.range (P + Q).mulVecLin ≤
          LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin := by
        rintro y ⟨x, rfl⟩
        change (P + Q).mulVec x ∈ _
        rw [Matrix.add_mulVec]
        exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range P.mulVecLin) (LinearMap.range Q.mulVecLin)
      have hmono := Submodule.finrank_mono hsub
      unfold Matrix.rank; omega
    have hrk_sum : ∀ {n : ℕ} (s : Finset (Fin n)) (P : Fin n → Matrix (Fin L) (Fin L) (ZMod 2)),
        (∑ i ∈ s, P i).rank ≤ ∑ i ∈ s, (P i).rank := by
      intro n s P
      induction s using Finset.induction_on with
      | empty =>
        have h0 : LinearMap.range (0 : Matrix (Fin L) (Fin L) (ZMod 2)).mulVecLin = ⊥ := by
          rw [eq_bot_iff]; rintro _ ⟨x, rfl⟩; simp
        simp only [Finset.sum_empty]; unfold Matrix.rank; rw [h0, finrank_bot]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (hrk_add _ _).trans (Nat.add_le_add_left ih _)
    have hrk_one : (1 : Matrix (Fin L) (Fin L) (ZMod 2)).rank = L := by
      have htop : LinearMap.range (1 : Matrix (Fin L) (Fin L) (ZMod 2)).mulVecLin = ⊤ := by
        rw [eq_top_iff]; intro y _; exact ⟨y, by simp⟩
      unfold Matrix.rank; rw [htop, finrank_top, Module.finrank_fin_fun]
    -- Check the 4 hypotheses of `u3_facets_mem_P_bin` for `(r0, r1)`!
    have hr_nn : ∀ j : Fin 7, 0 ≤ r0 j ∧ 0 ≤ r1 j := fun j =>
      ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hL_pos),
       div_nonneg (Nat.cast_nonneg _) (le_of_lt hL_pos)⟩
    have hpair : ∀ j : Fin 7, 1 ≤ r0 j + r1 j := by
      intro j
      dsimp only [r0, r1]; rw [← add_div, one_le_div hL_pos]
      have h1 : (1 : Matrix (Fin L) (Fin L) (ZMod 2)) = M0 j + M1 j := by
        dsimp only [M1]; ext a b
        simp only [Matrix.add_apply]
        rw [add_comm ((1 : Matrix (Fin L) (Fin L) (ZMod 2)) a b), ← add_assoc,
          CharTwo.add_self_eq_zero, zero_add]
      have hrk : L ≤ (M0 j).rank + (M1 j).rank := by
        calc L = (1 : Matrix (Fin L) (Fin L) (ZMod 2)).rank := hrk_one.symm
          _ = (M0 j + M1 j).rank := by rw [h1]
          _ ≤ (M0 j).rank + (M1 j).rank := hrk_add (M0 j) (M1 j)
      exact_mod_cast hrk
    have hcut : ∀ (S0 S1 : Finset (Fin 7)),
        (∀ v : Fin 8, (∃ j ∈ S0, cwBit v j = true) ∨ (∃ j ∈ S1, cwBit v j = false)) →
        1 ≤ ∑ j ∈ S0, r0 j + ∑ j ∈ S1, r1 j := by
      intro S0 S1 hhit
      -- Every `(1, v) ∈ 𝔽₂⁴` is nonzero on at least one row of `S0 ∪ S1`, so `e₀ ∈ span(rows)`.
      let row0 (j : Fin 7) : Fin 4 → ZMod 2 := fun i => Fin.cases (0 : ZMod 2) (natToVec3 (j.val + 1)) i
      let row1 (j : Fin 7) : Fin 4 → ZMod 2 := fun i => Fin.cases (1 : ZMod 2) (natToVec3 (j.val + 1)) i
      let e0 : Fin 4 → ZMod 2 := fun i => if i = 0 then 1 else 0
      let Uspan : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
        Submodule.span (ZMod 2) ((row0 '' (S0 : Set (Fin 7))) ∪ (row1 '' (S1 : Set (Fin 7))))
      have he0_mem : e0 ∈ Uspan := by
        by_contra hnot
        -- Extend `Uspan` to a hyperplane `W` not containing `e0`, i.e., a linear functional `φ` vanishing on `Uspan` with `φ e0 = 1`.
        have hind : ¬ (Submodule.span (ZMod 2) {e0} ≤ Uspan) := fun h =>
          hnot (h (Submodule.subset_span (Set.mem_singleton e0)))
        obtain ⟨φ, hφ_ker, hφ_e0⟩ : ∃ φ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2,
            (∀ u ∈ Uspan, φ u = 0) ∧ φ e0 = 1 := by
          obtain ⟨φ, hφ_ne⟩ := Submodule.exists_le_ker_of_notMem hnot
          have h1 : φ e0 = 1 := by
            have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
            exact this _ hφ_ne.1
          exact ⟨φ, fun u hu => LinearMap.mem_ker.mp (hφ_ne.2 hu), h1⟩
        let v3 : Fin 3 → ZMod 2 := fun i => φ (Pi.single i.succ 1)
        let v : Fin 8 := ⟨vec3ToNat v3, vec3ToNat_lt v3⟩
        have hv_eq : natToVec3 v.val = v3 := natToVec3_vec3ToNat v3
        have hφ_eval : ∀ w : Fin 4 → ZMod 2, φ w = w 0 + ∑ i : Fin 3, w i.succ * v3 i := by
          intro w
          have hw : w = w 0 • e0 + ∑ i : Fin 3, w i.succ • Pi.single i.succ (1 : ZMod 2) := by
            ext k; cases k using Fin.cases with
            | zero => simp [e0, Finset.sum_apply, Pi.single_apply]
            | succ i => simp [e0, Finset.sum_apply, Pi.single_apply, Fin.succ_ne_zero]
          conv_lhs => rw [hw]
          rw [map_add, map_smul, hφ_e0, smul_eq_mul, mul_one, map_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
        rcases hhit v with ⟨j, hj, hcw⟩ | ⟨j, hj, hcw⟩
        · have h0 := hφ_ker (row0 j) (Submodule.subset_span (Or.inl ⟨j, hj, rfl⟩))
          rw [hφ_eval] at h0
          simp only [row0, Fin.cases_zero, Fin.cases_succ, zero_add] at h0
          have h1 := (cwBit_eq_dot v j).mpr hcw
          rw [hv_eq] at h1
          have hcomm : ∑ i : Fin 3, v3 i * natToVec3 (j.val + 1) i =
              ∑ i : Fin 3, natToVec3 (j.val + 1) i * v3 i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [hcomm, h0] at h1; exact zero_ne_one h1
        · have h0 := hφ_ker (row1 j) (Submodule.subset_span (Or.inr ⟨j, hj, rfl⟩))
          rw [hφ_eval] at h0
          simp only [row1, Fin.cases_zero, Fin.cases_succ] at h0
          have hne1 : ∑ i : Fin 3, natToVec3 v.val i * natToVec3 (j.val + 1) i ≠ 1 := by
            intro h1; rw [(cwBit_eq_dot v j).mp h1] at hcw; exact Bool.noConfusion hcw
          rw [hv_eq] at hne1
          have hcomm : ∑ i : Fin 3, v3 i * natToVec3 (j.val + 1) i =
              ∑ i : Fin 3, natToVec3 (j.val + 1) i * v3 i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
          have h0' : ∑ i : Fin 3, natToVec3 (j.val + 1) i * v3 i = 1 := by
            have : ∀ x : ZMod 2, (1 : ZMod 2) + x = 0 → x = 1 := by decide
            exact this _ h0
          exact hne1 (hcomm.trans h0')
      -- Express `e0` as a `ZMod 2`-linear combination of `row0` (`S0`) and `row1` (`S1`).
      have hcomb : ∃ (c0 : Fin 7 → ZMod 2) (c1 : Fin 7 → ZMod 2),
          ∑ j ∈ S0, c0 j • row0 j + ∑ j ∈ S1, c1 j • row1 j = e0 := by
        have hspan_eq : Uspan = Submodule.span (ZMod 2) (row0 '' (S0 : Set (Fin 7))) ⊔
            Submodule.span (ZMod 2) (row1 '' (S1 : Set (Fin 7))) := Submodule.span_union _ _
        rw [hspan_eq, Submodule.mem_sup] at he0_mem
        rcases he0_mem with ⟨u0, hu0, u1, hu1, hu_eq⟩
        rw [Finsupp.mem_span_image_iff_linearCombination] at hu0 hu1
        rcases hu0 with ⟨f0, hf0_supp, rfl⟩
        rcases hu1 with ⟨f1, hf1_supp, rfl⟩
        refine ⟨fun j => f0 j, fun j => f1 j, ?_⟩
        rw [← hu_eq]
        congr 1
        · rw [Finsupp.linearCombination_apply, Finsupp.sum]
          exact (Finset.sum_subset (fun j hj => hf0_supp hj)
            (fun j _ hj => by simp [Finsupp.notMem_support_iff.mp hj])).symm
        · rw [Finsupp.linearCombination_apply, Finsupp.sum]
          exact (Finset.sum_subset (fun j hj => hf1_supp hj)
            (fun j _ hj => by simp [Finsupp.notMem_support_iff.mp hj])).symm
      obtain ⟨c0, c1, hce0⟩ := hcomb
      have hI_comb : ∑ j ∈ S0, c0 j • M0 j + ∑ j ∈ S1, c1 j • M1 j = (1 : Matrix (Fin L) (Fin L) (ZMod 2)) := by
        have h0 := congrFun hce0 0
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row0, row1, e0,
          Fin.cases_zero, mul_zero, Finset.sum_const_zero, zero_add, mul_one, ↓reduceIte] at h0
        have hi : ∀ i : Fin 3, ∑ j ∈ S0, c0 j * natToVec3 (j.val + 1) i +
            ∑ j ∈ S1, c1 j * natToVec3 (j.val + 1) i = 0 := fun i => by
          have h := congrFun hce0 i.succ
          simpa [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row0, row1, e0,
            Fin.cases_succ, Fin.succ_ne_zero] using h
        dsimp only [M1, M0]
        simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
        rw [← Finset.sum_smul, h0, one_smul]
        have hrest : ∑ j ∈ S0, ∑ i : Fin 3, (c0 j * natToVec3 (j.val + 1) i) • A' i +
            ∑ j ∈ S1, ∑ i : Fin 3, (c1 j * natToVec3 (j.val + 1) i) • A' i = 0 := by
          rw [Finset.sum_comm, Finset.sum_comm (s := S1), ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← Finset.sum_smul, ← Finset.sum_smul, ← add_smul, hi i, zero_smul]
        calc ∑ j ∈ S0, ∑ i : Fin 3, (c0 j * natToVec3 (j.val + 1) i) • A' i +
              ((1 : Matrix (Fin L) (Fin L) (ZMod 2)) +
               ∑ j ∈ S1, ∑ i : Fin 3, (c1 j * natToVec3 (j.val + 1) i) • A' i)
            = 1 + (∑ j ∈ S0, ∑ i : Fin 3, (c0 j * natToVec3 (j.val + 1) i) • A' i +
               ∑ j ∈ S1, ∑ i : Fin 3, (c1 j * natToVec3 (j.val + 1) i) • A' i) := by abel
          _ = 1 := by rw [hrest, add_zero]
      have hrk_smul : ∀ (c : ZMod 2) (P : Matrix (Fin L) (Fin L) (ZMod 2)), (c • P).rank ≤ P.rank := fun c P => by
        by_cases hc : c = 0
        · subst hc
          have h0 : LinearMap.range (0 : Matrix (Fin L) (Fin L) (ZMod 2)).mulVecLin = ⊥ := by
            rw [eq_bot_iff]; rintro _ ⟨x, rfl⟩; simp
          rw [zero_smul]; unfold Matrix.rank; rw [h0, finrank_bot]; exact Nat.zero_le _
        · have hc1 : c = 1 := by
            have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
            exact this c hc
          subst hc1; simp
      have hL_le : L ≤ ∑ j ∈ S0, (M0 j).rank + ∑ j ∈ S1, (M1 j).rank := by
        calc L = (1 : Matrix (Fin L) (Fin L) (ZMod 2)).rank := hrk_one.symm
          _ = (∑ j ∈ S0, c0 j • M0 j + ∑ j ∈ S1, c1 j • M1 j).rank := by rw [← hI_comb]
          _ ≤ (∑ j ∈ S0, c0 j • M0 j).rank + (∑ j ∈ S1, c1 j • M1 j).rank := hrk_add _ _
          _ ≤ ∑ j ∈ S0, (c0 j • M0 j).rank + ∑ j ∈ S1, (c1 j • M1 j).rank :=
              Nat.add_le_add (hrk_sum _ _) (hrk_sum _ _)
          _ ≤ ∑ j ∈ S0, (M0 j).rank + ∑ j ∈ S1, (M1 j).rank :=
              Nat.add_le_add (Finset.sum_le_sum fun j _ => hrk_smul _ _)
                (Finset.sum_le_sum fun j _ => hrk_smul _ _)
      dsimp only [r0, r1]
      rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, one_le_div hL_pos]
      exact_mod_cast hL_le
    have hham : ∀ v : Fin 8, 3 ≤ ∑ j : Fin 7, if cwBit v j then r0 j else r1 j := by
      intro v
      let A'' : Fin 3 → Matrix (Fin L) (Fin L) (ZMod 2) := fun i =>
        A' i + natToVec3 v.val i • (1 : Matrix (Fin L) (Fin L) (ZMod 2))
      have hmsz := rmStar1_rank_sum_ge (d := 3) (by norm_num) A''
      have hbij : ∑ b ∈ (Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0,
          ((1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ i : Fin 3, b i • A'' i).rank =
          ∑ j : Fin 7, if cwBit v j then (M0 j).rank else (M1 j).rank := by
        refine Finset.sum_bij (fun b _ => ⟨vec3ToNat b - 1, by
            have := vec3ToNat_lt b
            have hne : vec3ToNat b ≠ 0 := mt (vec3ToNat_eq_zero_iff b).mp (Finset.mem_erase.mp ‹_›).1
            omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun b₁ hb₁ b₂ hb₂ heq => by
            have hn1 : vec3ToNat b₁ ≠ 0 := mt (vec3ToNat_eq_zero_iff b₁).mp (Finset.mem_erase.mp hb₁).1
            have hn2 : vec3ToNat b₂ ≠ 0 := mt (vec3ToNat_eq_zero_iff b₂).mp (Finset.mem_erase.mp hb₂).1
            have hv := congrArg Fin.val heq; dsimp at hv
            have hveq : vec3ToNat b₁ = vec3ToNat b₂ := by omega
            rw [← natToVec3_vec3ToNat b₁, ← natToVec3_vec3ToNat b₂, hveq])
          (fun j _ => ⟨natToVec3 (j.val + 1),
            Finset.mem_erase.mpr ⟨mt (vec3ToNat_eq_zero_iff _).mpr (by
              have := vec3ToNat_natToVec3 ⟨j.val + 1, by omega⟩; dsimp at this; omega), Finset.mem_univ _⟩,
            Fin.ext (by
              have := vec3ToNat_natToVec3 ⟨j.val + 1, by omega⟩
              simp only [Fin.val_mk] at this ⊢; omega)⟩)
          (fun b hb => by
            let j : Fin 7 := ⟨vec3ToNat b - 1, by
              have := vec3ToNat_lt b
              have hne : vec3ToNat b ≠ 0 := mt (vec3ToNat_eq_zero_iff b).mp (Finset.mem_erase.mp hb).1
              omega⟩
            have hjb : natToVec3 (j.val + 1) = b := by
              have hne : vec3ToNat b ≠ 0 := mt (vec3ToNat_eq_zero_iff b).mp (Finset.mem_erase.mp hb).1
              have : j.val + 1 = vec3ToNat b := by dsimp [j]; omega
              rw [this, natToVec3_vec3ToNat]
            have hmat : (1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ i : Fin 3, b i • A'' i =
                if cwBit v j then M0 j else M1 j := by
              dsimp only [A'', M1, M0]
              simp_rw [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, hjb]
              have hdot : ∑ i : Fin 3, b i * natToVec3 v.val i = if cwBit v j then 1 else 0 := by
                have hcomm : ∑ i : Fin 3, b i * natToVec3 v.val i =
                    ∑ i : Fin 3, natToVec3 v.val i * natToVec3 (j.val + 1) i := by
                  rw [hjb]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
                rw [hcomm]
                by_cases hcb : cwBit v j = true
                · rw [if_pos hcb]; exact (cwBit_eq_dot v j).mpr hcb
                · rw [if_neg hcb]
                  have hne1 : ∑ i : Fin 3, natToVec3 v.val i * natToVec3 (j.val + 1) i ≠ 1 :=
                    mt (cwBit_eq_dot v j).mp hcb
                  have : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
                  exact this _ hne1
              rw [hdot]
              by_cases hcb : cwBit v j = true
              · simp only [hcb, ↓reduceIte, one_smul]
                ext a c
                simp only [Matrix.add_apply]
                rw [add_comm ((∑ x, b x • A' x) a c), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
              · simp [hcb]
            rw [hmat]; split_ifs <;> rfl)
      rw [hbij] at hmsz
      have hcast : (3 * L : ℝ) ≤ ∑ j : Fin 7, (if cwBit v j then ((M0 j).rank : ℝ) else ((M1 j).rank : ℝ)) := by
        have hnat : 3 * L ≤ ∑ j : Fin 7, if cwBit v j then (M0 j).rank else (M1 j).rank := by
          simpa using hmsz
        have h1 : ((3 * L : ℕ) : ℝ) ≤ ((∑ j : Fin 7, if cwBit v j then (M0 j).rank else (M1 j).rank : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        push_cast at h1
        refine h1.trans (le_of_eq (Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl))
      have hsum_eq : ∑ j : Fin 7, (if cwBit v j then r0 j else r1 j) =
          (∑ j : Fin 7, if cwBit v j then ((M0 j).rank : ℝ) else ((M1 j).rank : ℝ)) / (L : ℝ) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
      rw [hsum_eq, le_div_iff₀ hL_pos]; linarith
    obtain ⟨w, hw_nn, hw_sum, hw_dom⟩ := u3_facets_mem_P_bin r0 r1 hr_nn hpair hcut hham
    -- Connect `h k` to `r0 / r1 / 1` and push `w` down to `inst.P_bin`!
    have hrk_pencil : ∀ k : Fin K,
        (pencilMatrix (H.H1 k) (H.H2 k) A).rank =
          (H.H1 k 0 • (1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ i : Fin 3, H.H2 k i • A' i).rank := by
      intro k
      let eCol : Fin 1 × Fin L ≃ Fin L :=
        { toFun := fun p => p.2, invFun := fun l => (0, l),
          left_inv := fun ⟨i, l⟩ => by fin_cases i; rfl, right_inv := fun _ => rfl }
      set B := H.H1 k 0 • (1 : Matrix (Fin L) (Fin L) (ZMod 2)) + ∑ i : Fin 3, H.H2 k i • A' i
      have hmat : ∀ v : Fin 1 × Fin L → ZMod 2,
          (pencilMatrix (H.H1 k) (H.H2 k) A).mulVec v = B.mulVec (v ∘ eCol.symm) := by
        intro v; ext l
        simp only [Matrix.mulVec, dotProduct, pencilMatrix, Matrix.of_apply, B, eCol,
          Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Fintype.sum_prod_type, Fin.sum_univ_one, Function.comp_apply, Equiv.coe_fn_symm_mk]
        refine Finset.sum_congr rfl fun l' _ => ?_
        by_cases hll : l = l'
        · subst hll; simp [A']
        · simp [hll, A']
      have hrange : LinearMap.range (pencilMatrix (H.H1 k) (H.H2 k) A).mulVecLin =
          LinearMap.range B.mulVecLin := by
        ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
        constructor
        · rintro ⟨v, rfl⟩; exact ⟨v ∘ eCol.symm, (hmat v).symm⟩
        · rintro ⟨w, rfl⟩; refine ⟨w ∘ eCol, ?_⟩; rw [hmat]; congr 1
      unfold Matrix.rank; rw [hrange]
    refine mem_P_bin_of_u3_weights inst H R
      (fun k => (div_nonneg (Nat.cast_nonneg _) (le_of_lt hL_pos)).trans (hh k ▸ hle k))
      (fun k h1 h2 => by
        have hhk : h k = 1 := by
          rw [hh k, hrk_pencil k, h1, h2]
          simp [hrk_one, div_self (ne_of_gt hL_pos)]
        linarith [hle k])
      w hw_nn hw_sum (fun k hH2 => by
        have hne0 : vec3ToNat (H.H2 k) ≠ 0 := mt (vec3ToNat_eq_zero_iff _).mp hH2
        let j : Fin 7 := ⟨vec3ToNat (H.H2 k) - 1, by have := vec3ToNat_lt (H.H2 k); omega⟩
        have hj_vec : natToVec3 (j.val + 1) = H.H2 k := by
          have : j.val + 1 = vec3ToNat (H.H2 k) := by dsimp [j]; omega
          rw [this, natToVec3_vec3ToNat]
        by_cases h1 : H.H1 k 0 = 0
        · simp only [h1, ↓reduceIte]
          have hhk : h k = r0 j := by
            rw [hh k, hrk_pencil k, h1, zero_smul, zero_add]
            dsimp only [r0, M0]; rw [hj_vec]
          exact (hw_dom j).1.trans (hhk ▸ hle k)
        · have h1' : H.H1 k 0 = 1 := by
            have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
            exact this _ h1
          simp only [h1, ↓reduceIte]
          have hhk : h k = r1 j := by
            rw [hh k, hrk_pencil k, h1', one_smul]
            dsimp only [r1, M1, M0]; rw [hj_vec]
          exact (hw_dom j).2.trans (hhk ▸ hle k))

private def fanoLines : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]

private lemma fano_hit_bool_ok :
    (List.range 8).all (fun v =>
      fanoLines.all (fun L =>
        (List.range 8).all (fun v' =>
          let fv (x : Nat) (j : Fin 7) : Bool := (pop3 (x &&& (j.val + 1)) % 2) == 1
          (fv v L.1 == fv v' L.1) || (fv v L.2.1 == fv v' L.2.1) || (fv v L.2.2 == fv v' L.2.2)))) = true := by
  decide

private lemma fano_hit_ok (v : Fin 8) (L : Fin 7 × Fin 7 × Fin 7) (hL : L ∈ fanoLines) (v' : Fin 8) :
    (∃ j ∈ ({L.1, L.2.1, L.2.2} : Finset (Fin 7)), cwBit v j = true ∧ cwBit v' j = true) ∨
    (∃ j ∈ ({L.1, L.2.1, L.2.2} : Finset (Fin 7)), cwBit v j = false ∧ cwBit v' j = false) := by
  have h1 := list_all_range' fano_hit_bool_ok v.val v.isLt
  have h2 := List.all_eq_true.mp h1 L hL
  have h3 := list_all_range' h2 v'.val v'.isLt
  simp only [Bool.or_eq_true, beq_iff_eq] at h3
  rcases h3 with (h | h) | h
  · cases hc : cwBit v L.1
    · right; exact ⟨L.1, by simp, hc, h.symm.trans hc⟩
    · left; exact ⟨L.1, by simp, hc, h.symm.trans hc⟩
  · cases hc : cwBit v L.2.1
    · right; exact ⟨L.2.1, by simp, hc, h.symm.trans hc⟩
    · left; exact ⟨L.2.1, by simp, hc, h.symm.trans hc⟩
  · cases hc : cwBit v L.2.2
    · right; exact ⟨L.2.2, by simp, hc, h.symm.trans hc⟩
    · left; exact ⟨L.2.2, by simp, hc, h.symm.trans hc⟩

private lemma fano_dist_ok : ∀ p ∈ fanoLines, p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 := by
  decide

private lemma fano_avoid2_bool_ok :
    (List.range 7).all (fun a => (List.range 7).all (fun b =>
      fanoLines.any (fun L => L.1.val != a && L.2.1.val != a && L.2.2.val != a &&
        L.1.val != b && L.2.1.val != b && L.2.2.val != b))) = true := by
  decide

private lemma fano_avoid2_ok (a b : Fin 7) :
    ∃ L ∈ fanoLines, L.1 ≠ a ∧ L.2.1 ≠ a ∧ L.2.2 ≠ a ∧ L.1 ≠ b ∧ L.2.1 ≠ b ∧ L.2.2 ≠ b := by
  have h := list_all_range' (list_all_range' fano_avoid2_bool_ok a.val a.isLt) b.val b.isLt
  rw [List.any_eq_true] at h
  rcases h with ⟨L, hL, hcond⟩
  simp only [Bool.and_eq_true, bne_iff_ne] at hcond
  exact ⟨L, hL,
    fun h => hcond.1.1.1.1.1 (congrArg Fin.val h),
    fun h => hcond.1.1.1.1.2 (congrArg Fin.val h),
    fun h => hcond.1.1.1.2 (congrArg Fin.val h),
    fun h => hcond.1.1.2 (congrArg Fin.val h),
    fun h => hcond.1.2 (congrArg Fin.val h),
    fun h => hcond.2 (congrArg Fin.val h)⟩

private def fanoAvoid1Tbl (p : Fin 7) :
    (Fin 7 × Fin 7 × Fin 7) × (Fin 7 × Fin 7 × Fin 7) × (Fin 7 × Fin 7 × Fin 7) × (Fin 7 × Fin 7 × Fin 7) :=
  match p.val with
  | 0 => ((1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5))
  | 1 => ((0, 3, 4), (0, 5, 6), (2, 3, 6), (2, 4, 5))
  | 2 => ((0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6))
  | 3 => ((0, 1, 2), (0, 5, 6), (1, 4, 6), (2, 4, 5))
  | 4 => ((0, 1, 2), (0, 5, 6), (1, 3, 5), (2, 3, 6))
  | 5 => ((0, 1, 2), (0, 3, 4), (1, 4, 6), (2, 3, 6))
  | _ => ((0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5))

private lemma fano_avoid1_bool_ok :
    (List.range 7).all (fun pi =>
      if h : pi < 7 then
        let t := fanoAvoid1Tbl ⟨pi, h⟩
        fanoLines.contains t.1 && fanoLines.contains t.2.1 &&
        fanoLines.contains t.2.2.1 && fanoLines.contains t.2.2.2 &&
        (List.range 7).all (fun ji =>
          ((if t.1.1.val == ji then 1 else 0) + (if t.1.2.1.val == ji then 1 else 0) + (if t.1.2.2.val == ji then 1 else 0) +
           (if t.2.1.1.val == ji then 1 else 0) + (if t.2.1.2.1.val == ji then 1 else 0) + (if t.2.1.2.2.val == ji then 1 else 0) +
           (if t.2.2.1.1.val == ji then 1 else 0) + (if t.2.2.1.2.1.val == ji then 1 else 0) + (if t.2.2.1.2.2.val == ji then 1 else 0) +
           (if t.2.2.2.1.val == ji then 1 else 0) + (if t.2.2.2.2.1.val == ji then 1 else 0) + (if t.2.2.2.2.2.val == ji then 1 else 0)) ==
          (if ji == pi then 0 else 2))
      else true) = true := by
  decide

private lemma fano_avoid1_ok (p : Fin 7) : ∃ L₁ L₂ L₃ L₄ : Fin 7 × Fin 7 × Fin 7,
    L₁ ∈ fanoLines ∧ L₂ ∈ fanoLines ∧ L₃ ∈ fanoLines ∧ L₄ ∈ fanoLines ∧
    ∀ j : Fin 7,
      ((if L₁.1 = j then 1 else 0) + (if L₁.2.1 = j then 1 else 0) + (if L₁.2.2 = j then 1 else 0) +
       (if L₂.1 = j then 1 else 0) + (if L₂.2.1 = j then 1 else 0) + (if L₂.2.2 = j then 1 else 0) +
       (if L₃.1 = j then 1 else 0) + (if L₃.2.1 = j then 1 else 0) + (if L₃.2.2 = j then 1 else 0) +
       (if L₄.1 = j then 1 else 0) + (if L₄.2.1 = j then 1 else 0) + (if L₄.2.2 = j then 1 else 0) : Nat) =
      if j = p then 0 else 2 := by
  have h := list_all_range' fano_avoid1_bool_ok p.val p.isLt
  rw [dif_pos p.isLt] at h
  simp only [Bool.and_eq_true] at h
  refine ⟨(fanoAvoid1Tbl p).1, (fanoAvoid1Tbl p).2.1, (fanoAvoid1Tbl p).2.2.1, (fanoAvoid1Tbl p).2.2.2,
    List.mem_of_elem_eq_true (by simpa using h.1.1.1.1),
    List.mem_of_elem_eq_true (by simpa using h.1.1.1.2),
    List.mem_of_elem_eq_true (by simpa using h.1.1.2),
    List.mem_of_elem_eq_true (by simpa using h.1.2),
    fun j => ?_⟩
  have hj := list_all_range' h.2 j.val j.isLt
  simp only [beq_iff_eq] at hj
  have hfin : ∀ a b : Fin 7, (a.val = b.val) ↔ (a = b) := fun a b => Fin.ext_iff.symm
  simpa [hfin] using hj

set_option maxHeartbeats 400000 in
open Classical in
/-- **Theorem 2(b), Part 2 — `≤ 6` Distinct Points of `U_3` Unrestricted Collapse:**
For any binary `(d = 3, N = 1)` instance whose rows of `H` use at most `6` distinct points
of `U_3 = ℙ³(𝔽₂) \ {[1:0:0:0]}` (excluding `(0, 0)` and `(1, 0)`),
`R_ind = R_lin = P_bin = P_cut`. -/
theorem thm_binary_msz_b_le6 {M K : ℕ}
    (inst : VLSAInstance (ZMod 2) M 1 K) (H : AdaptedBasis inst 3)
    (hle6 : (Finset.univ.filter (fun p : Bool × Fin 7 =>
      ∃ k : Fin K, H.H2 k ≠ 0 ∧ (H.H1 k 0 == 1) = p.1 ∧
        vec3ToNat (H.H2 k) = p.2.val + 1)).card ≤ 6) :
    inst.R_ind = inst.R_lin ∧ inst.R_lin = inst.P_bin ∧ inst.P_bin = inst.P_cut := by
  classical
  have h1 : inst.P_bin ⊆ inst.R_lin := P_bin_sub_R_lin inst
  have h2 : inst.R_lin ⊆ inst.R_ind := R_lin_sub_R_ind inst
  have h3 : inst.R_ind ⊆ inst.P_cut := prop_foundations_b inst
  suffices hsub : inst.P_cut ⊆ inst.P_bin by
    exact ⟨Set.Subset.antisymm (h3.trans (hsub.trans h1)) h2,
           Set.Subset.antisymm ((h2.trans h3).trans hsub) h1,
           Set.Subset.antisymm (h1.trans (h2.trans h3)) hsub⟩
  intro R hR
  have hR_nn : ∀ k : Fin K, 0 ≤ R k := hR.1
  let cw (v : Fin 8) : Fin K → ZMod 2 :=
    H.H1.mulVec (fun _ => 1) + H.H2.mulVec (natToVec3 v.val)
  -- Key cut-bound helper: any `A ⊆ [K]` hitting all 8 codewords has `1 ≤ ∑_{k ∈ A} R k`.
  have hhit_cut : ∀ A : Finset (Fin K), (∀ v : Fin 8, ∃ k ∈ A, cw v k ≠ 0) → 1 ≤ ∑ k ∈ A, R k := by
    intro A hA
    have hrho0 : inst.rho Aᶜ = 0 := by
      by_contra hne
      have hpos : 0 < inst.rho Aᶜ := Nat.pos_of_ne_zero hne
      rw [rho_eq_finrank_range_G_kerF] at hpos
      have hne_bot : LinearMap.range
          ((Matrix.mulVecLin (inst.G.submatrix id Subtype.val)).domRestrict
            (LinearMap.ker (Matrix.mulVecLin (inst.subF Aᶜ)))) ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
      obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      rcases LinearMap.mem_range.mp hy_mem with ⟨⟨xA, hxA⟩, hGx⟩
      have hy0 : y 0 = 1 := by
        have hne0 : y 0 ≠ 0 := fun h0 => hy_ne (by ext i; fin_cases i; exact h0)
        have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        exact this _ hne0
      let x : Fin K → ZMod 2 := fun k => if hk : k ∈ Aᶜ then xA ⟨k, hk⟩ else 0
      have hxF : inst.F.mulVec x = 0 := by
        ext i
        have h0 := congrFun (LinearMap.mem_ker.mp hxA) i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, VLSAInstance.subF,
          Matrix.submatrix_apply, id_eq, Pi.zero_apply] at h0 ⊢
        rw [← h0]
        calc ∑ k : Fin K, inst.F i k * x k
            = ∑ k ∈ Aᶜ, inst.F i k * x k :=
              (Finset.sum_subset (Finset.subset_univ Aᶜ) fun k _ hk => by
                have : x k = 0 := dif_neg hk; rw [this, mul_zero]).symm
          _ = ∑ k : {k : Fin K // k ∈ Aᶜ}, inst.F i k.1 * xA k := by
              refine Finset.sum_bij (fun k hk => (⟨k, hk⟩ : {k : Fin K // k ∈ Aᶜ}))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun k _ => ⟨k.1, k.2, rfl⟩)
                (fun k hk => by have : x k = xA ⟨k, hk⟩ := dif_pos hk; rw [this])
      have hxG : inst.G.mulVec x = fun _ => 1 := by
        ext i; fin_cases i
        have h0 := congrFun hGx 0
        simp only [LinearMap.domRestrict_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, hy0] at h0 ⊢
        rw [← h0]
        calc ∑ k : Fin K, inst.G 0 k * x k
            = ∑ k ∈ Aᶜ, inst.G 0 k * x k :=
              (Finset.sum_subset (Finset.subset_univ Aᶜ) fun k _ hk => by
                have : x k = 0 := dif_neg hk; rw [this, mul_zero]).symm
          _ = ∑ k : {k : Fin K // k ∈ Aᶜ}, inst.G 0 k.1 * xA k := by
              refine Finset.sum_bij (fun k hk => (⟨k, hk⟩ : {k : Fin K // k ∈ Aᶜ}))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun k _ => ⟨k.1, k.2, rfl⟩)
                (fun k hk => by have : x k = xA ⟨k, hk⟩ := dif_pos hk; rw [this])
      -- Express `x ∈ ker F` in the adapted basis `H`: `x = H1 * (G x) + H2 * c`.
      obtain ⟨u, v3, hv3⟩ := H.spans_kerF x hxF
      have hu1 : u = fun _ => 1 := by
        have h1 : inst.G.mulVec x = u := by
          rw [hv3, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            H.GH1, H.GH2, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
        rw [← h1, hxG]
      let v : Fin 8 := ⟨vec3ToNat v3, vec3ToNat_lt v3⟩
      have hx_eq : x = cw v := by
        dsimp only [cw]; rw [natToVec3_vec3ToNat, ← hu1]; exact hv3
      obtain ⟨k, hkA, hcw_ne⟩ := hA v
      rw [← hx_eq] at hcw_ne
      have hnot : k ∉ Aᶜ := by simpa using hkA
      have hxk0 : x k = 0 := dif_neg hnot
      exact hcw_ne hxk0
    have hcut_A := hR.2 A
    rw [hrho0] at hcut_A
    simpa using hcut_A
  -- For `k` with `H1 k 0 = 1, H2 k = 0`, `{k}` hits all 8 codewords, so `1 ≤ R k`.
  have hR_star : ∀ k : Fin K, H.H1 k 0 = 1 → H.H2 k = 0 → 1 ≤ R k := by
    intro k h1 h2
    have := hhit_cut {k} fun v => ⟨k, Finset.mem_singleton_self k, by
      simp [cw, Matrix.mulVec, dotProduct, Fin.sum_univ_one, h1, h2]⟩
    simpa using this
  -- Define `S_pts ⊆ Bool × Fin 7` (size ≤ 6) and `r0, r1 : Fin 7 → ℝ`.
  let bucket (a : Bool) (j : Fin 7) : Finset (Fin K) :=
    Finset.univ.filter fun k => H.H2 k ≠ 0 ∧ (H.H1 k 0 == 1) = a ∧ vec3ToNat (H.H2 k) = j.val + 1
  let rOf (a : Bool) (j : Fin 7) : ℝ :=
    if h : (bucket a j).Nonempty then (bucket a j).inf' h R else 1
  let r0 (j : Fin 7) : ℝ := rOf false j
  let r1 (j : Fin 7) : ℝ := rOf true j
  have hr_nn : ∀ j : Fin 7, 0 ≤ r0 j ∧ 0 ≤ r1 j := fun j => by
    constructor
    · dsimp only [r0, rOf]; split_ifs with h
      · exact Finset.le_inf' h _ fun k _ => hR_nn k
      · norm_num
    · dsimp only [r1, rOf]; split_ifs with h
      · exact Finset.le_inf' h _ fun k _ => hR_nn k
      · norm_num
  have hcut : ∀ (S0 S1 : Finset (Fin 7)),
      (∀ v : Fin 8, (∃ j ∈ S0, cwBit v j = true) ∨ (∃ j ∈ S1, cwBit v j = false)) →
      1 ≤ ∑ j ∈ S0, r0 j + ∑ j ∈ S1, r1 j := by
    intro S0 S1 hhit
    by_cases hall : (∀ j ∈ S0, (bucket false j).Nonempty) ∧ (∀ j ∈ S1, (bucket true j).Nonempty)
    · -- Pick a minimizer `k` in each bucket and apply `hhit_cut`.
      have hmin0 : ∀ j ∈ S0, ∃ k ∈ bucket false j, R k = r0 j := fun j hj => by
        obtain ⟨k, hk, hmin⟩ := (bucket false j).exists_min_image R (hall.1 j hj)
        refine ⟨k, hk, le_antisymm ?_ ?_⟩
        · dsimp only [r0, rOf]; rw [dif_pos (hall.1 j hj)]
          exact Finset.le_inf' (hall.1 j hj) _ fun k' hk' => hmin k' hk'
        · dsimp only [r0, rOf]; rw [dif_pos (hall.1 j hj)]
          exact Finset.inf'_le R hk
      have hmin1 : ∀ j ∈ S1, ∃ k ∈ bucket true j, R k = r1 j := fun j hj => by
        obtain ⟨k, hk, hmin⟩ := (bucket true j).exists_min_image R (hall.2 j hj)
        refine ⟨k, hk, le_antisymm ?_ ?_⟩
        · dsimp only [r1, rOf]; rw [dif_pos (hall.2 j hj)]
          exact Finset.le_inf' (hall.2 j hj) _ fun k' hk' => hmin k' hk'
        · dsimp only [r1, rOf]; rw [dif_pos (hall.2 j hj)]
          exact Finset.inf'_le R hk
      choose pick0 hpick0_mem hpick0_eq using hmin0
      choose pick1 hpick1_mem hpick1_eq using hmin1
      let A0 : Finset (Fin K) := S0.attach.image fun j => pick0 j.1 j.2
      let A1 : Finset (Fin K) := S1.attach.image fun j => pick1 j.1 j.2
      have hA_hit : ∀ v : Fin 8, ∃ k ∈ A0 ∪ A1, cw v k ≠ 0 := by
        intro v
        rcases hhit v with ⟨j, hj, hcb⟩ | ⟨j, hj, hcb⟩
        · refine ⟨pick0 j hj, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
          have hbk := Finset.mem_filter.mp (hpick0_mem j hj)
          have hH1 : H.H1 (pick0 j hj) 0 = 0 := by
            have hne1 : H.H1 (pick0 j hj) 0 ≠ 1 := by simpa using hbk.2.2.1
            have : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
            exact this _ hne1
          have hH2 : H.H2 (pick0 j hj) = natToVec3 (j.val + 1) := by
            rw [← hbk.2.2.2, natToVec3_vec3ToNat]
          have hdot := (cwBit_eq_dot v j).mpr hcb
          simp only [cw, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hH1, hH2, zero_mul, zero_add]
          have hcomm : ∑ i : Fin 3, natToVec3 (j.val + 1) i * natToVec3 v.val i =
              ∑ i : Fin 3, natToVec3 v.val i * natToVec3 (j.val + 1) i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [hcomm, hdot]; exact one_ne_zero
        · refine ⟨pick1 j hj, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
          have hbk := Finset.mem_filter.mp (hpick1_mem j hj)
          have hH1 : H.H1 (pick1 j hj) 0 = 1 := by simpa using hbk.2.2.1
          have hH2 : H.H2 (pick1 j hj) = natToVec3 (j.val + 1) := by
            rw [← hbk.2.2.2, natToVec3_vec3ToNat]
          have hne1 : ∑ i : Fin 3, natToVec3 v.val i * natToVec3 (j.val + 1) i ≠ 1 := by
            intro h1; rw [(cwBit_eq_dot v j).mp h1] at hcb; exact Bool.noConfusion hcb
          have hdot0 : ∑ i : Fin 3, natToVec3 v.val i * natToVec3 (j.val + 1) i = 0 := by
            have : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
            exact this _ hne1
          simp only [cw, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hH1, hH2, one_mul]
          have hcomm : ∑ i : Fin 3, natToVec3 (j.val + 1) i * natToVec3 v.val i =
              ∑ i : Fin 3, natToVec3 v.val i * natToVec3 (j.val + 1) i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [hcomm, hdot0, add_zero]; exact one_ne_zero
      have h1_le := hhit_cut (A0 ∪ A1) hA_hit
      have hsum_le : ∑ k ∈ A0 ∪ A1, R k ≤ ∑ j ∈ S0, r0 j + ∑ j ∈ S1, r1 j := by
        have hunion_le : ∑ k ∈ A0 ∪ A1, R k ≤ ∑ k ∈ A0, R k + ∑ k ∈ A1, R k := by
          have h1 := Finset.sum_union_inter (s₁ := A0) (s₂ := A1) (f := R)
          have hnn : 0 ≤ ∑ k ∈ A0 ∩ A1, R k := Finset.sum_nonneg fun k _ => hR_nn k
          linarith
        calc ∑ k ∈ A0 ∪ A1, R k
            ≤ ∑ k ∈ A0, R k + ∑ k ∈ A1, R k := hunion_le
          _ ≤ ∑ j ∈ S0.attach, R (pick0 j.1 j.2) + ∑ j ∈ S1.attach, R (pick1 j.1 j.2) :=
              add_le_add (Finset.sum_image_le_of_nonneg (fun k _ => hR_nn k))
                (Finset.sum_image_le_of_nonneg (fun k _ => hR_nn k))
          _ = ∑ j ∈ S0, r0 j + ∑ j ∈ S1, r1 j := by
              congr 1
              · rw [← Finset.sum_attach S0 r0]; exact Finset.sum_congr rfl fun j _ => hpick0_eq j.1 j.2
              · rw [← Finset.sum_attach S1 r1]; exact Finset.sum_congr rfl fun j _ => hpick1_eq j.1 j.2
      linarith
    · -- Some bucket in `S0` or `S1` is empty, so its `r`-value is `1`!
      rw [not_and_or] at hall
      rcases hall with h0 | h1
      · push_neg at h0; rcases h0 with ⟨j, hj, hempty⟩
        have hr1 : r0 j = 1 := by dsimp only [r0, rOf]; rw [dif_neg (Finset.not_nonempty_iff_eq_empty.mpr hempty)]
        have hle1 : r0 j ≤ ∑ j' ∈ S0, r0 j' := Finset.single_le_sum (fun j' _ => (hr_nn j').1) hj
        have hnn : 0 ≤ ∑ j' ∈ S1, r1 j' := Finset.sum_nonneg fun j' _ => (hr_nn j').2
        linarith
      · push_neg at h1; rcases h1 with ⟨j, hj, hempty⟩
        have hr1 : r1 j = 1 := by dsimp only [r1, rOf]; rw [dif_neg (Finset.not_nonempty_iff_eq_empty.mpr hempty)]
        have hle1 : r1 j ≤ ∑ j' ∈ S1, r1 j' := Finset.single_le_sum (fun j' _ => (hr_nn j').2) hj
        have hnn : 0 ≤ ∑ j' ∈ S0, r0 j' := Finset.sum_nonneg fun j' _ => (hr_nn j').1
        linarith
  have hpair : ∀ j : Fin 7, 1 ≤ r0 j + r1 j := fun j => by
    have := hcut {j} {j} fun v => by cases h : cwBit v j <;> simp [h]
    simpa using this
  -- Fano-line 3-case argument for all 8 Hamming sum facets!
  have hfano_cut : ∀ (v : Fin 8) (L : Fin 7 × Fin 7 × Fin 7), L ∈ fanoLines →
      1 ≤ (if cwBit v L.1 then r0 L.1 else r1 L.1) +
          (if cwBit v L.2.1 then r0 L.2.1 else r1 L.2.1) +
          (if cwBit v L.2.2 then r0 L.2.2 else r1 L.2.2) := by
    intro v L hL
    let S0 : Finset (Fin 7) := ({L.1, L.2.1, L.2.2} : Finset (Fin 7)).filter fun j => cwBit v j = true
    let S1 : Finset (Fin 7) := ({L.1, L.2.1, L.2.2} : Finset (Fin 7)).filter fun j => cwBit v j = false
    have hhit : ∀ v' : Fin 8, (∃ j ∈ S0, cwBit v' j = true) ∨ (∃ j ∈ S1, cwBit v' j = false) := fun v' => by
      rcases fano_hit_ok v L hL v' with ⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩
      · left; exact ⟨j, Finset.mem_filter.mpr ⟨hj, h1⟩, h2⟩
      · right; exact ⟨j, Finset.mem_filter.mpr ⟨hj, h1⟩, h2⟩
    have hge := hcut S0 S1 hhit
    have hdist : L.1 ≠ L.2.1 ∧ L.1 ≠ L.2.2 ∧ L.2.1 ≠ L.2.2 := fano_dist_ok L hL
    have hsum_eq : ∑ j ∈ S0, r0 j + ∑ j ∈ S1, r1 j =
        (if cwBit v L.1 then r0 L.1 else r1 L.1) +
        (if cwBit v L.2.1 then r0 L.2.1 else r1 L.2.1) +
        (if cwBit v L.2.2 then r0 L.2.2 else r1 L.2.2) := by
      dsimp only [S0, S1]
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
          Finset.sum_insert (by simp [hdist.1, hdist.2.1]),
          Finset.sum_insert (by simp [hdist.2.2]), Finset.sum_singleton]
      cases cwBit v L.1 <;> cases cwBit v L.2.1 <;> cases cwBit v L.2.2 <;> simp <;> ring
    linarith
  have hham : ∀ v : Fin 8, 3 ≤ ∑ j : Fin 7, if cwBit v j then r0 j else r1 j := by
    intro v
    let f (j : Fin 7) : ℝ := if cwBit v j then r0 j else r1 j
    have hf_nn : ∀ j : Fin 7, 0 ≤ f j := fun j => by
      dsimp only [f]; split_ifs; exact (hr_nn j).1; exact (hr_nn j).2
    let miss : Finset (Fin 7) := Finset.univ.filter fun j => ¬ (bucket (!cwBit v j) j).Nonempty
    have hmiss_val : ∀ j ∈ miss, f j = 1 := fun j hj => by
      have hnot := (Finset.mem_filter.mp hj).2
      dsimp only [f, r0, r1, rOf]
      cases hc : cwBit v j <;> simp only [hc, Bool.not_true, Bool.not_false] at hnot ⊢ <;> simp [hnot]
    have hmiss_ge1 : 1 ≤ miss.card := by
      by_contra h0
      have hemp : miss = ∅ := Finset.card_eq_zero.mp (by omega)
      have hall_ne : ∀ j : Fin 7, (bucket (!cwBit v j) j).Nonempty := fun j => by
        by_contra hne
        have : j ∈ miss := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      have h7 : 7 ≤ (Finset.univ.filter (fun p : Bool × Fin 7 =>
          ∃ k : Fin K, H.H2 k ≠ 0 ∧ (H.H1 k 0 == 1) = p.1 ∧ vec3ToNat (H.H2 k) = p.2.val + 1)).card := by
        have hsub : (Finset.univ.image fun j : Fin 7 => (!cwBit v j, j)) ⊆
            Finset.univ.filter (fun p : Bool × Fin 7 =>
              ∃ k : Fin K, H.H2 k ≠ 0 ∧ (H.H1 k 0 == 1) = p.1 ∧ vec3ToNat (H.H2 k) = p.2.val + 1) := by
          intro p hp; rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
          obtain ⟨k, hk⟩ := hall_ne j
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, (Finset.mem_filter.mp hk).2⟩
        have hc7 : (Finset.univ.image fun j : Fin 7 => (!cwBit v j, j)).card = 7 := by
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]; simp
        have hle7 := Finset.card_le_card hsub
        rw [hc7] at hle7
        exact hle7
      have hle6' : (Finset.univ.filter (fun p : Bool × Fin 7 =>
          ∃ k : Fin K, H.H2 k ≠ 0 ∧ (H.H1 k 0 == 1) = p.1 ∧ vec3ToNat (H.H2 k) = p.2.val + 1)).card ≤ 6 := by
        convert hle6 using 2
      omega
    by_cases hm3 : 3 ≤ miss.card
    · calc (3 : ℝ) ≤ (miss.card : ℝ) := by exact_mod_cast hm3
        _ = ∑ j ∈ miss, f j := by
            rw [Finset.sum_congr rfl (fun j hj => hmiss_val j hj), Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ j : Fin 7, f j := Finset.sum_le_univ_sum_of_nonneg hf_nn
    · by_cases hm2 : miss.card = 2
      · -- Two missing points: some Fano line avoids both!
        obtain ⟨a, b, hab, hmiss_eq⟩ := Finset.card_eq_two.mp hm2
        obtain ⟨L, hL, h1a, h2a, h3a, h1b, h2b, h3b⟩ := fano_avoid2_ok a b
        have hdist : L.1 ≠ L.2.1 ∧ L.1 ≠ L.2.2 ∧ L.2.1 ≠ L.2.2 := fano_dist_ok L hL
        have hdisj : Disjoint miss {L.1, L.2.1, L.2.2} := by
          rw [hmiss_eq]; simp [Finset.disjoint_left, h1a.symm, h2a.symm, h3a.symm, h1b.symm, h2b.symm, h3b.symm]
        have hline_ge : 1 ≤ ∑ j ∈ ({L.1, L.2.1, L.2.2} : Finset (Fin 7)), f j := by
          rw [Finset.sum_insert (by simp [hdist.1, hdist.2.1]),
              Finset.sum_insert (by simp [hdist.2.2]), Finset.sum_singleton]
          linarith [hfano_cut v L hL]
        have hmiss_sum : ∑ j ∈ miss, f j = 2 := by
          rw [Finset.sum_congr rfl (fun j hj => hmiss_val j hj), Finset.sum_const, hm2]; norm_num
        calc (3 : ℝ) ≤ ∑ j ∈ miss, f j + ∑ j ∈ ({L.1, L.2.1, L.2.2} : Finset (Fin 7)), f j := by linarith
          _ = ∑ j ∈ miss ∪ {L.1, L.2.1, L.2.2}, f j := (Finset.sum_union hdisj).symm
          _ ≤ ∑ j : Fin 7, f j := Finset.sum_le_univ_sum_of_nonneg hf_nn
      · -- Exactly 1 missing point `a`: the 4 Fano lines avoiding `a` cover `univ.erase a` twice!
        have hm1 : miss.card = 1 := by omega
        obtain ⟨a, hmiss_eq⟩ := Finset.card_eq_one.mp hm1
        obtain ⟨L₁, L₂, L₃, L₄, hL1, hL2, hL3, hL4, hcov⟩ := fano_avoid1_ok a
        have hc1 := hfano_cut v L₁ hL1
        have hc2 := hfano_cut v L₂ hL2
        have hc3 := hfano_cut v L₃ hL3
        have hc4 := hfano_cut v L₄ hL4
        have hsum_lines :
            (f L₁.1 + f L₁.2.1 + f L₁.2.2) + (f L₂.1 + f L₂.2.1 + f L₂.2.2) +
            (f L₃.1 + f L₃.2.1 + f L₃.2.2) + (f L₄.1 + f L₄.2.1 + f L₄.2.2) =
            2 * ∑ j ∈ Finset.univ.erase a, f j := by
          have h1 : ∀ L : Fin 7 × Fin 7 × Fin 7,
              f L.1 + f L.2.1 + f L.2.2 =
              ∑ j : Fin 7, (((if L.1 = j then (1 : Nat) else 0) + (if L.2.1 = j then 1 else 0) +
                (if L.2.2 = j then 1 else 0) : Nat) : ℝ) * f j := by
            intro L
            simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib]
            simp
          rw [h1 L₁, h1 L₂, h1 L₃, h1 L₄, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
              ← Finset.sum_add_distrib]
          have h2 : ∑ j : Fin 7,
              ((((if L₁.1 = j then (1 : Nat) else 0) + (if L₁.2.1 = j then 1 else 0) + (if L₁.2.2 = j then 1 else 0)) +
                ((if L₂.1 = j then 1 else 0) + (if L₂.2.1 = j then 1 else 0) + (if L₂.2.2 = j then 1 else 0)) +
                ((if L₃.1 = j then 1 else 0) + (if L₃.2.1 = j then 1 else 0) + (if L₃.2.2 = j then 1 else 0)) +
                ((if L₄.1 = j then 1 else 0) + (if L₄.2.1 = j then 1 else 0) + (if L₄.2.2 = j then 1 else 0)) : Nat) : ℝ) * f j =
              2 * ∑ j ∈ Finset.univ.erase a, f j := by
            rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
            have ha0 : ((((if L₁.1 = a then (1 : Nat) else 0) + (if L₁.2.1 = a then 1 else 0) + (if L₁.2.2 = a then 1 else 0)) +
                ((if L₂.1 = a then 1 else 0) + (if L₂.2.1 = a then 1 else 0) + (if L₂.2.2 = a then 1 else 0)) +
                ((if L₃.1 = a then 1 else 0) + (if L₃.2.1 = a then 1 else 0) + (if L₃.2.2 = a then 1 else 0)) +
                ((if L₄.1 = a then 1 else 0) + (if L₄.2.1 = a then 1 else 0) + (if L₄.2.2 = a then 1 else 0)) : Nat) : ℝ) = 0 := by
              have := hcov a; simp only [↓reduceIte] at this
              have : ((if L₁.1 = a then (1 : Nat) else 0) + (if L₁.2.1 = a then 1 else 0) + (if L₁.2.2 = a then 1 else 0)) +
                  ((if L₂.1 = a then 1 else 0) + (if L₂.2.1 = a then 1 else 0) + (if L₂.2.2 = a then 1 else 0)) +
                  ((if L₃.1 = a then 1 else 0) + (if L₃.2.1 = a then 1 else 0) + (if L₃.2.2 = a then 1 else 0)) +
                  ((if L₄.1 = a then 1 else 0) + (if L₄.2.1 = a then 1 else 0) + (if L₄.2.2 = a then 1 else 0)) = 0 := by omega
              exact_mod_cast this
            rw [ha0, zero_mul, add_zero]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hja : j ≠ a := (Finset.mem_erase.mp hj).1
            have := hcov j; simp only [hja, ↓reduceIte] at this
            have h2j : ((if L₁.1 = j then (1 : Nat) else 0) + (if L₁.2.1 = j then 1 else 0) + (if L₁.2.2 = j then 1 else 0)) +
                ((if L₂.1 = j then 1 else 0) + (if L₂.2.1 = j then 1 else 0) + (if L₂.2.2 = j then 1 else 0)) +
                ((if L₃.1 = j then 1 else 0) + (if L₃.2.1 = j then 1 else 0) + (if L₃.2.2 = j then 1 else 0)) +
                ((if L₄.1 = j then 1 else 0) + (if L₄.2.1 = j then 1 else 0) + (if L₄.2.2 = j then 1 else 0)) = 2 := by omega
            have h2r : (((((if L₁.1 = j then (1 : Nat) else 0) + (if L₁.2.1 = j then 1 else 0) + (if L₁.2.2 = j then 1 else 0)) +
                ((if L₂.1 = j then 1 else 0) + (if L₂.2.1 = j then 1 else 0) + (if L₂.2.2 = j then 1 else 0)) +
                ((if L₃.1 = j then 1 else 0) + (if L₃.2.1 = j then 1 else 0) + (if L₃.2.2 = j then 1 else 0)) +
                ((if L₄.1 = j then 1 else 0) + (if L₄.2.1 = j then 1 else 0) + (if L₄.2.2 = j then 1 else 0)) : Nat) : ℝ)) = 2 := by
              exact_mod_cast h2j
            rw [h2r]
          rw [← h2]
          refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        have hfa : f a = 1 := hmiss_val a (by rw [hmiss_eq]; exact Finset.mem_singleton_self a)
        have hsplit : ∑ j : Fin 7, f j = ∑ j ∈ Finset.univ.erase a, f j + f a :=
          (Finset.sum_erase_add _ _ (Finset.mem_univ a)).symm
        linarith
  obtain ⟨w, hw_nn, hw_sum, hw_dom⟩ := u3_facets_mem_P_bin r0 r1 hr_nn hpair hcut hham
  refine mem_P_bin_of_u3_weights inst H R hR_nn hR_star w hw_nn hw_sum fun k hH2 => ?_
  have hne0 : vec3ToNat (H.H2 k) ≠ 0 := mt (vec3ToNat_eq_zero_iff _).mp hH2
  let j : Fin 7 := ⟨vec3ToNat (H.H2 k) - 1, by have := vec3ToNat_lt (H.H2 k); omega⟩
  have hjeq : vec3ToNat (H.H2 k) = j.val + 1 := by dsimp [j]; omega
  by_cases h1 : H.H1 k 0 = 0
  · simp only [h1, ↓reduceIte]
    have hk_mem : k ∈ bucket false j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH2, by simp [h1], hjeq⟩
    have hle : r0 j ≤ R k := by
      dsimp only [r0, rOf]; rw [dif_pos ⟨k, hk_mem⟩]; exact Finset.inf'_le R hk_mem
    exact (hw_dom j).1.trans hle
  · have h1' : H.H1 k 0 = 1 := by
      have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact this _ h1
    simp only [h1, ↓reduceIte]
    have hk_mem : k ∈ bucket true j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH2, by simp [h1'], hjeq⟩
    have hle : r1 j ≤ R k := by
      dsimp only [r1, rOf]; rw [dif_pos ⟨k, hk_mem⟩]; exact Finset.inf'_le R hk_mem
    exact (hw_dom j).2.trans hle

private def castAdaptedBasis {M N K d₁ d₂ : ℕ} {inst : VLSAInstance (ZMod 2) M N K}
    (h : d₁ = d₂) (H : AdaptedBasis inst d₁) : AdaptedBasis inst d₂ :=
  h ▸ H

/-- **Theorem 1(b)(v) — Complete Binary Collapse for `K ≤ 6` Users:**
Every reduced binary instance `(F, G)` over `𝔽₂` with `K ≤ 6` users (arbitrary `M, N`)
satisfies `R_ind(F, G) = R_lin(F, G) = P_bin(F, G)`. -/
theorem thm_collapse_b_v {M N K : ℕ} (hK : K ≤ 6)
    (inst : VLSAInstance (ZMod 2) M N K)
    (H : AdaptedBasis inst (K - M - N)) :
    inst.R_ind = inst.R_lin ∧ inst.R_lin = inst.P_bin := by
  classical
  have hMNK : M + N ≤ K := by
    have h := inst.rank_FG
    have hleK : (stackMatrix inst.F inst.G).rank ≤ K := by
      have := LinearMap.finrank_range_le (stackMatrix inst.F inst.G).mulVecLin
      simpa [Matrix.rank, Module.finrank_fin_fun] using this
    omega
  -- Case 1: `N = 0` (trivial: `R_ind = R_lin = P_bin = ℝ_{\ge 0}^K`).
  by_cases hN0 : N = 0
  · subst hN0
    have h1 : inst.P_bin ⊆ inst.R_lin := P_bin_sub_R_lin inst
    have h2 : inst.R_lin ⊆ inst.R_ind := R_lin_sub_R_ind inst
    have h3 : inst.R_ind ⊆ {R : Fin K → ℝ | ∀ k, 0 ≤ R k} := fun R hR => (prop_foundations_b inst hR).1
    have h4 : {R : Fin K → ℝ | ∀ k, 0 ≤ R k} ⊆ inst.P_bin := fun R hR => by
      have hrho0 : inst.rho ∅ = 0 := by
        unfold VLSAInstance.rho
        have hfg0 : (inst.subFG ∅).rank = 0 := by
          have hbot : (inst.subFG ∅).mulVecLin.range = ⊥ := by
            have := LinearMap.finrank_range_le (inst.subFG ∅).mulVecLin
            simpa using this
          unfold Matrix.rank; rw [hbot, finrank_bot]
        rw [hfg0]; simp
      refine ⟨VLSAInstance.indicatorVec ∅, subset_convexHull ℝ _ ⟨∅, hrho0, rfl⟩, fun k => ?_⟩
      simpa [VLSAInstance.indicatorVec] using hR k
    exact ⟨Set.Subset.antisymm (h3.trans (h4.trans h1)) h2,
           Set.Subset.antisymm ((h2.trans h3).trans h4) h1⟩
  -- Case 2: `M = 0` (forces `K = 0` by `col_ne_zero`, contradicting `N ≥ 1` and `M + N ≤ K`).
  have hM_pos : 1 ≤ M := by
    by_contra hM0
    have hM : M = 0 := by omega
    subst hM
    have hKpos : 0 < K := by omega
    obtain ⟨i, _⟩ := inst.col_ne_zero ⟨0, hKpos⟩
    exact Fin.elim0 i
  -- Case 3: `M = 1` (Theorem 1(b)(ii) over `𝔽₂`).
  by_cases hM1 : M = 1
  · subst hM1
    refine thm_collapse_b_ii inst (by omega : 1 ≤ N) ?_
    refine ⟨fun i => if i = ⟨0, by omega⟩ then 1 else 0, 0, ?_, fun k => ?_⟩
    · intro h0; have := congrFun h0 ⟨0, by omega⟩; simp at this
    · have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact this _
  -- Case 4: `d = 0` (`thm_collapse_d0`).
  by_cases hd0 : K - M - N = 0
  · have h := thm_collapse_d0 inst (castAdaptedBasis hd0 H)
    exact ⟨h.1, h.2.1⟩
  -- Case 5: `d = 1` (`thm_collapse_b_iii` over `𝔽₂` with `c0 = 0, P = I_N`).
  by_cases hd1 : K - M - N = 1
  · let H1 := castAdaptedBasis hd1 H
    refine thm_collapse_b_iii inst (by omega : 1 ≤ N) H1 0 1 (by simp) ?_
    intro k _
    refine ⟨fun i => ((-(H1.H2 k 0)⁻¹) • H1.H1 k) i == 1, ?_⟩
    ext i
    simp only [zero_add, Matrix.one_mulVec]
    have : ∀ x : ZMod 2, x = if (x == 1) = true then 1 else 0 := by decide
    exact this _
  -- Remaining cases: `M ≥ 2, N ≥ 1, d ≥ 2` and `M + N + d = K ≤ 6` forces:
  -- `(N = 1, d = 2)`, `(N = 2, d = 2)`, or `(N = 1, d = 3)`.
  have hrem : (N = 1 ∧ K - M - N = 2) ∨ (N = 2 ∧ K - M - N = 2) ∨ (N = 1 ∧ K - M - N = 3) := by omega
  rcases hrem with ⟨hN1, hd2⟩ | ⟨hN2, hd2⟩ | ⟨hN1, hd3⟩
  · subst hN1
    have h := thm_collapse_b_iv_N1 inst (castAdaptedBasis hd2 H)
    exact ⟨h.1, h.2.1⟩
  · subst hN2
    exact thm_collapse_b_iv_N2 inst (castAdaptedBasis hd2 H)
  · subst hN1
    let H3 := castAdaptedBasis hd3 H
    have hle6 : (Finset.univ.filter (fun p : Bool × Fin 7 =>
        ∃ k : Fin K, H3.H2 k ≠ 0 ∧ (H3.H1 k 0 == 1) = p.1 ∧
          vec3ToNat (H3.H2 k) = p.2.val + 1)).card ≤ 6 := by
      let S := Finset.univ.filter (fun p : Bool × Fin 7 =>
        ∃ k : Fin K, H3.H2 k ≠ 0 ∧ (H3.H1 k 0 == 1) = p.1 ∧
          vec3ToNat (H3.H2 k) = p.2.val + 1)
      have hsub : S ⊆ (Finset.univ.filter (fun k : Fin K => H3.H2 k ≠ 0)).attach.image
          (fun k => ((H3.H1 k.1 0 == 1),
            ⟨vec3ToNat (H3.H2 k.1) - 1, by
              have hne : vec3ToNat (H3.H2 k.1) ≠ 0 :=
                mt (vec3ToNat_eq_zero_iff _).mp (Finset.mem_filter.mp k.2).2
              have := vec3ToNat_lt (H3.H2 k.1); omega⟩)) := by
        intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨k, hk_ne, hp1, hp2⟩
        refine Finset.mem_image.mpr ⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_ne⟩⟩,
          Finset.mem_attach _ _, Prod.ext hp1 (Fin.ext (by dsimp; omega))⟩
      calc S.card ≤ ((Finset.univ.filter (fun k : Fin K => H3.H2 k ≠ 0)).attach.image _).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter (fun k : Fin K => H3.H2 k ≠ 0)).attach.card := Finset.card_image_le
        _ = (Finset.univ.filter (fun k : Fin K => H3.H2 k ≠ 0)).card := Finset.card_attach
        _ ≤ K := by simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun k : Fin K => H3.H2 k ≠ 0))
        _ ≤ 6 := hK
    have h := thm_binary_msz_b_le6 inst H3 hle6
    exact ⟨h.1, h.2.1⟩

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
