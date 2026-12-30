/-
  CovertBroadcastSquareRootRegionSupport/SuperpositionCoding.lean
  ---------------------------------------------------------------
  Theorem 2 of the covert broadcast channel paper (Appendix A.2) and the
  single-layer memoryless channel prefixing engine for Theorem 3:
    - `singleLayer_random_coding`: unified 1-layer error + Jensen resolvability +
      simultaneous Markov existence theorem over an arbitrary auxiliary alphabet `U`.
    - `twoLayer_random_coding`: 2-layer superposition error + Jensen resolvability (eq. (20)) +
      simultaneous Markov existence theorem for `superCBToDetCode`.
    - Single-letter profile auxiliary distribution `(P_U, K)` with MI/KL expansions
      (eqs. (16)–(18)) and uniform Bernstein parameters `(C_0, C_1)`.
    - `theorem2_superposition_coding`: strict profile `(A(π̃) - B_1(π̃), B_2(π̃)) ∈ C_det(k)`.
    - `theorem2_superposition_L2_zero`: `L_2 = 0` single-user deterministic branch.
    - `single_layer_prefix_achievable`: single-layer memoryless channel prefixing for Theorem 3.
-/
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.CodingEngine

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Filter Topology

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

/-! ## Unified Single-Layer Random Coding (Covers Theorem 2 `L_2 = 0` and Theorem 3 Prefixing) -/

section SingleLayerCoding

variable {U Y Z : Type*} [Fintype U] [Fintype Y] [Fintype Z]

/-- Space of single-layer codebooks `U^n(m, s)`. -/
abbrev SingleCB (U : Type*) (n M KS : ℕ) := (Fin M × Fin KS) → (Fin n → U)

/-- i.i.d. random codebook distribution on `SingleCB U n M KS`. -/
noncomputable def singleCBDist (PU : ProbDist U) (n M KS : ℕ) : ProbDist (SingleCB U n M KS) where
  pmf cb := ∏ a : Fin M × Fin KS, (Bridge.iidDist PU n).pmf (cb a)
  nonneg cb := Finset.prod_nonneg fun a _ => (Bridge.iidDist PU n).nonneg _
  sum_one := by
    rw [← Fintype.prod_sum (fun (_ : Fin M × Fin KS) (u : Fin n → U) => (Bridge.iidDist PU n).pmf u)]
    exact Finset.prod_eq_one fun a _ => (Bridge.iidDist PU n).sum_one

/-- Induced warden output distribution for a single-layer codebook `cb`. -/
noncomputable def singleCBOut (VZ : DMC U Z) {n M KS : ℕ} (hM : 0 < M) (hKS : 0 < KS)
    (cb : SingleCB U n M KS) : ProbDist (Fin n → Z) where
  pmf z := (1 / ((M : ℝ) * (KS : ℝ))) * ∑ a : Fin M × Fin KS, (VZ.power n).trans (cb a) z
  nonneg z := mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => (VZ.power n).nonneg _ _)
  sum_one := by
    have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hKSp : (0 : ℝ) < (KS : ℝ) := Nat.cast_pos.mpr hKS
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [(VZ.power n).sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; field_simp [hMp.ne', hKSp.ne']

/-- Average error probability of `cloudDecoder` on `SingleCB U n M KS` over `VY`. -/
noncomputable def singleCBErr (PU : ProbDist U) (VY : DMC U Y) {n M KS : ℕ}
    (hM : 0 < M) (τ : ℝ) (cb : SingleCB U n M KS) : ℝ :=
  (1 / ((M : ℝ) * (KS : ℝ))) *
    ∑ m : Fin M, ∑ s : Fin KS, ∑ y : Fin n → Y,
      if cloudDecoder PU VY hM τ cb (y, s) ≠ m then (VY.power n).trans (cb (m, s)) y else 0

lemma singleCBErr_nonneg (PU : ProbDist U) (VY : DMC U Y) {n M KS : ℕ}
    (hM : 0 < M) (τ : ℝ) (cb : SingleCB U n M KS) :
    0 ≤ singleCBErr PU VY hM τ cb := by
  unfold singleCBErr
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => ?_)
  split_ifs
  · exact (VY.power n).nonneg _ _
  · exact le_rfl

/-- Marginal of `singleCBDist` on one entry `a0`. -/
lemma singleCBDist_marginal_one (PU : ProbDist U) {n M KS : ℕ}
    (a0 : Fin M × Fin KS) (f : (Fin n → U) → ℝ) :
    (∑ cb : SingleCB U n M KS, (singleCBDist PU n M KS).pmf cb * f (cb a0)) =
      ∑ u : Fin n → U, (Bridge.iidDist PU n).pmf u * f u := by
  simp only [singleCBDist]
  have hprod : ∀ cb : SingleCB U n M KS,
      (∏ a : Fin M × Fin KS, (Bridge.iidDist PU n).pmf (cb a)) * f (cb a0) =
      ∏ a : Fin M × Fin KS, if a = a0 then (Bridge.iidDist PU n).pmf (cb a) * f (cb a)
        else (Bridge.iidDist PU n).pmf (cb a) := by
    intro cb
    have h1 := (Finset.mul_prod_erase Finset.univ (fun a => (Bridge.iidDist PU n).pmf (cb a)) (Finset.mem_univ a0)).symm
    have h2 := (Finset.mul_prod_erase Finset.univ
      (fun a => if a = a0 then (Bridge.iidDist PU n).pmf (cb a) * f (cb a) else (Bridge.iidDist PU n).pmf (cb a))
      (Finset.mem_univ a0)).symm
    have hrest : (∏ a ∈ Finset.univ.erase a0,
        if a = a0 then (Bridge.iidDist PU n).pmf (cb a) * f (cb a) else (Bridge.iidDist PU n).pmf (cb a)) =
        ∏ a ∈ Finset.univ.erase a0, (Bridge.iidDist PU n).pmf (cb a) :=
      Finset.prod_congr rfl fun a ha => by simp [Finset.ne_of_mem_erase ha]
    rw [h1, h2, hrest]; simp only [↓reduceIte]; ring
  rw [Finset.sum_congr rfl fun cb _ => hprod cb]
  rw [← Fintype.prod_sum (fun (a : Fin M × Fin KS) (u : Fin n → U) =>
    if a = a0 then (Bridge.iidDist PU n).pmf u * f u else (Bridge.iidDist PU n).pmf u)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0)]
  have hrest1 : (∏ a ∈ Finset.univ.erase a0, ∑ u : Fin n → U,
      if a = a0 then (Bridge.iidDist PU n).pmf u * f u else (Bridge.iidDist PU n).pmf u) = 1 :=
    Finset.prod_eq_one fun a ha => by simp [Finset.ne_of_mem_erase ha, (Bridge.iidDist PU n).sum_one]
  rw [hrest1, mul_one]; simp only [↓reduceIte]

/-- Marginal of `singleCBDist` on two distinct entries `a0 ≠ a1`. -/
lemma singleCBDist_marginal_two (PU : ProbDist U) {n M KS : ℕ}
    {a0 a1 : Fin M × Fin KS} (hne : a0 ≠ a1) (f : (Fin n → U) → (Fin n → U) → ℝ) :
    (∑ cb : SingleCB U n M KS, (singleCBDist PU n M KS).pmf cb * f (cb a0) (cb a1)) =
      ∑ u0 : Fin n → U, ∑ u1 : Fin n → U,
        (Bridge.iidDist PU n).pmf u0 * (Bridge.iidDist PU n).pmf u1 * f u0 u1 := by
  -- Decompose `SingleCB` via `cb a0`, `cb a1`, and the rest
  let Rest := { a : Fin M × Fin KS // a ≠ a0 ∧ a ≠ a1 }
  let e : SingleCB U n M KS ≃ ((Fin n → U) × (Fin n → U) × (Rest → (Fin n → U))) :=
    { toFun := fun cb => (cb a0, cb a1, fun r => cb r.1)
      invFun := fun p a => if h0 : a = a0 then p.1 else if h1 : a = a1 then p.2.1 else p.2.2 ⟨a, h0, h1⟩
      left_inv := fun cb => by funext a; dsimp only; split_ifs with h0 h1 <;> [subst h0; subst h1; skip] <;> rfl
      right_inv := fun ⟨u0, u1, r⟩ => by
        refine Prod.ext (by simp) (Prod.ext (by simp [hne.symm]) ?_)
        funext ⟨a, ha0, ha1⟩; simp [ha0, ha1] }
  rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u0 _ => Finset.sum_congr rfl fun u1 _ => ?_
  have hpmf : ∀ r : Rest → (Fin n → U),
      (singleCBDist PU n M KS).pmf (e.symm (u0, u1, r)) * f (e.symm (u0, u1, r) a0) (e.symm (u0, u1, r) a1) =
        ((Bridge.iidDist PU n).pmf u0 * (Bridge.iidDist PU n).pmf u1 * f u0 u1) *
          ∏ b : Rest, (Bridge.iidDist PU n).pmf (r b) := by
    intro r
    have ha0 : e.symm (u0, u1, r) a0 = u0 := by simp [e]
    have ha1 : e.symm (u0, u1, r) a1 = u1 := by simp [e, hne.symm]
    rw [ha0, ha1]
    simp only [singleCBDist]
    have hsplit : (∏ a : Fin M × Fin KS, (Bridge.iidDist PU n).pmf (e.symm (u0, u1, r) a)) =
        (Bridge.iidDist PU n).pmf u0 * (Bridge.iidDist PU n).pmf u1 *
          ∏ b : Rest, (Bridge.iidDist PU n).pmf (r b) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0), ha0]
      have hmem1 : a1 ∈ Finset.univ.erase a0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase a0) _ hmem1, ha1, ← mul_assoc]
      congr 1
      symm
      refine Finset.prod_bij (fun (b : Rest) _ => b.1)
        (fun b _ => Finset.mem_erase.mpr ⟨b.2.2, Finset.mem_erase.mpr ⟨b.2.1, Finset.mem_univ _⟩⟩)
        (fun b1 _ b2 _ h => Subtype.ext h)
        (fun a ha => by
          rcases Finset.mem_erase.mp ha with ⟨ha1', ha'⟩
          rcases Finset.mem_erase.mp ha' with ⟨ha0', _⟩
          exact ⟨⟨a, ha0', ha1'⟩, Finset.mem_univ _, rfl⟩)
        (fun b _ => by simp [e, b.2.1, b.2.2])
    rw [hsplit]; ring
  simp_rw [hpmf, ← Finset.mul_sum]
  have hrest1 : (∑ r : Rest → (Fin n → U), ∏ b : Rest, (Bridge.iidDist PU n).pmf (r b)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Rest) (u : Fin n → U) => (Bridge.iidDist PU n).pmf u)]
    exact Finset.prod_eq_one fun _ _ => (Bridge.iidDist PU n).sum_one
  rw [hrest1, mul_one]

/-- Expected decoding error bound for `singleCBErr`:
    `E[err] ≤ Pr[ ι(U^n; Y^n) ≤ τ ] + M * exp(-τ)`. -/
lemma singleCBDist_avg_err (PU : ProbDist U) (VY : DMC U Y) {n M KS : ℕ}
    (hM : 0 < M) (hKS : 0 < KS) (τ : ℝ) :
    (∑ cb : SingleCB U n M KS, (singleCBDist PU n M KS).pmf cb * singleCBErr PU VY hM τ cb) ≤
      (∑ u : Fin n → U, ∑ y : Fin n → Y,
        if infoDensN PU VY u y ≤ τ then (Bridge.iidDist PU n).pmf u * (VY.power n).trans u y else 0) +
      (M : ℝ) * Real.exp (-τ) := by
  have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hKSp : (0 : ℝ) < (KS : ℝ) := Nat.cast_pos.mpr hKS
  -- For fixed `m, s, y`, bound the error indicator by miss indicator + ∑_{m' ≠ m} false-alarm indicator
  have hind : ∀ (cb : SingleCB U n M KS) (m : Fin M) (s : Fin KS) (y : Fin n → Y),
      (if cloudDecoder PU VY hM τ cb (y, s) ≠ m then (VY.power n).trans (cb (m, s)) y else 0) ≤
      (if infoDensN PU VY (cb (m, s)) y ≤ τ then (VY.power n).trans (cb (m, s)) y else 0) +
      ∑ m' ∈ Finset.univ.erase m,
        if (∀ i : Fin n, 0 < VY.trans (cb (m', s) i) (y i)) ∧ τ < infoDensN PU VY (cb (m', s)) y
        then (VY.power n).trans (cb (m, s)) y else 0 := by
    intro cb m s y
    by_cases hwy : (VY.power n).trans (cb (m, s)) y = 0
    · simp [hwy]
    have hwy_pos : 0 < (VY.power n).trans (cb (m, s)) y :=
      lt_of_le_of_ne ((VY.power n).nonneg _ _) (Ne.symm hwy)
    have hpos_i : ∀ i : Fin n, 0 < VY.trans (cb (m, s) i) (y i) := fun i => by
      by_contra h; push Not at h
      have h0 : VY.trans (cb (m, s) i) (y i) = 0 := le_antisymm h (VY.nonneg _ _)
      exact hwy (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    by_cases herr : cloudDecoder PU VY hM τ cb (y, s) ≠ m
    · rw [if_pos herr]
      by_cases hmiss : infoDensN PU VY (cb (m, s)) y ≤ τ
      · rw [if_pos hmiss]
        have hnn : 0 ≤ ∑ m' ∈ Finset.univ.erase m,
            if (∀ i : Fin n, 0 < VY.trans (cb (m', s) i) (y i)) ∧ τ < infoDensN PU VY (cb (m', s)) y
            then (VY.power n).trans (cb (m, s)) y else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hwy_pos.le; exact le_rfl]
        linarith
      · push Not at hmiss
        -- True `m` is in `cands`, so `cands` is nonempty and `min' cands ≠ m` implies some `m' ∈ cands` with `m' ≠ m`!
        let cands := Finset.univ.filter fun m2 : Fin M =>
          (∀ i : Fin n, 0 < VY.trans (cb (m2, s) i) (y i)) ∧ τ < infoDensN PU VY (cb (m2, s)) y
        have hm_mem : m ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos_i, hmiss⟩
        have hne : cands.Nonempty := ⟨m, hm_mem⟩
        have hdec : cloudDecoder PU VY hM τ cb (y, s) = cands.min' hne := by
          unfold cloudDecoder; exact dif_pos hne
        set m' := cands.min' hne
        have hm'_mem : m' ∈ cands := Finset.min'_mem cands hne
        have hm'_ne : m' ≠ m := by rw [← hdec]; exact herr
        have hm'_cond : (∀ i : Fin n, 0 < VY.trans (cb (m', s) i) (y i)) ∧ τ < infoDensN PU VY (cb (m', s)) y :=
          (Finset.mem_filter.mp hm'_mem).2
        have hsum_ge : (VY.power n).trans (cb (m, s)) y ≤ ∑ m2 ∈ Finset.univ.erase m,
            if (∀ i : Fin n, 0 < VY.trans (cb (m2, s) i) (y i)) ∧ τ < infoDensN PU VY (cb (m2, s)) y
            then (VY.power n).trans (cb (m, s)) y else 0 := by
          calc (VY.power n).trans (cb (m, s)) y
              = (if (∀ i : Fin n, 0 < VY.trans (cb (m', s) i) (y i)) ∧ τ < infoDensN PU VY (cb (m', s)) y
                 then (VY.power n).trans (cb (m, s)) y else 0) := (if_pos hm'_cond).symm
            _ ≤ _ := Finset.single_le_sum
                (f := fun m2 : Fin M => if (∀ i : Fin n, 0 < VY.trans (cb (m2, s) i) (y i)) ∧ τ < infoDensN PU VY (cb (m2, s)) y
                  then (VY.power n).trans (cb (m, s)) y else 0)
                (fun m2 _ => by split_ifs <;> [exact hwy_pos.le; exact le_rfl])
                (Finset.mem_erase.mpr ⟨hm'_ne, Finset.mem_univ _⟩)
        have h0_nn : 0 ≤ if infoDensN PU VY (cb (m, s)) y ≤ τ then (VY.power n).trans (cb (m, s)) y else 0 := by
          split_ifs <;> [exact hwy_pos.le; exact le_rfl]
        linarith
    · rw [if_neg herr]
      exact add_nonneg (by split_ifs <;> [exact hwy_pos.le; exact le_rfl])
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hwy_pos.le; exact le_rfl])
  -- Take expectation over `singleCBDist`
  unfold singleCBErr
  calc (∑ cb : SingleCB U n M KS, (singleCBDist PU n M KS).pmf cb *
          ((1 / ((M : ℝ) * (KS : ℝ))) * ∑ m : Fin M, ∑ s : Fin KS, ∑ y : Fin n → Y,
            if cloudDecoder PU VY hM τ cb (y, s) ≠ m then (VY.power n).trans (cb (m, s)) y else 0))
      ≤ (1 / ((M : ℝ) * (KS : ℝ))) * ∑ m : Fin M, ∑ s : Fin KS,
          ((∑ cb : SingleCB U n M KS, (singleCBDist PU n M KS).pmf cb *
              ∑ y : Fin n → Y, if infoDensN PU VY (cb (m, s)) y ≤ τ then (VY.power n).trans (cb (m, s)) y else 0) +
           ∑ m' ∈ Finset.univ.erase m, ∑ cb : SingleCB U n M KS, (singleCBDist PU n M KS).pmf cb *
              ∑ y : Fin n → Y,
                if (∀ i : Fin n, 0 < VY.trans (cb (m', s) i) (y i)) ∧ τ < infoDensN PU VY (cb (m', s)) y
                then (VY.power n).trans (cb (m, s)) y else 0) := by
        have h1 : ∀ cb : SingleCB U n M KS,
            (singleCBDist PU n M KS).pmf cb * ((1 / ((M : ℝ) * (KS : ℝ))) *
              ∑ m : Fin M, ∑ s : Fin KS, ∑ y : Fin n → Y,
                if cloudDecoder PU VY hM τ cb (y, s) ≠ m then (VY.power n).trans (cb (m, s)) y else 0) ≤
            (1 / ((M : ℝ) * (KS : ℝ))) * ∑ m : Fin M, ∑ s : Fin KS,
              ((singleCBDist PU n M KS).pmf cb *
                (∑ y : Fin n → Y, if infoDensN PU VY (cb (m, s)) y ≤ τ then (VY.power n).trans (cb (m, s)) y else 0) +
               ∑ m' ∈ Finset.univ.erase m, (singleCBDist PU n M KS).pmf cb *
                (∑ y : Fin n → Y,
                  if (∀ i : Fin n, 0 < VY.trans (cb (m', s) i) (y i)) ∧ τ < infoDensN PU VY (cb (m', s)) y
                  then (VY.power n).trans (cb (m, s)) y else 0)) := by
          intro cb
          rw [mul_left_comm]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← Finset.mul_sum, ← mul_add]
          apply mul_le_mul_of_nonneg_left _ ((singleCBDist PU n M KS).nonneg cb)
          calc (∑ y : Fin n → Y, if cloudDecoder PU VY hM τ cb (y, s) ≠ m then (VY.power n).trans (cb (m, s)) y else 0)
              ≤ ∑ y : Fin n → Y, ((if infoDensN PU VY (cb (m, s)) y ≤ τ then (VY.power n).trans (cb (m, s)) y else 0) +
                  ∑ m' ∈ Finset.univ.erase m,
                    if (∀ i : Fin n, 0 < VY.trans (cb (m', s) i) (y i)) ∧ τ < infoDensN PU VY (cb (m', s)) y
                    then (VY.power n).trans (cb (m, s)) y else 0) :=
                Finset.sum_le_sum fun y _ => hind cb m s y
            _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
        calc _ ≤ ∑ cb : SingleCB U n M KS, (1 / ((M : ℝ) * (KS : ℝ))) * ∑ m : Fin M, ∑ s : Fin KS,
              ((singleCBDist PU n M KS).pmf cb *
                (∑ y : Fin n → Y, if infoDensN PU VY (cb (m, s)) y ≤ τ then (VY.power n).trans (cb (m, s)) y else 0) +
               ∑ m' ∈ Finset.univ.erase m, (singleCBDist PU n M KS).pmf cb *
                (∑ y : Fin n → Y,
                  if (∀ i : Fin n, 0 < VY.trans (cb (m', s) i) (y i)) ∧ τ < infoDensN PU VY (cb (m', s)) y
                  then (VY.power n).trans (cb (m, s)) y else 0)) :=
              Finset.sum_le_sum fun cb _ => h1 cb
          _ = _ := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1; refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_add_distrib]
              congr 1; exact Finset.sum_comm
    _ ≤ (1 / ((M : ℝ) * (KS : ℝ))) * ∑ m : Fin M, ∑ s : Fin KS,
          ((∑ u : Fin n → U, ∑ y : Fin n → Y,
              if infoDensN PU VY u y ≤ τ then (Bridge.iidDist PU n).pmf u * (VY.power n).trans u y else 0) +
           (M : ℝ) * Real.exp (-τ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun s _ => add_le_add ?_ ?_
        · rw [singleCBDist_marginal_one PU (m, s) (fun u =>
            ∑ y : Fin n → Y, if infoDensN PU VY u y ≤ τ then (VY.power n).trans u y else 0)]
          refine le_of_eq (Finset.sum_congr rfl fun u _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        · have hfa : ∀ m' ∈ Finset.univ.erase m,
              (∑ cb : SingleCB U n M KS, (singleCBDist PU n M KS).pmf cb *
                ∑ y : Fin n → Y,
                  if (∀ i : Fin n, 0 < VY.trans (cb (m', s) i) (y i)) ∧ τ < infoDensN PU VY (cb (m', s)) y
                  then (VY.power n).trans (cb (m, s)) y else 0) ≤ Real.exp (-τ) := by
            intro m' hm'
            have hne : ((m, s) : Fin M × Fin KS) ≠ (m', s) := fun h =>
              (Finset.ne_of_mem_erase hm') (Prod.mk.inj h).1.symm
            rw [singleCBDist_marginal_two PU hne (fun u u' =>
              ∑ y : Fin n → Y,
                if (∀ i : Fin n, 0 < VY.trans (u' i) (y i)) ∧ τ < infoDensN PU VY u' y
                then (VY.power n).trans u y else 0)]
            -- Sum over `u` first: `∑ u, PU^n(u) VY^n(y | u) = PY^n(y)`!
            have hpy : ∀ y : Fin n → Y,
                (∑ u : Fin n → U, (Bridge.iidDist PU n).pmf u * (VY.power n).trans u y) =
                  (Bridge.iidDist (outDist VY PU) n).pmf y := by
              intro y
              have h1 : ∀ u : Fin n → U, (Bridge.iidDist PU n).pmf u * (VY.power n).trans u y =
                  ∏ i : Fin n, (PU.pmf (u i) * VY.trans (u i) (y i)) := fun u => by
                simp only [Bridge.iidDist, DMC.power, Finset.prod_mul_distrib]
              simp_rw [h1]
              rw [← Fintype.prod_sum (fun (i : Fin n) (a : U) => PU.pmf a * VY.trans a (y i))]
              rfl
            have heq : (∑ u : Fin n → U, ∑ u' : Fin n → U,
                (Bridge.iidDist PU n).pmf u * (Bridge.iidDist PU n).pmf u' *
                  ∑ y : Fin n → Y,
                    if (∀ i : Fin n, 0 < VY.trans (u' i) (y i)) ∧ τ < infoDensN PU VY u' y
                    then (VY.power n).trans u y else 0) =
                ∑ u' : Fin n → U, ∑ y : Fin n → Y,
                  if (∀ i : Fin n, 0 < VY.trans (u' i) (y i)) ∧ τ < infoDensN PU VY u' y
                  then (Bridge.iidDist PU n).pmf u' * (Bridge.iidDist (outDist VY PU) n).pmf y else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u' _ => ?_
              have h2 : ∀ u : Fin n → U,
                  (Bridge.iidDist PU n).pmf u * (Bridge.iidDist PU n).pmf u' *
                    (∑ y : Fin n → Y,
                      if (∀ i : Fin n, 0 < VY.trans (u' i) (y i)) ∧ τ < infoDensN PU VY u' y
                      then (VY.power n).trans u y else 0) =
                  ∑ y : Fin n → Y,
                    if (∀ i : Fin n, 0 < VY.trans (u' i) (y i)) ∧ τ < infoDensN PU VY u' y
                    then (Bridge.iidDist PU n).pmf u' * ((Bridge.iidDist PU n).pmf u * (VY.power n).trans u y) else 0 := by
                intro u; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
              simp_rw [h2]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases hc : (∀ i : Fin n, 0 < VY.trans (u' i) (y i)) ∧ τ < infoDensN PU VY u' y
              · rw [if_pos hc]
                simp_rw [if_pos hc, ← Finset.mul_sum, hpy y]
              · simp [hc]
            rw [heq]
            exact false_alarm_infoDensN PU VY n τ
          calc (∑ m' ∈ Finset.univ.erase m, ∑ cb : SingleCB U n M KS, (singleCBDist PU n M KS).pmf cb *
                  ∑ y : Fin n → Y,
                    if (∀ i : Fin n, 0 < VY.trans (cb (m', s) i) (y i)) ∧ τ < infoDensN PU VY (cb (m', s)) y
                    then (VY.power n).trans (cb (m, s)) y else 0)
              ≤ ∑ _m' ∈ Finset.univ.erase m, Real.exp (-τ) := Finset.sum_le_sum hfa
            _ = ((Finset.univ.erase m).card : ℝ) * Real.exp (-τ) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (M : ℝ) * Real.exp (-τ) := by
                apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                have hle : (Finset.univ.erase m).card ≤ Fintype.card (Fin M) :=
                  Finset.card_le_univ _
                simpa using (Nat.cast_le (α := ℝ)).mpr hle
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hMp.ne', hKSp.ne']

/-- Single-layer Jensen resolvability bound:
    `E_{cb}[ D(R_{cb} ‖ P_Z^{⊗ n}) ] ≤ E_{U^n, Z^n}[ log(1 + exp(ι(U^n; Z^n)) / (M * KS)) ]`. -/
lemma singleCBDist_jensen_resolvability (PU : ProbDist U) (VZ : DMC U Z) {n M KS : ℕ}
    (hM : 0 < M) (hKS : 0 < KS) :
    let PZ := outDist VZ PU
    (∑ cb : SingleCB U n M KS, (singleCBDist PU n M KS).pmf cb *
      klNats (singleCBOut VZ hM hKS cb) (Bridge.iidDist PZ n)) ≤
    ∑ u : Fin n → U, ∑ z : Fin n → Z,
      (Bridge.iidDist PU n).pmf u * (VZ.power n).trans u z *
        Real.log (1 + Real.exp (infoDensN PU VZ u z) / ((M : ℝ) * (KS : ℝ))) := by
  intro PZ
  have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hKSp : (0 : ℝ) < (KS : ℝ) := Nat.cast_pos.mpr hKS
  have hMK : (0 : ℝ) < (M : ℝ) * (KS : ℝ) := mul_pos hMp hKSp
  -- Rewrite LHS as average over `a : Fin M × Fin KS` of `E_{cb, Z^n ~ VZ^n(·|cb a)}[ log(R_{cb}(Z^n) / PZ^n(Z^n)) ]`
  have hLHS : (∑ cb : SingleCB U n M KS, (singleCBDist PU n M KS).pmf cb *
      klNats (singleCBOut VZ hM hKS cb) (Bridge.iidDist PZ n)) =
      (1 / ((M : ℝ) * (KS : ℝ))) * ∑ a : Fin M × Fin KS, ∑ cb : SingleCB U n M KS, ∑ z : Fin n → Z,
        if (singleCBOut VZ hM hKS cb).pmf z ≤ 0 then 0
        else (singleCBDist PU n M KS).pmf cb * (VZ.power n).trans (cb a) z *
          Real.log ((singleCBOut VZ hM hKS cb).pmf z / (Bridge.iidDist PZ n).pmf z) := by
    simp_rw [klNats_eq_sum, Finset.mul_sum]
    have hstep : ∀ cb : SingleCB U n M KS, ∀ z : Fin n → Z,
        (singleCBDist PU n M KS).pmf cb *
          (if (singleCBOut VZ hM hKS cb).pmf z ≤ 0 then 0
           else (singleCBOut VZ hM hKS cb).pmf z * Real.log ((singleCBOut VZ hM hKS cb).pmf z / (Bridge.iidDist PZ n).pmf z)) =
        (1 / ((M : ℝ) * (KS : ℝ))) * ∑ a : Fin M × Fin KS,
          if (singleCBOut VZ hM hKS cb).pmf z ≤ 0 then 0
          else (singleCBDist PU n M KS).pmf cb * (VZ.power n).trans (cb a) z *
            Real.log ((singleCBOut VZ hM hKS cb).pmf z / (Bridge.iidDist PZ n).pmf z) := by
      intro cb z
      by_cases hr : (singleCBOut VZ hM hKS cb).pmf z ≤ 0
      · simp [hr]
      · rw [if_neg hr]
        simp_rw [if_neg hr]
        have hout_z : (singleCBOut VZ hM hKS cb).pmf z =
            (1 / ((M : ℝ) * (KS : ℝ))) * ∑ a : Fin M × Fin KS, (VZ.power n).trans (cb a) z := rfl
        rw [hout_z, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hstep, ← Finset.mul_sum]
    congr 1
    have hcomm1 : (∑ cb : SingleCB U n M KS, ∑ z : Fin n → Z, ∑ a : Fin M × Fin KS,
        if (singleCBOut VZ hM hKS cb).pmf z ≤ 0 then 0
        else (singleCBDist PU n M KS).pmf cb * (VZ.power n).trans (cb a) z *
          Real.log ((singleCBOut VZ hM hKS cb).pmf z / (Bridge.iidDist PZ n).pmf z)) =
        ∑ cb : SingleCB U n M KS, ∑ a : Fin M × Fin KS, ∑ z : Fin n → Z,
          if (singleCBOut VZ hM hKS cb).pmf z ≤ 0 then 0
          else (singleCBDist PU n M KS).pmf cb * (VZ.power n).trans (cb a) z *
            Real.log ((singleCBOut VZ hM hKS cb).pmf z / (Bridge.iidDist PZ n).pmf z) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm1, Finset.sum_comm]
  rw [hLHS]
  -- Bound each `a : Fin M × Fin KS` uniformly by conditioning on `cb a = u` and applying Jensen over `cb_rest`!
  have heach : ∀ a0 : Fin M × Fin KS,
      (∑ cb : SingleCB U n M KS, ∑ z : Fin n → Z,
        if (singleCBOut VZ hM hKS cb).pmf z ≤ 0 then 0
        else (singleCBDist PU n M KS).pmf cb * (VZ.power n).trans (cb a0) z *
          Real.log ((singleCBOut VZ hM hKS cb).pmf z / (Bridge.iidDist PZ n).pmf z)) ≤
      ∑ u : Fin n → U, ∑ z : Fin n → Z,
        (Bridge.iidDist PU n).pmf u * (VZ.power n).trans u z *
          Real.log (1 + Real.exp (infoDensN PU VZ u z) / ((M : ℝ) * (KS : ℝ))) := by
    intro a0
    let Rest := { a : Fin M × Fin KS // a ≠ a0 }
    let e : SingleCB U n M KS ≃ ((Fin n → U) × (Rest → (Fin n → U))) :=
      { toFun := fun cb => (cb a0, fun r => cb r.1)
        invFun := fun p a => if h : a = a0 then p.1 else p.2 ⟨a, h⟩
        left_inv := fun cb => by
          funext a
          by_cases h : a = a0
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨u, r⟩ => Prod.ext (by simp) (funext fun ⟨a, ha⟩ => by simp [ha]) }
    let PRest : ProbDist (Rest → (Fin n → U)) :=
      { pmf := fun r => ∏ b : Rest, (Bridge.iidDist PU n).pmf (r b)
        nonneg := fun r => Finset.prod_nonneg fun b _ => (Bridge.iidDist PU n).nonneg _
        sum_one := by
          rw [← Fintype.prod_sum (fun (_ : Rest) (u : Fin n → U) => (Bridge.iidDist PU n).pmf u)]
          exact Finset.prod_eq_one fun _ _ => (Bridge.iidDist PU n).sum_one }
    rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases huz : (Bridge.iidDist PU n).pmf u * (VZ.power n).trans u z ≤ 0
    · have huz0 : (Bridge.iidDist PU n).pmf u * (VZ.power n).trans u z = 0 :=
        le_antisymm huz (mul_nonneg ((Bridge.iidDist PU n).nonneg u) ((VZ.power n).nonneg u z))
      have hLHS0 : (∑ r : Rest → (Fin n → U),
          if (singleCBOut VZ hM hKS (e.symm (u, r))).pmf z ≤ 0 then 0
          else (singleCBDist PU n M KS).pmf (e.symm (u, r)) * (VZ.power n).trans (e.symm (u, r) a0) z *
            Real.log ((singleCBOut VZ hM hKS (e.symm (u, r))).pmf z / (Bridge.iidDist PZ n).pmf z)) = 0 := by
        apply Finset.sum_eq_zero; intro r _
        have ha0 : e.symm (u, r) a0 = u := by simp [e]
        have hcb_split : (singleCBDist PU n M KS).pmf (e.symm (u, r)) =
            (Bridge.iidDist PU n).pmf u * PRest.pmf r := by
          simp only [singleCBDist, PRest]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0), ha0]
          congr 1; symm
          refine Finset.prod_bij (fun (b : Rest) _ => b.1)
            (fun b _ => Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩)
            (fun b1 _ b2 _ h => Subtype.ext h)
            (fun a ha => ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩)
            (fun b _ => by simp [e, b.2])
        rw [ha0, hcb_split]
        have hzero : (Bridge.iidDist PU n).pmf u * PRest.pmf r * (VZ.power n).trans u z = 0 := by
          calc _ = ((Bridge.iidDist PU n).pmf u * (VZ.power n).trans u z) * PRest.pmf r := by ring
            _ = 0 := by rw [huz0, zero_mul]
        simp [hzero]
      rw [hLHS0, huz0, zero_mul]
    · push Not at huz
      have hu_pos : 0 < (Bridge.iidDist PU n).pmf u := by
        by_contra h; push Not at h
        have h0 : (Bridge.iidDist PU n).pmf u = 0 := le_antisymm h ((Bridge.iidDist PU n).nonneg u)
        simp [h0] at huz
      have hv_pos : 0 < (VZ.power n).trans u z := by
        by_contra h; push Not at h
        have h0 : (VZ.power n).trans u z = 0 := le_antisymm h ((VZ.power n).nonneg u z)
        simp [h0] at huz
      have hpz_pos : 0 < (Bridge.iidDist PZ n).pmf z := by
        change 0 < ∏ i : Fin n, PZ.pmf (z i)
        refine Finset.prod_pos fun i _ => ?_
        have hui : 0 < PU.pmf (u i) := by
          by_contra h; push Not at h
          have h0 : PU.pmf (u i) = 0 := le_antisymm h (PU.nonneg _)
          have hp0 : (Bridge.iidDist PU n).pmf u = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
          linarith
        have hvi : 0 < VZ.trans (u i) (z i) := by
          by_contra h; push Not at h
          have h0 : VZ.trans (u i) (z i) = 0 := le_antisymm h (VZ.nonneg _ _)
          have hp0 : (VZ.power n).trans u z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
          linarith
        calc (0 : ℝ) < PU.pmf (u i) * VZ.trans (u i) (z i) := mul_pos hui hvi
          _ ≤ ∑ a : U, PU.pmf a * VZ.trans a (z i) :=
              Finset.single_le_sum (fun a _ => mul_nonneg (PU.nonneg a) (VZ.nonneg a (z i))) (Finset.mem_univ (u i))
      -- For every `r`, `R_{e.symm (u, r)}(z) > 0` (since the `a0` term alone is `> 0`)
      have hr_pos : ∀ r : Rest → (Fin n → U), 0 < (singleCBOut VZ hM hKS (e.symm (u, r))).pmf z := by
        intro r
        have ha0 : e.symm (u, r) a0 = u := by simp [e]
        simp only [singleCBOut]
        apply mul_pos (by positivity)
        calc (0 : ℝ) < (VZ.power n).trans u z := hv_pos
          _ = (VZ.power n).trans (e.symm (u, r) a0) z := by rw [ha0]
          _ ≤ ∑ a : Fin M × Fin KS, (VZ.power n).trans (e.symm (u, r) a) z :=
              Finset.single_le_sum (fun a _ => (VZ.power n).nonneg _ _) (Finset.mem_univ a0)
      -- Factor out `(Bridge.iidDist PU n).pmf u * (VZ.power n).trans u z` and apply `sum_mul_log_le_log_sum` to `PRest`!
      have hfactor : (∑ r : Rest → (Fin n → U),
          if (singleCBOut VZ hM hKS (e.symm (u, r))).pmf z ≤ 0 then 0
          else (singleCBDist PU n M KS).pmf (e.symm (u, r)) * (VZ.power n).trans (e.symm (u, r) a0) z *
            Real.log ((singleCBOut VZ hM hKS (e.symm (u, r))).pmf z / (Bridge.iidDist PZ n).pmf z)) =
          ((Bridge.iidDist PU n).pmf u * (VZ.power n).trans u z) *
            ∑ r : Rest → (Fin n → U), PRest.pmf r *
              Real.log ((singleCBOut VZ hM hKS (e.symm (u, r))).pmf z / (Bridge.iidDist PZ n).pmf z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have ha0 : e.symm (u, r) a0 = u := by simp [e]
        have hcb_split : (singleCBDist PU n M KS).pmf (e.symm (u, r)) =
            (Bridge.iidDist PU n).pmf u * PRest.pmf r := by
          simp only [singleCBDist, PRest]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0), ha0]
          congr 1; symm
          refine Finset.prod_bij (fun (b : Rest) _ => b.1)
            (fun b _ => Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩)
            (fun b1 _ b2 _ h => Subtype.ext h)
            (fun a ha => ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩)
            (fun b _ => by simp [e, b.2])
        rw [if_neg (not_le.mpr (hr_pos r)), ha0, hcb_split]; ring
      rw [hfactor]
      apply mul_le_mul_of_nonneg_left _ huz.le
      have hj := sum_mul_log_le_log_sum PRest
        (fun r => (singleCBOut VZ hM hKS (e.symm (u, r))).pmf z / (Bridge.iidDist PZ n).pmf z)
        (fun r => div_pos (hr_pos r) hpz_pos)
      refine hj.trans (Real.log_le_log ?_ ?_)
      · refine Finset.sum_pos' (fun r _ => mul_nonneg (PRest.nonneg r) (div_pos (hr_pos r) hpz_pos).le) ?_
        obtain ⟨r0, _, hr0⟩ : ∃ r0 ∈ Finset.univ, 0 < PRest.pmf r0 := by
          by_contra h; push Not at h
          have h0 : (∑ r : Rest → (Fin n → U), PRest.pmf r) = 0 :=
            Finset.sum_eq_zero fun r hr => le_antisymm (h r hr) (PRest.nonneg r)
          linarith [PRest.sum_one]
        exact ⟨r0, Finset.mem_univ _, mul_pos hr0 (div_pos (hr_pos r0) hpz_pos)⟩
      · -- Compute `E_{r ~ PRest}[ R_{e.symm (u, r)}(z) / PZ^n(z) ] ≤ 1 + exp(ι(u; z)) / (M * KS)`!
        have hexp_eq : Real.exp (infoDensN PU VZ u z) = (VZ.power n).trans u z / (Bridge.iidDist PZ n).pmf z := by
          unfold infoDensN DMC.power Bridge.iidDist
          rw [Real.exp_sum, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hvi : 0 < VZ.trans (u i) (z i) := by
            by_contra h; push Not at h
            have h0 : VZ.trans (u i) (z i) = 0 := le_antisymm h (VZ.nonneg _ _)
            have hp0 : (VZ.power n).trans u z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
            linarith
          have hpzi : 0 < PZ.pmf (z i) := by
            by_contra h; push Not at h
            have h0 : PZ.pmf (z i) = 0 := le_antisymm h (PZ.nonneg _)
            have hp0 : (Bridge.iidDist PZ n).pmf z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
            linarith
          unfold infoDens
          rw [if_neg (not_or.mpr ⟨not_le.mpr hvi, not_le.mpr hpzi⟩), Real.exp_log (div_pos hvi hpzi)]
        have havg_rest : ∀ b : Rest,
            (∑ r : Rest → (Fin n → U), PRest.pmf r * (VZ.power n).trans (r b) z) = (Bridge.iidDist PZ n).pmf z := by
          intro b
          simp only [PRest]
          have hprod : ∀ r : Rest → (Fin n → U),
              (∏ b' : Rest, (Bridge.iidDist PU n).pmf (r b')) * (VZ.power n).trans (r b) z =
              ∏ b' : Rest, if b' = b then (Bridge.iidDist PU n).pmf (r b') * (VZ.power n).trans (r b') z
                else (Bridge.iidDist PU n).pmf (r b') := by
            intro r
            have h1 := (Finset.mul_prod_erase Finset.univ (fun b' => (Bridge.iidDist PU n).pmf (r b')) (Finset.mem_univ b)).symm
            have h2 := (Finset.mul_prod_erase Finset.univ
              (fun b' => if b' = b then (Bridge.iidDist PU n).pmf (r b') * (VZ.power n).trans (r b') z
                else (Bridge.iidDist PU n).pmf (r b')) (Finset.mem_univ b)).symm
            have hrest : (∏ b' ∈ Finset.univ.erase b,
                if b' = b then (Bridge.iidDist PU n).pmf (r b') * (VZ.power n).trans (r b') z
                else (Bridge.iidDist PU n).pmf (r b')) = ∏ b' ∈ Finset.univ.erase b, (Bridge.iidDist PU n).pmf (r b') :=
              Finset.prod_congr rfl fun b' hb' => by simp [Finset.ne_of_mem_erase hb']
            rw [h1, h2, hrest]; simp only [↓reduceIte]; ring
          rw [Finset.sum_congr rfl fun r _ => hprod r]
          rw [← Fintype.prod_sum (fun (b' : Rest) (u' : Fin n → U) =>
            if b' = b then (Bridge.iidDist PU n).pmf u' * (VZ.power n).trans u' z else (Bridge.iidDist PU n).pmf u')]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
          have hrest1 : (∏ b' ∈ Finset.univ.erase b, ∑ u' : Fin n → U,
              if b' = b then (Bridge.iidDist PU n).pmf u' * (VZ.power n).trans u' z
              else (Bridge.iidDist PU n).pmf u') = 1 :=
            Finset.prod_eq_one fun b' hb' => by simp [Finset.ne_of_mem_erase hb', (Bridge.iidDist PU n).sum_one]
          rw [hrest1, mul_one]; simp only [↓reduceIte]
          have h1 : ∀ u' : Fin n → U, (Bridge.iidDist PU n).pmf u' * (VZ.power n).trans u' z =
              ∏ i : Fin n, (PU.pmf (u' i) * VZ.trans (u' i) (z i)) := fun u' => by
            simp only [Bridge.iidDist, DMC.power, Finset.prod_mul_distrib]
          simp_rw [h1]
          rw [← Fintype.prod_sum (fun (i : Fin n) (a : U) => PU.pmf a * VZ.trans a (z i))]
          rfl
        have hsum_R : (∑ r : Rest → (Fin n → U), PRest.pmf r *
            ((singleCBOut VZ hM hKS (e.symm (u, r))).pmf z / (Bridge.iidDist PZ n).pmf z)) =
            ((Fintype.card Rest : ℝ) / ((M : ℝ) * (KS : ℝ))) +
              ((VZ.power n).trans u z / (Bridge.iidDist PZ n).pmf z) / ((M : ℝ) * (KS : ℝ)) := by
          have hsplit : ∀ r : Rest → (Fin n → U),
              (singleCBOut VZ hM hKS (e.symm (u, r))).pmf z =
                (1 / ((M : ℝ) * (KS : ℝ))) * ((VZ.power n).trans u z + ∑ b : Rest, (VZ.power n).trans (r b) z) := by
            intro r
            simp only [singleCBOut]
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
            have ha0 : e.symm (u, r) a0 = u := by simp [e]
            rw [ha0]; congr 1; symm
            refine Finset.sum_bij (fun (b : Rest) _ => b.1)
              (fun b _ => Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩)
              (fun b1 _ b2 _ h => Subtype.ext h)
              (fun a ha => ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩)
              (fun b _ => by simp [e, b.2])
          simp_rw [hsplit]
          have hrew : ∀ r : Rest → (Fin n → U),
              PRest.pmf r * ((1 / ((M : ℝ) * (KS : ℝ))) *
                ((VZ.power n).trans u z + ∑ b : Rest, (VZ.power n).trans (r b) z) / (Bridge.iidDist PZ n).pmf z) =
              PRest.pmf r * (((VZ.power n).trans u z / (Bridge.iidDist PZ n).pmf z) / ((M : ℝ) * (KS : ℝ))) +
                (1 / (((M : ℝ) * (KS : ℝ)) * (Bridge.iidDist PZ n).pmf z)) *
                  ∑ b : Rest, PRest.pmf r * (VZ.power n).trans (r b) z := by
            intro r
            have h1 : (1 / ((M : ℝ) * (KS : ℝ))) * ((VZ.power n).trans u z + ∑ b : Rest, (VZ.power n).trans (r b) z) /
                (Bridge.iidDist PZ n).pmf z =
                ((VZ.power n).trans u z / (Bridge.iidDist PZ n).pmf z) / ((M : ℝ) * (KS : ℝ)) +
                (1 / (((M : ℝ) * (KS : ℝ)) * (Bridge.iidDist PZ n).pmf z)) * ∑ b : Rest, (VZ.power n).trans (r b) z := by
              field_simp [hMK.ne', hpz_pos.ne']
            rw [h1, mul_add]
            congr 1
            rw [← mul_assoc, mul_comm (PRest.pmf r), mul_assoc, Finset.mul_sum]
          simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, PRest.sum_one, one_mul]
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp_rw [havg_rest, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hMK.ne', hpz_pos.ne']
          ring
        rw [hsum_R, hexp_eq]
        have hcard_le : (Fintype.card Rest : ℝ) ≤ (M : ℝ) * (KS : ℝ) := by
          have h1 : Fintype.card Rest ≤ Fintype.card (Fin M × Fin KS) := Fintype.card_subtype_le _
          have h2 : Fintype.card (Fin M × Fin KS) = M * KS := by simp
          exact_mod_cast h1.trans_eq h2
        have hdiv_le : (Fintype.card Rest : ℝ) / ((M : ℝ) * (KS : ℝ)) ≤ 1 := (div_le_one hMK).mpr hcard_le
        linarith
  calc (1 / ((M : ℝ) * (KS : ℝ))) * ∑ a : Fin M × Fin KS, ∑ cb : SingleCB U n M KS, ∑ z : Fin n → Z,
          (if (singleCBOut VZ hM hKS cb).pmf z ≤ 0 then (0 : ℝ)
           else (singleCBDist PU n M KS).pmf cb * (VZ.power n).trans (cb a) z *
             Real.log ((singleCBOut VZ hM hKS cb).pmf z / (Bridge.iidDist PZ n).pmf z))
      ≤ (1 / ((M : ℝ) * (KS : ℝ))) * ∑ _a : Fin M × Fin KS,
          ∑ u : Fin n → U, ∑ z : Fin n → Z,
            (Bridge.iidDist PU n).pmf u * (VZ.power n).trans u z *
              Real.log (1 + Real.exp (infoDensN PU VZ u z) / ((M : ℝ) * (KS : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => heach a) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [hMp.ne', hKSp.ne']

/-- Exact KL decomposition for `singleCBDist`:
    `E_{cb}[D(R_{cb} ‖ Q_0^{⊗ n})] = E_{cb}[D(R_{cb} ‖ P_Z^{⊗ n})] + n * D(P_Z ‖ Q_0)`. -/
lemma singleCBDist_kl_decomp (PU : ProbDist U) (VZ : DMC U Z) (Q0 : ProbDist Z)
    (hac : ∀ u, AbsCont (dmcRow VZ u) Q0) {n M KS : ℕ} (hM : 0 < M) (hKS : 0 < KS) :
    let PZ := outDist VZ PU
    (∑ cb : SingleCB U n M KS, (singleCBDist PU n M KS).pmf cb *
      klNats (singleCBOut VZ hM hKS cb) (Bridge.iidDist Q0 n)) =
    (∑ cb : SingleCB U n M KS, (singleCBDist PU n M KS).pmf cb *
      klNats (singleCBOut VZ hM hKS cb) (Bridge.iidDist PZ n)) +
      (n : ℝ) * klNats PZ Q0 := by
  intro PZ
  have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hKSp : (0 : ℝ) < (KS : ℝ) := Nat.cast_pos.mpr hKS
  have havg : ∀ z : Fin n → Z,
      (∑ cb : SingleCB U n M KS, (singleCBDist PU n M KS).pmf cb * (singleCBOut VZ hM hKS cb).pmf z) =
        (Bridge.iidDist PZ n).pmf z := by
    intro z
    simp only [singleCBOut]
    simp_rw [mul_left_comm _ (1 / ((M : ℝ) * (KS : ℝ))), ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have heach : ∀ a : Fin M × Fin KS,
        (∑ cb : SingleCB U n M KS, (singleCBDist PU n M KS).pmf cb * (VZ.power n).trans (cb a) z) =
          (Bridge.iidDist PZ n).pmf z := by
      intro a
      rw [singleCBDist_marginal_one PU a (fun u => (VZ.power n).trans u z)]
      have h1 : ∀ u : Fin n → U, (Bridge.iidDist PU n).pmf u * (VZ.power n).trans u z =
          ∏ i : Fin n, (PU.pmf (u i) * VZ.trans (u i) (z i)) := fun u => by
        simp only [Bridge.iidDist, DMC.power, Finset.prod_mul_distrib]
      simp_rw [h1]
      rw [← Fintype.prod_sum (fun (i : Fin n) (u : U) => PU.pmf u * VZ.trans u (z i))]
      rfl
    have hsum : (∑ a : Fin M × Fin KS, ∑ cb : SingleCB U n M KS,
        (singleCBDist PU n M KS).pmf cb * (VZ.power n).trans (cb a) z) =
        ∑ _a : Fin M × Fin KS, (Bridge.iidDist PZ n).pmf z :=
      Finset.sum_congr rfl fun a _ => heach a
    simp_rw [← Finset.mul_sum]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [hMp.ne', hKSp.ne']
  have hac_PZ : AbsCont PZ Q0 := fun z hz => by
    simp only [PZ, outDist_pmf]
    exact Finset.sum_eq_zero fun u _ => by rw [show VZ.trans u z = 0 from hac u z hz, mul_zero]
  have hiid_kl : klNats (Bridge.iidDist PZ n) (Bridge.iidDist Q0 n) = (n : ℝ) * klNats PZ Q0 := by
    rw [klNats_eq_sum, klNats_eq_sum]
    have hlog_split : ∀ z : Fin n → Z,
        (if (Bridge.iidDist PZ n).pmf z ≤ 0 then 0
         else (Bridge.iidDist PZ n).pmf z * Real.log ((Bridge.iidDist PZ n).pmf z / (Bridge.iidDist Q0 n).pmf z)) =
        ∑ i : Fin n, (Bridge.iidDist PZ n).pmf z *
          (if PZ.pmf (z i) ≤ 0 then 0 else Real.log (PZ.pmf (z i) / Q0.pmf (z i))) := by
      intro z
      by_cases hz : (Bridge.iidDist PZ n).pmf z ≤ 0
      · have hz0 : (Bridge.iidDist PZ n).pmf z = 0 := le_antisymm hz ((Bridge.iidDist PZ n).nonneg z)
        simp [hz0]
      · push Not at hz
        rw [if_neg (not_le.mpr hz)]
        have hpos : ∀ i : Fin n, 0 < PZ.pmf (z i) := fun i => by
          by_contra h; push Not at h
          have h0 : PZ.pmf (z i) = 0 := le_antisymm h (PZ.nonneg _)
          have hp0 : (Bridge.iidDist PZ n).pmf z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
          linarith
        have hqpos : ∀ i : Fin n, 0 < Q0.pmf (z i) := fun i => by
          by_contra h; push Not at h
          have h0 : Q0.pmf (z i) = 0 := le_antisymm h (Q0.nonneg _)
          linarith [hpos i, hac_PZ (z i) h0]
        rw [← Finset.mul_sum]; congr 1
        have hdiv : (Bridge.iidDist PZ n).pmf z / (Bridge.iidDist Q0 n).pmf z =
            ∏ i : Fin n, (PZ.pmf (z i) / Q0.pmf (z i)) := by
          simp only [Bridge.iidDist, Finset.prod_div_distrib]
        rw [hdiv, Real.log_prod fun i _ => (div_pos (hpos i) (hqpos i)).ne']
        refine Finset.sum_congr rfl fun i _ => by rw [if_neg (not_le.mpr (hpos i))]
    simp_rw [hlog_split]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin n,
        (∑ z : Fin n → Z, (Bridge.iidDist PZ n).pmf z *
          if PZ.pmf (z i) ≤ 0 then 0 else Real.log (PZ.pmf (z i) / Q0.pmf (z i))) =
        ∑ a : Z, if PZ.pmf a ≤ 0 then 0 else PZ.pmf a * Real.log (PZ.pmf a / Q0.pmf a) := by
      intro i
      have h1 : (∑ z : Fin n → Z, (Bridge.iidDist PZ n).pmf z *
          if PZ.pmf (z i) ≤ 0 then 0 else Real.log (PZ.pmf (z i) / Q0.pmf (z i))) =
          ∑ z : Fin n → Z, ∏ j : Fin n,
            if j = i then (if PZ.pmf (z j) ≤ 0 then 0 else PZ.pmf (z j) * Real.log (PZ.pmf (z j) / Q0.pmf (z j)))
            else PZ.pmf (z j) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        have h2 := (Finset.mul_prod_erase Finset.univ (fun j => PZ.pmf (z j)) (Finset.mem_univ i)).symm
        have h3 := (Finset.mul_prod_erase Finset.univ
          (fun j => if j = i then (if PZ.pmf (z j) ≤ 0 then 0 else PZ.pmf (z j) * Real.log (PZ.pmf (z j) / Q0.pmf (z j)))
                    else PZ.pmf (z j)) (Finset.mem_univ i)).symm
        have hrest : (∏ j ∈ Finset.univ.erase i,
            if j = i then (if PZ.pmf (z j) ≤ 0 then 0 else PZ.pmf (z j) * Real.log (PZ.pmf (z j) / Q0.pmf (z j)))
            else PZ.pmf (z j)) = ∏ j ∈ Finset.univ.erase i, PZ.pmf (z j) :=
          Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
        change (∏ j : Fin n, PZ.pmf (z j)) * _ = _
        rw [h2, h3, hrest]; simp only [↓reduceIte]
        split_ifs <;> ring
      rw [h1, ← Fintype.prod_sum (fun (j : Fin n) (a : Z) =>
        if j = i then (if PZ.pmf a ≤ 0 then 0 else PZ.pmf a * Real.log (PZ.pmf a / Q0.pmf a)) else PZ.pmf a)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest1 : (∏ j ∈ Finset.univ.erase i, ∑ a : Z,
          if j = i then (if PZ.pmf a ≤ 0 then 0 else PZ.pmf a * Real.log (PZ.pmf a / Q0.pmf a)) else PZ.pmf a) = 1 :=
        Finset.prod_eq_one fun j hj => by simp [Finset.ne_of_mem_erase hj, PZ.sum_one]
      rw [hrest1, mul_one]; simp only [↓reduceIte]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hiid_kl]
  have hdiff : ∀ cb : SingleCB U n M KS,
      (singleCBDist PU n M KS).pmf cb * klNats (singleCBOut VZ hM hKS cb) (Bridge.iidDist Q0 n) =
      (singleCBDist PU n M KS).pmf cb * klNats (singleCBOut VZ hM hKS cb) (Bridge.iidDist PZ n) +
      ∑ z : Fin n → Z,
        (singleCBDist PU n M KS).pmf cb * (singleCBOut VZ hM hKS cb).pmf z *
          (if (Bridge.iidDist PZ n).pmf z ≤ 0 then 0
           else Real.log ((Bridge.iidDist PZ n).pmf z / (Bridge.iidDist Q0 n).pmf z)) := by
    intro cb
    by_cases hcb : (singleCBDist PU n M KS).pmf cb ≤ 0
    · have h0 : (singleCBDist PU n M KS).pmf cb = 0 := le_antisymm hcb ((singleCBDist PU n M KS).nonneg cb)
      simp [h0]
    · push Not at hcb
      rw [klNats_eq_sum, klNats_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      set r := (singleCBOut VZ hM hKS cb).pmf z
      by_cases hr : r ≤ 0
      · have hr0 : r = 0 := le_antisymm hr ((singleCBOut VZ hM hKS cb).nonneg z)
        simp [hr0]
      · push Not at hr
        have hpz_pos : 0 < (Bridge.iidDist PZ n).pmf z := by
          rw [← havg z]
          calc (0 : ℝ) < (singleCBDist PU n M KS).pmf cb * r := mul_pos hcb hr
            _ ≤ _ := Finset.single_le_sum (fun cb' _ => mul_nonneg ((singleCBDist PU n M KS).nonneg cb')
                ((singleCBOut VZ hM hKS cb').nonneg z)) (Finset.mem_univ cb)
        have hq0_pos : 0 < (Bridge.iidDist Q0 n).pmf z := by
          by_contra h; push Not at h
          have h0 : (Bridge.iidDist Q0 n).pmf z = 0 := le_antisymm h ((Bridge.iidDist Q0 n).nonneg z)
          change (∏ i : Fin n, Q0.pmf (z i)) = 0 at h0
          obtain ⟨i0, _, hi0⟩ := Finset.prod_eq_zero_iff.mp h0
          have : (Bridge.iidDist PZ n).pmf z = 0 := Finset.prod_eq_zero (Finset.mem_univ i0) (hac_PZ (z i0) hi0)
          linarith
        simp only [not_le.mpr hr, not_le.mpr hpz_pos, ↓reduceIte]
        have hlog : Real.log (r / (Bridge.iidDist Q0 n).pmf z) =
            Real.log (r / (Bridge.iidDist PZ n).pmf z) +
            Real.log ((Bridge.iidDist PZ n).pmf z / (Bridge.iidDist Q0 n).pmf z) := by
          rw [← Real.log_mul (div_pos hr hpz_pos).ne' (div_pos hpz_pos hq0_pos).ne']
          congr 1; field_simp [hpz_pos.ne', hq0_pos.ne']
        rw [hlog]; ring
  simp_rw [hdiff]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm, klNats_eq_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul, havg z]
  split_ifs <;> ring

end SingleLayerCoding

/-! ## Two-Layer Deterministic Superposition Coding (Error + Resolvability Bounds) -/

section TwoLayerCoding

variable {U X Y1 Y2 Z : Type*} [Fintype U] [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- Marginal of `superCBDist` on `(cb.1 (m2, s), cb.2 (m1, m2, s), cb.1 (m2', s'))`
    when `(m2, s) ≠ (m2', s')`. -/
lemma superCBDist_cloud_pair_marginal (PU : ProbDist U) (K : DMC U X) {n M1 M2 KS : ℕ}
    (m1 : Fin M1) (m2 m2' : Fin M2) (s s' : Fin KS) (hne : (m2, s) ≠ (m2', s'))
    (f : (Fin n → U) → (Fin n → X) → (Fin n → U) → ℝ) :
    (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
      f (cb.1 (m2, s)) (cb.2 (m1, m2, s)) (cb.1 (m2', s'))) =
    ∑ u : Fin n → U, ∑ x : Fin n → X, ∑ u' : Fin n → U,
      (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (Bridge.iidDist PU n).pmf u' * f u x u' := by
  simp only [superCBDist]
  rw [Fintype.sum_prod_type]
  -- Integrate out all satellites except `a0 = (m1, m2, s)`
  let a0 : Fin M1 × Fin M2 × Fin KS := (m1, m2, s)
  have hsat : ∀ uc : (Fin M2 × Fin KS) → (Fin n → U),
      (∑ xc : (Fin M1 × Fin M2 × Fin KS) → (Fin n → X),
        (∏ a : Fin M1 × Fin M2 × Fin KS, (K.power n).trans (uc (a.2.1, a.2.2)) (xc a)) *
          f (uc (m2, s)) (xc a0) (uc (m2', s'))) =
      ∑ x : Fin n → X, (K.power n).trans (uc (m2, s)) x * f (uc (m2, s)) x (uc (m2', s')) := by
    intro uc
    have hprod : ∀ xc : (Fin M1 × Fin M2 × Fin KS) → (Fin n → X),
        (∏ a : Fin M1 × Fin M2 × Fin KS, (K.power n).trans (uc (a.2.1, a.2.2)) (xc a)) *
          f (uc (m2, s)) (xc a0) (uc (m2', s')) =
        ∏ a : Fin M1 × Fin M2 × Fin KS,
          if a = a0 then (K.power n).trans (uc (m2, s)) (xc a) * f (uc (m2, s)) (xc a) (uc (m2', s'))
          else (K.power n).trans (uc (a.2.1, a.2.2)) (xc a) := by
      intro xc
      have h1 := (Finset.mul_prod_erase Finset.univ
        (fun a : Fin M1 × Fin M2 × Fin KS => (K.power n).trans (uc (a.2.1, a.2.2)) (xc a))
        (Finset.mem_univ a0)).symm
      have h2 := (Finset.mul_prod_erase Finset.univ
        (fun a : Fin M1 × Fin M2 × Fin KS =>
          if a = a0 then (K.power n).trans (uc (m2, s)) (xc a) * f (uc (m2, s)) (xc a) (uc (m2', s'))
          else (K.power n).trans (uc (a.2.1, a.2.2)) (xc a))
        (Finset.mem_univ a0)).symm
      have hrest : (∏ a ∈ Finset.univ.erase a0,
          if a = a0 then (K.power n).trans (uc (m2, s)) (xc a) * f (uc (m2, s)) (xc a) (uc (m2', s'))
          else (K.power n).trans (uc (a.2.1, a.2.2)) (xc a)) =
          ∏ a ∈ Finset.univ.erase a0, (K.power n).trans (uc (a.2.1, a.2.2)) (xc a) :=
        Finset.prod_congr rfl fun a ha => by simp [Finset.ne_of_mem_erase ha]
      rw [h1, h2, hrest]; simp only [↓reduceIte, a0]; ring
    rw [Finset.sum_congr rfl fun xc _ => hprod xc]
    rw [← Fintype.prod_sum (fun (a : Fin M1 × Fin M2 × Fin KS) (x : Fin n → X) =>
      if a = a0 then (K.power n).trans (uc (m2, s)) x * f (uc (m2, s)) x (uc (m2', s'))
      else (K.power n).trans (uc (a.2.1, a.2.2)) x)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0)]
    have hrest1 : (∏ a ∈ Finset.univ.erase a0, ∑ x : Fin n → X,
        if a = a0 then (K.power n).trans (uc (m2, s)) x * f (uc (m2, s)) x (uc (m2', s'))
        else (K.power n).trans (uc (a.2.1, a.2.2)) x) = 1 :=
      Finset.prod_eq_one fun a ha => by simp [Finset.ne_of_mem_erase ha, (K.power n).sum_one]
    rw [hrest1, mul_one]; simp only [↓reduceIte]
  have h1 : ∀ uc : (Fin M2 × Fin KS) → (Fin n → U),
      (∑ xc : (Fin M1 × Fin M2 × Fin KS) → (Fin n → X),
        ((∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf (uc t)) *
         (∏ a : Fin M1 × Fin M2 × Fin KS, (K.power n).trans (uc (a.2.1, a.2.2)) (xc a))) *
          f (uc (m2, s)) (xc a0) (uc (m2', s'))) =
      (∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf (uc t)) *
        ∑ x : Fin n → X, (K.power n).trans (uc (m2, s)) x * f (uc (m2, s)) x (uc (m2', s')) := by
    intro uc
    simp_rw [mul_assoc, ← Finset.mul_sum, hsat uc]
  have h1' : (∑ uc : (Fin M2 × Fin KS) → (Fin n → U),
      ∑ xc : (Fin M1 × Fin M2 × Fin KS) → (Fin n → X),
        ((∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf (uc t)) *
         (∏ a : Fin M1 × Fin M2 × Fin KS, (K.power n).trans (uc (a.2.1, a.2.2)) (xc a))) *
          f (uc (m2, s)) (xc (m1, m2, s)) (uc (m2', s'))) =
      ∑ uc : (Fin M2 × Fin KS) → (Fin n → U),
        (∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf (uc t)) *
          ∑ x : Fin n → X, (K.power n).trans (uc (m2, s)) x * f (uc (m2, s)) x (uc (m2', s')) :=
    Finset.sum_congr rfl fun uc _ => h1 uc
  rw [h1']
  -- Now pull out `t1 = (m2, s)` and `t2 = (m2', s')` via an equivalence
  let t1 : Fin M2 × Fin KS := (m2, s)
  let t2 : Fin M2 × Fin KS := (m2', s')
  let Rest := { t : Fin M2 × Fin KS // t ≠ t1 ∧ t ≠ t2 }
  let e : ((Fin M2 × Fin KS) → (Fin n → U)) ≃ ((Fin n → U) × (Fin n → U) × (Rest → (Fin n → U))) :=
    { toFun := fun uc => (uc t1, uc t2, fun r => uc r.1)
      invFun := fun p t =>
        if h1 : t = t1 then p.1
        else if h2 : t = t2 then p.2.1
        else p.2.2 ⟨t, h1, h2⟩
      left_inv := fun uc => by
        funext t
        by_cases h1 : t = t1
        · subst h1; simp
        · by_cases h2 : t = t2
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨u, u', r⟩ => by
        refine Prod.ext (by simp) (Prod.ext ?_ ?_)
        · dsimp only [t1, t2]; rw [dif_neg hne.symm, dif_pos rfl]
        · funext ⟨t, h1, h2⟩; simp [h1, h2] }
  rw [Fintype.sum_equiv e _ (fun p =>
    (∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf (e.symm p t)) *
      ∑ x : Fin n → X, (K.power n).trans p.1 x * f p.1 x p.2.1)
    (fun uc => by
      have he : e.symm (e uc) = uc := e.symm_apply_apply uc
      rw [he]; rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type]
  have hswap : (∑ u' : Fin n → U, ∑ r : Rest → (Fin n → U),
      (∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf (e.symm (u, u', r) t)) *
        ∑ x : Fin n → X, (K.power n).trans u x * f u x u') =
      ∑ u' : Fin n → U,
        ((Bridge.iidDist PU n).pmf u * (Bridge.iidDist PU n).pmf u') *
          ∑ x : Fin n → X, (K.power n).trans u x * f u x u' := by
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hsplit : ∀ r : Rest → (Fin n → U),
        (∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf (e.symm (u, u', r) t)) =
        ((Bridge.iidDist PU n).pmf u * (Bridge.iidDist PU n).pmf u') *
          ∏ b : Rest, (Bridge.iidDist PU n).pmf (r b) := by
      intro r
      have ht1 : e.symm (u, u', r) t1 = u := by simp [e]
      have ht2 : e.symm (u, u', r) t2 = u' := by
        change (if h1 : t2 = t1 then u else if h2 : t2 = t2 then u' else r ⟨t2, h1, h2⟩) = u'
        rw [dif_neg hne.symm, dif_pos rfl]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t1), ht1]
      have ht2_mem : t2 ∈ Finset.univ.erase t1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t2⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase t1) _ ht2_mem, ht2, ← mul_assoc]
      congr 1; symm
      refine Finset.prod_bij (fun (b : Rest) _ => b.1)
        (fun b _ => Finset.mem_erase.mpr ⟨b.2.2, Finset.mem_erase.mpr ⟨b.2.1, Finset.mem_univ _⟩⟩)
        (fun b1 _ b2 _ h => Subtype.ext h)
        (fun t ht => by
          have ht' := Finset.mem_erase.mp ht
          have ht'' := Finset.mem_erase.mp ht'.2
          exact ⟨⟨t, ht''.1, ht'.1⟩, Finset.mem_univ _, rfl⟩)
        (fun b _ => by simp [e, b.2.1, b.2.2])
    simp_rw [hsplit, ← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Rest) (v : Fin n → U) => (Bridge.iidDist PU n).pmf v)]
    simp [(Bridge.iidDist PU n).sum_one]
  rw [hswap]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u' _ => by ring

/-- Marginal of `superCBDist` on `(cb.1 (m2, s), cb.2 (m1, m2, s), cb.2 (m1', m2, s))`
    when `m1 ≠ m1'`. -/
lemma superCBDist_sat_pair_marginal (PU : ProbDist U) (K : DMC U X) {n M1 M2 KS : ℕ}
    (m1 m1' : Fin M1) (m2 : Fin M2) (s : Fin KS) (hne : m1 ≠ m1')
    (f : (Fin n → U) → (Fin n → X) → (Fin n → X) → ℝ) :
    (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
      f (cb.1 (m2, s)) (cb.2 (m1, m2, s)) (cb.2 (m1', m2, s))) =
    ∑ u : Fin n → U, ∑ x : Fin n → X, ∑ x' : Fin n → X,
      (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (K.power n).trans u x' * f u x x' := by
  simp only [superCBDist]
  rw [Fintype.sum_prod_type]
  let a1 : Fin M1 × Fin M2 × Fin KS := (m1, m2, s)
  let a2 : Fin M1 × Fin M2 × Fin KS := (m1', m2, s)
  have ha_ne : a1 ≠ a2 := fun h => hne (congrArg Prod.fst h)
  -- Integrate out all satellites except `a1` and `a2`
  let RestA := { a : Fin M1 × Fin M2 × Fin KS // a ≠ a1 ∧ a ≠ a2 }
  let eA : ((Fin M1 × Fin M2 × Fin KS) → (Fin n → X)) ≃
      ((Fin n → X) × (Fin n → X) × (RestA → (Fin n → X))) :=
    { toFun := fun xc => (xc a1, xc a2, fun r => xc r.1)
      invFun := fun p a =>
        if h1 : a = a1 then p.1
        else if h2 : a = a2 then p.2.1
        else p.2.2 ⟨a, h1, h2⟩
      left_inv := fun xc => by
        funext a
        by_cases h1 : a = a1
        · subst h1; simp
        · by_cases h2 : a = a2
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨x, x', r⟩ => by
        refine Prod.ext (by simp) (Prod.ext ?_ ?_)
        · simp [ha_ne.symm]
        · funext ⟨a, h1, h2⟩; simp [h1, h2] }
  have hsat : ∀ uc : (Fin M2 × Fin KS) → (Fin n → U),
      (∑ xc : (Fin M1 × Fin M2 × Fin KS) → (Fin n → X),
        (∏ a : Fin M1 × Fin M2 × Fin KS, (K.power n).trans (uc (a.2.1, a.2.2)) (xc a)) *
          f (uc (m2, s)) (xc a1) (xc a2)) =
      ∑ x : Fin n → X, ∑ x' : Fin n → X,
        (K.power n).trans (uc (m2, s)) x * (K.power n).trans (uc (m2, s)) x' * f (uc (m2, s)) x x' := by
    intro uc
    rw [Fintype.sum_equiv eA _ (fun p =>
      (∏ a : Fin M1 × Fin M2 × Fin KS, (K.power n).trans (uc (a.2.1, a.2.2)) (eA.symm p a)) *
        f (uc (m2, s)) p.1 p.2.1)
      (fun xc => by
        have he : eA.symm (eA xc) = xc := eA.symm_apply_apply xc
        rw [he]; rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => ?_
    dsimp only
    rw [← Finset.sum_mul]
    congr 1
    have hsplit : ∀ r : RestA → (Fin n → X),
        (∏ a : Fin M1 × Fin M2 × Fin KS, (K.power n).trans (uc (a.2.1, a.2.2)) (eA.symm (x, x', r) a)) =
        ((K.power n).trans (uc (m2, s)) x * (K.power n).trans (uc (m2, s)) x') *
          ∏ b : RestA, (K.power n).trans (uc (b.1.2.1, b.1.2.2)) (r b) := by
      intro r
      have ha1 : eA.symm (x, x', r) a1 = x := by simp [eA]
      have ha2 : eA.symm (x, x', r) a2 = x' := by simp [eA, ha_ne.symm]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a1), ha1]
      have ha2_mem : a2 ∈ Finset.univ.erase a1 := Finset.mem_erase.mpr ⟨ha_ne.symm, Finset.mem_univ a2⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase a1) _ ha2_mem, ha2, ← mul_assoc]
      congr 1; symm
      refine Finset.prod_bij (fun (b : RestA) _ => b.1)
        (fun b _ => Finset.mem_erase.mpr ⟨b.2.2, Finset.mem_erase.mpr ⟨b.2.1, Finset.mem_univ _⟩⟩)
        (fun b1 _ b2 _ h => Subtype.ext h)
        (fun a ha => by
          have ha' := Finset.mem_erase.mp ha
          have ha'' := Finset.mem_erase.mp ha'.2
          exact ⟨⟨a, ha''.1, ha'.1⟩, Finset.mem_univ _, rfl⟩)
        (fun b _ => by simp [eA, b.2.1, b.2.2])
    simp_rw [hsplit, ← Finset.mul_sum, ← Fintype.prod_sum (fun (b : RestA) (v : Fin n → X) =>
      (K.power n).trans (uc (b.1.2.1, b.1.2.2)) v)]
    have h1 : (∏ b : RestA, ∑ v : Fin n → X, (K.power n).trans (uc (b.1.2.1, b.1.2.2)) v) = 1 :=
      Finset.prod_eq_one fun b _ => (K.power n).sum_one _
    rw [h1, mul_one]
  have h1 : ∀ uc : (Fin M2 × Fin KS) → (Fin n → U),
      (∑ xc : (Fin M1 × Fin M2 × Fin KS) → (Fin n → X),
        ((∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf (uc t)) *
         (∏ a : Fin M1 × Fin M2 × Fin KS, (K.power n).trans (uc (a.2.1, a.2.2)) (xc a))) *
          f (uc (m2, s)) (xc a1) (xc a2)) =
      (∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf (uc t)) *
        ∑ x : Fin n → X, ∑ x' : Fin n → X,
          (K.power n).trans (uc (m2, s)) x * (K.power n).trans (uc (m2, s)) x' * f (uc (m2, s)) x x' := by
    intro uc
    rw [← hsat uc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xc _ => by ring
  have h1' : (∑ uc : (Fin M2 × Fin KS) → (Fin n → U),
      ∑ xc : (Fin M1 × Fin M2 × Fin KS) → (Fin n → X),
        ((∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf (uc t)) *
         (∏ a : Fin M1 × Fin M2 × Fin KS, (K.power n).trans (uc (a.2.1, a.2.2)) (xc a))) *
          f (uc (m2, s)) (xc (m1, m2, s)) (xc (m1', m2, s))) =
      ∑ uc : (Fin M2 × Fin KS) → (Fin n → U),
        (∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf (uc t)) *
          ∑ x : Fin n → X, ∑ x' : Fin n → X,
            (K.power n).trans (uc (m2, s)) x * (K.power n).trans (uc (m2, s)) x' * f (uc (m2, s)) x x' :=
    Finset.sum_congr rfl fun uc _ => h1 uc
  rw [h1']
  -- Now integrate out all clouds except `t0 = (m2, s)`
  let t0 : Fin M2 × Fin KS := (m2, s)
  have hprod_u : ∀ uc : (Fin M2 × Fin KS) → (Fin n → U),
      (∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf (uc t)) *
        (∑ x : Fin n → X, ∑ x' : Fin n → X,
          (K.power n).trans (uc t0) x * (K.power n).trans (uc t0) x' * f (uc t0) x x') =
      ∏ t : Fin M2 × Fin KS,
        if t = t0 then (Bridge.iidDist PU n).pmf (uc t) *
          (∑ x : Fin n → X, ∑ x' : Fin n → X,
            (K.power n).trans (uc t) x * (K.power n).trans (uc t) x' * f (uc t) x x')
        else (Bridge.iidDist PU n).pmf (uc t) := by
    intro uc
    have h1' := (Finset.mul_prod_erase Finset.univ
      (fun t : Fin M2 × Fin KS => (Bridge.iidDist PU n).pmf (uc t)) (Finset.mem_univ t0)).symm
    have h2' := (Finset.mul_prod_erase Finset.univ
      (fun t : Fin M2 × Fin KS =>
        if t = t0 then (Bridge.iidDist PU n).pmf (uc t) *
          (∑ x : Fin n → X, ∑ x' : Fin n → X,
            (K.power n).trans (uc t) x * (K.power n).trans (uc t) x' * f (uc t) x x')
        else (Bridge.iidDist PU n).pmf (uc t))
      (Finset.mem_univ t0)).symm
    have hrest : (∏ t ∈ Finset.univ.erase t0,
        if t = t0 then (Bridge.iidDist PU n).pmf (uc t) *
          (∑ x : Fin n → X, ∑ x' : Fin n → X,
            (K.power n).trans (uc t) x * (K.power n).trans (uc t) x' * f (uc t) x x')
        else (Bridge.iidDist PU n).pmf (uc t)) =
        ∏ t ∈ Finset.univ.erase t0, (Bridge.iidDist PU n).pmf (uc t) :=
      Finset.prod_congr rfl fun t ht => by simp [Finset.ne_of_mem_erase ht]
    rw [h1', h2', hrest]; simp only [↓reduceIte]; ring
  rw [Finset.sum_congr rfl fun uc _ => hprod_u uc]
  rw [← Fintype.prod_sum (fun (t : Fin M2 × Fin KS) (u : Fin n → U) =>
    if t = t0 then (Bridge.iidDist PU n).pmf u *
      (∑ x : Fin n → X, ∑ x' : Fin n → X,
        (K.power n).trans u x * (K.power n).trans u x' * f u x x')
    else (Bridge.iidDist PU n).pmf u)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t0)]
  have hrest1 : (∏ t ∈ Finset.univ.erase t0, ∑ u : Fin n → U,
      if t = t0 then (Bridge.iidDist PU n).pmf u *
        (∑ x : Fin n → X, ∑ x' : Fin n → X,
          (K.power n).trans u x * (K.power n).trans u x' * f u x x')
      else (Bridge.iidDist PU n).pmf u) = 1 :=
    Finset.prod_eq_one fun t ht => by simp [Finset.ne_of_mem_erase ht, (Bridge.iidDist PU n).sum_one]
  rw [hrest1, mul_one]
  simp only [↓reduceIte]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring

/-- Helper: `(K.power n) ∘ (W.power n) = (dmcComp K W).power n`. -/
lemma dmc_power_comp {Y : Type*} [Fintype Y] (K : DMC U X) (W : DMC X Y) (n : ℕ)
    (u : Fin n → U) (y : Fin n → Y) :
    (∑ x : Fin n → X, (K.power n).trans u x * (W.power n).trans x y) =
      ((dmcComp K W).power n).trans u y := by
  simp only [DMC.power, dmcComp]
  have h1 : ∀ x : Fin n → X,
      (∏ i : Fin n, K.trans (u i) (x i)) * (∏ i : Fin n, W.trans (x i) (y i)) =
      ∏ i : Fin n, K.trans (u i) (x i) * W.trans (x i) (y i) := fun x =>
    (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun (i : Fin n) (x : X) => K.trans (u i) x * W.trans x (y i))).symm

/-- Expected cloud-decoding error probability for any receiver `W : DMC X Y` under `superCBDist`. -/
lemma superCBDist_avg_cloud_err {Y : Type*} [Fintype Y]
    (PU : ProbDist U) (K : DMC U X) (W : DMC X Y)
    {n M1 M2 KS : ℕ} (hM1 : 0 < M1) (hM2 : 0 < M2) (hKS : 0 < KS) (τ2 : ℝ) :
    let V := dmcComp K W
    (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
      (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
        ∑ a : Fin M1 × Fin M2 × Fin KS, ∑ y : Fin n → Y,
          (W.power n).trans (cb.2 a) y *
            (if cloudDecoder PU V hM2 τ2 cb.1 (y, a.2.2) ≠ a.2.1 then (1 : ℝ) else 0)) ≤
    (∑ u : Fin n → U, ∑ y : Fin n → Y, (Bridge.iidDist PU n).pmf u * (V.power n).trans u y *
      (if ¬((∀ i : Fin n, 0 < V.trans (u i) (y i)) ∧ τ2 < infoDensN PU V u y) then (1 : ℝ) else 0)) +
    (M2 : ℝ) * Real.exp (-τ2) := by
  intro V
  have hM1p : (0 : ℝ) < (M1 : ℝ) := Nat.cast_pos.mpr hM1
  have hM2p : (0 : ℝ) < (M2 : ℝ) := Nat.cast_pos.mpr hM2
  have hKSp : (0 : ℝ) < (KS : ℝ) := Nat.cast_pos.mpr hKS
  -- Union bound on `cloudDecoder ≠ m2`
  have hpoint : ∀ (cb : SuperCB U X n M1 M2 KS) (a : Fin M1 × Fin M2 × Fin KS) (y : Fin n → Y),
      (if cloudDecoder PU V hM2 τ2 cb.1 (y, a.2.2) ≠ a.2.1 then (1 : ℝ) else 0) ≤
      (if ¬((∀ i : Fin n, 0 < V.trans (cb.1 (a.2.1, a.2.2) i) (y i)) ∧
            τ2 < infoDensN PU V (cb.1 (a.2.1, a.2.2)) y) then (1 : ℝ) else 0) +
      ∑ m2' ∈ Finset.univ.erase a.2.1,
        (if (∀ i : Fin n, 0 < V.trans (cb.1 (m2', a.2.2) i) (y i)) ∧
            τ2 < infoDensN PU V (cb.1 (m2', a.2.2)) y then (1 : ℝ) else 0) := by
    intro cb a y
    by_cases hgood : (∀ i : Fin n, 0 < V.trans (cb.1 (a.2.1, a.2.2) i) (y i)) ∧
        τ2 < infoDensN PU V (cb.1 (a.2.1, a.2.2)) y
    · by_cases hfa : ∃ m2' ∈ Finset.univ.erase a.2.1,
          (∀ i : Fin n, 0 < V.trans (cb.1 (m2', a.2.2) i) (y i)) ∧
            τ2 < infoDensN PU V (cb.1 (m2', a.2.2)) y
      · obtain ⟨m2', hm2', hfa'⟩ := hfa
        have h1 : (1 : ℝ) ≤ ∑ m2'' ∈ Finset.univ.erase a.2.1,
            if (∀ i : Fin n, 0 < V.trans (cb.1 (m2'', a.2.2) i) (y i)) ∧
              τ2 < infoDensN PU V (cb.1 (m2'', a.2.2)) y then (1 : ℝ) else 0 := by
          calc (1 : ℝ)
              = (if (∀ i : Fin n, 0 < V.trans (cb.1 (m2', a.2.2) i) (y i)) ∧
                  τ2 < infoDensN PU V (cb.1 (m2', a.2.2)) y then (1 : ℝ) else 0) := (if_pos hfa').symm
            _ ≤ _ := Finset.single_le_sum
                (f := fun m2'' : Fin M2 => if (∀ i : Fin n, 0 < V.trans (cb.1 (m2'', a.2.2) i) (y i)) ∧
                  τ2 < infoDensN PU V (cb.1 (m2'', a.2.2)) y then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> linarith) hm2'
        have h2 : (if cloudDecoder PU V hM2 τ2 cb.1 (y, a.2.2) ≠ a.2.1 then (1 : ℝ) else 0) ≤ 1 := by
          split_ifs <;> linarith
        rw [if_neg (not_not.mpr hgood), zero_add]; linarith
      · push Not at hfa
        have hdec : cloudDecoder PU V hM2 τ2 cb.1 (y, a.2.2) = a.2.1 := by
          unfold cloudDecoder
          have hmem : a.2.1 ∈ Finset.univ.filter (fun m2 : Fin M2 =>
              (∀ i : Fin n, 0 < V.trans (cb.1 (m2, a.2.2) i) (y i)) ∧
                τ2 < infoDensN PU V (cb.1 (m2, a.2.2)) y) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩
          have hne : (Finset.univ.filter (fun m2 : Fin M2 =>
              (∀ i : Fin n, 0 < V.trans (cb.1 (m2, a.2.2) i) (y i)) ∧
                τ2 < infoDensN PU V (cb.1 (m2, a.2.2)) y)).Nonempty := ⟨a.2.1, hmem⟩
          rw [dif_pos hne]
          have hmin_mem := Finset.min'_mem _ hne
          have hmin_p := (Finset.mem_filter.mp hmin_mem).2
          by_contra hneq
          exact not_le.mpr hmin_p.2 (hfa _ (Finset.mem_erase.mpr ⟨hneq, Finset.mem_univ _⟩) hmin_p.1)
        rw [if_neg (not_not.mpr hdec)]
        positivity
    · rw [if_pos hgood]
      have h1 : (if cloudDecoder PU V hM2 τ2 cb.1 (y, a.2.2) ≠ a.2.1 then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> linarith
      have h2 : (0 : ℝ) ≤ ∑ m2' ∈ Finset.univ.erase a.2.1,
          if (∀ i : Fin n, 0 < V.trans (cb.1 (m2', a.2.2) i) (y i)) ∧
            τ2 < infoDensN PU V (cb.1 (m2', a.2.2)) y then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
      linarith
  -- Average over `a` and `cb`
  have hstep1 : (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
      (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
        ∑ a : Fin M1 × Fin M2 × Fin KS, ∑ y : Fin n → Y,
          (W.power n).trans (cb.2 a) y *
            (if cloudDecoder PU V hM2 τ2 cb.1 (y, a.2.2) ≠ a.2.1 then (1 : ℝ) else 0)) ≤
      (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
        ∑ a : Fin M1 × Fin M2 × Fin KS,
          ((∑ u : Fin n → U, ∑ y : Fin n → Y, (Bridge.iidDist PU n).pmf u * (V.power n).trans u y *
              (if ¬((∀ i : Fin n, 0 < V.trans (u i) (y i)) ∧ τ2 < infoDensN PU V u y) then (1 : ℝ) else 0)) +
           (M2 : ℝ) * Real.exp (-τ2)) := by
    have hpull : (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
        (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
          ∑ a : Fin M1 × Fin M2 × Fin KS, ∑ y : Fin n → Y,
            (W.power n).trans (cb.2 a) y *
              (if cloudDecoder PU V hM2 τ2 cb.1 (y, a.2.2) ≠ a.2.1 then (1 : ℝ) else 0)) =
        (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
          ∑ a : Fin M1 × Fin M2 × Fin KS,
            ∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
              ∑ y : Fin n → Y, (W.power n).trans (cb.2 a) y *
                (if cloudDecoder PU V hM2 τ2 cb.1 (y, a.2.2) ≠ a.2.1 then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun cb _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hpull]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun a _ => ?_
    rcases a with ⟨m1, m2, s⟩
    -- Apply pointwise bound
    have hle1 : (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
        ∑ y : Fin n → Y, (W.power n).trans (cb.2 (m1, m2, s)) y *
          (if cloudDecoder PU V hM2 τ2 cb.1 (y, s) ≠ m2 then (1 : ℝ) else 0)) ≤
      (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
        ∑ y : Fin n → Y, (W.power n).trans (cb.2 (m1, m2, s)) y *
          (if ¬((∀ i : Fin n, 0 < V.trans (cb.1 (m2, s) i) (y i)) ∧
                τ2 < infoDensN PU V (cb.1 (m2, s)) y) then (1 : ℝ) else 0)) +
      ∑ m2' ∈ Finset.univ.erase m2,
        ∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
          ∑ y : Fin n → Y, (W.power n).trans (cb.2 (m1, m2, s)) y *
            (if (∀ i : Fin n, 0 < V.trans (cb.1 (m2', s) i) (y i)) ∧
                τ2 < infoDensN PU V (cb.1 (m2', s)) y then (1 : ℝ) else 0) := by
      have hcomm : (∑ m2' ∈ Finset.univ.erase m2,
          ∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
            ∑ y : Fin n → Y, (W.power n).trans (cb.2 (m1, m2, s)) y *
              (if (∀ i : Fin n, 0 < V.trans (cb.1 (m2', s) i) (y i)) ∧
                  τ2 < infoDensN PU V (cb.1 (m2', s)) y then (1 : ℝ) else 0)) =
          ∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
            ∑ y : Fin n → Y, (W.power n).trans (cb.2 (m1, m2, s)) y *
              ∑ m2' ∈ Finset.univ.erase m2,
                (if (∀ i : Fin n, 0 < V.trans (cb.1 (m2', s) i) (y i)) ∧
                    τ2 < infoDensN PU V (cb.1 (m2', s)) y then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun cb _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      rw [hcomm, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun cb _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ ((superCBDist PU K n M1 M2 KS).nonneg cb)
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hpoint cb (m1, m2, s) y) ((W.power n).nonneg _ _)
    refine hle1.trans (add_le_add ?_ ?_)
    · -- Miss term via `superCBDist_single_marginal` + `dmc_power_comp`
      rw [superCBDist_single_marginal PU K m1 m2 s (fun u x =>
        ∑ y : Fin n → Y, (W.power n).trans x y *
          (if ¬((∀ i : Fin n, 0 < V.trans (u i) (y i)) ∧ τ2 < infoDensN PU V u y) then (1 : ℝ) else 0))]
      refine le_of_eq ?_
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hfac : (∑ x : Fin n → X, (Bridge.iidDist PU n).pmf u * (K.power n).trans u x *
          ((W.power n).trans x y *
            (if ¬((∀ i : Fin n, 0 < V.trans (u i) (y i)) ∧ τ2 < infoDensN PU V u y) then (1 : ℝ) else 0))) =
          (Bridge.iidDist PU n).pmf u * (∑ x : Fin n → X, (K.power n).trans u x * (W.power n).trans x y) *
            (if ¬((∀ i : Fin n, 0 < V.trans (u i) (y i)) ∧ τ2 < infoDensN PU V u y) then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hfac, dmc_power_comp]
    · -- False-alarm term via `superCBDist_cloud_pair_marginal` + `false_alarm_infoDensN`
      have hfa_each : ∀ m2' ∈ Finset.univ.erase m2,
          (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
            ∑ y : Fin n → Y, (W.power n).trans (cb.2 (m1, m2, s)) y *
              (if (∀ i : Fin n, 0 < V.trans (cb.1 (m2', s) i) (y i)) ∧
                  τ2 < infoDensN PU V (cb.1 (m2', s)) y then (1 : ℝ) else 0)) ≤
          Real.exp (-τ2) := by
        intro m2' hm2'
        have hne : (m2, s) ≠ (m2', s) := fun h => (Finset.ne_of_mem_erase hm2') (congrArg Prod.fst h).symm
        rw [superCBDist_cloud_pair_marginal PU K m1 m2 m2' s s hne (fun _ x u' =>
          ∑ y : Fin n → Y, (W.power n).trans x y *
            (if (∀ i : Fin n, 0 < V.trans (u' i) (y i)) ∧ τ2 < infoDensN PU V u' y then (1 : ℝ) else 0))]
        have hmarg : (∑ u : Fin n → U, ∑ x : Fin n → X, ∑ u' : Fin n → U,
            (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (Bridge.iidDist PU n).pmf u' *
              ∑ y : Fin n → Y, (W.power n).trans x y *
                (if (∀ i : Fin n, 0 < V.trans (u' i) (y i)) ∧ τ2 < infoDensN PU V u' y then (1 : ℝ) else 0)) =
            ∑ u' : Fin n → U, ∑ y : Fin n → Y,
              (Bridge.iidDist PU n).pmf u' * (Bridge.iidDist (outDist V PU) n).pmf y *
                (if (∀ i : Fin n, 0 < V.trans (u' i) (y i)) ∧ τ2 < infoDensN PU V u' y then (1 : ℝ) else 0) := by
          -- First sum out `u` and `x` to get `(Bridge.iidDist (outDist V PU) n).pmf y`
          have hy_marg : ∀ y : Fin n → Y,
              (∑ u : Fin n → U, ∑ x : Fin n → X,
                (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (W.power n).trans x y) =
              (Bridge.iidDist (outDist V PU) n).pmf y := by
            intro y
            have hstep : ∀ u : Fin n → U,
                (∑ x : Fin n → X, (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (W.power n).trans x y) =
                (Bridge.iidDist PU n).pmf u * (V.power n).trans u y := by
              intro u
              rw [← dmc_power_comp, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
            simp_rw [hstep]
            simp only [Bridge.iidDist, DMC.power]
            have h2 : ∀ u : Fin n → U,
                (∏ i : Fin n, PU.pmf (u i)) * (∏ i : Fin n, V.trans (u i) (y i)) =
                ∏ i : Fin n, PU.pmf (u i) * V.trans (u i) (y i) := fun u => (Finset.prod_mul_distrib).symm
            simp_rw [h2, ← Fintype.prod_sum (fun (i : Fin n) (a : U) => PU.pmf a * V.trans a (y i))]
            refine Finset.prod_congr rfl fun i _ => ?_
            simp [outDist_pmf]
          -- Rearrange sums
          calc (∑ u : Fin n → U, ∑ x : Fin n → X, ∑ u' : Fin n → U,
                (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (Bridge.iidDist PU n).pmf u' *
                  ∑ y : Fin n → Y, (W.power n).trans x y *
                    (if (∀ i : Fin n, 0 < V.trans (u' i) (y i)) ∧ τ2 < infoDensN PU V u' y then (1 : ℝ) else 0))
              = ∑ u : Fin n → U, ∑ u' : Fin n → U, ∑ x : Fin n → X, ∑ y : Fin n → Y,
                  ((Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (W.power n).trans x y) *
                    ((Bridge.iidDist PU n).pmf u' *
                      (if (∀ i : Fin n, 0 < V.trans (u' i) (y i)) ∧ τ2 < infoDensN PU V u' y then (1 : ℝ) else 0)) := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => by ring
            _ = ∑ u' : Fin n → U, ∑ y : Fin n → Y,
                  (∑ u : Fin n → U, ∑ x : Fin n → X,
                    (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (W.power n).trans x y) *
                    ((Bridge.iidDist PU n).pmf u' *
                      (if (∀ i : Fin n, 0 < V.trans (u' i) (y i)) ∧ τ2 < infoDensN PU V u' y then (1 : ℝ) else 0)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u' _ => ?_
                have hsw : (∑ u : Fin n → U, ∑ x : Fin n → X, ∑ y : Fin n → Y,
                    ((Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (W.power n).trans x y) *
                      ((Bridge.iidDist PU n).pmf u' *
                        (if (∀ i : Fin n, 0 < V.trans (u' i) (y i)) ∧ τ2 < infoDensN PU V u' y then (1 : ℝ) else 0))) =
                    ∑ u : Fin n → U, ∑ y : Fin n → Y, ∑ x : Fin n → X,
                      ((Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (W.power n).trans x y) *
                        ((Bridge.iidDist PU n).pmf u' *
                          (if (∀ i : Fin n, 0 < V.trans (u' i) (y i)) ∧ τ2 < infoDensN PU V u' y then (1 : ℝ) else 0)) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                rw [hsw, Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ => ?_
                simp_rw [Finset.sum_mul]
            _ = ∑ u' : Fin n → U, ∑ y : Fin n → Y,
                  (Bridge.iidDist PU n).pmf u' * (Bridge.iidDist (outDist V PU) n).pmf y *
                    (if (∀ i : Fin n, 0 < V.trans (u' i) (y i)) ∧ τ2 < infoDensN PU V u' y then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun y _ => ?_
                rw [hy_marg y]; ring
        rw [hmarg]
        have hrew : (∑ u' : Fin n → U, ∑ y : Fin n → Y,
            (Bridge.iidDist PU n).pmf u' * (Bridge.iidDist (outDist V PU) n).pmf y *
              (if (∀ i : Fin n, 0 < V.trans (u' i) (y i)) ∧ τ2 < infoDensN PU V u' y then (1 : ℝ) else 0)) =
            ∑ u' : Fin n → U, ∑ y : Fin n → Y,
              if (∀ i : Fin n, 0 < V.trans (u' i) (y i)) ∧ τ2 < infoDensN PU V u' y
              then (Bridge.iidDist PU n).pmf u' * (Bridge.iidDist (outDist V PU) n).pmf y else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        rw [hrew]
        exact false_alarm_infoDensN PU V n τ2
      calc (∑ m2' ∈ Finset.univ.erase m2, _)
          ≤ ∑ _m2' ∈ Finset.univ.erase m2, Real.exp (-τ2) := Finset.sum_le_sum hfa_each
        _ = ((Finset.univ.erase m2).card : ℝ) * Real.exp (-τ2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M2 : ℝ) * Real.exp (-τ2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            have hle : (Finset.univ.erase m2).card ≤ M2 := by
              calc (Finset.univ.erase m2).card ≤ (Finset.univ : Finset (Fin M2)).card := Finset.card_erase_le
                _ = M2 := by simp
            exact_mod_cast hle
  refine hstep1.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hM1p.ne', hM2p.ne', hKSp.ne']

/-- Expected combined error probability `E[err1 + err2]` of the deterministic two-layer
    superposition code under `superCBDist`. -/
lemma superCBDist_avg_errProb
    (PU : ProbDist U) (K : DMC U X) (W1 : DMC X Y1) (W2 : DMC X Y2)
    {n M1 M2 KS : ℕ} (hM1 : 0 < M1) (hM2 : 0 < M2) (hKS : 0 < KS) (τ1 τ2 : ℝ) :
    let V1 := dmcComp K W1
    let V2 := dmcComp K W2
    (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
      (superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.errProb W1 W2) ≤
    (∑ u : Fin n → U, ∑ y : Fin n → Y2, (Bridge.iidDist PU n).pmf u * (V2.power n).trans u y *
      (if ¬((∀ i : Fin n, 0 < V2.trans (u i) (y i)) ∧ τ2 < infoDensN PU V2 u y) then (1 : ℝ) else 0)) +
    (∑ u : Fin n → U, ∑ y : Fin n → Y1, (Bridge.iidDist PU n).pmf u * (V1.power n).trans u y *
      (if ¬((∀ i : Fin n, 0 < V1.trans (u i) (y i)) ∧ τ2 < infoDensN PU V1 u y) then (1 : ℝ) else 0)) +
    (∑ u : Fin n → U, ∑ x : Fin n → X, ∑ y : Fin n → Y1,
      (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (W1.power n).trans x y *
      (if ¬((∀ i : Fin n, 0 < W1.trans (x i) (y i)) ∧ τ1 < condInfoDensN K W1 u x y) then (1 : ℝ) else 0)) +
    2 * (M2 : ℝ) * Real.exp (-τ2) + (M1 : ℝ) * Real.exp (-τ1) := by
  intro V1 V2
  have hM1p : (0 : ℝ) < (M1 : ℝ) := Nat.cast_pos.mpr hM1
  have hM2p : (0 : ℝ) < (M2 : ℝ) := Nat.cast_pos.mpr hM2
  have hKSp : (0 : ℝ) < (KS : ℝ) := Nat.cast_pos.mpr hKS
  -- Rewrite `err2` and `err1` in terms of uniform sums over `a : Fin M1 × Fin M2 × Fin KS`
  have herr2_eq : ∀ cb : SuperCB U X n M1 M2 KS,
      (superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.err2 W2 =
      (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
        ∑ a : Fin M1 × Fin M2 × Fin KS, ∑ y : Fin n → Y2,
          (W2.power n).trans (cb.2 a) y *
            (if cloudDecoder PU V2 hM2 τ2 cb.1 (y, a.2.2) ≠ a.2.1 then (1 : ℝ) else 0) := by
    intro cb
    have hcard : ∀ (k : ℕ), (Fintype.card (Fin k) : ℝ) = (k : ℝ) := fun k => by simp
    unfold StochBCCode.err2 DetBCCode.toStoch superCBToDetCode
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [StochBCCode.msgKeyDist, ProbDist.uniform, hcard, dmcComp, detEncKernel, ProbDist.prod, V2]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcoll : (∑ x : Fin n → X, (if x = cb.2 (m1, m2, s) then (1 : ℝ) else 0) * (W2.power n).trans x y) =
        (W2.power n).trans (cb.2 (m1, m2, s)) y := by
      rw [Finset.sum_eq_single (cb.2 (m1, m2, s))]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    by_cases hc : cloudDecoder PU V2 hM2 τ2 cb.1 (y, s) = m2
    · simp only [V2, dmcComp] at hc; simp [hc]
    · simp only [V2, dmcComp] at hc; simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte, hcoll]
      field_simp [hM1p.ne', hM2p.ne', hKSp.ne']
  have herr1_eq : ∀ cb : SuperCB U X n M1 M2 KS,
      (superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.err1 W1 =
      (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
        ∑ a : Fin M1 × Fin M2 × Fin KS, ∑ y : Fin n → Y1,
          (W1.power n).trans (cb.2 a) y *
            (if satDecoder PU K W1 hM1 hM2 τ1 τ2 cb (y, a.2.2) ≠ a.1 then (1 : ℝ) else 0) := by
    intro cb
    have hcard : ∀ (k : ℕ), (Fintype.card (Fin k) : ℝ) = (k : ℝ) := fun k => by simp
    unfold StochBCCode.err1 DetBCCode.toStoch superCBToDetCode
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [StochBCCode.msgKeyDist, ProbDist.uniform, hcard, dmcComp, detEncKernel, ProbDist.prod]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcoll : (∑ x : Fin n → X, (if x = cb.2 (m1, m2, s) then (1 : ℝ) else 0) * (W1.power n).trans x y) =
        (W1.power n).trans (cb.2 (m1, m2, s)) y := by
      rw [Finset.sum_eq_single (cb.2 (m1, m2, s))]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    split_ifs
    · rw [hcoll]; field_simp [hM1p.ne', hM2p.ne', hKSp.ne']
    · simp
  -- Pointwise union bound for `satDecoder ≠ m1`
  have hsat_point : ∀ (cb : SuperCB U X n M1 M2 KS) (a : Fin M1 × Fin M2 × Fin KS) (y : Fin n → Y1),
      (if satDecoder PU K W1 hM1 hM2 τ1 τ2 cb (y, a.2.2) ≠ a.1 then (1 : ℝ) else 0) ≤
      (if cloudDecoder PU V1 hM2 τ2 cb.1 (y, a.2.2) ≠ a.2.1 then (1 : ℝ) else 0) +
      (if ¬((∀ i : Fin n, 0 < W1.trans (cb.2 a i) (y i)) ∧
            τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 a) y) then (1 : ℝ) else 0) +
      ∑ m1' ∈ Finset.univ.erase a.1,
        (if (∀ i : Fin n, 0 < W1.trans (cb.2 (m1', a.2.1, a.2.2) i) (y i)) ∧
            τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 (m1', a.2.1, a.2.2)) y then (1 : ℝ) else 0) := by
    intro cb a y
    by_cases hcloud : cloudDecoder PU V1 hM2 τ2 cb.1 (y, a.2.2) ≠ a.2.1
    · rw [if_pos hcloud]
      have h1 : (if satDecoder PU K W1 hM1 hM2 τ1 τ2 cb (y, a.2.2) ≠ a.1 then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> linarith
      have h2 : (0 : ℝ) ≤ (if ¬((∀ i : Fin n, 0 < W1.trans (cb.2 a i) (y i)) ∧
            τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 a) y) then (1 : ℝ) else 0) := by
        split_ifs <;> linarith
      have h3 : (0 : ℝ) ≤ ∑ m1' ∈ Finset.univ.erase a.1,
          (if (∀ i : Fin n, 0 < W1.trans (cb.2 (m1', a.2.1, a.2.2) i) (y i)) ∧
              τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 (m1', a.2.1, a.2.2)) y then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
      linarith
    · push Not at hcloud
      rw [if_neg (not_not.mpr hcloud), zero_add]
      by_cases hgood : (∀ i : Fin n, 0 < W1.trans (cb.2 a i) (y i)) ∧
          τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 a) y
      · by_cases hfa : ∃ m1' ∈ Finset.univ.erase a.1,
            (∀ i : Fin n, 0 < W1.trans (cb.2 (m1', a.2.1, a.2.2) i) (y i)) ∧
              τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 (m1', a.2.1, a.2.2)) y
        · obtain ⟨m1', hm1', hfa'⟩ := hfa
          have h1 : (1 : ℝ) ≤ ∑ m1'' ∈ Finset.univ.erase a.1,
              (if (∀ i : Fin n, 0 < W1.trans (cb.2 (m1'', a.2.1, a.2.2) i) (y i)) ∧
                τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 (m1'', a.2.1, a.2.2)) y then (1 : ℝ) else 0) := by
            calc (1 : ℝ)
                = (if (∀ i : Fin n, 0 < W1.trans (cb.2 (m1', a.2.1, a.2.2) i) (y i)) ∧
                    τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 (m1', a.2.1, a.2.2)) y then (1 : ℝ) else 0) :=
                  (if_pos hfa').symm
              _ ≤ _ := Finset.single_le_sum
                  (f := fun m1'' : Fin M1 => if (∀ i : Fin n, 0 < W1.trans (cb.2 (m1'', a.2.1, a.2.2) i) (y i)) ∧
                    τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 (m1'', a.2.1, a.2.2)) y then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> linarith) hm1'
          have h2 : (if satDecoder PU K W1 hM1 hM2 τ1 τ2 cb (y, a.2.2) ≠ a.1 then (1 : ℝ) else 0) ≤ 1 := by
            split_ifs <;> linarith
          rw [if_neg (not_not.mpr hgood), zero_add]; linarith
        · push Not at hfa
          have hdec : satDecoder PU K W1 hM1 hM2 τ1 τ2 cb (y, a.2.2) = a.1 := by
            unfold satDecoder
            dsimp only
            rw [hcloud]
            have hmem : a.1 ∈ Finset.univ.filter (fun m1 : Fin M1 =>
                (∀ i : Fin n, 0 < W1.trans (cb.2 (m1, a.2.1, a.2.2) i) (y i)) ∧
                  τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 (m1, a.2.1, a.2.2)) y) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩
            have hne : (Finset.univ.filter (fun m1 : Fin M1 =>
                (∀ i : Fin n, 0 < W1.trans (cb.2 (m1, a.2.1, a.2.2) i) (y i)) ∧
                  τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 (m1, a.2.1, a.2.2)) y)).Nonempty := ⟨a.1, hmem⟩
            rw [dif_pos hne]
            have hmin_mem := Finset.min'_mem _ hne
            have hmin_p := (Finset.mem_filter.mp hmin_mem).2
            by_contra hneq
            exact not_le.mpr hmin_p.2 (hfa _ (Finset.mem_erase.mpr ⟨hneq, Finset.mem_univ _⟩) hmin_p.1)
          rw [if_neg (not_not.mpr hdec)]
          positivity
      · rw [if_pos hgood]
        have h1 : (if satDecoder PU K W1 hM1 hM2 τ1 τ2 cb (y, a.2.2) ≠ a.1 then (1 : ℝ) else 0) ≤ 1 := by
          split_ifs <;> linarith
        have h3 : (0 : ℝ) ≤ ∑ m1' ∈ Finset.univ.erase a.1,
            (if (∀ i : Fin n, 0 < W1.trans (cb.2 (m1', a.2.1, a.2.2) i) (y i)) ∧
                τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 (m1', a.2.1, a.2.2)) y then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
        linarith
  -- Split `errProb = err1 + err2`
  have hsplit_err : (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
      (superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.errProb W1 W2) =
      (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
        (superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.err1 W1) +
      (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
        (superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.err2 W2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun cb _ => by unfold StochBCCode.errProb; ring
  rw [hsplit_err]
  -- Bound `E[err2]` using `superCBDist_avg_cloud_err`
  have hE2 : (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
      (superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.err2 W2) ≤
      (∑ u : Fin n → U, ∑ y : Fin n → Y2, (Bridge.iidDist PU n).pmf u * (V2.power n).trans u y *
        (if ¬((∀ i : Fin n, 0 < V2.trans (u i) (y i)) ∧ τ2 < infoDensN PU V2 u y) then (1 : ℝ) else 0)) +
      (M2 : ℝ) * Real.exp (-τ2) := by
    have hrew : (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
        (superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.err2 W2) =
        ∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
          (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
            ∑ a : Fin M1 × Fin M2 × Fin KS, ∑ y : Fin n → Y2,
              (W2.power n).trans (cb.2 a) y *
                (if cloudDecoder PU V2 hM2 τ2 cb.1 (y, a.2.2) ≠ a.2.1 then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun cb _ => by rw [herr2_eq cb, ← mul_assoc]
    rw [hrew]
    exact superCBDist_avg_cloud_err PU K W2 hM1 hM2 hKS τ2
  -- Bound `E[err1]` by `cloud_err(W1) + sat_miss + sat_FA`
  have hE1 : (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
      (superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.err1 W1) ≤
      ((∑ u : Fin n → U, ∑ y : Fin n → Y1, (Bridge.iidDist PU n).pmf u * (V1.power n).trans u y *
        (if ¬((∀ i : Fin n, 0 < V1.trans (u i) (y i)) ∧ τ2 < infoDensN PU V1 u y) then (1 : ℝ) else 0)) +
       (M2 : ℝ) * Real.exp (-τ2)) +
      ((∑ u : Fin n → U, ∑ x : Fin n → X, ∑ y : Fin n → Y1,
        (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (W1.power n).trans x y *
        (if ¬((∀ i : Fin n, 0 < W1.trans (x i) (y i)) ∧ τ1 < condInfoDensN K W1 u x y) then (1 : ℝ) else 0)) +
       (M1 : ℝ) * Real.exp (-τ1)) := by
    -- Split `E[err1]` using `hsat_point` into cloud error + satellite miss/FA
    have hsplit1 : (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
        (superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.err1 W1) ≤
        (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
          (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
            ∑ a : Fin M1 × Fin M2 × Fin KS, ∑ y : Fin n → Y1,
              (W1.power n).trans (cb.2 a) y *
                (if cloudDecoder PU V1 hM2 τ2 cb.1 (y, a.2.2) ≠ a.2.1 then (1 : ℝ) else 0)) +
        (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
          ∑ a : Fin M1 × Fin M2 × Fin KS,
            ((∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
                ∑ y : Fin n → Y1, (W1.power n).trans (cb.2 a) y *
                  (if ¬((∀ i : Fin n, 0 < W1.trans (cb.2 a i) (y i)) ∧
                        τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 a) y) then (1 : ℝ) else 0)) +
             ∑ m1' ∈ Finset.univ.erase a.1,
                ∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
                  ∑ y : Fin n → Y1, (W1.power n).trans (cb.2 a) y *
                    (if (∀ i : Fin n, 0 < W1.trans (cb.2 (m1', a.2.1, a.2.2) i) (y i)) ∧
                        τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 (m1', a.2.1, a.2.2)) y then (1 : ℝ) else 0)) := by
      -- Rearrange RHS to a single sum over `cb`
      have hrhs : (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
            ∑ a : Fin M1 × Fin M2 × Fin KS,
              ((∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
                  ∑ y : Fin n → Y1, (W1.power n).trans (cb.2 a) y *
                    (if ¬((∀ i : Fin n, 0 < W1.trans (cb.2 a i) (y i)) ∧
                          τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 a) y) then (1 : ℝ) else 0)) +
               ∑ m1' ∈ Finset.univ.erase a.1,
                  ∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
                    ∑ y : Fin n → Y1, (W1.power n).trans (cb.2 a) y *
                      (if (∀ i : Fin n, 0 < W1.trans (cb.2 (m1', a.2.1, a.2.2) i) (y i)) ∧
                          τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 (m1', a.2.1, a.2.2)) y then (1 : ℝ) else 0)) =
          ∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
            (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
              ∑ a : Fin M1 × Fin M2 × Fin KS, ∑ y : Fin n → Y1,
                (W1.power n).trans (cb.2 a) y *
                  ((if ¬((∀ i : Fin n, 0 < W1.trans (cb.2 a i) (y i)) ∧
                        τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 a) y) then (1 : ℝ) else 0) +
                   ∑ m1' ∈ Finset.univ.erase a.1,
                     (if (∀ i : Fin n, 0 < W1.trans (cb.2 (m1', a.2.1, a.2.2) i) (y i)) ∧
                         τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 (m1', a.2.1, a.2.2)) y then (1 : ℝ) else 0)) := by
        have hinner : ∀ a : Fin M1 × Fin M2 × Fin KS,
            ((∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
                ∑ y : Fin n → Y1, (W1.power n).trans (cb.2 a) y *
                  (if ¬((∀ i : Fin n, 0 < W1.trans (cb.2 a i) (y i)) ∧
                        τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 a) y) then (1 : ℝ) else 0)) +
             ∑ m1' ∈ Finset.univ.erase a.1,
                ∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
                  ∑ y : Fin n → Y1, (W1.power n).trans (cb.2 a) y *
                    (if (∀ i : Fin n, 0 < W1.trans (cb.2 (m1', a.2.1, a.2.2) i) (y i)) ∧
                        τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 (m1', a.2.1, a.2.2)) y then (1 : ℝ) else 0)) =
            ∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
              ∑ y : Fin n → Y1, (W1.power n).trans (cb.2 a) y *
                ((if ¬((∀ i : Fin n, 0 < W1.trans (cb.2 a i) (y i)) ∧
                      τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 a) y) then (1 : ℝ) else 0) +
                 ∑ m1' ∈ Finset.univ.erase a.1,
                   (if (∀ i : Fin n, 0 < W1.trans (cb.2 (m1', a.2.1, a.2.2) i) (y i)) ∧
                       τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 (m1', a.2.1, a.2.2)) y then (1 : ℝ) else 0)) := by
          intro a
          rw [Finset.sum_comm (s := Finset.univ.erase a.1), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun cb _ => ?_
          rw [← Finset.mul_sum, ← mul_add]
          congr 1
          rw [Finset.sum_comm (s := Finset.univ.erase a.1), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum, ← mul_add]
        simp_rw [hinner]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun cb _ => by rw [← Finset.mul_sum]; ring
      rw [hrhs, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun cb _ => ?_
      rw [herr1_eq cb, ← mul_assoc, ← mul_add, ← Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg ((superCBDist PU K n M1 M2 KS).nonneg cb) (by positivity))
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ ((W1.power n).nonneg _ _)
      have hp := hsat_point cb a y
      linarith
    refine hsplit1.trans (add_le_add (superCBDist_avg_cloud_err PU K W1 hM1 hM2 hKS τ2) ?_)
    -- Bound the satellite miss + FA term for each `a = (m1, m2, s)`
    have hsat_each : ∀ a : Fin M1 × Fin M2 × Fin KS,
        ((∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
            ∑ y : Fin n → Y1, (W1.power n).trans (cb.2 a) y *
              (if ¬((∀ i : Fin n, 0 < W1.trans (cb.2 a i) (y i)) ∧
                    τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 a) y) then (1 : ℝ) else 0)) +
         ∑ m1' ∈ Finset.univ.erase a.1,
            ∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
              ∑ y : Fin n → Y1, (W1.power n).trans (cb.2 a) y *
                (if (∀ i : Fin n, 0 < W1.trans (cb.2 (m1', a.2.1, a.2.2) i) (y i)) ∧
                    τ1 < condInfoDensN K W1 (cb.1 (a.2.1, a.2.2)) (cb.2 (m1', a.2.1, a.2.2)) y then (1 : ℝ) else 0)) ≤
        (∑ u : Fin n → U, ∑ x : Fin n → X, ∑ y : Fin n → Y1,
          (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (W1.power n).trans x y *
          (if ¬((∀ i : Fin n, 0 < W1.trans (x i) (y i)) ∧ τ1 < condInfoDensN K W1 u x y) then (1 : ℝ) else 0)) +
        (M1 : ℝ) * Real.exp (-τ1) := by
      rintro ⟨m1, m2, s⟩
      apply add_le_add
      · rw [superCBDist_single_marginal PU K m1 m2 s (fun u x =>
          ∑ y : Fin n → Y1, (W1.power n).trans x y *
            (if ¬((∀ i : Fin n, 0 < W1.trans (x i) (y i)) ∧ τ1 < condInfoDensN K W1 u x y) then (1 : ℝ) else 0))]
        refine le_of_eq ?_
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      · have hfa_sat : ∀ m1' ∈ Finset.univ.erase m1,
            (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
              ∑ y : Fin n → Y1, (W1.power n).trans (cb.2 (m1, m2, s)) y *
                (if (∀ i : Fin n, 0 < W1.trans (cb.2 (m1', m2, s) i) (y i)) ∧
                    τ1 < condInfoDensN K W1 (cb.1 (m2, s)) (cb.2 (m1', m2, s)) y then (1 : ℝ) else 0)) ≤
            Real.exp (-τ1) := by
          intro m1' hm1'
          have hne : m1 ≠ m1' := (Finset.ne_of_mem_erase hm1').symm
          rw [superCBDist_sat_pair_marginal PU K m1 m1' m2 s hne (fun u x x' =>
            ∑ y : Fin n → Y1, (W1.power n).trans x y *
              (if (∀ i : Fin n, 0 < W1.trans (x' i) (y i)) ∧ τ1 < condInfoDensN K W1 u x' y then (1 : ℝ) else 0))]
          have hmarg : (∑ u : Fin n → U, ∑ x : Fin n → X, ∑ x' : Fin n → X,
              (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (K.power n).trans u x' *
                ∑ y : Fin n → Y1, (W1.power n).trans x y *
                  (if (∀ i : Fin n, 0 < W1.trans (x' i) (y i)) ∧ τ1 < condInfoDensN K W1 u x' y then (1 : ℝ) else 0)) =
              ∑ u : Fin n → U, (Bridge.iidDist PU n).pmf u *
                ∑ x' : Fin n → X, ∑ y : Fin n → Y1,
                  (K.power n).trans u x' * (V1.power n).trans u y *
                    (if (∀ i : Fin n, 0 < W1.trans (x' i) (y i)) ∧ τ1 < condInfoDensN K W1 u x' y then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ => ?_
            have hstep : (∑ x : Fin n → X,
                (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (K.power n).trans u x' *
                  ∑ y : Fin n → Y1, (W1.power n).trans x y *
                    (if (∀ i : Fin n, 0 < W1.trans (x' i) (y i)) ∧ τ1 < condInfoDensN K W1 u x' y then (1 : ℝ) else 0)) =
                ∑ y : Fin n → Y1,
                  (Bridge.iidDist PU n).pmf u * (K.power n).trans u x' *
                    (∑ x : Fin n → X, (K.power n).trans u x * (W1.power n).trans x y) *
                    (if (∀ i : Fin n, 0 < W1.trans (x' i) (y i)) ∧ τ1 < condInfoDensN K W1 u x' y then (1 : ℝ) else 0) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => by ring
            rw [hstep, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by rw [dmc_power_comp]; ring
          rw [hmarg]
          calc (∑ u : Fin n → U, (Bridge.iidDist PU n).pmf u *
                ∑ x' : Fin n → X, ∑ y : Fin n → Y1,
                  (K.power n).trans u x' * (V1.power n).trans u y *
                    (if (∀ i : Fin n, 0 < W1.trans (x' i) (y i)) ∧ τ1 < condInfoDensN K W1 u x' y then (1 : ℝ) else 0))
              ≤ ∑ u : Fin n → U, (Bridge.iidDist PU n).pmf u * Real.exp (-τ1) :=
                Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
                  (by
                    have hrew_fa : (∑ x' : Fin n → X, ∑ y : Fin n → Y1,
                        (K.power n).trans u x' * (V1.power n).trans u y *
                          (if (∀ i : Fin n, 0 < W1.trans (x' i) (y i)) ∧ τ1 < condInfoDensN K W1 u x' y then (1 : ℝ) else 0)) =
                        ∑ x' : Fin n → X, ∑ y : Fin n → Y1,
                          if (∀ i : Fin n, 0 < W1.trans (x' i) (y i)) ∧ τ1 < condInfoDensN K W1 u x' y then
                            (K.power n).trans u x' * (V1.power n).trans u y else 0 := by
                      refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
                    rw [hrew_fa]
                    exact false_alarm_condInfoDensN K W1 u τ1)
                  ((Bridge.iidDist PU n).nonneg u)
            _ = Real.exp (-τ1) := by rw [← Finset.sum_mul, (Bridge.iidDist PU n).sum_one, one_mul]
        calc (∑ m1' ∈ Finset.univ.erase m1, _)
            ≤ ∑ _m1' ∈ Finset.univ.erase m1, Real.exp (-τ1) := Finset.sum_le_sum hfa_sat
          _ = ((Finset.univ.erase m1).card : ℝ) * Real.exp (-τ1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (M1 : ℝ) * Real.exp (-τ1) := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
              have hle : (Finset.univ.erase m1).card ≤ M1 := by
                calc (Finset.univ.erase m1).card ≤ (Finset.univ : Finset (Fin M1)).card := Finset.card_erase_le
                  _ = M1 := by simp
              exact_mod_cast hle
    calc (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) * ∑ a : Fin M1 × Fin M2 × Fin KS, _
        ≤ (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) * ∑ _a : Fin M1 × Fin M2 × Fin KS,
            ((∑ u : Fin n → U, ∑ x : Fin n → X, ∑ y : Fin n → Y1,
              (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (W1.power n).trans x y *
              (if ¬((∀ i : Fin n, 0 < W1.trans (x i) (y i)) ∧ τ1 < condInfoDensN K W1 u x y) then (1 : ℝ) else 0)) +
             (M1 : ℝ) * Real.exp (-τ1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hsat_each a) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          field_simp [hM1p.ne', hM2p.ne', hKSp.ne']
  linarith

/-- Elementary log-sum bound: for `C ≥ 1` and `X, Y ≥ 0`,
    `Real.log (C + X + Y) ≤ Real.log C + Real.log (1 + X) + Real.log (1 + Y)`. -/
private lemma log_add_add_le {C X Y : ℝ} (hC : 1 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    Real.log (C + X + Y) ≤ Real.log C + Real.log (1 + X) + Real.log (1 + Y) := by
  have hCpos : 0 < C := by linarith
  have h1X : 0 < 1 + X := by linarith
  have h1Y : 0 < 1 + Y := by linarith
  have hprod : C + X + Y ≤ C * (1 + X) * (1 + Y) := by
    have h1 : 0 ≤ (C - 1) * X := mul_nonneg (by linarith) hX
    have h2 : 0 ≤ (C - 1) * Y := mul_nonneg (by linarith) hY
    have h3 : 0 ≤ C * X * Y := mul_nonneg (mul_nonneg hCpos.le hX) hY
    nlinarith
  calc Real.log (C + X + Y)
      ≤ Real.log (C * (1 + X) * (1 + Y)) := Real.log_le_log (by linarith) hprod
    _ = Real.log (C * (1 + X)) + Real.log (1 + Y) := Real.log_mul (mul_pos hCpos h1X).ne' h1Y.ne'
    _ = Real.log C + Real.log (1 + X) + Real.log (1 + Y) := by
        rw [Real.log_mul hCpos.ne' h1X.ne']

set_option maxHeartbeats 600000 in
/-- Two-layer superposition Jensen resolvability bound (eq. (20) of the paper):
    `E_{cb}[D(R_{cb} ‖ P_Z^{⊗ n})] ≤ log(1 + e^{τ_Z}/(M_1 M_2 K) + ((M_1-1)/(M_1 M_2 K)) e^{τ_U}) + tail_Z + tail_U`. -/
lemma superCBDist_jensen_resolvability
    (PU : ProbDist U) (K : DMC U X) (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z)
    {n M1 M2 KS : ℕ} (hM1 : 0 < M1) (hM2 : 0 < M2) (hKS : 0 < KS) (τ1 τ2 τZ τU : ℝ) :
    let PX := outDist K PU
    let PZ := outDist WZ PX
    let VZ := dmcComp K WZ
    (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
      klNats ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ)
        (Bridge.iidDist PZ n)) ≤
    Real.log (1 + Real.exp τZ / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) +
      ((M1 : ℝ) - 1) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) * Real.exp τU) +
    (∑ u : Fin n → U, ∑ x : Fin n → X, ∑ z : Fin n → Z,
      (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z *
        (if τZ < infoDensN PX WZ x z then
          Real.log (1 + (WZ.power n).trans x z / (Bridge.iidDist PZ n).pmf z)
         else 0)) +
    (∑ u : Fin n → U, ∑ x : Fin n → X, ∑ z : Fin n → Z,
      (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z *
        (if τU < infoDensN PU VZ u z then
          Real.log (1 + (VZ.power n).trans u z / (Bridge.iidDist PZ n).pmf z)
         else 0)) := by
  intro PX PZ VZ
  have hM1p : (0 : ℝ) < (M1 : ℝ) := Nat.cast_pos.mpr hM1
  have hM2p : (0 : ℝ) < (M2 : ℝ) := Nat.cast_pos.mpr hM2
  have hKSp : (0 : ℝ) < (KS : ℝ) := Nat.cast_pos.mpr hKS
  have hM1_ge1 : (1 : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast hM1
  have hM2_ge1 : (1 : ℝ) ≤ (M2 : ℝ) := by exact_mod_cast hM2
  have hKS_ge1 : (1 : ℝ) ≤ (KS : ℝ) := by exact_mod_cast hKS
  have hN_ge1 : (1 : ℝ) ≤ (M1 : ℝ) * (M2 : ℝ) * (KS : ℝ) := by
    have : (1 : ℝ) ≤ (M1 : ℝ) * (M2 : ℝ) := by nlinarith
    nlinarith
  -- Helper for `outputDist WZ`
  have hout : ∀ (cb : SuperCB U X n M1 M2 KS) (z : Fin n → Z),
      ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ).pmf z =
        (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
          ∑ a : Fin M1 × Fin M2 × Fin KS, (WZ.power n).trans (cb.2 a) z := by
    intro cb z
    have hcard : ∀ (k : ℕ), (Fintype.card (Fin k) : ℝ) = (k : ℝ) := fun k => by simp
    change (∑ w : Fin n → X,
        (∑ a : Fin M1 × Fin M2 × Fin KS,
          (1 / (Fintype.card (Fin M1) : ℝ) * (1 / (Fintype.card (Fin M2) : ℝ) * (1 / (Fintype.card (Fin KS) : ℝ)))) *
            (if w = cb.2 a then (1 : ℝ) else 0)) * (WZ.power n).trans w z) = _
    simp only [hcard]
    have hcollapse : ∀ w : Fin n → X,
        (∑ a : Fin M1 × Fin M2 × Fin KS,
          (1 / (M1 : ℝ) * (1 / (M2 : ℝ) * (1 / (KS : ℝ)))) * (if w = cb.2 a then 1 else 0)) *
          (WZ.power n).trans w z =
        ∑ a : Fin M1 × Fin M2 × Fin KS,
          if w = cb.2 a then (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) * (WZ.power n).trans w z else 0 := by
      intro w
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    simp_rw [hcollapse]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (cb.2 a)]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Rewrite LHS by expanding `klNats` and `outputDist`
  have hLHS : (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
      klNats ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ)
        (Bridge.iidDist PZ n)) =
      (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
        ∑ a : Fin M1 × Fin M2 × Fin KS, ∑ z : Fin n → Z,
          ∑ cb : SuperCB U X n M1 M2 KS,
            if ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ).pmf z ≤ 0 then 0
            else (superCBDist PU K n M1 M2 KS).pmf cb * (WZ.power n).trans (cb.2 a) z *
              Real.log (((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ).pmf z /
                (Bridge.iidDist PZ n).pmf z) := by
    have h1 : ∀ cb : SuperCB U X n M1 M2 KS,
        (superCBDist PU K n M1 M2 KS).pmf cb *
          klNats ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ)
            (Bridge.iidDist PZ n) =
        (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
          ∑ a : Fin M1 × Fin M2 × Fin KS, ∑ z : Fin n → Z,
            if ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ).pmf z ≤ 0 then 0
            else (superCBDist PU K n M1 M2 KS).pmf cb * (WZ.power n).trans (cb.2 a) z *
              Real.log (((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ).pmf z /
                (Bridge.iidDist PZ n).pmf z) := by
      intro cb
      rw [klNats_eq_sum, Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hr : ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ).pmf z ≤ 0
      · simp [hr]
      · simp only [hr, ↓reduceIte]
        rw [hout cb z, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hLHS]
  -- Bound the inner sum for each fixed `a0 = (m1, m2, s)`
  have heach : ∀ a0 : Fin M1 × Fin M2 × Fin KS,
      (∑ z : Fin n → Z, ∑ cb : SuperCB U X n M1 M2 KS,
        if ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ).pmf z ≤ 0 then 0
        else (superCBDist PU K n M1 M2 KS).pmf cb * (WZ.power n).trans (cb.2 a0) z *
          Real.log (((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ).pmf z /
            (Bridge.iidDist PZ n).pmf z)) ≤
      Real.log (1 + Real.exp τZ / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) +
        ((M1 : ℝ) - 1) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) * Real.exp τU) +
      (∑ u : Fin n → U, ∑ x : Fin n → X, ∑ z : Fin n → Z,
        (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z *
          (if τZ < infoDensN PX WZ x z then
            Real.log (1 + (WZ.power n).trans x z / (Bridge.iidDist PZ n).pmf z)
           else 0)) +
      (∑ u : Fin n → U, ∑ x : Fin n → X, ∑ z : Fin n → Z,
        (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z *
          (if τU < infoDensN PU VZ u z then
            Real.log (1 + (VZ.power n).trans u z / (Bridge.iidDist PZ n).pmf z)
           else 0)) := by
    rintro ⟨m1, m2, s⟩
    let t0 : Fin M2 × Fin KS := (m2, s)
    let a0 : Fin M1 × Fin M2 × Fin KS := (m1, m2, s)
    let RestT := { t : Fin M2 × Fin KS // t ≠ t0 }
    let RestA := { a : Fin M1 × Fin M2 × Fin KS // a ≠ a0 }
    -- Split `SuperCB` into `(u0, x0)` and `(restU, restX)`
    let e : SuperCB U X n M1 M2 KS ≃
        ((Fin n → U) × (Fin n → X)) × ((RestT → (Fin n → U)) × (RestA → (Fin n → X))) :=
      { toFun := fun cb => ((cb.1 t0, cb.2 a0), (fun r => cb.1 r.1, fun r => cb.2 r.1))
        invFun := fun p =>
          (fun t => if h : t = t0 then p.1.1 else p.2.1 ⟨t, h⟩,
           fun a => if h : a = a0 then p.1.2 else p.2.2 ⟨a, h⟩)
        left_inv := fun ⟨uc, xc⟩ => by
          refine Prod.ext ?_ ?_
          · funext t; by_cases h : t = t0 <;> simp [h]
          · funext a; by_cases h : a = a0 <;> simp [h]
        right_inv := fun ⟨⟨u, x⟩, ⟨ru, rx⟩⟩ => by
          refine Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext ?_ ?_)
          · funext ⟨t, ht⟩; simp [ht]
          · funext ⟨a, ha⟩; simp [ha] }
    -- Conditional distribution on `(restU, restX)` given `u0 = u`
    let PRest (u : Fin n → U) : ProbDist ((RestT → (Fin n → U)) × (RestA → (Fin n → X))) :=
      { pmf := fun r =>
          (∏ t : RestT, (Bridge.iidDist PU n).pmf (r.1 t)) *
          (∏ a : RestA, (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else r.1 ⟨(a.1.2.1, a.1.2.2), h⟩) (r.2 a))
        nonneg := fun r => mul_nonneg
          (Finset.prod_nonneg fun t _ => (Bridge.iidDist PU n).nonneg _)
          (Finset.prod_nonneg fun a _ => (K.power n).nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum]
          have hsat : ∀ ru : RestT → (Fin n → U),
              (∑ rx : RestA → (Fin n → X),
                ∏ a : RestA, (K.power n).trans
                  (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a)) = 1 := by
            intro ru
            rw [← Fintype.prod_sum (fun (a : RestA) (v : Fin n → X) =>
              (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) v)]
            exact Finset.prod_eq_one fun a _ => (K.power n).sum_one _
          simp_rw [hsat, mul_one, ← Fintype.prod_sum (fun (_ : RestT) (v : Fin n → U) => (Bridge.iidDist PU n).pmf v)]
          exact Finset.prod_eq_one fun t _ => (Bridge.iidDist PU n).sum_one }
    -- Factorization of `superCBDist` under `e.symm`
    have hcb_split : ∀ (u : Fin n → U) (x : Fin n → X) (r : (RestT → (Fin n → U)) × (RestA → (Fin n → X))),
        (superCBDist PU K n M1 M2 KS).pmf (e.symm ((u, x), r)) =
        (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (PRest u).pmf r := by
      intro u x r
      simp only [superCBDist, PRest]
      have ht0 : (e.symm ((u, x), r)).1 t0 = u := by simp [e]
      have ha0 : (e.symm ((u, x), r)).2 a0 = x := by simp [e]
      have hU : (∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf ((e.symm ((u, x), r)).1 t)) =
          (Bridge.iidDist PU n).pmf u * ∏ t : RestT, (Bridge.iidDist PU n).pmf (r.1 t) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t0), ht0]
        congr 1; symm
        refine Finset.prod_bij (fun (b : RestT) _ => b.1)
          (fun b _ => Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩)
          (fun b1 _ b2 _ h => Subtype.ext h)
          (fun t ht => ⟨⟨t, (Finset.mem_erase.mp ht).1⟩, Finset.mem_univ _, rfl⟩)
          (fun b _ => by simp [e, b.2])
      have hX : (∏ a : Fin M1 × Fin M2 × Fin KS,
            (K.power n).trans ((e.symm ((u, x), r)).1 (a.2.1, a.2.2)) ((e.symm ((u, x), r)).2 a)) =
          (K.power n).trans u x *
            ∏ a : RestA, (K.power n).trans
              (if h : (a.1.2.1, a.1.2.2) = t0 then u else r.1 ⟨(a.1.2.1, a.1.2.2), h⟩) (r.2 a) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0), ha0]
        have ha0t : (a0.2.1, a0.2.2) = t0 := rfl
        rw [ha0t, ht0]
        congr 1; symm
        refine Finset.prod_bij (fun (b : RestA) _ => b.1)
          (fun b _ => Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩)
          (fun b1 _ b2 _ h => Subtype.ext h)
          (fun a ha => ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩)
          (fun b _ => by
            have hb2 : (e.symm ((u, x), r)).2 b.1 = r.2 b := by simp [e, b.2]
            rw [hb2]
            by_cases h : (b.1.2.1, b.1.2.2) = t0
            · simp [e, h]
            · simp [e, h])
      rw [hU, hX]; ring
    -- Apply Jensen for each `(u, x, z)`
    have hpt : ∀ (u : Fin n → U) (x : Fin n → X) (z : Fin n → Z),
        (∑ r : (RestT → (Fin n → U)) × (RestA → (Fin n → X)),
          if ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 (e.symm ((u, x), r))).toStoch.outputDist WZ).pmf z ≤ 0 then 0
          else (superCBDist PU K n M1 M2 KS).pmf (e.symm ((u, x), r)) * (WZ.power n).trans ((e.symm ((u, x), r)).2 a0) z *
            Real.log (((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 (e.symm ((u, x), r))).toStoch.outputDist WZ).pmf z /
              (Bridge.iidDist PZ n).pmf z)) ≤
        (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z *
          (Real.log (1 + Real.exp τZ / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) +
              ((M1 : ℝ) - 1) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) * Real.exp τU) +
           (if τZ < infoDensN PX WZ x z then
              Real.log (1 + (WZ.power n).trans x z / (Bridge.iidDist PZ n).pmf z)
            else 0) +
           (if τU < infoDensN PU VZ u z then
              Real.log (1 + (VZ.power n).trans u z / (Bridge.iidDist PZ n).pmf z)
            else 0)) := by
      intro u x z
      by_cases huxz : (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z ≤ 0
      · have h0 : (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z = 0 :=
          le_antisymm huxz (mul_nonneg (mul_nonneg ((Bridge.iidDist PU n).nonneg u) ((K.power n).nonneg u x)) ((WZ.power n).nonneg x z))
        have hLHS0 : (∑ r : (RestT → (Fin n → U)) × (RestA → (Fin n → X)),
            if ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 (e.symm ((u, x), r))).toStoch.outputDist WZ).pmf z ≤ 0 then 0
            else (superCBDist PU K n M1 M2 KS).pmf (e.symm ((u, x), r)) * (WZ.power n).trans ((e.symm ((u, x), r)).2 a0) z *
              Real.log (((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 (e.symm ((u, x), r))).toStoch.outputDist WZ).pmf z /
                (Bridge.iidDist PZ n).pmf z)) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          have ha0 : (e.symm ((u, x), r)).2 a0 = x := by simp [e]
          rw [ha0, hcb_split u x r]
          have hz0 : (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (PRest u).pmf r * (WZ.power n).trans x z = 0 := by
            calc _ = ((Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z) * (PRest u).pmf r := by ring
              _ = 0 := by rw [h0, zero_mul]
          simp [hz0]
        rw [hLHS0, h0, zero_mul]
      · push Not at huxz
        have hu_pos : 0 < (Bridge.iidDist PU n).pmf u := by
          by_contra h; push Not at h
          have h0 : (Bridge.iidDist PU n).pmf u = 0 := le_antisymm h ((Bridge.iidDist PU n).nonneg u)
          simp [h0] at huxz
        have hk_pos : 0 < (K.power n).trans u x := by
          by_contra h; push Not at h
          have h0 : (K.power n).trans u x = 0 := le_antisymm h ((K.power n).nonneg u x)
          simp [h0] at huxz
        have hw_pos : 0 < (WZ.power n).trans x z := by
          by_contra h; push Not at h
          have h0 : (WZ.power n).trans x z = 0 := le_antisymm h ((WZ.power n).nonneg x z)
          simp [h0] at huxz
        have hv_pos : 0 < (VZ.power n).trans u z := by
          rw [← dmc_power_comp]
          calc (0 : ℝ) < (K.power n).trans u x * (WZ.power n).trans x z := mul_pos hk_pos hw_pos
            _ ≤ _ := Finset.single_le_sum (fun x' _ => mul_nonneg ((K.power n).nonneg u x') ((WZ.power n).nonneg x' z)) (Finset.mem_univ x)
        have hpz_pos : 0 < (Bridge.iidDist PZ n).pmf z := by
          change 0 < ∏ i : Fin n, PZ.pmf (z i)
          refine Finset.prod_pos (s := Finset.univ) fun i _ => ?_
          have hui : 0 < PU.pmf (u i) := by
            by_contra h; push Not at h
            have h0 : PU.pmf (u i) = 0 := le_antisymm h (PU.nonneg _)
            have hp0 : (Bridge.iidDist PU n).pmf u = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
            linarith
          have hki : 0 < K.trans (u i) (x i) := by
            by_contra h; push Not at h
            have h0 : K.trans (u i) (x i) = 0 := le_antisymm h (K.nonneg _ _)
            have hp0 : (K.power n).trans u x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
            linarith
          have hwi : 0 < WZ.trans (x i) (z i) := by
            by_contra h; push Not at h
            have h0 : WZ.trans (x i) (z i) = 0 := le_antisymm h (WZ.nonneg _ _)
            have hp0 : (WZ.power n).trans x z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
            linarith
          have hpxi : 0 < PX.pmf (x i) := by
            simp only [PX, outDist_pmf]
            calc (0 : ℝ) < PU.pmf (u i) * K.trans (u i) (x i) := mul_pos hui hki
              _ ≤ _ := Finset.single_le_sum (fun a _ => mul_nonneg (PU.nonneg a) (K.nonneg a (x i))) (Finset.mem_univ (u i))
          simp only [PZ, outDist_pmf]
          calc (0 : ℝ) < PX.pmf (x i) * WZ.trans (x i) (z i) := mul_pos hpxi hwi
            _ ≤ _ := Finset.single_le_sum (fun a _ => mul_nonneg (PX.nonneg a) (WZ.nonneg a (z i))) (Finset.mem_univ (x i))
        have hr_pos : ∀ r : (RestT → (Fin n → U)) × (RestA → (Fin n → X)),
            0 < ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 (e.symm ((u, x), r))).toStoch.outputDist WZ).pmf z := by
          intro r
          rw [hout]
          apply mul_pos (by positivity)
          have ha0 : (e.symm ((u, x), r)).2 a0 = x := by simp [e]
          calc (0 : ℝ) < (WZ.power n).trans x z := hw_pos
            _ = (WZ.power n).trans ((e.symm ((u, x), r)).2 a0) z := by rw [ha0]
            _ ≤ _ := Finset.single_le_sum (fun a _ => (WZ.power n).nonneg _ _) (Finset.mem_univ a0)
        -- Factor out `PU^n(u) K^n(x|u) WZ^n(z|x)` and apply Jensen (`sum_mul_log_le_log_sum`)
        have hfactor : (∑ r : (RestT → (Fin n → U)) × (RestA → (Fin n → X)),
            if ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 (e.symm ((u, x), r))).toStoch.outputDist WZ).pmf z ≤ 0 then 0
            else (superCBDist PU K n M1 M2 KS).pmf (e.symm ((u, x), r)) * (WZ.power n).trans ((e.symm ((u, x), r)).2 a0) z *
              Real.log (((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 (e.symm ((u, x), r))).toStoch.outputDist WZ).pmf z /
                (Bridge.iidDist PZ n).pmf z)) =
            ((Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z) *
              ∑ r : (RestT → (Fin n → U)) × (RestA → (Fin n → X)), (PRest u).pmf r *
                Real.log (((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 (e.symm ((u, x), r))).toStoch.outputDist WZ).pmf z /
                  (Bridge.iidDist PZ n).pmf z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          have ha0 : (e.symm ((u, x), r)).2 a0 = x := by simp [e]
          rw [if_neg (not_le.mpr (hr_pos r)), ha0, hcb_split u x r]; ring
        rw [hfactor]
        apply mul_le_mul_of_nonneg_left _ huxz.le
        have hj := sum_mul_log_le_log_sum (PRest u)
          (fun r => ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 (e.symm ((u, x), r))).toStoch.outputDist WZ).pmf z /
            (Bridge.iidDist PZ n).pmf z)
          (fun r => div_pos (hr_pos r) hpz_pos)
        -- Compute the conditional expectation `E_{r ~ PRest u}[ R(z) / PZ^n(z) ]`
        have hexp_same : ∀ b : RestA, (b.1.2.1, b.1.2.2) = t0 →
            (∑ r : (RestT → (Fin n → U)) × (RestA → (Fin n → X)), (PRest u).pmf r * (WZ.power n).trans (r.2 b) z) =
            (VZ.power n).trans u z := by
          intro b hb
          simp only [PRest]
          rw [Fintype.sum_prod_type]
          have hinner : ∀ ru : RestT → (Fin n → U),
              (∑ rx : RestA → (Fin n → X),
                (∏ a : RestA, (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a)) *
                  (WZ.power n).trans (rx b) z) = (VZ.power n).trans u z := by
            intro ru
            have hprod : ∀ rx : RestA → (Fin n → X),
                (∏ a : RestA, (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a)) *
                  (WZ.power n).trans (rx b) z =
                ∏ a : RestA,
                  if a = b then (K.power n).trans u (rx a) * (WZ.power n).trans (rx a) z
                  else (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a) := by
              intro rx
              have h1 := (Finset.mul_prod_erase Finset.univ
                (fun a : RestA => (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a))
                (Finset.mem_univ b)).symm
              have h2 := (Finset.mul_prod_erase Finset.univ
                (fun a : RestA =>
                  if a = b then (K.power n).trans u (rx a) * (WZ.power n).trans (rx a) z
                  else (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a))
                (Finset.mem_univ b)).symm
              have hrest : (∏ a ∈ Finset.univ.erase b,
                  if a = b then (K.power n).trans u (rx a) * (WZ.power n).trans (rx a) z
                  else (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a)) =
                  ∏ a ∈ Finset.univ.erase b, (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a) :=
                Finset.prod_congr rfl fun a ha => by simp [Finset.ne_of_mem_erase ha]
              rw [h1, h2, hrest]; simp only [↓reduceIte, dif_pos hb]; ring
            rw [Finset.sum_congr rfl fun rx _ => hprod rx]
            rw [← Fintype.prod_sum (fun (a : RestA) (v : Fin n → X) =>
              if a = b then (K.power n).trans u v * (WZ.power n).trans v z
              else (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) v)]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
            have hrest1 : (∏ a ∈ Finset.univ.erase b, ∑ v : Fin n → X,
                if a = b then (K.power n).trans u v * (WZ.power n).trans v z
                else (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) v) = 1 :=
              Finset.prod_eq_one fun a ha => by simp [Finset.ne_of_mem_erase ha, (K.power n).sum_one]
            rw [hrest1, mul_one]; simp only [↓reduceIte]; exact dmc_power_comp K WZ n u z
          have hstep : ∀ ru : RestT → (Fin n → U),
              (∑ rx : RestA → (Fin n → X),
                ((∏ t : RestT, (Bridge.iidDist PU n).pmf (ru t)) *
                 (∏ a : RestA, (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a))) *
                  (WZ.power n).trans (rx b) z) =
              (∏ t : RestT, (Bridge.iidDist PU n).pmf (ru t)) * (VZ.power n).trans u z := by
            intro ru; simp_rw [mul_assoc, ← Finset.mul_sum, hinner ru]
          simp_rw [hstep, ← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : RestT) (v : Fin n → U) => (Bridge.iidDist PU n).pmf v)]
          simp [(Bridge.iidDist PU n).sum_one]
        have hexp_diff : ∀ b : RestA, (b.1.2.1, b.1.2.2) ≠ t0 →
            (∑ r : (RestT → (Fin n → U)) × (RestA → (Fin n → X)), (PRest u).pmf r * (WZ.power n).trans (r.2 b) z) =
            (Bridge.iidDist PZ n).pmf z := by
          intro b hb
          let tb : RestT := ⟨(b.1.2.1, b.1.2.2), hb⟩
          simp only [PRest]
          rw [Fintype.sum_prod_type]
          have hinner : ∀ ru : RestT → (Fin n → U),
              (∑ rx : RestA → (Fin n → X),
                (∏ a : RestA, (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a)) *
                  (WZ.power n).trans (rx b) z) = (VZ.power n).trans (ru tb) z := by
            intro ru
            have hprod : ∀ rx : RestA → (Fin n → X),
                (∏ a : RestA, (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a)) *
                  (WZ.power n).trans (rx b) z =
                ∏ a : RestA,
                  if a = b then (K.power n).trans (ru tb) (rx a) * (WZ.power n).trans (rx a) z
                  else (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a) := by
              intro rx
              have h1 := (Finset.mul_prod_erase Finset.univ
                (fun a : RestA => (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a))
                (Finset.mem_univ b)).symm
              have h2 := (Finset.mul_prod_erase Finset.univ
                (fun a : RestA =>
                  if a = b then (K.power n).trans (ru tb) (rx a) * (WZ.power n).trans (rx a) z
                  else (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a))
                (Finset.mem_univ b)).symm
              have hrest : (∏ a ∈ Finset.univ.erase b,
                  if a = b then (K.power n).trans (ru tb) (rx a) * (WZ.power n).trans (rx a) z
                  else (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a)) =
                  ∏ a ∈ Finset.univ.erase b, (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a) :=
                Finset.prod_congr rfl fun a ha => by simp [Finset.ne_of_mem_erase ha]
              rw [h1, h2, hrest]; simp only [↓reduceIte, dif_neg hb, tb]; ring
            rw [Finset.sum_congr rfl fun rx _ => hprod rx]
            rw [← Fintype.prod_sum (fun (a : RestA) (v : Fin n → X) =>
              if a = b then (K.power n).trans (ru tb) v * (WZ.power n).trans v z
              else (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) v)]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
            have hrest1 : (∏ a ∈ Finset.univ.erase b, ∑ v : Fin n → X,
                if a = b then (K.power n).trans (ru tb) v * (WZ.power n).trans v z
                else (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) v) = 1 :=
              Finset.prod_eq_one fun a ha => by simp [Finset.ne_of_mem_erase ha, (K.power n).sum_one]
            rw [hrest1, mul_one]; simp only [↓reduceIte]; exact dmc_power_comp K WZ n (ru tb) z
          have hstep : ∀ ru : RestT → (Fin n → U),
              (∑ rx : RestA → (Fin n → X),
                ((∏ t : RestT, (Bridge.iidDist PU n).pmf (ru t)) *
                 (∏ a : RestA, (K.power n).trans (if h : (a.1.2.1, a.1.2.2) = t0 then u else ru ⟨(a.1.2.1, a.1.2.2), h⟩) (rx a))) *
                  (WZ.power n).trans (rx b) z) =
              ∏ t : RestT, if t = tb then (Bridge.iidDist PU n).pmf (ru t) * (VZ.power n).trans (ru t) z
                else (Bridge.iidDist PU n).pmf (ru t) := by
            intro ru
            simp_rw [mul_assoc, ← Finset.mul_sum, hinner ru]
            have h1 := (Finset.mul_prod_erase Finset.univ (fun t : RestT => (Bridge.iidDist PU n).pmf (ru t)) (Finset.mem_univ tb)).symm
            have h2 := (Finset.mul_prod_erase Finset.univ
              (fun t : RestT => if t = tb then (Bridge.iidDist PU n).pmf (ru t) * (VZ.power n).trans (ru t) z
                else (Bridge.iidDist PU n).pmf (ru t)) (Finset.mem_univ tb)).symm
            have hrest : (∏ t ∈ Finset.univ.erase tb,
                if t = tb then (Bridge.iidDist PU n).pmf (ru t) * (VZ.power n).trans (ru t) z
                else (Bridge.iidDist PU n).pmf (ru t)) = ∏ t ∈ Finset.univ.erase tb, (Bridge.iidDist PU n).pmf (ru t) :=
              Finset.prod_congr rfl fun t ht => by simp [Finset.ne_of_mem_erase ht]
            rw [h1, h2, hrest]; simp only [↓reduceIte]; ring
          simp_rw [hstep]
          rw [← Fintype.prod_sum (fun (t : RestT) (v : Fin n → U) =>
            if t = tb then (Bridge.iidDist PU n).pmf v * (VZ.power n).trans v z else (Bridge.iidDist PU n).pmf v)]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ tb)]
          have hrest1 : (∏ t ∈ Finset.univ.erase tb, ∑ v : Fin n → U,
              if t = tb then (Bridge.iidDist PU n).pmf v * (VZ.power n).trans v z else (Bridge.iidDist PU n).pmf v) = 1 :=
            Finset.prod_eq_one fun t ht => by simp [Finset.ne_of_mem_erase ht, (Bridge.iidDist PU n).sum_one]
          rw [hrest1, mul_one]; simp only [↓reduceIte]
          -- `∑ v, PU^n(v) VZ^n(z|v) = PZ^n(z)`
          simp only [Bridge.iidDist, DMC.power]
          have h2 : ∀ v : Fin n → U,
              (∏ i : Fin n, PU.pmf (v i)) * (∏ i : Fin n, VZ.trans (v i) (z i)) =
              ∏ i : Fin n, PU.pmf (v i) * VZ.trans (v i) (z i) := fun v => (Finset.prod_mul_distrib).symm
          simp_rw [h2, ← Fintype.prod_sum (fun (i : Fin n) (a : U) => PU.pmf a * VZ.trans a (z i))]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp only [PZ, PX, VZ, dmcComp, outDist_pmf, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        -- Combine into the bound on `E_{r ~ PRest u}[ R(z) / PZ^n(z) ]`
        have hexp_bound : (∑ r : (RestT → (Fin n → U)) × (RestA → (Fin n → X)), (PRest u).pmf r *
            (((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 (e.symm ((u, x), r))).toStoch.outputDist WZ).pmf z /
              (Bridge.iidDist PZ n).pmf z)) ≤
            1 + ((WZ.power n).trans x z / (Bridge.iidDist PZ n).pmf z) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) +
              ((M1 : ℝ) - 1) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) *
                ((VZ.power n).trans u z / (Bridge.iidDist PZ n).pmf z) := by
          have hrew : (∑ r : (RestT → (Fin n → U)) × (RestA → (Fin n → X)), (PRest u).pmf r *
              (((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 (e.symm ((u, x), r))).toStoch.outputDist WZ).pmf z /
                (Bridge.iidDist PZ n).pmf z)) =
              (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ) * (Bridge.iidDist PZ n).pmf z)) *
                ((WZ.power n).trans x z +
                 ∑ b : RestA, ∑ r : (RestT → (Fin n → U)) × (RestA → (Fin n → X)),
                   (PRest u).pmf r * (WZ.power n).trans (r.2 b) z) := by
            have hsum_a : ∀ r : (RestT → (Fin n → U)) × (RestA → (Fin n → X)),
                (∑ a : Fin M1 × Fin M2 × Fin KS, (WZ.power n).trans ((e.symm ((u, x), r)).2 a) z) =
                (WZ.power n).trans x z + ∑ b : RestA, (WZ.power n).trans (r.2 b) z := by
              intro r
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a0)]
              have ha0 : (e.symm ((u, x), r)).2 a0 = x := by simp [e]
              rw [ha0]; congr 1; symm
              refine Finset.sum_bij (fun (b : RestA) _ => b.1)
                (fun b _ => Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩)
                (fun b1 _ b2 _ h => Subtype.ext h)
                (fun a ha => ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩)
                (fun b _ => by simp [e, b.2])
            simp_rw [hout, hsum_a]
            have hpull : (∑ r : (RestT → (Fin n → U)) × (RestA → (Fin n → X)), (PRest u).pmf r *
                ((1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
                  ((WZ.power n).trans x z + ∑ b : RestA, (WZ.power n).trans (r.2 b) z) /
                    (Bridge.iidDist PZ n).pmf z)) =
                (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ) * (Bridge.iidDist PZ n).pmf z)) *
                  ((∑ r, (PRest u).pmf r * (WZ.power n).trans x z) +
                   ∑ r, ∑ b : RestA, (PRest u).pmf r * (WZ.power n).trans (r.2 b) z) := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← Finset.mul_sum]; ring
            rw [hpull, ← Finset.sum_mul, (PRest u).sum_one, one_mul, Finset.sum_comm]
          rw [hrew]
          -- Split `∑ b : RestA` into same-cloud (`(b.1.2.1, b.1.2.2) = t0`, count `M1 - 1`) and other-cloud (count `≤ M1 * M2 * KS`)
          let sameS : Finset RestA := Finset.univ.filter fun b => (b.1.2.1, b.1.2.2) = t0
          let diffS : Finset RestA := Finset.univ.filter fun b => (b.1.2.1, b.1.2.2) ≠ t0
          have hpart : (∑ b : RestA, ∑ r : (RestT → (Fin n → U)) × (RestA → (Fin n → X)),
                (PRest u).pmf r * (WZ.power n).trans (r.2 b) z) =
              (sameS.card : ℝ) * (VZ.power n).trans u z + (diffS.card : ℝ) * (Bridge.iidDist PZ n).pmf z := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : RestA => (b.1.2.1, b.1.2.2) = t0)]
            congr 1
            · rw [Finset.sum_congr rfl fun b hb => hexp_same b (Finset.mem_filter.mp hb).2,
                Finset.sum_const, nsmul_eq_mul]
            · rw [Finset.sum_congr rfl fun b hb => hexp_diff b (Finset.mem_filter.mp hb).2,
                Finset.sum_const, nsmul_eq_mul]
          rw [hpart]
          have hsame_card : sameS.card = M1 - 1 := by
            have hbij : sameS.card = (Finset.univ.erase m1).card := by
              refine Finset.card_bij (fun b _ => b.1.1) ?_ ?_ ?_
              · intro b hb
                have hbt : (b.1.2.1, b.1.2.2) = t0 := (Finset.mem_filter.mp hb).2
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
                intro hm
                apply b.2
                rcases b with ⟨⟨b1, b2, bs⟩, hne⟩
                simp only at hm hbt
                have hb2 : b2 = m2 := congrArg Prod.fst hbt
                have hbs : bs = s := congrArg Prod.snd hbt
                subst hm hb2 hbs; rfl
              · intro b1 hb1 b2 hb2 h
                have h1 := (Finset.mem_filter.mp hb1).2
                have h2 := (Finset.mem_filter.mp hb2).2
                apply Subtype.ext
                rcases b1 with ⟨⟨x1, y1, s1⟩, _⟩
                rcases b2 with ⟨⟨x2, y2, s2⟩, _⟩
                simp only at h h1 h2
                have hy1 : y1 = m2 := congrArg Prod.fst h1
                have hs1 : s1 = s := congrArg Prod.snd h1
                have hy2 : y2 = m2 := congrArg Prod.fst h2
                have hs2 : s2 = s := congrArg Prod.snd h2
                subst h hy1 hs1 hy2 hs2; rfl
              · intro m1' hm1'
                have hne : (m1', m2, s) ≠ a0 := fun h => (Finset.ne_of_mem_erase hm1') (congrArg Prod.fst h)
                exact ⟨⟨(m1', m2, s), hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
            rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ m1), Finset.card_univ, Fintype.card_fin]
          have hdiff_le : (diffS.card : ℝ) ≤ (M1 : ℝ) * (M2 : ℝ) * (KS : ℝ) := by
            have h1 : diffS.card ≤ Fintype.card (Fin M1 × Fin M2 × Fin KS) := by
              calc diffS.card ≤ Fintype.card RestA := Finset.card_le_univ _
                _ ≤ Fintype.card (Fin M1 × Fin M2 × Fin KS) := Fintype.card_subtype_le _
            rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← mul_assoc] at h1
            exact_mod_cast h1
          have hsame_cast : (sameS.card : ℝ) = (M1 : ℝ) - 1 := by
            rw [hsame_card, Nat.cast_sub hM1, Nat.cast_one]
          rw [hsame_cast]
          have hdenom_pos : 0 < (M1 : ℝ) * (M2 : ℝ) * (KS : ℝ) * (Bridge.iidDist PZ n).pmf z := by positivity
          calc (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ) * (Bridge.iidDist PZ n).pmf z)) *
                ((WZ.power n).trans x z + (((M1 : ℝ) - 1) * (VZ.power n).trans u z +
                  (diffS.card : ℝ) * (Bridge.iidDist PZ n).pmf z))
              ≤ (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ) * (Bridge.iidDist PZ n).pmf z)) *
                ((WZ.power n).trans x z + (((M1 : ℝ) - 1) * (VZ.power n).trans u z +
                  ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) * (Bridge.iidDist PZ n).pmf z)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                nlinarith [hpz_pos.le]
            _ = 1 + ((WZ.power n).trans x z / (Bridge.iidDist PZ n).pmf z) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) +
                ((M1 : ℝ) - 1) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) *
                  ((VZ.power n).trans u z / (Bridge.iidDist PZ n).pmf z) := by
                field_simp [hM1p.ne', hM2p.ne', hKSp.ne', hpz_pos.ne']
                ring
        -- Apply `log_add_add_le` to separate the two thresholds `τZ` and `τU`
        have hexp_r1 : Real.exp (infoDensN PX WZ x z) = (WZ.power n).trans x z / (Bridge.iidDist PZ n).pmf z := by
          unfold infoDensN DMC.power Bridge.iidDist
          rw [Real.exp_sum, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hwi : 0 < WZ.trans (x i) (z i) := by
            by_contra h; push Not at h
            have h0 : WZ.trans (x i) (z i) = 0 := le_antisymm h (WZ.nonneg _ _)
            have hp0 : (WZ.power n).trans x z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
            linarith
          have hpzi : 0 < PZ.pmf (z i) := by
            by_contra h; push Not at h
            have h0 : PZ.pmf (z i) = 0 := le_antisymm h (PZ.nonneg _)
            have hp0 : (Bridge.iidDist PZ n).pmf z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
            linarith
          unfold infoDens
          rw [if_neg (not_or.mpr ⟨not_le.mpr hwi, not_le.mpr hpzi⟩), Real.exp_log (div_pos hwi hpzi)]
        have hexp_r2 : Real.exp (infoDensN PU VZ u z) = (VZ.power n).trans u z / (Bridge.iidDist PZ n).pmf z := by
          unfold infoDensN DMC.power Bridge.iidDist
          rw [Real.exp_sum, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hvi : 0 < VZ.trans (u i) (z i) := by
            by_contra h; push Not at h
            have h0 : VZ.trans (u i) (z i) = 0 := le_antisymm h (VZ.nonneg _ _)
            have hp0 : (VZ.power n).trans u z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
            linarith
          have hpzi : 0 < PZ.pmf (z i) := by
            by_contra h; push Not at h
            have h0 : PZ.pmf (z i) = 0 := le_antisymm h (PZ.nonneg _)
            have hp0 : (Bridge.iidDist PZ n).pmf z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
            linarith
          have hPZ_eq : outDist VZ PU = PZ := by
            apply probDist_ext; intro z'
            simp only [PZ, VZ, outDist_pmf, PX, dmcComp]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun x' _ => by ring
          have hpzi' : 0 < (outDist VZ PU).pmf (z i) := by rw [hPZ_eq]; exact hpzi
          unfold infoDens
          rw [if_neg (not_or.mpr ⟨not_le.mpr hvi, not_le.mpr hpzi'⟩), Real.exp_log (div_pos hvi hpzi'), hPZ_eq]
        set r1 := (WZ.power n).trans x z / (Bridge.iidDist PZ n).pmf z
        set r2 := (VZ.power n).trans u z / (Bridge.iidDist PZ n).pmf z
        set C0 := 1 + Real.exp τZ / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) +
          ((M1 : ℝ) - 1) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) * Real.exp τU
        set X1 := if τZ < infoDensN PX WZ x z then r1 else 0
        set Y1' := if τU < infoDensN PU VZ u z then r2 else 0
        have hr1_nn : 0 ≤ r1 := div_nonneg hw_pos.le hpz_pos.le
        have hr2_nn : 0 ≤ r2 := div_nonneg hv_pos.le hpz_pos.le
        have hC0_ge1 : 1 ≤ C0 := by
          have h1 : 0 ≤ Real.exp τZ / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) := by positivity
          have h2 : 0 ≤ ((M1 : ℝ) - 1) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) * Real.exp τU :=
            mul_nonneg (div_nonneg (by linarith) (by positivity)) (Real.exp_pos _).le
          linarith
        have hX1_nn : 0 ≤ X1 := by dsimp [X1]; split_ifs <;> linarith
        have hY1_nn : 0 ≤ Y1' := by dsimp [Y1']; split_ifs <;> linarith
        have hsum_le : 1 + r1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) +
            ((M1 : ℝ) - 1) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) * r2 ≤ C0 + X1 + Y1' := by
          have hterm1 : r1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) ≤
              Real.exp τZ / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) + X1 := by
            by_cases h : τZ < infoDensN PX WZ x z
            · simp only [X1, if_pos h]
              have hdiv : r1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) ≤ r1 :=
                div_le_self hr1_nn hN_ge1
              have hpos : 0 ≤ Real.exp τZ / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) := by positivity
              linarith
            · push Not at h
              simp only [X1, if_neg (not_lt.mpr h), add_zero]
              apply div_le_div_of_nonneg_right _ (by positivity)
              rw [← hexp_r1]
              exact Real.exp_le_exp.mpr h
          have hterm2 : ((M1 : ℝ) - 1) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) * r2 ≤
              ((M1 : ℝ) - 1) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) * Real.exp τU + Y1' := by
            by_cases h : τU < infoDensN PU VZ u z
            · simp only [Y1', if_pos h]
              have hcoef : ((M1 : ℝ) - 1) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) ≤ 1 := by
                rw [div_le_one (by positivity)]
                have hM2KS : (1 : ℝ) ≤ (M2 : ℝ) * (KS : ℝ) := by nlinarith
                have hM1le : (M1 : ℝ) ≤ (M1 : ℝ) * ((M2 : ℝ) * (KS : ℝ)) := le_mul_of_one_le_right hM1p.le hM2KS
                linarith
              have h1 : ((M1 : ℝ) - 1) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) * r2 ≤ r2 := by nlinarith
              have hpos : 0 ≤ ((M1 : ℝ) - 1) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) * Real.exp τU :=
                mul_nonneg (div_nonneg (by linarith) (by positivity)) (Real.exp_pos _).le
              linarith
            · push Not at h
              simp only [Y1', if_neg (not_lt.mpr h), add_zero]
              apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (by positivity))
              rw [← hexp_r2]
              exact Real.exp_le_exp.mpr h
          dsimp only [C0]; linarith
        have hpos_sum : 0 < ∑ r : (RestT → (Fin n → U)) × (RestA → (Fin n → X)), (PRest u).pmf r *
            (((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 (e.symm ((u, x), r))).toStoch.outputDist WZ).pmf z /
              (Bridge.iidDist PZ n).pmf z) := by
          refine Finset.sum_pos' (fun r _ => mul_nonneg ((PRest u).nonneg r) (div_pos (hr_pos r) hpz_pos).le) ?_
          obtain ⟨r0, _, hr0⟩ : ∃ r0 ∈ Finset.univ, 0 < (PRest u).pmf r0 := by
            by_contra h; push Not at h
            have h0 : (∑ r, (PRest u).pmf r) = 0 :=
              Finset.sum_eq_zero fun r hr => le_antisymm (h r hr) ((PRest u).nonneg r)
            linarith [(PRest u).sum_one]
          exact ⟨r0, Finset.mem_univ _, mul_pos hr0 (div_pos (hr_pos r0) hpz_pos)⟩
        calc (∑ r, (PRest u).pmf r * Real.log _)
            ≤ Real.log (∑ r, (PRest u).pmf r * _) := hj
          _ ≤ Real.log (C0 + X1 + Y1') := Real.log_le_log hpos_sum (hexp_bound.trans hsum_le)
          _ ≤ Real.log C0 + Real.log (1 + X1) + Real.log (1 + Y1') := log_add_add_le hC0_ge1 hX1_nn hY1_nn
          _ = Real.log C0 +
              (if τZ < infoDensN PX WZ x z then Real.log (1 + r1) else 0) +
              (if τU < infoDensN PU VZ u z then Real.log (1 + r2) else 0) := by
              congr 1
              · congr 1
                by_cases h : τZ < infoDensN PX WZ x z <;> simp [X1, h]
              · by_cases h : τU < infoDensN PU VZ u z <;> simp [Y1', h]
    -- Sum `hpt` over `(u, x, z)`
    have hreidx : ∀ z : Fin n → Z,
        (∑ cb : SuperCB U X n M1 M2 KS,
          if ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ).pmf z ≤ 0 then 0
          else (superCBDist PU K n M1 M2 KS).pmf cb * (WZ.power n).trans (cb.2 a0) z *
            Real.log (((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ).pmf z /
              (Bridge.iidDist PZ n).pmf z)) =
        ∑ u : Fin n → U, ∑ x : Fin n → X, ∑ r : (RestT → (Fin n → U)) × (RestA → (Fin n → X)),
          if ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 (e.symm ((u, x), r))).toStoch.outputDist WZ).pmf z ≤ 0 then 0
          else (superCBDist PU K n M1 M2 KS).pmf (e.symm ((u, x), r)) * (WZ.power n).trans ((e.symm ((u, x), r)).2 a0) z *
            Real.log (((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 (e.symm ((u, x), r))).toStoch.outputDist WZ).pmf z /
              (Bridge.iidDist PZ n).pmf z) := by
      intro z
      rw [Fintype.sum_equiv e _ (fun p =>
        if ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 (e.symm p)).toStoch.outputDist WZ).pmf z ≤ 0 then 0
        else (superCBDist PU K n M1 M2 KS).pmf (e.symm p) * (WZ.power n).trans ((e.symm p).2 a0) z *
          Real.log (((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 (e.symm p)).toStoch.outputDist WZ).pmf z /
            (Bridge.iidDist PZ n).pmf z))
        (fun cb => by rw [e.symm_apply_apply cb])]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun z _ => hreidx z]
    calc (∑ z : Fin n → Z, ∑ u : Fin n → U, ∑ x : Fin n → X, ∑ r, _)
        ≤ ∑ z : Fin n → Z, ∑ u : Fin n → U, ∑ x : Fin n → X,
            (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z *
              (Real.log (1 + Real.exp τZ / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) +
                  ((M1 : ℝ) - 1) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) * Real.exp τU) +
               (if τZ < infoDensN PX WZ x z then
                  Real.log (1 + (WZ.power n).trans x z / (Bridge.iidDist PZ n).pmf z)
                else 0) +
               (if τU < infoDensN PU VZ u z then
                  Real.log (1 + (VZ.power n).trans u z / (Bridge.iidDist PZ n).pmf z)
                else 0)) :=
          Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun x _ => hpt u x z
      _ = _ := by
          -- Swap `z` inside `(u, x)` and split the 3 summands
          rw [Finset.sum_comm]
          have hswap : ∀ u : Fin n → U,
              (∑ z : Fin n → Z, ∑ x : Fin n → X,
                (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z *
                  (Real.log (1 + Real.exp τZ / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) +
                      ((M1 : ℝ) - 1) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) * Real.exp τU) +
                   (if τZ < infoDensN PX WZ x z then
                      Real.log (1 + (WZ.power n).trans x z / (Bridge.iidDist PZ n).pmf z)
                    else 0) +
                   (if τU < infoDensN PU VZ u z then
                      Real.log (1 + (VZ.power n).trans u z / (Bridge.iidDist PZ n).pmf z)
                    else 0))) =
              (∑ x : Fin n → X, ∑ z : Fin n → Z,
                (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z *
                  Real.log (1 + Real.exp τZ / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) +
                      ((M1 : ℝ) - 1) / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ)) * Real.exp τU)) +
              (∑ x : Fin n → X, ∑ z : Fin n → Z,
                (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z *
                  (if τZ < infoDensN PX WZ x z then
                    Real.log (1 + (WZ.power n).trans x z / (Bridge.iidDist PZ n).pmf z)
                   else 0)) +
              (∑ x : Fin n → X, ∑ z : Fin n → Z,
                (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z *
                  (if τU < infoDensN PU VZ u z then
                    Real.log (1 + (VZ.power n).trans u z / (Bridge.iidDist PZ n).pmf z)
                   else 0)) := by
            intro u
            rw [Finset.sum_comm]
            simp_rw [mul_add, Finset.sum_add_distrib]
          simp_rw [hswap, Finset.sum_add_distrib]
          congr 2
          have htot : (∑ u : Fin n → U, ∑ x : Fin n → X, ∑ z : Fin n → Z,
              (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z) = 1 := by
            have h1 : ∀ u : Fin n → U, (∑ x : Fin n → X, ∑ z : Fin n → Z,
                (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z) =
                (Bridge.iidDist PU n).pmf u := fun u => by
              have h2 : ∀ x : Fin n → X, (∑ z : Fin n → Z,
                  (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z) =
                  (Bridge.iidDist PU n).pmf u * (K.power n).trans u x := fun x => by
                rw [← Finset.mul_sum, (WZ.power n).sum_one, mul_one]
              simp_rw [h2, ← Finset.mul_sum, (K.power n).sum_one, mul_one]
            simp_rw [h1, (Bridge.iidDist PU n).sum_one]
          simp_rw [← Finset.sum_mul, htot, one_mul]
  calc (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) * ∑ a : Fin M1 × Fin M2 × Fin KS, _
      ≤ (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) * ∑ _a : Fin M1 × Fin M2 × Fin KS, _ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => heach a) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp [hM1p.ne', hM2p.ne', hKSp.ne']

end TwoLayerCoding

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
