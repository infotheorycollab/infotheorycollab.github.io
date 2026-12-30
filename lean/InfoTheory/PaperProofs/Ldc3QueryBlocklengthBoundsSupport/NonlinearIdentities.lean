import Mathlib
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Core

open scoped BigOperators

namespace InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds

/-! ### Section 4.1–4.2: Unanimous Opposite-Target Triple Identities, M ≥ 4 Barrier,
    TV Idealization, and Moment Inequalities (Lemmas 6, 7, 8 and Proposition 1) -/

/-- Single-coordinate flip-rate polynomial `ψ_M(m) = ((1+m)/2)(1-m)^M + ((1-m)/2)(1+m)^M`. -/
noncomputable def psiM (M : ℕ) (m : ℝ) : ℝ :=
  ((1 + m) / 2) * (1 - m) ^ M + ((1 - m) / 2) * (1 + m) ^ M

lemma psiM_one (m : ℝ) : psiM 1 m = 1 - m ^ 2 := by unfold psiM; ring
lemma psiM_two (m : ℝ) : psiM 2 m = 1 - m ^ 2 := by unfold psiM; ring
lemma psiM_three (m : ℝ) : psiM 3 m = 1 - m ^ 4 := by unfold psiM; ring
lemma psiM_four (m : ℝ) : psiM 4 m = (1 - m ^ 2) * (1 + 3 * m ^ 2) := by unfold psiM; ring

lemma psiM_le_one_of_le_three {M : ℕ} (hM1 : 1 ≤ M) (hM3 : M ≤ 3) {m : ℝ} (hm : |m| ≤ 1) :
    psiM M m ≤ 1 := by
  have hm2 : m ^ 2 ≤ 1 := by nlinarith [sq_abs m, abs_nonneg m]
  interval_cases M
  · rw [psiM_one]; nlinarith [sq_nonneg m]
  · rw [psiM_two]; nlinarith [sq_nonneg m]
  · rw [psiM_three]; nlinarith [sq_nonneg (m ^ 2)]

/-- **Proposition 1 (Sharp `M ≥ 4` Bias Barrier)**:
    (i) `ψ_4(m) = (1 - m^2)(1 + 3m^2)` attains maximum `4/3 > 1` on `[-1, 1]` at `m^2 = 1/3`.
    (ii) For every `M ≥ 4`, `ψ_M''(0) = M(M - 3) > 0` and `∃ m ∈ [-1, 1], 1 < ψ_M(m)`. -/
theorem prop_M4_barrier_four :
    (∀ m : ℝ, psiM 4 m = (1 - m ^ 2) * (1 + 3 * m ^ 2)) ∧
    (∀ m : ℝ, psiM 4 m ≤ 4 / 3) ∧
    (psiM 4 (1 / Real.sqrt 3) = 4 / 3 ∧ 1 / Real.sqrt 3 ∈ Set.Icc (-1 : ℝ) 1) := by
  refine ⟨psiM_four, ?_, ?_, ?_⟩
  · intro m
    rw [psiM_four]
    nlinarith [sq_nonneg (3 * m ^ 2 - 1)]
  · rw [psiM_four]
    have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hsq]; norm_num
  · have h3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hpos : (0 : ℝ) < Real.sqrt 3 := by linarith
    constructor
    · linarith [div_pos one_pos hpos]
    · exact (div_le_one hpos).mpr h3

lemma hasDerivAt_psiM (M : ℕ) (m : ℝ) :
    HasDerivAt (psiM M)
      ((1 / 2) * (1 - m) ^ M + ((1 + m) / 2) * (-(M : ℝ) * (1 - m) ^ (M - 1)) +
       ((-1 / 2) * (1 + m) ^ M + ((1 - m) / 2) * ((M : ℝ) * (1 + m) ^ (M - 1)))) m := by
  unfold psiM
  have h1 : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) m := by
    simpa using ((hasDerivAt_id' m).const_add (1 : ℝ)).div_const 2
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ M) (-(M : ℝ) * (1 - m) ^ (M - 1)) m := by
    have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) m := by
      simpa using (hasDerivAt_id' m).const_sub (1 : ℝ)
    convert ha.pow M using 1; ring
  have h3 : HasDerivAt (fun x : ℝ => (1 - x) / 2) (-1 / 2) m := by
    simpa using ((hasDerivAt_id' m).const_sub (1 : ℝ)).div_const 2
  have h4 : HasDerivAt (fun x : ℝ => (1 + x) ^ M) ((M : ℝ) * (1 + m) ^ (M - 1)) m := by
    have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 m := by
      simpa using (hasDerivAt_id' m).const_add (1 : ℝ)
    convert ha.pow M using 1; ring
  exact (h1.mul h2).add (h3.mul h4)

lemma deriv_psiM_eq (M : ℕ) (m : ℝ) :
    deriv (psiM M) m =
      ((1 / 2) * (1 - m) ^ M + ((1 + m) / 2) * (-(M : ℝ) * (1 - m) ^ (M - 1)) +
       ((-1 / 2) * (1 + m) ^ M + ((1 - m) / 2) * ((M : ℝ) * (1 + m) ^ (M - 1)))) :=
  (hasDerivAt_psiM M m).deriv

theorem prop_M4_barrier_general {M : ℕ} (hM : 4 ≤ M) :
    deriv (deriv (psiM M)) 0 = (M : ℝ) * ((M : ℝ) - 3) ∧
    0 < deriv (deriv (psiM M)) 0 ∧
    ∃ m ∈ Set.Icc (-1 : ℝ) 1, 1 < psiM M m := by
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  -- Compute second derivative at 0
  have hd2 : HasDerivAt (deriv (psiM M)) ((M : ℝ) * ((M : ℝ) - 3)) 0 := by
    have hfun : deriv (psiM M) = fun m : ℝ =>
        (1 / 2) * (1 - m) ^ M - ((M : ℝ) / 2) * ((1 + m) * (1 - m) ^ (M - 1)) -
        (1 / 2) * (1 + m) ^ M + ((M : ℝ) / 2) * ((1 - m) * (1 + m) ^ (M - 1)) := by
      ext m; rw [deriv_psiM_eq]; ring
    rw [hfun]
    have ha1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_sub (1 : ℝ)
    have ha2 : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)
    have ht1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * (1 - x) ^ M) (-(M : ℝ) / 2) 0 := by
      have h := (ha1.pow M).const_mul (1 / 2 : ℝ)
      convert h using 1; simp [show M ≠ 0 by omega]; ring
    have ht2 : HasDerivAt (fun x : ℝ => ((M : ℝ) / 2) * ((1 + x) * (1 - x) ^ (M - 1)))
        (((M : ℝ) / 2) * (1 - ((M - 1 : ℕ) : ℝ))) 0 := by
      have h := (ha2.mul (ha1.pow (M - 1))).const_mul ((M : ℝ) / 2)
      convert h using 1
      have h1 : ((fun x : ℝ => 1 - x) ^ (M - 1)) 0 = 1 := by simp
      rw [h1]; ring
    have ht3 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * (1 + x) ^ M) ((M : ℝ) / 2) 0 := by
      have h := (ha2.pow M).const_mul (1 / 2 : ℝ)
      convert h using 1; simp; ring
    have ht4 : HasDerivAt (fun x : ℝ => ((M : ℝ) / 2) * ((1 - x) * (1 + x) ^ (M - 1)))
        (((M : ℝ) / 2) * (-1 + ((M - 1 : ℕ) : ℝ))) 0 := by
      have h := (ha1.mul (ha2.pow (M - 1))).const_mul ((M : ℝ) / 2)
      convert h using 1
      have h1 : ((fun x : ℝ => 1 + x) ^ (M - 1)) 0 = 1 := by simp
      rw [h1]; ring
    have hcomb := ((ht1.sub ht2).sub ht3).add ht4
    convert hcomb using 1
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := Nat.cast_sub hM1
    rw [hcast]; ring
  have hval : deriv (deriv (psiM M)) 0 = (M : ℝ) * ((M : ℝ) - 3) := hd2.deriv
  have hpos : 0 < deriv (deriv (psiM M)) 0 := by
    rw [hval]
    have hM' : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith
  refine ⟨hval, hpos, ?_⟩
  -- Since psiM M 0 = 1, psiM' 0 = 0, and psiM'' 0 > 0, psiM'(t) > 0 for small t > 0
  have hd0 : deriv (psiM M) 0 = 0 := by rw [deriv_psiM_eq]; simp; ring
  have hpsi0 : psiM M 0 = 1 := by unfold psiM; norm_num
  have hslope := hd2.tendsto_slope_zero_right
  have hpos' : (0 : ℝ) < (M : ℝ) * ((M : ℝ) - 3) := hval ▸ hpos
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t⁻¹ • (deriv (psiM M) (0 + t) - deriv (psiM M) 0) :=
    hslope.eventually (lt_mem_nhds hpos')
  rw [eventually_nhdsWithin_iff] at hev
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδpos, hδ⟩
  set m0 : ℝ := min (δ / 2) 1
  have hm0_pos : 0 < m0 := lt_min (half_pos hδpos) one_pos
  have hm0_le1 : m0 ≤ 1 := min_le_right _ _
  have hm0_ltδ : m0 < δ := (min_le_left _ _).trans_lt (half_lt_self hδpos)
  -- Apply MVT on [0, m0]
  have hcont : ContinuousOn (psiM M) (Set.Icc 0 m0) := by
    unfold psiM; fun_prop
  have hdiff : ∀ x ∈ Set.Ioo 0 m0, HasDerivAt (psiM M) (deriv (psiM M) x) x :=
    fun x _ => hasDerivAt_psiM M x |>.congr_deriv (deriv_psiM_eq M x).symm
  obtain ⟨c, hc, hEq⟩ := exists_hasDerivAt_eq_slope (psiM M) (deriv (psiM M)) hm0_pos hcont hdiff
  have hc_pos : 0 < c := hc.1
  have hc_ltδ : c < δ := hc.2.trans hm0_ltδ
  have hdist : dist c 0 < δ := by simpa [Real.dist_eq, abs_of_pos hc_pos] using hc_ltδ
  have hderiv_pos : 0 < deriv (psiM M) c := by
    have h := hδ hdist hc_pos
    simp only [zero_add, hd0, sub_zero, smul_eq_mul] at h
    have := mul_pos hc_pos h
    rwa [mul_inv_cancel_left₀ hc_pos.ne'] at this
  have hgt : 1 < psiM M m0 := by
    rw [sub_zero, hpsi0, eq_div_iff hm0_pos.ne'] at hEq
    nlinarith
  exact ⟨m0, ⟨by linarith, hm0_le1⟩, hgt⟩

/-! ### Lemma 6: Exact Unanimous Opposite-Target Triple Identities -/

/-- Conditional distribution `p_z(x)` on `{±1}^3` with target-independent 1- and 2-way moments
    `m0, m1, m2, m01, m02, m12` and 3-way moment `m012 + z * t`. -/
noncomputable def tripleCondDist (m0 m1 m2 m01 m02 m12 m012 t : ℝ) (z : Bool) (x : Fin 3 → Bool) : ℝ :=
  let s0 := bitSign (x 0)
  let s1 := bitSign (x 1)
  let s2 := bitSign (x 2)
  (1 + m0 * s0 + m1 * s1 + m2 * s2 +
   m01 * s0 * s1 + m02 * s0 * s2 + m12 * s1 * s2 +
   (m012 + bitSign z * t) * s0 * s1 * s2) / 8

/-- Auxiliary expectation `g_U(x, z') = E_{u ~ p_{z'}}[∏_{j ∈ U} (1 - x_j u_j)]`. -/
noncomputable def tripleAuxG (m0 m1 m2 m01 m02 m12 m012 t : ℝ) (U : Finset (Fin 3))
    (x : Fin 3 → Bool) (z' : Bool) : ℝ :=
  ∑ u : Fin 3 → Bool, tripleCondDist m0 m1 m2 m01 m02 m12 m012 t z' u *
    ∏ j ∈ U, (1 - bitSign (x j) * bitSign (u j))

/-- Corrupted correlation `E[Z ∏_{j ∈ T} Y_j]` under `M`-auxiliary unanimous opposite-target
    flipping at rate `2^M a`. -/
noncomputable def unanimousTripleCorr (M : ℕ) (a m0 m1 m2 m01 m02 m12 m012 t : ℝ) (T : Finset (Fin 3)) : ℝ :=
  (1 / 2) * ∑ z : Bool, bitSign z *
    ∑ x : Fin 3 → Bool, tripleCondDist m0 m1 m2 m01 m02 m12 m012 t z x *
      (∏ j ∈ T, bitSign (x j)) *
      ∑ U ∈ T.powerset, (-2 * a) ^ U.card *
        (tripleAuxG m0 m1 m2 m01 m02 m12 m012 t U x (!z)) ^ M

/-- Helper to expand a sum over `Fin 3 → Bool` into its 8 explicit terms. -/
lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ x : Fin 3 → Bool, f x =
      f ![false, false, false] + f ![false, false, true] +
      f ![false, true, false] + f ![false, true, true] +
      f ![true, false, false] + f ![true, false, true] +
      f ![true, true, false] + f ![true, true, true] := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun x => (x 0, x 1, x 2)
      left_inv := by rintro ⟨_, _, _⟩; rfl
      right_inv := by intro x; ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]
  ring

lemma tripleAuxG_empty (m0 m1 m2 m01 m02 m12 m012 t : ℝ) (x : Fin 3 → Bool) (z' : Bool) :
    tripleAuxG m0 m1 m2 m01 m02 m12 m012 t ∅ x z' = 1 := by
  unfold tripleAuxG tripleCondDist
  rw [sum_fin3_bool]
  simp only [Finset.prod_empty, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    bitSign_false, bitSign_true]
  ring

lemma tripleAuxG_singleton_0 (m0 m1 m2 m01 m02 m12 m012 t : ℝ) (x : Fin 3 → Bool) (z' : Bool) :
    tripleAuxG m0 m1 m2 m01 m02 m12 m012 t {0} x z' = 1 - bitSign (x 0) * m0 := by
  unfold tripleAuxG tripleCondDist
  rw [sum_fin3_bool]
  simp only [Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    bitSign_false, bitSign_true]
  ring

lemma tripleAuxG_singleton_1 (m0 m1 m2 m01 m02 m12 m012 t : ℝ) (x : Fin 3 → Bool) (z' : Bool) :
    tripleAuxG m0 m1 m2 m01 m02 m12 m012 t {1} x z' = 1 - bitSign (x 1) * m1 := by
  unfold tripleAuxG tripleCondDist
  rw [sum_fin3_bool]
  simp only [Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    bitSign_false, bitSign_true]
  ring

lemma tripleAuxG_singleton_2 (m0 m1 m2 m01 m02 m12 m012 t : ℝ) (x : Fin 3 → Bool) (z' : Bool) :
    tripleAuxG m0 m1 m2 m01 m02 m12 m012 t {2} x z' = 1 - bitSign (x 2) * m2 := by
  unfold tripleAuxG tripleCondDist
  rw [sum_fin3_bool]
  simp only [Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    bitSign_false, bitSign_true]
  ring

lemma tripleAuxG_pair_01 (m0 m1 m2 m01 m02 m12 m012 t : ℝ) (x : Fin 3 → Bool) (z' : Bool) :
    tripleAuxG m0 m1 m2 m01 m02 m12 m012 t {0, 1} x z' =
      1 - bitSign (x 0) * m0 - bitSign (x 1) * m1 + bitSign (x 0) * bitSign (x 1) * m01 := by
  unfold tripleAuxG tripleCondDist
  rw [sum_fin3_bool]
  simp only [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, bitSign_false, bitSign_true]
  ring

lemma tripleAuxG_pair_02 (m0 m1 m2 m01 m02 m12 m012 t : ℝ) (x : Fin 3 → Bool) (z' : Bool) :
    tripleAuxG m0 m1 m2 m01 m02 m12 m012 t {0, 2} x z' =
      1 - bitSign (x 0) * m0 - bitSign (x 2) * m2 + bitSign (x 0) * bitSign (x 2) * m02 := by
  unfold tripleAuxG tripleCondDist
  rw [sum_fin3_bool]
  simp only [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, bitSign_false, bitSign_true]
  ring

lemma tripleAuxG_pair_12 (m0 m1 m2 m01 m02 m12 m012 t : ℝ) (x : Fin 3 → Bool) (z' : Bool) :
    tripleAuxG m0 m1 m2 m01 m02 m12 m012 t {1, 2} x z' =
      1 - bitSign (x 1) * m1 - bitSign (x 2) * m2 + bitSign (x 1) * bitSign (x 2) * m12 := by
  unfold tripleAuxG tripleCondDist
  rw [sum_fin3_bool]
  simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, bitSign_false, bitSign_true]
  ring

lemma tripleAuxG_univ (m0 m1 m2 m01 m02 m12 m012 t : ℝ) (x : Fin 3 → Bool) (z' : Bool) :
    tripleAuxG m0 m1 m2 m01 m02 m12 m012 t Finset.univ x z' =
      1 - bitSign (x 0) * m0 - bitSign (x 1) * m1 - bitSign (x 2) * m2 +
      bitSign (x 0) * bitSign (x 1) * m01 + bitSign (x 0) * bitSign (x 2) * m02 +
      bitSign (x 1) * bitSign (x 2) * m12 -
      bitSign (x 0) * bitSign (x 1) * bitSign (x 2) * (m012 + bitSign z' * t) := by
  unfold tripleAuxG tripleCondDist
  rw [sum_fin3_bool]
  have hprod : ∀ u : Fin 3 → Bool,
      ∏ j : Fin 3, (1 - bitSign (x j) * bitSign (u j)) =
        (1 - bitSign (x 0) * bitSign (u 0)) *
        (1 - bitSign (x 1) * bitSign (u 1)) *
        (1 - bitSign (x 2) * bitSign (u 2)) := by
    intro u; rw [Fin.prod_univ_three]
  simp_rw [hprod]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, bitSign_false, bitSign_true]
  ring

/-- **Lemma 6, Part 1**: Marginal flip probability at coordinate `0` is `a * ψ_M(m_0)`. -/
theorem lem_M123_marginal_flip (M : ℕ) (a m0 m1 m2 m01 m02 m12 m012 t : ℝ) (z : Bool) :
    ∑ x : Fin 3 → Bool, tripleCondDist m0 m1 m2 m01 m02 m12 m012 t z x *
      (a * (tripleAuxG m0 m1 m2 m01 m02 m12 m012 t {0} x (!z)) ^ M) =
      a * psiM M m0 := by
  simp_rw [tripleAuxG_singleton_0]
  rw [sum_fin3_bool]
  unfold tripleCondDist psiM
  simp [bitSign]
  ring

/-- **Lemma 6, Part 2**: All 1- and 2-query target correlations vanish identically for any `M`. -/
theorem lem_M123_low_order_zero (M : ℕ) (a m0 m1 m2 m01 m02 m12 m012 t : ℝ)
    (T : Finset (Fin 3)) (hT1 : 1 ≤ T.card) (hT2 : T.card ≤ 2) :
    unanimousTripleCorr M a m0 m1 m2 m01 m02 m12 m012 t T = 0 := by
  -- For any U ⊆ T with |T| ≤ 2, tripleAuxG U x (!z) is independent of z
  have hGindep : ∀ U ∈ T.powerset, ∀ x : Fin 3 → Bool,
      tripleAuxG m0 m1 m2 m01 m02 m12 m012 t U x true =
      tripleAuxG m0 m1 m2 m01 m02 m12 m012 t U x false := by
    intro U hU x
    have hUcard : U.card ≤ 2 := (Finset.card_le_card (Finset.mem_powerset.mp hU)).trans hT2
    have hUcases : U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {2} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = {1, 2} := by
      have hne : U ≠ Finset.univ := by
        intro h; rw [h, Finset.card_univ, Fintype.card_fin] at hUcard; omega
      have hsub : U ⊆ ({0, 1, 2} : Finset (Fin 3)) := fun j _ => by fin_cases j <;> simp
      by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U <;> by_cases h2 : (2 : Fin 3) ∈ U
      · exfalso; apply hne; ext j; fin_cases j <;> simp [h0, h1, h2]
      · right; right; right; right; left; ext j; fin_cases j <;> simp [h0, h1, h2]
      · right; right; right; right; right; left; ext j; fin_cases j <;> simp [h0, h1, h2]
      · right; left; ext j; fin_cases j <;> simp [h0, h1, h2]
      · right; right; right; right; right; right; ext j; fin_cases j <;> simp [h0, h1, h2]
      · right; right; left; ext j; fin_cases j <;> simp [h0, h1, h2]
      · right; right; right; left; ext j; fin_cases j <;> simp [h0, h1, h2]
      · left; ext j; fin_cases j <;> simp [h0, h1, h2]
    rcases hUcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [tripleAuxG_empty, tripleAuxG_empty]
    · rw [tripleAuxG_singleton_0, tripleAuxG_singleton_0]
    · rw [tripleAuxG_singleton_1, tripleAuxG_singleton_1]
    · rw [tripleAuxG_singleton_2, tripleAuxG_singleton_2]
    · rw [tripleAuxG_pair_01, tripleAuxG_pair_01]
    · rw [tripleAuxG_pair_02, tripleAuxG_pair_02]
    · rw [tripleAuxG_pair_12, tripleAuxG_pair_12]
  -- So the factor ∑ U ∈ T.powerset, (-2a)^|U| g_U(x, !z)^M is independent of z!
  unfold unanimousTripleCorr
  rw [Fintype.sum_bool]
  simp only [Bool.not_true, Bool.not_false, bitSign_true, bitSign_false, one_mul, neg_one_mul]
  -- Combine into ∑ x, (p_false(x) - p_true(x)) * f(x) = (t/4) ∑ x, x0 x1 x2 * f(x)
  -- Wait: for |T| ≤ 2, every term in f(x) depends only on at most 2 coordinates (specifically T)!
  have hTne : ∃ j0 : Fin 3, j0 ∉ T := by
    by_contra hall
    push_neg at hall
    have : T = Finset.univ := Finset.eq_univ_of_forall hall
    rw [this, Finset.card_univ, Fintype.card_fin] at hT2
    omega
  rcases hTne with ⟨j0, hj0⟩
  -- For any x, flipping x at j0 negates x0 x1 x2 while leaving (x_j)_{j ∈ T} unchanged!
  let flip : (Fin 3 → Bool) → (Fin 3 → Bool) := fun x => Function.update x j0 (!x j0)
  have hflip_inv : ∀ x, flip (flip x) = x := by
    intro x; ext j; by_cases hj : j = j0
    · subst hj; simp [flip]
    · simp [flip, hj]
  have hdiff : ∀ x : Fin 3 → Bool,
      tripleCondDist m0 m1 m2 m01 m02 m12 m012 t false x -
      tripleCondDist m0 m1 m2 m01 m02 m12 m012 t true x =
      (t / 4) * (bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) := by
    intro x; unfold tripleCondDist; simp only [bitSign_false, bitSign_true]; ring
  have hindep_z : ∀ x : Fin 3 → Bool,
      ∑ U ∈ T.powerset, (-2 * a) ^ U.card * (tripleAuxG m0 m1 m2 m01 m02 m12 m012 t U x false) ^ M =
      ∑ U ∈ T.powerset, (-2 * a) ^ U.card * (tripleAuxG m0 m1 m2 m01 m02 m12 m012 t U x true) ^ M := by
    intro x
    apply Finset.sum_congr rfl
    intro U hU
    rw [hGindep U hU x]
  set f : (Fin 3 → Bool) → ℝ := fun x =>
    (∏ j ∈ T, bitSign (x j)) *
      ∑ U ∈ T.powerset, (-2 * a) ^ U.card * (tripleAuxG m0 m1 m2 m01 m02 m12 m012 t U x true) ^ M
  have hcomb :
      -(∑ x : Fin 3 → Bool, tripleCondDist m0 m1 m2 m01 m02 m12 m012 t true x *
          (∏ j ∈ T, bitSign (x j)) *
          ∑ U ∈ T.powerset, (-2 * a) ^ U.card * (tripleAuxG m0 m1 m2 m01 m02 m12 m012 t U x false) ^ M) +
      (∑ x : Fin 3 → Bool, tripleCondDist m0 m1 m2 m01 m02 m12 m012 t false x *
          (∏ j ∈ T, bitSign (x j)) *
          ∑ U ∈ T.powerset, (-2 * a) ^ U.card * (tripleAuxG m0 m1 m2 m01 m02 m12 m012 t U x true) ^ M) =
      (t / 4) * ∑ x : Fin 3 → Bool, (bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) * f x := by
    rw [Finset.mul_sum, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [hindep_z x]
    have hd := hdiff x
    simp only [f]
    linear_combination hd * f x
  rw [hcomb]
  -- Show ∑ x, s0 s1 s2 * f x = 0 by pairing x with flip x
  have hf_flip : ∀ x, f (flip x) = f x := by
    intro x
    simp only [f]
    have hprod : ∏ j ∈ T, bitSign (flip x j) = ∏ j ∈ T, bitSign (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hne : j ≠ j0 := fun h => hj0 (h ▸ hj)
      simp [flip, hne]
    have hsum : ∀ U ∈ T.powerset,
        tripleAuxG m0 m1 m2 m01 m02 m12 m012 t U (flip x) true =
        tripleAuxG m0 m1 m2 m01 m02 m12 m012 t U x true := by
      intro U hU
      unfold tripleAuxG
      apply Finset.sum_congr rfl
      intro u _
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hne : j ≠ j0 := fun h => hj0 (h ▸ Finset.mem_powerset.mp hU hj)
      simp [flip, hne]
    rw [hprod]
    congr 1
    apply Finset.sum_congr rfl
    intro U hU
    rw [hsum U hU]
  have hneg : ∀ x, bitSign (flip x 0) * bitSign (flip x 1) * bitSign (flip x 2) =
      -(bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) := by
    intro x
    fin_cases j0 <;> simp [flip] <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num [bitSign]
  have hsum_zero : ∑ x : Fin 3 → Bool, (bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) * f x = 0 := by
    have hbij : ∑ x : Fin 3 → Bool, (bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) * f x =
        ∑ x : Fin 3 → Bool, (bitSign (flip x 0) * bitSign (flip x 1) * bitSign (flip x 2)) * f (flip x) := by
      symm
      exact Fintype.sum_equiv (Function.Involutive.toPerm flip hflip_inv) _ _ (fun _ => rfl)
    have hneg_sum : ∑ x : Fin 3 → Bool,
        (bitSign (flip x 0) * bitSign (flip x 1) * bitSign (flip x 2)) * f (flip x) =
        -(∑ x : Fin 3 → Bool, (bitSign (x 0) * bitSign (x 1) * bitSign (x 2)) * f x) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [hneg x, hf_flip x]; ring
    linarith
  rw [hsum_zero, mul_zero, mul_zero]

/-- Helper expanding the inner sum over `U ⊆ Finset.univ` for `Fin 3`. -/
lemma sum_powerset_fin3 (f : Finset (Fin 3) → ℝ) :
    ∑ U ∈ (Finset.univ : Finset (Fin 3)).powerset, f U =
      f ∅ + f {0} + f {1} + f {2} + f {0, 1} + f {0, 2} + f {1, 2} + f Finset.univ := by
  have h1 : ∑ U ∈ (Finset.univ : Finset (Fin 3)).powerset, f U = ∑ U : Finset (Fin 3), f U := by
    congr 1
  rw [h1]
  let e : (Bool × Bool × Bool) ≃ Finset (Fin 3) :=
    { toFun := fun p =>
        (if p.1 then ({0} : Finset (Fin 3)) else ∅) ∪
        (if p.2.1 then {1} else ∅) ∪ (if p.2.2 then {2} else ∅)
      invFun := fun U => ((0 : Fin 3) ∈ U, (1 : Fin 3) ∈ U, (2 : Fin 3) ∈ U)
      left_inv := by rintro ⟨b0, b1, b2⟩; cases b0 <;> cases b1 <;> cases b2 <;> decide
      right_inv := by
        intro U; ext i; fin_cases i <;> by_cases h0 : (0 : Fin 3) ∈ U <;>
          by_cases h1 : (1 : Fin 3) ∈ U <;> by_cases h2 : (2 : Fin 3) ∈ U <;>
          simp [h0, h1, h2] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true]
  have e0 : ((∅ : Finset (Fin 3)) ∪ ∅ ∪ ∅) = ∅ := by decide
  have e1 : ((∅ : Finset (Fin 3)) ∪ ∅ ∪ {2}) = {2} := by decide
  have e2 : ((∅ : Finset (Fin 3)) ∪ {1} ∪ ∅) = {1} := by decide
  have e3 : ((∅ : Finset (Fin 3)) ∪ {1} ∪ {2}) = {1, 2} := by decide
  have e4 : (({0} : Finset (Fin 3)) ∪ ∅ ∪ ∅) = {0} := by decide
  have e5 : (({0} : Finset (Fin 3)) ∪ ∅ ∪ {2}) = {0, 2} := by decide
  have e6 : (({0} : Finset (Fin 3)) ∪ {1} ∪ ∅) = {0, 1} := by decide
  have e7 : (({0} : Finset (Fin 3)) ∪ {1} ∪ {2}) = Finset.univ := by decide
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  ring

/-- **Lemma 6, Part 3 (`M = 1`)**: Exact 3-query identity (Eq. (11)). -/
theorem lem_M1_id (a m0 m1 m2 m01 m02 m12 m012 t : ℝ) :
    unanimousTripleCorr 1 a m0 m1 m2 m01 m02 m12 m012 t Finset.univ =
      t * ((1 - 2 * a) ^ 3 - (2 * a) ^ 3) := by
  unfold unanimousTripleCorr
  simp_rw [sum_powerset_fin3, tripleAuxG_empty, tripleAuxG_singleton_0, tripleAuxG_singleton_1,
    tripleAuxG_singleton_2, tripleAuxG_pair_01, tripleAuxG_pair_02, tripleAuxG_pair_12,
    tripleAuxG_univ]
  rw [Fintype.sum_bool]
  simp_rw [sum_fin3_bool]
  unfold tripleCondDist
  simp [Fin.prod_univ_three, bitSign]
  ring

/-- **Lemma 6, Part 3 (`M = 2`)**: Exact 3-query identity (Eq. (12)). -/
theorem lem_M2_id (a m0 m1 m2 m01 m02 m12 m012 t : ℝ) :
    let c0 := 1 - 2 * a
    let d := 2 * a
    let σ1 := m0 ^ 2 + m1 ^ 2 + m2 ^ 2
    let σ2 := m01 ^ 2 + m02 ^ 2 + m12 ^ 2
    unanimousTripleCorr 2 a m0 m1 m2 m01 m02 m12 m012 t Finset.univ =
      t * (c0 ^ 3 - 2 * d ^ 3 + d * (2 * d ^ 2 - c0 ^ 2) * σ1 +
        d ^ 2 * (c0 - 2 * d) * σ2 + d ^ 3 * (m012 ^ 2 - t ^ 2)) := by
  unfold unanimousTripleCorr
  simp_rw [sum_powerset_fin3, tripleAuxG_empty, tripleAuxG_singleton_0, tripleAuxG_singleton_1,
    tripleAuxG_singleton_2, tripleAuxG_pair_01, tripleAuxG_pair_02, tripleAuxG_pair_12,
    tripleAuxG_univ]
  rw [Fintype.sum_bool]
  simp_rw [sum_fin3_bool]
  unfold tripleCondDist
  simp [Fin.prod_univ_three, bitSign]
  ring

set_option maxHeartbeats 800000 in
/-- **Lemma 6, Part 3 (`M = 3`)**: Exact 3-query identity (Eq. (13)). -/
theorem lem_M3_id (a m0 m1 m2 m01 m02 m12 m012 t : ℝ) :
    let σ1 := m0 ^ 2 + m1 ^ 2 + m2 ^ 2
    let σ2 := m01 ^ 2 + m02 ^ 2 + m12 ^ 2
    let τ12 := m0 * m1 * m01 + m0 * m2 * m02 + m1 * m2 * m12
    let τ22 := m01 * m02 * m12
    unanimousTripleCorr 3 a m0 m1 m2 m01 m02 m12 m012 t Finset.univ =
      t * (1 - 6 * a + 12 * a ^ 2 - 32 * a ^ 3 - 32 * a ^ 3 * t ^ 2 +
        6 * a * ((4 * a - 1) * σ1 + 2 * a * (1 - 8 * a) * σ2 + 4 * a * τ12 - 32 * a ^ 2 * τ22)) := by
  unfold unanimousTripleCorr
  simp_rw [sum_powerset_fin3, tripleAuxG_empty, tripleAuxG_singleton_0, tripleAuxG_singleton_1,
    tripleAuxG_singleton_2, tripleAuxG_pair_01, tripleAuxG_pair_02, tripleAuxG_pair_12,
    tripleAuxG_univ]
  rw [Fintype.sum_bool]
  simp_rw [sum_fin3_bool]
  unfold tripleCondDist
  simp [Fin.prod_univ_three, bitSign]
  ring

/-! ### Lemma 7: Total-Variation Idealization on Triples -/

/-- Walsh expansion identity on `{±1}^3` for any function `f : (Fin 3 → Bool) → ℝ`. -/
lemma walsh_expansion_fin3 (f : (Fin 3 → Bool) → ℝ) (x : Fin 3 → Bool) :
    f x = (∑ U : Finset (Fin 3),
      (∑ y : Fin 3 → Bool, f y * ∏ j ∈ U, bitSign (y j)) * ∏ j ∈ U, bitSign (x j)) / 8 := by
  have hsum : ∀ y : Fin 3 → Bool,
      ∑ U : Finset (Fin 3), (∏ j ∈ U, bitSign (y j)) * (∏ j ∈ U, bitSign (x j)) =
      if y = x then 8 else 0 := by
    intro y
    have h1 : ∑ U : Finset (Fin 3), (∏ j ∈ U, bitSign (y j)) * (∏ j ∈ U, bitSign (x j)) =
        ∏ j : Fin 3, (1 + bitSign (y j) * bitSign (x j)) := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro U _
      rw [Finset.prod_mul_distrib]
    rw [h1, Fin.prod_univ_three]
    by_cases hyx : y = x
    · subst hyx
      simp [bitSign_mul_self]; norm_num
    · rw [if_neg hyx]
      have hex : ∃ j : Fin 3, y j ≠ x j := by
        by_contra hall; push_neg at hall; exact hyx (funext hall)
      rcases hex with ⟨j, hj⟩
      fin_cases j
      · cases hy : y 0 <;> cases hx : x 0 <;> simp_all [bitSign]
      · cases hy : y 1 <;> cases hx : x 1 <;> simp_all [bitSign]
      · cases hy : y 2 <;> cases hx : x 2 <;> simp_all [bitSign]
  have hrhs : ∑ U : Finset (Fin 3),
      (∑ y : Fin 3 → Bool, f y * ∏ j ∈ U, bitSign (y j)) * ∏ j ∈ U, bitSign (x j) =
      8 * f x := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsum]
    simp [mul_comm]
  rw [hrhs]; ring

/-- **Lemma 7 (Total-Variation Idealization on Triples)**:
    If `P_+, P_-` are probability laws on `{±1}^3` whose 1- and 2-way moments differ by at most `4η`
    (`0 < η ≤ 1/24`), then there exist probability laws `P̄_+, P̄_-` with identical 1- and 2-way
    marginals and `TV(P_±, P̄_±) ≤ 18η`. -/
theorem lem_tv_ideal (Ppos Pneg : (Fin 3 → Bool) → ℝ)
    (hpos_nn : ∀ x, 0 ≤ Ppos x) (hpos_sum : ∑ x, Ppos x = 1)
    (hneg_nn : ∀ x, 0 ≤ Pneg x) (hneg_sum : ∑ x, Pneg x = 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 24)
    (hlow : ∀ U : Finset (Fin 3), 1 ≤ U.card → U.card ≤ 2 →
      |∑ x, Ppos x * ∏ j ∈ U, bitSign (x j) - ∑ x, Pneg x * ∏ j ∈ U, bitSign (x j)| ≤ 4 * η) :
    ∃ (PbarPos PbarNeg : (Fin 3 → Bool) → ℝ),
      (∀ x, 0 ≤ PbarPos x) ∧ (∑ x, PbarPos x = 1) ∧
      (∀ x, 0 ≤ PbarNeg x) ∧ (∑ x, PbarNeg x = 1) ∧
      (∀ U : Finset (Fin 3), 1 ≤ U.card → U.card ≤ 2 →
        ∑ x, PbarPos x * ∏ j ∈ U, bitSign (x j) = ∑ x, PbarNeg x * ∏ j ∈ U, bitSign (x j)) ∧
      ((1 / 2) * ∑ x, |Ppos x - PbarPos x| ≤ 18 * η) ∧
      ((1 / 2) * ∑ x, |Pneg x - PbarNeg x| ≤ 18 * η) := by
  set P0 : (Fin 3 → Bool) → ℝ := fun x => (Ppos x + Pneg x) / 2
  set t_tilde : ℝ :=
    (∑ x, Ppos x * ∏ j : Fin 3, bitSign (x j) - ∑ x, Pneg x * ∏ j : Fin 3, bitSign (x j)) / 2
  set PtildePos : (Fin 3 → Bool) → ℝ := fun x => P0 x + (t_tilde / 8) * ∏ j : Fin 3, bitSign (x j)
  set PtildeNeg : (Fin 3 → Bool) → ℝ := fun x => P0 x - (t_tilde / 8) * ∏ j : Fin 3, bitSign (x j)
  set lam : ℝ := 12 * η
  have hlam0 : 0 ≤ lam := by linarith
  have hlam1 : lam ≤ 1 / 2 := by linarith
  set PbarPos : (Fin 3 → Bool) → ℝ := fun x => (1 - lam) * PtildePos x + lam / 8
  set PbarNeg : (Fin 3 → Bool) → ℝ := fun x => (1 - lam) * PtildeNeg x + lam / 8
  -- Bound |Ppos x - PtildePos x| ≤ (3/2) η via Walsh expansion of (Ppos - Pneg) / 2
  have hdiff_bound : ∀ x : Fin 3 → Bool, |Ppos x - PtildePos x| ≤ (3 / 2) * η := by
    intro x
    have hw := walsh_expansion_fin3 (fun y => (Ppos y - Pneg y) / 2) x
    have hPdiff : Ppos x - PtildePos x =
        (Ppos x - Pneg x) / 2 - (t_tilde / 8) * ∏ j : Fin 3, bitSign (x j) := by
      simp only [PtildePos, P0]; ring
    rw [hPdiff, hw]
    -- Split off U = ∅ (zero) and U = univ (equals (t_tilde / 8) * ∏ x_j)
    have hcoeff_empty : ∑ y : Fin 3 → Bool, (Ppos y - Pneg y) / 2 * ∏ j ∈ (∅ : Finset (Fin 3)), bitSign (y j) = 0 := by
      simp only [Finset.prod_empty, mul_one, ← Finset.sum_div, Finset.sum_sub_distrib, hpos_sum, hneg_sum]
      ring
    have hcoeff_univ : ∑ y : Fin 3 → Bool, (Ppos y - Pneg y) / 2 * ∏ j : Fin 3, bitSign (y j) = t_tilde := by
      simp only [t_tilde, sub_div, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_div, div_mul_eq_mul_div]
    have hsplit :
        (∑ U : Finset (Fin 3),
          (∑ y : Fin 3 → Bool, (Ppos y - Pneg y) / 2 * ∏ j ∈ U, bitSign (y j)) *
            ∏ j ∈ U, bitSign (x j)) / 8 -
        (t_tilde / 8) * ∏ j : Fin 3, bitSign (x j) =
        (∑ U ∈ (Finset.univ : Finset (Finset (Fin 3))).filter (fun U => 1 ≤ U.card ∧ U.card ≤ 2),
          (∑ y : Fin 3 → Bool, (Ppos y - Pneg y) / 2 * ∏ j ∈ U, bitSign (y j)) *
            ∏ j ∈ U, bitSign (x j)) / 8 := by
      have hpart : (Finset.univ : Finset (Finset (Fin 3))) =
          insert ∅ (insert Finset.univ
            ((Finset.univ : Finset (Finset (Fin 3))).filter (fun U => 1 ≤ U.card ∧ U.card ≤ 2))) := by
        ext U
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        have hle : U.card ≤ 3 := by
          calc U.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ U)
            _ = 3 := by simp
        by_cases h0 : U.card = 0
        · left; exact Finset.card_eq_zero.mp h0
        · by_cases h3 : U.card = 3
          · right; left; exact Finset.eq_univ_of_card U (by simp [h3])
          · right; right; omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), hcoeff_empty, hcoeff_univ]
      ring
    rw [hsplit, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hcard6 : ((Finset.univ : Finset (Finset (Fin 3))).filter (fun U => 1 ≤ U.card ∧ U.card ≤ 2)).card = 6 := by
      decide
    calc |∑ U ∈ (Finset.univ : Finset (Finset (Fin 3))).filter (fun U => 1 ≤ U.card ∧ U.card ≤ 2),
            (∑ y : Fin 3 → Bool, (Ppos y - Pneg y) / 2 * ∏ j ∈ U, bitSign (y j)) *
              ∏ j ∈ U, bitSign (x j)| / 8
        ≤ (∑ U ∈ (Finset.univ : Finset (Finset (Fin 3))).filter (fun U => 1 ≤ U.card ∧ U.card ≤ 2),
            |(∑ y : Fin 3 → Bool, (Ppos y - Pneg y) / 2 * ∏ j ∈ U, bitSign (y j)) *
              ∏ j ∈ U, bitSign (x j)|) / 8 := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ _U ∈ (Finset.univ : Finset (Finset (Fin 3))).filter (fun U => 1 ≤ U.card ∧ U.card ≤ 2),
            (2 * η)) / 8 := by
          gcongr with U hU
          have hU' := (Finset.mem_filter.mp hU).2
          rw [abs_mul]
          have hprod1 : |∏ j ∈ U, bitSign (x j)| = 1 := by
            rw [Finset.abs_prod]; exact Finset.prod_eq_one fun j _ => abs_bitSign _
          rw [hprod1, mul_one]
          have hrew : ∑ y : Fin 3 → Bool, (Ppos y - Pneg y) / 2 * ∏ j ∈ U, bitSign (y j) =
              (∑ y, Ppos y * ∏ j ∈ U, bitSign (y j) - ∑ y, Pneg y * ∏ j ∈ U, bitSign (y j)) / 2 := by
            simp only [sub_div, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_div, div_mul_eq_mul_div]
          rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [hlow U hU'.1 hU'.2]
      _ = (3 / 2) * η := by
          rw [Finset.sum_const, hcard6, nsmul_eq_mul]; ring
  have hdiff_neg : ∀ x : Fin 3 → Bool, |Pneg x - PtildeNeg x| ≤ (3 / 2) * η := by
    intro x
    have heq : Pneg x - PtildeNeg x = -(Ppos x - PtildePos x) := by
      simp only [PtildePos, PtildeNeg, P0]; ring
    rw [heq, abs_neg]; exact hdiff_bound x
  -- Zero sum of ∏ j : Fin 3, bitSign (x j)
  have hsum_parity : ∑ x : Fin 3 → Bool, ∏ j : Fin 3, bitSign (x j) = 0 := by
    rw [sum_fin3_bool]; simp [Fin.prod_univ_three, bitSign]
  have hsum_PtildePos : ∑ x : Fin 3 → Bool, PtildePos x = 1 := by
    simp only [PtildePos, P0, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      hpos_sum, hneg_sum, hsum_parity]
    ring
  have hsum_PtildeNeg : ∑ x : Fin 3 → Bool, PtildeNeg x = 1 := by
    simp only [PtildeNeg, P0, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum, hpos_sum, hneg_sum, hsum_parity]
    ring
  refine ⟨PbarPos, PbarNeg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have h1 := (abs_sub_le_iff.mp (hdiff_bound x)).1
    have h2 : PtildePos x ≥ Ppos x - (3 / 2) * η := by linarith
    have h3 : PtildePos x ≥ -(3 / 2) * η := by linarith [hpos_nn x]
    simp only [PbarPos, lam]
    nlinarith
  · simp only [PbarPos, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_PtildePos,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num; ring
  · intro x
    have h1 := (abs_sub_le_iff.mp (hdiff_neg x)).1
    have h3 : PtildeNeg x ≥ -(3 / 2) * η := by linarith [hneg_nn x]
    simp only [PbarNeg, lam]
    nlinarith
  · simp only [PbarNeg, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_PtildeNeg,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num; ring
  · intro U hU1 hU2
    have hdiff_bar : ∀ x, PbarPos x - PbarNeg x =
        (1 - lam) * (t_tilde / 4) * ∏ j : Fin 3, bitSign (x j) := by
      intro x; simp only [PbarPos, PbarNeg, PtildePos, PtildeNeg]; ring
    suffices h : ∑ x : Fin 3 → Bool, (PbarPos x - PbarNeg x) * ∏ j ∈ U, bitSign (x j) = 0 by
      simp_rw [sub_mul, Finset.sum_sub_distrib] at h; linarith
    simp_rw [hdiff_bar, mul_assoc, ← Finset.mul_sum]
    suffices h0 : ∑ x : Fin 3 → Bool, (∏ j : Fin 3, bitSign (x j)) * (∏ j ∈ U, bitSign (x j)) = 0 by
      rw [h0, mul_zero, mul_zero]
    -- Complement Uᶜ is nonempty since |U| ≤ 2
    have hUcompl : ∃ j0 : Fin 3, j0 ∉ U := by
      by_contra hall; push_neg at hall
      have hne : U ≠ Finset.univ := by
        intro h; rw [h, Finset.card_univ, Fintype.card_fin] at hU2; omega
      have := Finset.eq_univ_of_forall hall
      exact hne this
    rcases hUcompl with ⟨j0, hj0⟩
    let flip : (Fin 3 → Bool) → (Fin 3 → Bool) := fun x => Function.update x j0 (!x j0)
    have hflip_inv : ∀ x, flip (flip x) = x := by
      intro x; ext j; by_cases hj : j = j0
      · subst hj; simp [flip]
      · simp [flip, hj]
    have hbij : ∑ x : Fin 3 → Bool, (∏ j : Fin 3, bitSign (x j)) * (∏ j ∈ U, bitSign (x j)) =
        ∑ x : Fin 3 → Bool, (∏ j : Fin 3, bitSign (flip x j)) * (∏ j ∈ U, bitSign (flip x j)) := by
      symm; exact Fintype.sum_equiv (Function.Involutive.toPerm flip hflip_inv) _ _ (fun _ => rfl)
    have hneg_term : ∀ x, (∏ j : Fin 3, bitSign (flip x j)) * (∏ j ∈ U, bitSign (flip x j)) =
        -((∏ j : Fin 3, bitSign (x j)) * (∏ j ∈ U, bitSign (x j))) := by
      intro x
      have hUeq : ∏ j ∈ U, bitSign (flip x j) = ∏ j ∈ U, bitSign (x j) := by
        apply Finset.prod_congr rfl; intro j hj
        have hne : j ≠ j0 := fun h => hj0 (h ▸ hj)
        simp [flip, hne]
      have hall : ∏ j : Fin 3, bitSign (flip x j) = -(∏ j : Fin 3, bitSign (x j)) := by
        rw [Fin.prod_univ_three, Fin.prod_univ_three]
        fin_cases j0 <;> simp [flip] <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num [bitSign]
      rw [hUeq, hall]; ring
    simp_rw [hneg_term, Finset.sum_neg_distrib] at hbij
    linarith
  · -- TV(Ppos, PbarPos) ≤ 18 η
    have hterm : ∀ x, |Ppos x - PbarPos x| ≤ (1 - lam) * |Ppos x - PtildePos x| + lam * (Ppos x + 1 / 8) := by
      intro x
      have heq : Ppos x - PbarPos x = (1 - lam) * (Ppos x - PtildePos x) + lam * (Ppos x - 1 / 8) := by
        simp only [PbarPos]; ring
      rw [heq]
      calc |(1 - lam) * (Ppos x - PtildePos x) + lam * (Ppos x - 1 / 8)|
          ≤ |(1 - lam) * (Ppos x - PtildePos x)| + |lam * (Ppos x - 1 / 8)| := abs_add_le _ _
        _ = (1 - lam) * |Ppos x - PtildePos x| + lam * |Ppos x - 1 / 8| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hlam0]
        _ ≤ (1 - lam) * |Ppos x - PtildePos x| + lam * (Ppos x + 1 / 8) := by
            gcongr
            calc |Ppos x - 1 / 8| ≤ |Ppos x| + |1 / 8| := abs_sub _ _
              _ = Ppos x + 1 / 8 := by rw [abs_of_nonneg (hpos_nn x), abs_of_pos (by norm_num)]
    have hsum_l1 : ∑ x : Fin 3 → Bool, |Ppos x - PbarPos x| ≤ 3 * lam := by
      calc ∑ x : Fin 3 → Bool, |Ppos x - PbarPos x|
          ≤ ∑ x : Fin 3 → Bool, ((1 - lam) * |Ppos x - PtildePos x| + lam * (Ppos x + 1 / 8)) :=
            Finset.sum_le_sum fun x _ => hterm x
        _ ≤ ∑ x : Fin 3 → Bool, ((1 - lam) * ((3 / 2) * η) + lam * (Ppos x + 1 / 8)) := by
            apply Finset.sum_le_sum; intro x _
            have := mul_le_mul_of_nonneg_left (hdiff_bound x) (by linarith : 0 ≤ 1 - lam)
            linarith
        _ = (1 - lam) * lam + 2 * lam := by
            rw [Finset.sum_add_distrib]
            have h1 : ∑ _x : Fin 3 → Bool, (1 - lam) * (3 / 2 * η) = 8 * ((1 - lam) * (3 / 2 * η)) := by
              rw [Finset.sum_const, Finset.card_univ]; simp
            have h2 : ∑ x : Fin 3 → Bool, lam * (Ppos x + 1 / 8) = 2 * lam := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, hpos_sum]
              have h3 : ∑ _x : Fin 3 → Bool, (1 / 8 : ℝ) = 1 := by
                rw [Finset.sum_const, Finset.card_univ]; simp
              rw [h3]; ring
            rw [h1, h2]; simp only [lam]; ring
        _ ≤ 3 * lam := by nlinarith
    linarith
  · -- TV(Pneg, PbarNeg) ≤ 18 η
    have hterm : ∀ x, |Pneg x - PbarNeg x| ≤ (1 - lam) * |Pneg x - PtildeNeg x| + lam * (Pneg x + 1 / 8) := by
      intro x
      have heq : Pneg x - PbarNeg x = (1 - lam) * (Pneg x - PtildeNeg x) + lam * (Pneg x - 1 / 8) := by
        simp only [PbarNeg]; ring
      rw [heq]
      calc |(1 - lam) * (Pneg x - PtildeNeg x) + lam * (Pneg x - 1 / 8)|
          ≤ |(1 - lam) * (Pneg x - PtildeNeg x)| + |lam * (Pneg x - 1 / 8)| := abs_add_le _ _
        _ = (1 - lam) * |Pneg x - PtildeNeg x| + lam * |Pneg x - 1 / 8| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hlam0]
        _ ≤ (1 - lam) * |Pneg x - PtildeNeg x| + lam * (Pneg x + 1 / 8) := by
            gcongr
            calc |Pneg x - 1 / 8| ≤ |Pneg x| + |1 / 8| := abs_sub _ _
              _ = Pneg x + 1 / 8 := by rw [abs_of_nonneg (hneg_nn x), abs_of_pos (by norm_num)]
    have hsum_l1 : ∑ x : Fin 3 → Bool, |Pneg x - PbarNeg x| ≤ 3 * lam := by
      calc ∑ x : Fin 3 → Bool, |Pneg x - PbarNeg x|
          ≤ ∑ x : Fin 3 → Bool, ((1 - lam) * |Pneg x - PtildeNeg x| + lam * (Pneg x + 1 / 8)) :=
            Finset.sum_le_sum fun x _ => hterm x
        _ ≤ ∑ x : Fin 3 → Bool, ((1 - lam) * ((3 / 2) * η) + lam * (Pneg x + 1 / 8)) := by
            apply Finset.sum_le_sum; intro x _
            have := mul_le_mul_of_nonneg_left (hdiff_neg x) (by linarith : 0 ≤ 1 - lam)
            linarith
        _ = (1 - lam) * lam + 2 * lam := by
            rw [Finset.sum_add_distrib]
            have h1 : ∑ _x : Fin 3 → Bool, (1 - lam) * (3 / 2 * η) = 8 * ((1 - lam) * (3 / 2 * η)) := by
              rw [Finset.sum_const, Finset.card_univ]; simp
            have h2 : ∑ x : Fin 3 → Bool, lam * (Pneg x + 1 / 8) = 2 * lam := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, hneg_sum]
              have h3 : ∑ _x : Fin 3 → Bool, (1 / 8 : ℝ) = 1 := by
                rw [Finset.sum_const, Finset.card_univ]; simp
              rw [h3]; ring
            rw [h1, h2]; simp only [lam]; ring
        _ ≤ 3 * lam := by nlinarith
    linarith

/-! ### Lemma 8: Three Moment Inequalities on `Δ({±1}^3)` -/

set_option maxHeartbeats 800000 in
/-- **Lemma 8 (Three Moment Inequalities on `Δ({±1}^3)`)**:
    For every probability distribution `q` on `{±1}^3` with moments `u_j, v_{jl}, w`:
    (1) `S_1 + W_2 ≤ 1 + S_2`,
    (2) `|S_2 - S_1| ≤ 3(1 - W_2)`,
    (3) `v_{01} v_{02} v_{12} ≥ -1/27`. -/
theorem lem_moment_ineq (q : (Fin 3 → Bool) → ℝ)
    (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : ∑ x, q x = 1) :
    let u0 := ∑ x : Fin 3 → Bool, q x * bitSign (x 0)
    let u1 := ∑ x : Fin 3 → Bool, q x * bitSign (x 1)
    let u2 := ∑ x : Fin 3 → Bool, q x * bitSign (x 2)
    let v01 := ∑ x : Fin 3 → Bool, q x * bitSign (x 0) * bitSign (x 1)
    let v02 := ∑ x : Fin 3 → Bool, q x * bitSign (x 0) * bitSign (x 2)
    let v12 := ∑ x : Fin 3 → Bool, q x * bitSign (x 1) * bitSign (x 2)
    let w := ∑ x : Fin 3 → Bool, q x * bitSign (x 0) * bitSign (x 1) * bitSign (x 2)
    let S1 := u0 ^ 2 + u1 ^ 2 + u2 ^ 2
    let S2 := v01 ^ 2 + v02 ^ 2 + v12 ^ 2
    let W2 := w ^ 2
    S1 + W2 ≤ 1 + S2 ∧ |S2 - S1| ≤ 3 * (1 - W2) ∧ -(1 : ℝ) / 27 ≤ v01 * v02 * v12 := by
  intro u0 u1 u2 v01 v02 v12 w S1 S2 W2
  -- Expand q at all 8 points
  set q000 := q ![false, false, false]
  set q001 := q ![false, false, true]
  set q010 := q ![false, true, false]
  set q011 := q ![false, true, true]
  set q100 := q ![true, false, false]
  set q101 := q ![true, false, true]
  set q110 := q ![true, true, false]
  set q111 := q ![true, true, true]
  have hnn000 : 0 ≤ q000 := hq_nn _
  have hnn001 : 0 ≤ q001 := hq_nn _
  have hnn010 : 0 ≤ q010 := hq_nn _
  have hnn011 : 0 ≤ q011 := hq_nn _
  have hnn100 : 0 ≤ q100 := hq_nn _
  have hnn101 : 0 ≤ q101 := hq_nn _
  have hnn110 : 0 ≤ q110 := hq_nn _
  have hnn111 : 0 ≤ q111 := hq_nn _
  have hsum : q000 + q001 + q010 + q011 + q100 + q101 + q110 + q111 = 1 := by
    rw [sum_fin3_bool] at hq_sum; exact hq_sum
  have hu0 : u0 = q000 + q001 + q010 + q011 - q100 - q101 - q110 - q111 := by
    simp only [u0, sum_fin3_bool, bitSign]; norm_num; ring
  have hu1 : u1 = q000 + q001 - q010 - q011 + q100 + q101 - q110 - q111 := by
    simp only [u1, sum_fin3_bool, bitSign]; norm_num; ring
  have hu2 : u2 = q000 - q001 + q010 - q011 + q100 - q101 + q110 - q111 := by
    simp only [u2, sum_fin3_bool, bitSign]; norm_num; ring
  have hv01 : v01 = q000 + q001 - q010 - q011 - q100 - q101 + q110 + q111 := by
    simp only [v01, sum_fin3_bool, bitSign]; norm_num; ring
  have hv02 : v02 = q000 - q001 + q010 - q011 - q100 + q101 - q110 + q111 := by
    simp only [v02, sum_fin3_bool, bitSign]; norm_num; ring
  have hv12 : v12 = q000 - q001 - q010 + q011 + q100 - q101 - q110 + q111 := by
    simp only [v12, sum_fin3_bool, bitSign]; norm_num; ring
  have hw : w = q000 - q001 - q010 + q011 - q100 + q101 + q110 - q111 := by
    simp only [w, sum_fin3_bool, bitSign]; norm_num; ring
  refine ⟨?_, ?_, ?_⟩
  · -- (1) (1 + S2) - (S1 + W2) = 16 * (q000*q111 + q001*q110 + q010*q101 + q011*q100) ≥ 0
    have hid : (q000 + q001 + q010 + q011 + q100 + q101 + q110 + q111) ^ 2 + S2 - (S1 + W2) =
        16 * (q000 * q111 + q001 * q110 + q010 * q101 + q011 * q100) := by
      simp only [S1, S2, W2, hu0, hu1, hu2, hv01, hv02, hv12, hw]; ring
    rw [hsum, one_pow] at hid
    have hnn : 0 ≤ 16 * (q000 * q111 + q001 * q110 + q010 * q101 + q011 * q100) := by positivity
    linarith
  · -- (2) |S2 - S1| ≤ 3 * (1 - W2)
    set pPos := q000 + q011 + q101 + q110
    set pNeg := q001 + q010 + q100 + q111
    set u0p := q000 + q011 - q101 - q110
    set u0m := q001 + q010 - q100 - q111
    set u1p := q000 - q011 + q101 - q110
    set u1m := q001 - q010 + q100 - q111
    set u2p := q000 - q011 - q101 + q110
    set u2m := -q001 + q010 + q100 - q111
    have h1mW2 : (q000 + q001 + q010 + q011 + q100 + q101 + q110 + q111) ^ 2 - W2 = 4 * pPos * pNeg := by
      simp only [W2, hw, pPos, pNeg]; ring
    rw [hsum, one_pow] at h1mW2
    have hSdiff : S2 - S1 = -4 * (u0p * u0m + u1p * u1m + u2p * u2m) := by
      simp only [S1, S2, hu0, hu1, hu2, hv01, hv02, hv12, u0p, u0m, u1p, u1m, u2p, u2m]; ring
    have h0 : |u0p| ≤ pPos ∧ |u0m| ≤ pNeg := by
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    have h1 : |u1p| ≤ pPos ∧ |u1m| ≤ pNeg := by
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    have h2 : |u2p| ≤ pPos ∧ |u2m| ≤ pNeg := by
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    have hb0 : |u0p * u0m| ≤ pPos * pNeg := by
      rw [abs_mul]; exact mul_le_mul h0.1 h0.2 (abs_nonneg _) (by positivity)
    have hb1 : |u1p * u1m| ≤ pPos * pNeg := by
      rw [abs_mul]; exact mul_le_mul h1.1 h1.2 (abs_nonneg _) (by positivity)
    have hb2 : |u2p * u2m| ≤ pPos * pNeg := by
      rw [abs_mul]; exact mul_le_mul h2.1 h2.2 (abs_nonneg _) (by positivity)
    rw [hSdiff, h1mW2, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have htri : |u0p * u0m + u1p * u1m + u2p * u2m| ≤ |u0p * u0m| + |u1p * u1m| + |u2p * u2m| := by
      have h1' := abs_add_le (u0p * u0m + u1p * u1m) (u2p * u2m)
      have h2' := abs_add_le (u0p * u0m) (u1p * u1m)
      linarith
    linarith
  · -- (3) v01 * v02 * v12 ≥ -1/27
    have he1 : 0 ≤ 1 + v01 + v02 + v12 := by
      have : (q000 + q001 + q010 + q011 + q100 + q101 + q110 + q111) + v01 + v02 + v12 =
          4 * (q000 + q111) := by simp only [hv01, hv02, hv12]; ring
      rw [hsum] at this; linarith
    have he2 : 0 ≤ 1 + v01 - v02 - v12 := by
      have : (q000 + q001 + q010 + q011 + q100 + q101 + q110 + q111) + v01 - v02 - v12 =
          4 * (q001 + q110) := by simp only [hv01, hv02, hv12]; ring
      rw [hsum] at this; linarith
    have he3 : 0 ≤ 1 - v01 + v02 - v12 := by
      have : (q000 + q001 + q010 + q011 + q100 + q101 + q110 + q111) - v01 + v02 - v12 =
          4 * (q010 + q101) := by simp only [hv01, hv02, hv12]; ring
      rw [hsum] at this; linarith
    have he4 : 0 ≤ 1 - v01 - v02 + v12 := by
      have : (q000 + q001 + q010 + q011 + q100 + q101 + q110 + q111) - v01 - v02 + v12 =
          4 * (q011 + q100) := by simp only [hv01, hv02, hv12]; ring
      rw [hsum] at this; linarith
    -- AM-GM for 3 nonneg reals: 27 a b c ≤ (a + b + c)^3
    have amgm3 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 27 * a * b * c ≤ (a + b + c) ^ 3 := by
      intro a b c ha hb hc
      have h1 : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by positivity
      have h2 : 0 ≤ a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 := by positivity
      nlinarith
    have hfin : ∀ x y z : ℝ,
        0 ≤ 1 + x + y + z → 0 ≤ 1 + x - y - z → 0 ≤ 1 - x + y - z → 0 ≤ 1 - x - y + z →
        -(1 : ℝ) / 27 ≤ x * y * z := by
      intro x y z h1' h2' h3' h4'
      by_cases hprod : 0 ≤ x * y * z
      · linarith
      · push Not at hprod
        have hsum_abs : |x| + |y| + |z| ≤ 1 := by
          rcases lt_or_ge x 0 with hx | hx <;> rcases lt_or_ge y 0 with hy | hy <;>
            rcases lt_or_ge z 0 with hz | hz
          · rw [abs_of_neg hx, abs_of_neg hy, abs_of_neg hz]; linarith
          · exfalso; have := mul_nonneg (mul_pos_of_neg_of_neg hx hy).le hz; linarith
          · exfalso; have := mul_nonneg (mul_pos_of_neg_of_neg hx hz).le hy; linarith
          · rw [abs_of_neg hx, abs_of_nonneg hy, abs_of_nonneg hz]; linarith
          · exfalso; have := mul_nonneg (mul_pos_of_neg_of_neg hy hz).le hx; linarith
          · rw [abs_of_nonneg hx, abs_of_neg hy, abs_of_nonneg hz]; linarith
          · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_neg hz]; linarith
          · exfalso; have := mul_nonneg (mul_nonneg hx hy) hz; linarith
        have h3 := amgm3 |x| |y| |z| (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
        have hpow : (|x| + |y| + |z|) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hsum_abs
        have habs : |x * y * z| = |x| * |y| * |z| := by rw [abs_mul, abs_mul]
        have hneg_eq : -(x * y * z) = |x * y * z| := (abs_of_neg hprod).symm
        linarith
    exact hfin v01 v02 v12 he1 he2 he3 he4

end InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds
