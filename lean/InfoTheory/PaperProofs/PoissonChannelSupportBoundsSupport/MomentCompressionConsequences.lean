/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MomentCompressionAssembly

/-!
# Proposition 1 (Consequences): Universal ε-Capacity Support Upper Bound

Establishes the quantitative consequences of Proposition 1 (`prop:moment-compression`) of
`paper/poisson-channel-support-bounds/main.tex` (Handover item 1) and the upper-bound half of
Corollary 1 (`cor:tradeoff`, Handover item 7b):

* `dtpcCapacity_bddAbove`, `dtpcCapacity_nonempty`: boundedness and nonemptiness of the
  finite-input mutual-information set defining `dtpcCapacity lam₀ A mu`.
* `exists_near_optimal_finite_input`: existence of a feasible finite input within `δ > 0`
  nats of `dtpcCapNats lam₀ A mu`.
* `proposition1_eps_capacity_support_bound`: for every `ε ∈ (0, 1/2]`, `λ₀ ≥ 0`, `A > 0`,
  and `μ ∈ [0, A]`, there exists a feasible finite input with capacity gap `≤ ε` nats and
  at most `20 (S √(log(1/ε)) + log(1/ε))` mass points, where `S = 2(√(A+λ₀) - √λ₀)`.
* `minSupportEps`: the smallest number `N_ε(λ₀, A, μ)` of mass points of a feasible finite
  input losing at most `ε` nats of capacity.
* `minSupportEps_le_universal`: `(minSupportEps lam₀ A mu ε : ℝ) ≤ 20 (S √(log(1/ε)) + log(1/ε))`.
* `minSupportEps_stretched_exp_upper`: `N_{exp(-β A^{1/3})}(λ₀, A, A) = O_{λ₀,β}(A^{2/3})`.
* `minSupportEps_tradeoff_upper`: upper bound of Corollary 1,
  `N_ε(λ₀, A, A) ≤ C √(A log(1/ε))` uniformly for `exp(-β A^{1/3}) ≤ ε ≤ A^{-s}`.
-/

open scoped BigOperators Topology Classical
open Filter Real Set Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

/-! ### Part 1: Boundedness and near-optimal finite inputs for `dtpcCapNats` -/

lemma dtpcDiscreteMI_shift {lam₀ : ℝ} {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k)) :
    dtpcDiscreteMI lam₀ k pts w = dtpcDiscreteMI 0 k (fun i => pts i + lam₀) w := by
  unfold dtpcDiscreteMI
  simp [poissonTrans]

lemma dtpcCapacity_set_bddAbove {lam₀ A mu : ℝ} (hlam₀ : 0 ≤ lam₀) :
    BddAbove { r : ℝ | ∃ (k : ℕ) (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
      (∀ i : Fin k, 0 ≤ pts i ∧ pts i ≤ A) ∧
      (∑ i : Fin k, w.pmf i * pts i) ≤ mu ∧
      r = dtpcDiscreteMI lam₀ k pts w } := by
  refine ⟨(2 + Real.log 2 * (A + lam₀)) / Real.log 2, ?_⟩
  rintro r ⟨k, pts, w, hpts, _, rfl⟩
  rw [dtpcDiscreteMI_shift]
  exact frozenMI_le_bound (fun i => pts i + lam₀) w (fun i => ⟨by linarith [(hpts i).1], by linarith [(hpts i).2]⟩)

lemma dtpcCapacity_set_nonempty {lam₀ A mu : ℝ} (hA : 0 ≤ A) (hmu : 0 ≤ mu) :
    { r : ℝ | ∃ (k : ℕ) (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
      (∀ i : Fin k, 0 ≤ pts i ∧ pts i ≤ A) ∧
      (∑ i : Fin k, w.pmf i * pts i) ≤ mu ∧
      r = dtpcDiscreteMI lam₀ k pts w }.Nonempty := by
  let w0 : ProbDist (Fin 1) := {
    pmf := fun _ => 1
    nonneg := fun _ => zero_le_one
    sum_one := by simp
  }
  refine ⟨dtpcDiscreteMI lam₀ 1 (fun _ => 0) w0, 1, (fun _ => 0), w0, ?_, ?_, rfl⟩
  · intro i; exact ⟨le_rfl, hA⟩
  · simp [w0, hmu]

/-- Any feasible finite input has mutual information at most `dtpcCapNats lam₀ A mu`. -/
theorem dtpcMINats_le_dtpcCapNats {lam₀ A mu : ℝ} (hlam₀ : 0 ≤ lam₀)
    {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k))
    (hpts : ∀ i, 0 ≤ pts i ∧ pts i ≤ A)
    (hmean : (∑ i : Fin k, w.pmf i * pts i) ≤ mu) :
    dtpcMINats lam₀ pts w ≤ dtpcCapNats lam₀ A mu := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold dtpcMINats dtpcCapNats dtpcCapacity
  refine mul_le_mul_of_nonneg_left ?_ hlog2.le
  exact le_csSup (dtpcCapacity_set_bddAbove hlam₀) ⟨k, pts, w, hpts, hmean, rfl⟩

/-- For any `δ > 0`, there exists a feasible finite input within `δ` nats of `dtpcCapNats`. -/
theorem exists_near_optimal_finite_input {lam₀ A mu δ : ℝ}
    (_hlam₀ : 0 ≤ lam₀) (hA : 0 ≤ A) (hmu : 0 ≤ mu) (hδ : 0 < δ) :
    ∃ (k : ℕ) (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
      (∀ i, 0 ≤ pts i ∧ pts i ≤ A) ∧
      (∑ i : Fin k, w.pmf i * pts i) ≤ mu ∧
      dtpcCapNats lam₀ A mu - δ < dtpcMINats lam₀ pts w := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : dtpcCapacity lam₀ A mu - δ / Real.log 2 < dtpcCapacity lam₀ A mu := by
    linarith [div_pos hδ hlog2]
  obtain ⟨r, ⟨k, pts, w, hpts, hmean, rfl⟩, hr⟩ :=
    exists_lt_of_lt_csSup (dtpcCapacity_set_nonempty (lam₀ := lam₀) hA hmu) hlt
  refine ⟨k, pts, w, hpts, hmean, ?_⟩
  unfold dtpcMINats dtpcCapNats
  have hmul := mul_lt_mul_of_pos_left hr hlog2
  have hcalc : Real.log 2 * (dtpcCapacity lam₀ A mu - δ / Real.log 2) =
      Real.log 2 * dtpcCapacity lam₀ A mu - δ := by
    field_simp
  linarith

/-! ### Part 2: Shrinking a finite input to its nonzero support -/

/-- Restricting a finite input `(pts, w)` to its nonzero weights preserves feasibility, mean,
    and mutual information, and gives a `Fin k` indexing with `k = #{i | w_i ≠ 0}`. -/
lemma restrict_to_nonzero_support {lam₀ : ℝ} {n : ℕ} (pts : Fin n → ℝ) (w : ProbDist (Fin n)) :
    let S := Finset.univ.filter (fun i : Fin n => w.pmf i ≠ 0)
    ∃ (pts' : Fin S.card → ℝ) (w' : ProbDist (Fin S.card)),
      (∀ j, ∃ i, pts' j = pts i) ∧
      (∑ j : Fin S.card, w'.pmf j * pts' j = ∑ i : Fin n, w.pmf i * pts i) ∧
      dtpcMINats lam₀ pts' w' = dtpcMINats lam₀ pts w := by
  intro S
  let e : Fin S.card ≃ S := S.equivFin.symm
  let pts' : Fin S.card → ℝ := fun j => pts (e j).1
  have hsumS : ∑ i ∈ S, w.pmf i = 1 := by
    rw [← w.sum_one]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro i _ hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  let w' : ProbDist (Fin S.card) := {
    pmf := fun j => w.pmf (e j).1
    nonneg := fun j => w.nonneg (e j).1
    sum_one := by
      have h1 : ∑ j : Fin S.card, w.pmf (e j).1 = ∑ s : S, w.pmf s.1 :=
        Equiv.sum_comp e (fun s : S => w.pmf s.1)
      rw [h1, Finset.sum_coe_sort S (fun i => w.pmf i), hsumS]
  }
  refine ⟨pts', w', fun j => ⟨(e j).1, rfl⟩, ?_, ?_⟩
  · have h1 : ∑ j : Fin S.card, w'.pmf j * pts' j = ∑ s : S, w.pmf s.1 * pts s.1 :=
      Equiv.sum_comp e (fun s : S => w.pmf s.1 * pts s.1)
    rw [h1, Finset.sum_coe_sort S (fun i => w.pmf i * pts i)]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro i _ hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  · unfold dtpcMINats dtpcDiscreteMI
    congr 1
    have hpy : ∀ y : ℕ,
        (∑ j : Fin S.card, w'.pmf j * poissonTrans lam₀ (pts' j) y) =
        (∑ i : Fin n, w.pmf i * poissonTrans lam₀ (pts i) y) := by
      intro y
      have h1 : ∑ j : Fin S.card, w'.pmf j * poissonTrans lam₀ (pts' j) y =
          ∑ s : S, w.pmf s.1 * poissonTrans lam₀ (pts s.1) y :=
        Equiv.sum_comp e (fun s : S => w.pmf s.1 * poissonTrans lam₀ (pts s.1) y)
      rw [h1, Finset.sum_coe_sort S (fun i => w.pmf i * poissonTrans lam₀ (pts i) y)]
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro i _ hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    have hcond :
        (∑ j : Fin S.card, w'.pmf j * ∑' y : ℕ, negPLogP (poissonTrans lam₀ (pts' j) y)) =
        (∑ i : Fin n, w.pmf i * ∑' y : ℕ, negPLogP (poissonTrans lam₀ (pts i) y)) := by
      have h1 : ∑ j : Fin S.card, w'.pmf j * ∑' y : ℕ, negPLogP (poissonTrans lam₀ (pts' j) y) =
          ∑ s : S, w.pmf s.1 * ∑' y : ℕ, negPLogP (poissonTrans lam₀ (pts s.1) y) :=
        Equiv.sum_comp e (fun s : S => w.pmf s.1 * ∑' y : ℕ, negPLogP (poissonTrans lam₀ (pts s.1) y))
      rw [h1, Finset.sum_coe_sort S (fun i => w.pmf i * ∑' y : ℕ, negPLogP (poissonTrans lam₀ (pts i) y))]
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro i _ hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    simp_rw [hpy, hcond]

/-! ### Part 3: Monotonicity of `η ↦ η (1 + log(1/η))` and explicit constant `K = 20` -/

lemma eta_entropy_mono {η₁ η₂ : ℝ} (h1 : 0 < η₁) (h12 : η₁ ≤ η₂) (h2 : η₂ ≤ 1) :
    η₁ * (1 + Real.log (1 / η₁)) ≤ η₂ * (1 + Real.log (1 / η₂)) := by
  let f : ℝ → ℝ := fun x => x * (1 - Real.log x)
  have hf_eq : ∀ x > 0, x * (1 + Real.log (1 / x)) = f x := fun x _ => by
    dsimp [f]; rw [one_div, Real.log_inv]; ring
  rw [hf_eq η₁ h1, hf_eq η₂ (lt_of_lt_of_le h1 h12)]
  have hmono : MonotoneOn f (Set.Ioc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    · intro x hx
      have hcont : ContinuousAt f x := by
        dsimp [f]
        exact continuousAt_id.mul (continuousAt_const.sub (Real.continuousAt_log hx.1.ne'))
      exact hcont.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hderiv : HasDerivAt f (-Real.log x) x := by
        have h1 : HasDerivAt (fun t => t) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun t => 1 - Real.log t) (-x⁻¹) x := by
          simpa using (Real.hasDerivAt_log hx.1.ne').const_sub 1
        have hmul := h1.mul h2
        have hcalc : 1 * (1 - Real.log x) + x * -x⁻¹ = -Real.log x := by
          have hx0 : x ≠ 0 := hx.1.ne'
          field_simp; ring
        rwa [hcalc] at hmul
      exact hderiv.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hderiv : HasDerivAt f (-Real.log x) x := by
        have h1 : HasDerivAt (fun t => t) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun t => 1 - Real.log t) (-x⁻¹) x := by
          simpa using (Real.hasDerivAt_log hx.1.ne').const_sub 1
        have hmul := h1.mul h2
        have hcalc : 1 * (1 - Real.log x) + x * -x⁻¹ = -Real.log x := by
          have hx0 : x ≠ 0 := hx.1.ne'
          field_simp; ring
        rwa [hcalc] at hmul
      rw [hderiv.deriv]
      have hlog_le : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
      linarith
  exact hmono ⟨h1, h12.trans h2⟩ ⟨lt_of_lt_of_le h1 h12, h2⟩ h12

/-- Explicit bound on the atom count `m * J` from `moment_compression_eps_params`:
    for `ε ∈ (0, 1/2]` and `S ≥ 0`, `(m * J : ℝ) ≤ 20 * (S * √(log(1/ε)) + log(1/ε))`. -/
lemma moment_compression_card_bound {ε S : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) (hS : 0 ≤ S) :
    let m : ℕ := 2 * Nat.ceil (Real.log (16 / ε) / Real.log 2)
    let J : ℕ := max 1 (Nat.ceil (2 * Real.sqrt (Real.exp 1) * S / Real.sqrt (m : ℝ)))
    ((m * J : ℕ) : ℝ) ≤ 20 * (S * Real.sqrt (Real.log (1 / ε)) + Real.log (1 / ε)) := by
  intro m J
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog_ge : Real.log 2 ≤ Real.log (1 / ε) := by
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ hε0]; linarith
  have hlog_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le hlog2_pos hlog_ge
  -- Bound m ≤ 20 * log(1/ε)
  have h16 : Real.log (16 / ε) = 4 * Real.log 2 + Real.log (1 / ε) := by
    have h : 16 / ε = (2 : ℝ) ^ (4 : ℕ) * (1 / ε) := by ring
    rw [h, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have hlog16_nn : 0 ≤ Real.log (16 / ε) / Real.log 2 := by
    rw [h16]; positivity
  have hm_le : (m : ℝ) ≤ 20 * Real.log (1 / ε) := by
    have hceil_lt : (Nat.ceil (Real.log (16 / ε) / Real.log 2) : ℝ) <
        Real.log (16 / ε) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one hlog16_nn
    have hdiv : Real.log (16 / ε) / Real.log 2 = 4 + Real.log (1 / ε) / Real.log 2 := by
      rw [h16, add_div, mul_div_cancel_right₀ _ hlog2_pos.ne']
    have h1 : (m : ℝ) = 2 * (Nat.ceil (Real.log (16 / ε) / Real.log 2) : ℝ) := by
      dsimp [m]; push_cast; rfl
    rw [h1]
    have hinv : Real.log (1 / ε) / Real.log 2 ≤ (100 / 69 : ℝ) * Real.log (1 / ε) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    have hfive : (5 : ℝ) ≤ (5 * (100 / 69 : ℝ)) * Real.log (1 / ε) := by
      nlinarith
    nlinarith
  -- Bound J ≤ 1 + 2 √e S / √m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have hparams := moment_compression_eps_params hε0 hε2 hS
    have hm10 : 10 ≤ m := hparams.1
    exact_mod_cast (show 0 < m by omega)
  have hJ_le : (J : ℝ) ≤ 1 + 2 * Real.sqrt (Real.exp 1) * S / Real.sqrt (m : ℝ) := by
    dsimp [J]
    rw [Nat.cast_max, Nat.cast_one]
    apply max_le
    · have : 0 ≤ 2 * Real.sqrt (Real.exp 1) * S / Real.sqrt (m : ℝ) := by positivity
      linarith
    · have hceil_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.sqrt (Real.exp 1) * S / Real.sqrt (m : ℝ))
      linarith
  -- Multiply by m: m * J ≤ m + 2 √e S √m
  have hprod : ((m * J : ℕ) : ℝ) ≤ (m : ℝ) + 2 * Real.sqrt (Real.exp 1) * S * Real.sqrt (m : ℝ) := by
    push_cast
    have hmul := mul_le_mul_of_nonneg_left hJ_le hm_pos.le
    have hcalc : (m : ℝ) * (1 + 2 * Real.sqrt (Real.exp 1) * S / Real.sqrt (m : ℝ)) =
        (m : ℝ) + 2 * Real.sqrt (Real.exp 1) * S * Real.sqrt (m : ℝ) := by
      have hsq : (m : ℝ) / Real.sqrt (m : ℝ) = Real.sqrt (m : ℝ) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hm_pos).ne', Real.mul_self_sqrt hm_pos.le]
      calc (m : ℝ) * (1 + 2 * Real.sqrt (Real.exp 1) * S / Real.sqrt (m : ℝ))
          = (m : ℝ) + 2 * Real.sqrt (Real.exp 1) * S * ((m : ℝ) / Real.sqrt (m : ℝ)) := by ring
        _ = (m : ℝ) + 2 * Real.sqrt (Real.exp 1) * S * Real.sqrt (m : ℝ) := by rw [hsq]
    linarith
  -- Bound 2 * √e * √20 ≤ 20 (since 4 * e * 20 = 80 e < 80 * 3 = 240 < 400 = 20^2)
  have hconst : 2 * Real.sqrt (Real.exp 1) * Real.sqrt (m : ℝ) ≤ 20 * Real.sqrt (Real.log (1 / ε)) := by
    have hsqrt_m : Real.sqrt (m : ℝ) ≤ Real.sqrt 20 * Real.sqrt (Real.log (1 / ε)) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 20)]
      exact Real.sqrt_le_sqrt hm_le
    have he_lt : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    have h2e : 2 * Real.sqrt (Real.exp 1) * Real.sqrt 20 ≤ 20 := by
      have hsq : (2 * Real.sqrt (Real.exp 1) * Real.sqrt 20) ^ 2 ≤ 20 ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Real.exp_pos 1).le, Real.sq_sqrt (by norm_num)]
        nlinarith
      nlinarith [sq_nonneg (2 * Real.sqrt (Real.exp 1) * Real.sqrt 20)]
    calc 2 * Real.sqrt (Real.exp 1) * Real.sqrt (m : ℝ)
        ≤ 2 * Real.sqrt (Real.exp 1) * (Real.sqrt 20 * Real.sqrt (Real.log (1 / ε))) :=
          mul_le_mul_of_nonneg_left hsqrt_m (by positivity)
      _ = (2 * Real.sqrt (Real.exp 1) * Real.sqrt 20) * Real.sqrt (Real.log (1 / ε)) := by ring
      _ ≤ 20 * Real.sqrt (Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_right h2e (Real.sqrt_nonneg _)
  calc ((m * J : ℕ) : ℝ)
      ≤ (m : ℝ) + 2 * Real.sqrt (Real.exp 1) * S * Real.sqrt (m : ℝ) := hprod
    _ = (m : ℝ) + S * (2 * Real.sqrt (Real.exp 1) * Real.sqrt (m : ℝ)) := by ring
    _ ≤ 20 * Real.log (1 / ε) + S * (20 * Real.sqrt (Real.log (1 / ε))) := by
        have := mul_le_mul_of_nonneg_left hconst hS
        linarith
    _ = 20 * (S * Real.sqrt (Real.log (1 / ε)) + Real.log (1 / ε)) := by ring

/-! ### Part 4: Main Consequences of Proposition 1 and Corollary 1 Upper Bound -/

/-- **Proposition 1 (Consequence for ε-Capacity):**
    For every `ε ∈ (0, 1/2]`, `λ₀ ≥ 0`, `A > 0`, and `μ ∈ [0, A]`, there exists a feasible
    finite input `(k, pts, w)` on `[0, A]` with mean `≤ μ`, capacity gap at most `ε` nats,
    and support size `k ≤ 20 (S √(log(1/ε)) + log(1/ε))`, where `S = 2(√(A+λ₀) - √λ₀)`. -/
theorem proposition1_eps_capacity_support_bound {lam₀ A mu ε : ℝ}
    (hlam₀ : 0 ≤ lam₀) (hA : 0 < A) (hmu0 : 0 ≤ mu) (_hmuA : mu ≤ A)
    (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    let S := rootCoord (A + lam₀) - rootCoord lam₀
    ∃ (k : ℕ) (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
      (∀ i, 0 ≤ pts i ∧ pts i ≤ A) ∧
      (∑ i : Fin k, w.pmf i * pts i) ≤ mu ∧
      dtpcCapNats lam₀ A mu - dtpcMINats lam₀ pts w ≤ ε ∧
      (k : ℝ) ≤ 20 * (S * Real.sqrt (Real.log (1 / ε)) + Real.log (1 / ε)) := by
  intro S
  have hS_pos : 0 < S := by
    dsimp [S, rootCoord]
    have hlt : Real.sqrt lam₀ < Real.sqrt (A + lam₀) :=
      Real.sqrt_lt_sqrt hlam₀ (by linarith)
    linarith
  -- Step 1: Pick a feasible finite input within ε/2 of capacity
  obtain ⟨n, pts, w, hpts, hmean, hnear⟩ :=
    exists_near_optimal_finite_input hlam₀ hA.le hmu0 (half_pos hε0)
  -- Step 2: Apply Proposition 1 with parameters m, J from moment_compression_eps_params
  let m : ℕ := 2 * Nat.ceil (Real.log (16 / ε) / Real.log 2)
  let J : ℕ := max 1 (Nat.ceil (2 * Real.sqrt (Real.exp 1) * S / Real.sqrt (m : ℝ)))
  obtain ⟨hm10, hJ1, hθ4, hη_half⟩ := moment_compression_eps_params hε0 hε2 hS_pos.le
  obtain ⟨w', _, hcard, hmean_eq, hloss⟩ :=
    proposition1_moment_compression (show 2 ≤ m by omega) hJ1 hlam₀ hA pts
      (fun i => (hpts i).1) (fun i => (hpts i).2) w hθ4
  -- Step 3: Bound η = θ^(m/2) ≤ (1/2)^m and apply monotonicity
  set θ : ℝ := Real.exp 1 * S ^ 2 / ((m : ℝ) * (J : ℝ) ^ 2)
  set η : ℝ := θ ^ ((m : ℝ) / 2)
  have hθ_pos : 0 < θ := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
    dsimp [θ]; positivity
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hθ_pos _
  have hη_le : η ≤ (1 / 2 : ℝ) ^ m := by
    have h1 : θ ^ ((m : ℝ) / 2) ≤ (1 / 4 : ℝ) ^ ((m : ℝ) / 2) :=
      Real.rpow_le_rpow hθ_pos.le hθ4 (by positivity)
    have h2 : (1 / 4 : ℝ) ^ ((m : ℝ) / 2) = (1 / 2 : ℝ) ^ m := by
      have hm_even : (m : ℝ) / 2 = ((m / 2 : ℕ) : ℝ) := by
        have : m = 2 * (m / 2) := by dsimp [m]; omega
        have : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      rw [hm_even, Real.rpow_natCast]
      have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [hsq, ← pow_mul]
      have : 2 * (m / 2) = m := by dsimp [m]; omega
      rw [this]
    exact h1.trans h2.le
  have h2m_le_one : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hloss_eps2 : 8 * η * (1 + Real.log (1 / η)) ≤ ε / 2 := by
    have hmono := eta_entropy_mono hη_pos hη_le h2m_le_one
    linarith
  -- Step 4: Shrink w' to its nonzero support
  obtain ⟨pts', w'', hpts'_sub, hmean'', hmi''⟩ := restrict_to_nonzero_support (lam₀ := lam₀) pts w'
  refine ⟨(Finset.univ.filter (fun i : Fin n => w'.pmf i ≠ 0)).card, pts', w'', ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨i, hi⟩ := hpts'_sub j
    rw [hi]; exact hpts i
  · rw [hmean'', hmean_eq]; exact hmean
  · rw [hmi'']; linarith
  · have hcard_r : ((Finset.univ.filter (fun i : Fin n => w'.pmf i ≠ 0)).card : ℝ) ≤ ((m * J : ℕ) : ℝ) := by
      exact_mod_cast hcard
    exact hcard_r.trans (moment_compression_card_bound hε0 hε2 hS_pos.le)

/-- Smallest number `N_ε(λ₀, A, μ)` of mass points of a feasible finite input on `[0, A]`
    with mean `≤ μ` achieving mutual information at least `dtpcCapNats λ₀ A μ - ε`. -/
noncomputable def minSupportEps (lam₀ A mu ε : ℝ) : ℕ :=
  sInf { k : ℕ | ∃ (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
    (∀ i, 0 ≤ pts i ∧ pts i ≤ A) ∧
    (∑ i : Fin k, w.pmf i * pts i) ≤ mu ∧
    dtpcCapNats lam₀ A mu - dtpcMINats lam₀ pts w ≤ ε }

/-- Universal upper bound on `minSupportEps` from Proposition 1. -/
theorem minSupportEps_le_universal {lam₀ A mu ε : ℝ}
    (hlam₀ : 0 ≤ lam₀) (hA : 0 < A) (hmu0 : 0 ≤ mu) (hmuA : mu ≤ A)
    (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    let S := rootCoord (A + lam₀) - rootCoord lam₀
    (minSupportEps lam₀ A mu ε : ℝ) ≤ 20 * (S * Real.sqrt (Real.log (1 / ε)) + Real.log (1 / ε)) := by
  intro S
  obtain ⟨k, pts, w, hpts, hmean, hgap, hk⟩ :=
    proposition1_eps_capacity_support_bound hlam₀ hA hmu0 hmuA hε0 hε2
  have hle : minSupportEps lam₀ A mu ε ≤ k :=
    Nat.sInf_le ⟨pts, w, hpts, hmean, hgap⟩
  exact (Nat.cast_le.mpr hle).trans hk

/-- Elementary inequality `S = 2(√(A+λ₀) - √λ₀) ≤ 2√A`. -/
lemma rootWidth_le_two_sqrt {lam₀ A : ℝ} (hlam₀ : 0 ≤ lam₀) (hA : 0 ≤ A) :
    rootCoord (A + lam₀) - rootCoord lam₀ ≤ 2 * Real.sqrt A := by
  unfold rootCoord
  have h1 : Real.sqrt (A + lam₀) ≤ Real.sqrt A + Real.sqrt lam₀ := by
    have hsq : (Real.sqrt (A + lam₀)) ^ 2 ≤ (Real.sqrt A + Real.sqrt lam₀) ^ 2 := by
      rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt hA, Real.sq_sqrt hlam₀]
      nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg lam₀]
    nlinarith [Real.sqrt_nonneg (A + lam₀), Real.sqrt_nonneg A, Real.sqrt_nonneg lam₀]
  linarith

/-- **Corollary 1 (Upper Bound):**
    For fixed `λ₀ ≥ 0`, `β > 0`, `s > 1`, there exist `C > 0` and `A₀ ≥ 1` such that for all
    `A ≥ A₀` and `ε` with `exp(-β A^{1/3}) ≤ ε ≤ A^{-s}`,
    `N_ε(λ₀, A, A) ≤ C √(A log(1/ε))`. -/
theorem minSupportEps_tradeoff_upper {lam₀ β s : ℝ}
    (hlam₀ : 0 ≤ lam₀) (hβ : 0 < β) (hs : 1 < s) :
    ∃ (C A₀ : ℝ), 0 < C ∧ 1 ≤ A₀ ∧
      ∀ (A ε : ℝ), A₀ ≤ A →
        Real.exp (-β * A ^ ((1 : ℝ) / 3)) ≤ ε → ε ≤ A ^ (-s) →
        (minSupportEps lam₀ A A ε : ℝ) ≤ C * Real.sqrt (A * Real.log (1 / ε)) := by
  refine ⟨20 * (2 + Real.sqrt β), 2, by positivity, by norm_num, ?_⟩
  intro A ε hA2 hε_lo hε_hi
  have hA_pos : 0 < A := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (Real.exp_pos _) hε_lo
  have hε2 : ε ≤ 1 / 2 := by
    calc ε ≤ A ^ (-s) := hε_hi
      _ ≤ 2 ^ (-s) := Real.rpow_le_rpow_of_nonpos (by norm_num) hA2 (by linarith)
      _ ≤ 2 ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have hbase := minSupportEps_le_universal hlam₀ hA_pos hA_pos.le le_rfl hε0 hε2
  have hS_le : rootCoord (A + lam₀) - rootCoord lam₀ ≤ 2 * Real.sqrt A :=
    rootWidth_le_two_sqrt hlam₀ hA_pos.le
  set L := Real.log (1 / ε)
  have hL_pos : 0 < L := by
    dsimp [L]
    refine Real.log_pos ?_
    rw [one_lt_div hε0]; linarith
  have hL_le : L ≤ β * A ^ ((1 : ℝ) / 3) := by
    dsimp [L]
    rw [one_div, Real.log_inv]
    have hlog := Real.log_le_log (Real.exp_pos _) hε_lo
    rw [Real.log_exp] at hlog
    linarith
  -- Since A ≥ 1, A^(1/3) ≤ A, so L ≤ β A, hence √L ≤ √β √A, so L = √L * √L ≤ √β * √(A * L)
  have hA13_le : A ^ ((1 : ℝ) / 3) ≤ A := by
    calc A ^ ((1 : ℝ) / 3) ≤ A ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = A := Real.rpow_one A
  have hL_le_sqrt : L ≤ Real.sqrt β * Real.sqrt (A * L) := by
    have h1 : L ≤ β * A := hL_le.trans (mul_le_mul_of_nonneg_left hA13_le hβ.le)
    have hsqrt : Real.sqrt L ≤ Real.sqrt β * Real.sqrt A := by
      rw [← Real.sqrt_mul hβ.le]
      exact Real.sqrt_le_sqrt h1
    calc L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL_pos.le).symm
      _ ≤ (Real.sqrt β * Real.sqrt A) * Real.sqrt L :=
          mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg L)
      _ = Real.sqrt β * (Real.sqrt A * Real.sqrt L) := by ring
      _ = Real.sqrt β * Real.sqrt (A * L) := by rw [← Real.sqrt_mul hA_pos.le]
  have hS_term : (rootCoord (A + lam₀) - rootCoord lam₀) * Real.sqrt L ≤
      2 * Real.sqrt (A * L) := by
    calc (rootCoord (A + lam₀) - rootCoord lam₀) * Real.sqrt L
        ≤ (2 * Real.sqrt A) * Real.sqrt L :=
          mul_le_mul_of_nonneg_right hS_le (Real.sqrt_nonneg L)
      _ = 2 * (Real.sqrt A * Real.sqrt L) := by ring
      _ = 2 * Real.sqrt (A * L) := by rw [← Real.sqrt_mul hA_pos.le]
  calc (minSupportEps lam₀ A A ε : ℝ)
      ≤ 20 * ((rootCoord (A + lam₀) - rootCoord lam₀) * Real.sqrt L + L) := hbase
    _ ≤ 20 * (2 * Real.sqrt (A * L) + Real.sqrt β * Real.sqrt (A * L)) := by linarith
    _ = 20 * (2 + Real.sqrt β) * Real.sqrt (A * L) := by ring

/-- **Proposition 1 (Stretched-Exponential Upper Bound):**
    For fixed `λ₀ ≥ 0` and `β > 0`, `N_{exp(-β A^{1/3})}(λ₀, A, A) = O_{β}(A^{2/3})` for large `A`. -/
theorem minSupportEps_stretched_exp_upper {lam₀ β : ℝ}
    (hlam₀ : 0 ≤ lam₀) (hβ : 0 < β) :
    ∃ (C A₀ : ℝ), 0 < C ∧ 1 ≤ A₀ ∧
      ∀ A : ℝ, A₀ ≤ A →
        (minSupportEps lam₀ A A (Real.exp (-β * A ^ ((1 : ℝ) / 3))) : ℝ) ≤
          C * A ^ ((2 : ℝ) / 3) := by
  let A₀ : ℝ := max 1 ((Real.log 2 / β) ^ (3 : ℕ))
  refine ⟨20 * (2 * Real.sqrt β + β), A₀, by positivity, le_max_left _ _, ?_⟩
  intro A hA
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hA
  have hA_pos : 0 < A := by linarith
  set ε := Real.exp (-β * A ^ ((1 : ℝ) / 3))
  have hε0 : 0 < ε := Real.exp_pos _
  have hε2 : ε ≤ 1 / 2 := by
    have hA_ge : (Real.log 2 / β) ^ (3 : ℕ) ≤ A := (le_max_right _ _).trans hA
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hcube : Real.log 2 / β ≤ A ^ ((1 : ℝ) / 3) := by
      have h1 := Real.rpow_le_rpow (by positivity) hA_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h2 : ((Real.log 2 / β) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = Real.log 2 / β := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h2] at h1
    have hmul : Real.log 2 ≤ β * A ^ ((1 : ℝ) / 3) := by
      have h := (div_le_iff₀ hβ).mp hcube
      linarith
    calc ε = Real.exp (-β * A ^ ((1 : ℝ) / 3)) := rfl
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hbase := minSupportEps_le_universal hlam₀ hA_pos hA_pos.le le_rfl hε0 hε2
  have hS_le := rootWidth_le_two_sqrt hlam₀ hA_pos.le
  have hL_eq : Real.log (1 / ε) = β * A ^ ((1 : ℝ) / 3) := by
    dsimp [ε]; rw [one_div, Real.log_inv, Real.log_exp]; ring
  rw [hL_eq] at hbase
  have hsqrt_prod : Real.sqrt A * Real.sqrt (β * A ^ ((1 : ℝ) / 3)) =
      Real.sqrt β * A ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_mul hβ.le]
    have h1 : Real.sqrt A = A ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow A
    have h2 : Real.sqrt (A ^ ((1 : ℝ) / 3)) = A ^ ((1 : ℝ) / 6) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA_pos.le]; norm_num
    rw [h1, h2]
    calc A ^ ((1 : ℝ) / 2) * (Real.sqrt β * A ^ ((1 : ℝ) / 6))
        = Real.sqrt β * (A ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 6)) := by ring
      _ = Real.sqrt β * A ^ ((1 : ℝ) / 2 + (1 : ℝ) / 6) := by rw [← Real.rpow_add hA_pos]
      _ = Real.sqrt β * A ^ ((2 : ℝ) / 3) := by norm_num
  have hA13_le_23 : A ^ ((1 : ℝ) / 3) ≤ A ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
  have hS_term : (rootCoord (A + lam₀) - rootCoord lam₀) * Real.sqrt (β * A ^ ((1 : ℝ) / 3)) ≤
      2 * Real.sqrt β * A ^ ((2 : ℝ) / 3) := by
    calc (rootCoord (A + lam₀) - rootCoord lam₀) * Real.sqrt (β * A ^ ((1 : ℝ) / 3))
        ≤ (2 * Real.sqrt A) * Real.sqrt (β * A ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hS_le (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt A * Real.sqrt (β * A ^ ((1 : ℝ) / 3))) := by ring
      _ = 2 * Real.sqrt β * A ^ ((2 : ℝ) / 3) := by rw [hsqrt_prod]; ring
  calc (minSupportEps lam₀ A A ε : ℝ)
      ≤ 20 * ((rootCoord (A + lam₀) - rootCoord lam₀) * Real.sqrt (β * A ^ ((1 : ℝ) / 3)) +
          β * A ^ ((1 : ℝ) / 3)) := hbase
    _ ≤ 20 * (2 * Real.sqrt β * A ^ ((2 : ℝ) / 3) + β * A ^ ((2 : ℝ) / 3)) := by
        have := mul_le_mul_of_nonneg_left hA13_le_23 hβ.le
        linarith
    _ = 20 * (2 * Real.sqrt β + β) * A ^ ((2 : ℝ) / 3) := by ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
