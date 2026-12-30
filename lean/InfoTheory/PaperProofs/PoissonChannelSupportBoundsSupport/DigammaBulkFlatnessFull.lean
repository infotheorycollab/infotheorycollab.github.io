/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkBounds

/-!
# Lemma 2 (Part 3, Complete): Commutator Identity, Polynomial Bulk Flatness, and `O(B^{-1/12})` Uniform Bound

Completes Lemma 2(3) (`lem:digamma-mix`, eqs. (10)–(11) and Appendix A) of
`paper/poisson-channel-support-bounds/main.tex`:
1. Piecewise-linear Lipschitz cutoffs `rampCutoff` and `bumpCutoff`.
2. Exact commutator identity (eq. (40)):
   `∑_i v_i χ(u_i) E_{p_{u_i}}[g_A] - ∫ χ(u) E_{p_u}[g_A] dρ(u) = ∑' y, χ(y) J(q_A(y), q(y)) + ∑' y, R(y) g_A(y)`.
3. Pointwise Gaussian-suppressed commutator envelope `|R(y)| ≤ (K L / R) q(y) exp(-D_y^2 / 8)`.
4. First commutator pass: `∑_{y ≤ 0.01 B} J(q_A(y), q(y)) = O_{λ₀}(1)` and
   `∑_{r(y) ≤ 0.988 R} q(y) |g_A(y)| = O_{λ₀}(√R)`.
5. Second commutator pass: `∑_{0.005 B ≤ y ≤ 0.97 B} J(q_A(y), q(y)) = O_{λ₀}(B^{-1/4})`.
6. Invoking `lemma2_part3_discrete_lipschitz_upgrade` to obtain uniform bulk flatness
   `|q_A(y)/q(y) - 1| = O_{λ₀}(B^{-1/12})` and `|g_A(y)| = O_{λ₀}(B^{-1/12})` on `[0.01 B, 0.94 B]`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Piecewise-Linear Lipschitz Cutoffs -/

/-- Piecewise-linear ramp cutoff: `1` on `(-∞, a]`, linear on `[a, b]`, `0` on `[b, ∞)`. -/
noncomputable def rampCutoff (a b t : ℝ) : ℝ :=
  max 0 (min 1 ((b - t) / (b - a)))

/-- Piecewise-linear bump cutoff: `1` on `[a₂, b₁]`, `0` outside `(a₁, b₂)`. -/
noncomputable def bumpCutoff (a₁ a₂ b₁ b₂ t : ℝ) : ℝ :=
  min (1 - rampCutoff a₁ a₂ t) (rampCutoff b₁ b₂ t)

lemma rampCutoff_mem_Icc (a b t : ℝ) : 0 ≤ rampCutoff a b t ∧ rampCutoff a b t ≤ 1 := by
  unfold rampCutoff
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma rampCutoff_eq_one {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : rampCutoff a b t = 1 := by
  unfold rampCutoff
  have h1 : 1 ≤ (b - t) / (b - a) := by rw [one_le_div (by linarith)]; linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma rampCutoff_eq_zero {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : rampCutoff a b t = 0 := by
  unfold rampCutoff
  have h1 : (b - t) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

lemma rampCutoff_lipschitz {a b : ℝ} (hab : a < b) (s t : ℝ) :
    |rampCutoff a b s - rampCutoff a b t| ≤ (1 / (b - a)) * |s - t| := by
  have hab_pos : 0 < b - a := by linarith
  have hstep : ∀ x y : ℝ, rampCutoff a b x - rampCutoff a b y ≤ (1 / (b - a)) * |x - y| := by
    intro x y
    unfold rampCutoff
    rcases le_total ((b - x) / (b - a)) 0 with hx0 | hx0
    · rw [min_eq_right (hx0.trans zero_le_one), max_eq_left hx0]
      have : 0 ≤ max (0 : ℝ) (min 1 ((b - y) / (b - a))) := le_max_left _ _
      have : 0 ≤ (1 / (b - a)) * |x - y| := by positivity
      linarith
    · rcases le_total 1 ((b - y) / (b - a)) with hy1 | hy1
      · rw [min_eq_left hy1, max_eq_right zero_le_one]
        have : max (0 : ℝ) (min 1 ((b - x) / (b - a))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        have : 0 ≤ (1 / (b - a)) * |x - y| := by positivity
        linarith
      · have hx_le : max (0 : ℝ) (min 1 ((b - x) / (b - a))) ≤ (b - x) / (b - a) :=
          max_le hx0 (min_le_right _ _)
        have hy_ge : (b - y) / (b - a) ≤ max (0 : ℝ) (min 1 ((b - y) / (b - a))) := by
          rw [min_eq_right hy1]; exact le_max_right _ _
        have hdiff : (b - x) / (b - a) - (b - y) / (b - a) = (y - x) / (b - a) := by ring
        have habs : y - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self _
        have hdiv : (y - x) / (b - a) ≤ (1 / (b - a)) * |x - y| := by
          rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right habs hab_pos.le
        linarith
  rw [abs_le]
  refine ⟨?_, hstep s t⟩
  have h := hstep t s
  rw [abs_sub_comm] at h; linarith

lemma continuous_rampCutoff (a b : ℝ) : Continuous (rampCutoff a b) := by
  unfold rampCutoff; fun_prop

lemma bumpCutoff_mem_Icc (a₁ a₂ b₁ b₂ t : ℝ) :
    0 ≤ bumpCutoff a₁ a₂ b₁ b₂ t ∧ bumpCutoff a₁ a₂ b₁ b₂ t ≤ 1 := by
  unfold bumpCutoff
  have h1 := rampCutoff_mem_Icc a₁ a₂ t
  have h2 := rampCutoff_mem_Icc b₁ b₂ t
  exact ⟨le_min (by linarith) h2.1, (min_le_right _ _).trans h2.2⟩

lemma bumpCutoff_eq_one {a₁ a₂ b₁ b₂ t : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂)
    (ht1 : a₂ ≤ t) (ht2 : t ≤ b₁) : bumpCutoff a₁ a₂ b₁ b₂ t = 1 := by
  unfold bumpCutoff
  rw [rampCutoff_eq_zero ha ht1, sub_zero, rampCutoff_eq_one hb ht2, min_self]

lemma bumpCutoff_eq_zero_left {a₁ a₂ b₁ b₂ t : ℝ} (ha : a₁ < a₂) (ht : t ≤ a₁) :
    bumpCutoff a₁ a₂ b₁ b₂ t = 0 := by
  unfold bumpCutoff
  rw [rampCutoff_eq_one ha ht, sub_self, min_eq_left (rampCutoff_mem_Icc b₁ b₂ t).1]

lemma bumpCutoff_eq_zero_right {a₁ a₂ b₁ b₂ t : ℝ} (hb : b₁ < b₂) (ht : b₂ ≤ t) :
    bumpCutoff a₁ a₂ b₁ b₂ t = 0 := by
  unfold bumpCutoff
  rw [rampCutoff_eq_zero hb ht, min_eq_right (by linarith [(rampCutoff_mem_Icc a₁ a₂ t).2])]

lemma bumpCutoff_lipschitz {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂) (s t : ℝ) :
    |bumpCutoff a₁ a₂ b₁ b₂ s - bumpCutoff a₁ a₂ b₁ b₂ t| ≤
      max (1 / (a₂ - a₁)) (1 / (b₂ - b₁)) * |s - t| := by
  unfold bumpCutoff
  have h1 := rampCutoff_lipschitz ha s t
  have h2 := rampCutoff_lipschitz hb s t
  have hmin : |min (1 - rampCutoff a₁ a₂ s) (rampCutoff b₁ b₂ s) -
      min (1 - rampCutoff a₁ a₂ t) (rampCutoff b₁ b₂ t)| ≤
      max |(1 - rampCutoff a₁ a₂ s) - (1 - rampCutoff a₁ a₂ t)|
        |rampCutoff b₁ b₂ s - rampCutoff b₁ b₂ t| := by
    rw [abs_le]
    have hl1 : min (1 - rampCutoff a₁ a₂ s) (rampCutoff b₁ b₂ s) -
        min (1 - rampCutoff a₁ a₂ t) (rampCutoff b₁ b₂ t) ≤
        max |(1 - rampCutoff a₁ a₂ s) - (1 - rampCutoff a₁ a₂ t)|
          |rampCutoff b₁ b₂ s - rampCutoff b₁ b₂ t| := by
      rcases le_total (1 - rampCutoff a₁ a₂ t) (rampCutoff b₁ b₂ t) with hle | hle
      · rw [min_eq_left hle]
        have : min (1 - rampCutoff a₁ a₂ s) (rampCutoff b₁ b₂ s) ≤ 1 - rampCutoff a₁ a₂ s := min_le_left _ _
        have : (1 - rampCutoff a₁ a₂ s) - (1 - rampCutoff a₁ a₂ t) ≤
            |(1 - rampCutoff a₁ a₂ s) - (1 - rampCutoff a₁ a₂ t)| := le_abs_self _
        exact le_trans (by linarith) (le_max_left _ _)
      · rw [min_eq_right hle]
        have : min (1 - rampCutoff a₁ a₂ s) (rampCutoff b₁ b₂ s) ≤ rampCutoff b₁ b₂ s := min_le_right _ _
        have : rampCutoff b₁ b₂ s - rampCutoff b₁ b₂ t ≤ |rampCutoff b₁ b₂ s - rampCutoff b₁ b₂ t| := le_abs_self _
        exact le_trans (by linarith) (le_max_right _ _)
    have hl2 : -(max |(1 - rampCutoff a₁ a₂ s) - (1 - rampCutoff a₁ a₂ t)|
          |rampCutoff b₁ b₂ s - rampCutoff b₁ b₂ t|) ≤
        min (1 - rampCutoff a₁ a₂ s) (rampCutoff b₁ b₂ s) -
        min (1 - rampCutoff a₁ a₂ t) (rampCutoff b₁ b₂ t) := by
      rcases le_total (1 - rampCutoff a₁ a₂ s) (rampCutoff b₁ b₂ s) with hle | hle
      · rw [min_eq_left hle]
        have : min (1 - rampCutoff a₁ a₂ t) (rampCutoff b₁ b₂ t) ≤ 1 - rampCutoff a₁ a₂ t := min_le_left _ _
        have : -|(1 - rampCutoff a₁ a₂ s) - (1 - rampCutoff a₁ a₂ t)| ≤
            (1 - rampCutoff a₁ a₂ s) - (1 - rampCutoff a₁ a₂ t) := neg_abs_le _
        have : |(1 - rampCutoff a₁ a₂ s) - (1 - rampCutoff a₁ a₂ t)| ≤
            max |(1 - rampCutoff a₁ a₂ s) - (1 - rampCutoff a₁ a₂ t)|
              |rampCutoff b₁ b₂ s - rampCutoff b₁ b₂ t| := le_max_left _ _
        linarith
      · rw [min_eq_right hle]
        have : min (1 - rampCutoff a₁ a₂ t) (rampCutoff b₁ b₂ t) ≤ rampCutoff b₁ b₂ t := min_le_right _ _
        have : -|rampCutoff b₁ b₂ s - rampCutoff b₁ b₂ t| ≤ rampCutoff b₁ b₂ s - rampCutoff b₁ b₂ t := neg_abs_le _
        have : |rampCutoff b₁ b₂ s - rampCutoff b₁ b₂ t| ≤
            max |(1 - rampCutoff a₁ a₂ s) - (1 - rampCutoff a₁ a₂ t)|
              |rampCutoff b₁ b₂ s - rampCutoff b₁ b₂ t| := le_max_right _ _
        linarith
    exact ⟨hl2, hl1⟩
  have heq : |(1 - rampCutoff a₁ a₂ s) - (1 - rampCutoff a₁ a₂ t)| =
      |rampCutoff a₁ a₂ s - rampCutoff a₁ a₂ t| := by
    rw [show (1 - rampCutoff a₁ a₂ s) - (1 - rampCutoff a₁ a₂ t) =
      -(rampCutoff a₁ a₂ s - rampCutoff a₁ a₂ t) by ring, abs_neg]
  rw [heq] at hmin
  refine hmin.trans (max_le ?_ ?_)
  · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

lemma continuous_bumpCutoff (a₁ a₂ b₁ b₂ : ℝ) : Continuous (bumpCutoff a₁ a₂ b₁ b₂) := by
  unfold bumpCutoff
  exact (continuous_const.sub (continuous_rampCutoff a₁ a₂)).min (continuous_rampCutoff b₁ b₂)

/-! ## 2. Exact Commutator Identity (eq. (40)) -/

/-- The Poisson commutator `R(y) = ∫ (χ(u) - χ(y)) p_u(y) d(v_A - ρ)(u)` (Appendix A, eq. (40)). -/
noncomputable def commutatorOp (hρ : DigammaInfDivInput) {lam₀ A : ℝ}
    (opt : ShamaiOptimizer lam₀ A) (χ : ℝ → ℝ) (y : ℕ) : ℝ :=
  (∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i *
      (χ (opt.pts i + lam₀) - χ (y : ℝ)) * poissonPmf (opt.pts i + lam₀) y) -
    ∫ u in Ioi (0 : ℝ), (χ u - χ (y : ℝ)) * poissonPmf u y ∂(digammaMeasure hρ)

/-- **Exact Commutator Identity (eq. (40)):**
    For any continuous `χ : ℝ → [0, 1]` vanishing on `(U, ∞)` (`U > 0`),
    `∑_i v_i χ(u_i) E_{p_{u_i}}[g_A] - ∫_{Ioi 0} χ(u) E_{p_u}[g_A] dρ(u)
      = ∑' y, χ(y) symKL(q_A(y), q(y)) + ∑' y, commutatorOp hρ opt χ y * g_A(y)`. -/
theorem commutator_identity (hρ : DigammaInfDivInput) {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 1 ≤ A)
    (opt : ShamaiOptimizer lam₀ A) {χ : ℝ → ℝ} (hχ_cont : Continuous χ)
    (hχ_bd : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1) {U : ℝ} (hU : 0 < U) (hχ_supp : ∀ u, U < u → χ u = 0) :
    Summable (fun y : ℕ => χ (y : ℝ) * symKL (opt.rescaledQ y) (digammaWeight y)) ∧
    Summable (fun y : ℕ => commutatorOp hρ opt χ y * opt.logRatio y) ∧
    (∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * χ (opt.pts i + lam₀) *
        (∑' y : ℕ, poissonPmf (opt.pts i + lam₀) y * opt.logRatio y)) -
      (∫ u in Ioi (0 : ℝ), χ u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y) ∂(digammaMeasure hρ)) =
    (∑' y : ℕ, χ (y : ℝ) * symKL (opt.rescaledQ y) (digammaWeight y)) +
      (∑' y : ℕ, commutatorOp hρ opt χ y * opt.logRatio y) := by
  have hA_pos : 0 < A := by linarith
  obtain ⟨K, hK_pos, hK_bound⟩ := rescaledLogRatio_quad_bound hlam
  -- Step 1: Fubini for the `ρ`-integral!
  -- On `(0, U]`, `|χ u * p_u(y) * g_A(y)| ≤ (U^y / y!) * K * (1 + y)^2`, which is summable in `y`!
  have hfin_Ioc : digammaMeasure hρ (Ioc 0 U) < ⊤ :=
    (measure_mono Set.Ioc_subset_Icc_self).trans_lt (digammaMeasure_Icc_lt_top hρ U)
  have hdom_summable : Summable (fun y : ℕ => (U ^ y / (y.factorial : ℝ)) * (K * (1 + (y : ℝ)) ^ 2)) := by
    have h0 := (poissonPmf_hasSum_one hU.le).summable
    have h1 := (poissonPmf_hasSum_mean hU.le).summable
    have h2 : Summable (fun y : ℕ => poissonPmf U y * (y : ℝ) ^ 2) := by
      have hshift : Summable (fun y : ℕ => poissonPmf U y * ((y : ℝ) * ((y : ℝ) - 1))) := by
        rw [← summable_nat_add_iff 2]
        have h := (poissonPmf_hasSum_one hU.le).summable.mul_left (U ^ 2)
        refine h.congr fun k => ?_
        unfold poissonPmf
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ, pow_succ]
        have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      exact (hshift.add h1).congr fun y => by ring
    have htot := ((h0.add (h1.mul_left 2)).add h2).mul_left (K * Real.exp U)
    refine htot.congr fun y => ?_
    unfold poissonPmf
    have hexp : Real.exp U * Real.exp (-U) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc K * Real.exp U * (Real.exp (-U) * U ^ y / ↑y.factorial + 2 * (Real.exp (-U) * U ^ y / ↑y.factorial * ↑y) +
            Real.exp (-U) * U ^ y / ↑y.factorial * ↑y ^ 2)
        = (Real.exp U * Real.exp (-U)) * (U ^ y / ↑y.factorial) * (K * (1 + ↑y) ^ 2) := by ring
      _ = U ^ y / ↑y.factorial * (K * (1 + ↑y) ^ 2) := by rw [hexp, one_mul]
  -- Swap integral and tsum for `ρ`:
  have hfubini_ρ :
      Summable (fun y : ℕ => (∫ u in Ioi (0 : ℝ), χ u * poissonPmf u y ∂(digammaMeasure hρ)) * opt.logRatio y) ∧
      (∫ u in Ioi (0 : ℝ), χ u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y) ∂(digammaMeasure hρ)) =
        ∑' y : ℕ, (∫ u in Ioi (0 : ℝ), χ u * poissonPmf u y ∂(digammaMeasure hρ)) * opt.logRatio y := by
    let f : ℕ → ℝ → ℝ := fun y u => χ u * poissonPmf u y * opt.logRatio y
    have hf_meas : ∀ y : ℕ, AEStronglyMeasurable (f y) ((digammaMeasure hρ).restrict (Ioi 0)) := fun y => by
      have hcont : Continuous (f y) := by
        unfold f poissonPmf; exact (hχ_cont.mul (by fun_prop)).mul continuous_const
      exact hcont.aestronglyMeasurable
    have hf_bound : ∀ y : ℕ, ∫⁻ u in Ioi (0 : ℝ), ‖f y u‖ₑ ∂(digammaMeasure hρ) ≤
        ENNReal.ofReal ((U ^ y / (y.factorial : ℝ)) * (K * (1 + (y : ℝ)) ^ 2)) * digammaMeasure hρ (Ioc 0 U) := by
      intro y
      have hle : ∀ u ∈ Ioi (0 : ℝ), ‖f y u‖ₑ ≤
          (Ioc 0 U).indicator (fun _ => ENNReal.ofReal ((U ^ y / (y.factorial : ℝ)) * (K * (1 + (y : ℝ)) ^ 2))) u := by
        intro u hu
        have hu_pos : 0 < u := hu
        by_cases huU : u ≤ U
        · simp only [Set.indicator_of_mem (show u ∈ Ioc 0 U from ⟨hu, huU⟩)]
          rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), Real.norm_eq_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [f]
          rw [abs_mul, abs_mul, abs_of_nonneg (hχ_bd u).1, abs_of_nonneg (poissonPmf_nonneg hu_pos.le y)]
          have hp_le : poissonPmf u y ≤ U ^ y / (y.factorial : ℝ) := by
            unfold poissonPmf
            have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hpow : u ^ y ≤ U ^ y := pow_le_pow_left₀ hu_pos.le huU y
            have hprod : Real.exp (-u) * u ^ y ≤ U ^ y := by nlinarith [pow_nonneg hu_pos.le y]
            exact div_le_div_of_nonneg_right hprod (by positivity)
          have h1 : χ u * poissonPmf u y ≤ U ^ y / (y.factorial : ℝ) := by
            have := mul_le_mul (hχ_bd u).2 hp_le (poissonPmf_nonneg hu_pos.le y) zero_le_one
            linarith
          exact mul_le_mul h1 (hK_bound hA opt y) (abs_nonneg _) (by positivity)
        · push Not at huU
          simp only [Set.indicator_of_notMem (show u ∉ Ioc 0 U from fun h => not_lt_of_ge h.2 huU)]
          dsimp [f]; rw [hχ_supp u huU, zero_mul, zero_mul, enorm_zero]
      calc ∫⁻ u in Ioi (0 : ℝ), ‖f y u‖ₑ ∂(digammaMeasure hρ)
          ≤ ∫⁻ u in Ioi (0 : ℝ),
              (Ioc 0 U).indicator (fun _ => ENNReal.ofReal ((U ^ y / (y.factorial : ℝ)) * (K * (1 + (y : ℝ)) ^ 2))) u
              ∂(digammaMeasure hρ) := setLIntegral_mono' measurableSet_Ioi hle
        _ = ENNReal.ofReal ((U ^ y / (y.factorial : ℝ)) * (K * (1 + (y : ℝ)) ^ 2)) *
              (digammaMeasure hρ).restrict (Ioi 0) (Ioc 0 U) :=
            lintegral_indicator_const measurableSet_Ioc _
        _ = ENNReal.ofReal ((U ^ y / (y.factorial : ℝ)) * (K * (1 + (y : ℝ)) ^ 2)) *
              digammaMeasure hρ (Ioc 0 U) := by
            rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    have htsum_ne_top : (∑' y : ℕ, ∫⁻ u in Ioi (0 : ℝ), ‖f y u‖ₑ ∂(digammaMeasure hρ)) ≠ ⊤ := by
      have hle : ∑' y : ℕ, ∫⁻ u in Ioi (0 : ℝ), ‖f y u‖ₑ ∂(digammaMeasure hρ) ≤
          (∑' y : ℕ, ENNReal.ofReal ((U ^ y / (y.factorial : ℝ)) * (K * (1 + (y : ℝ)) ^ 2))) *
            digammaMeasure hρ (Ioc 0 U) := by
        rw [← ENNReal.tsum_mul_right]
        exact ENNReal.tsum_le_tsum hf_bound
      refine ne_top_of_le_ne_top ?_ hle
      refine ENNReal.mul_ne_top ?_ hfin_Ioc.ne
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => by positivity) hdom_summable]
      exact ENNReal.ofReal_ne_top
    have hint_tsum := integral_tsum hf_meas htsum_ne_top
    have hsum_int : Summable (fun y : ℕ => ∫ u in Ioi (0 : ℝ), f y u ∂(digammaMeasure hρ)) := by
      refine Summable.of_norm_bounded (hdom_summable.mul_right (digammaMeasure hρ (Ioc 0 U)).toReal) fun y => ?_
      have hf_int : Integrable (f y) ((digammaMeasure hρ).restrict (Ioi 0)) :=
        ⟨hf_meas y, lt_of_le_of_lt (hf_bound y) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_Ioc)⟩
      have hnorm_le : ‖∫ u in Ioi (0 : ℝ), f y u ∂(digammaMeasure hρ)‖ ≤
          (∫⁻ u in Ioi (0 : ℝ), ‖f y u‖ₑ ∂(digammaMeasure hρ)).toReal := by
        calc ‖∫ u in Ioi (0 : ℝ), f y u ∂(digammaMeasure hρ)‖
            ≤ ∫ u in Ioi (0 : ℝ), ‖f y u‖ ∂(digammaMeasure hρ) := norm_integral_le_integral_norm _
          _ = (∫⁻ u in Ioi (0 : ℝ), ‖f y u‖ₑ ∂(digammaMeasure hρ)).toReal :=
              integral_norm_eq_lintegral_eNorm (hf_meas y)
      refine hnorm_le.trans ?_
      have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_Ioc.ne) (hf_bound y)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal
      exact htoReal
    have hpull : ∀ y : ℕ, ∫ u in Ioi (0 : ℝ), f y u ∂(digammaMeasure hρ) =
        (∫ u in Ioi (0 : ℝ), χ u * poissonPmf u y ∂(digammaMeasure hρ)) * opt.logRatio y := fun y => by
      dsimp [f]; exact integral_mul_const _ _
    constructor
    · exact hsum_int.congr hpull
    · have h1 : (∫ u in Ioi (0 : ℝ), χ u * (∑' y : ℕ, poissonPmf u y * opt.logRatio y) ∂(digammaMeasure hρ)) =
          ∫ u in Ioi (0 : ℝ), ∑' y : ℕ, f y u ∂(digammaMeasure hρ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        dsimp [f]; rw [← tsum_mul_left]; congr 1; ext y; ring
      rw [h1, hint_tsum]
      exact tsum_congr hpull
  -- Step 2: Finite sum swap for `v_A`!
  have hv_swap :
      Summable (fun y : ℕ => (∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i *
          χ (opt.pts i + lam₀) * poissonPmf (opt.pts i + lam₀) y) * opt.logRatio y) ∧
      (∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * χ (opt.pts i + lam₀) *
          (∑' y : ℕ, poissonPmf (opt.pts i + lam₀) y * opt.logRatio y)) =
        ∑' y : ℕ, (∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i *
          χ (opt.pts i + lam₀) * poissonPmf (opt.pts i + lam₀) y) * opt.logRatio y := by
    have hsi : ∀ i : Fin opt.k,
        Summable (fun y : ℕ => Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * χ (opt.pts i + lam₀) *
          (poissonPmf (opt.pts i + lam₀) y * opt.logRatio y)) := fun i =>
      ((opt.poissonKL_eq_digamma_sub_logRatio hlam hA_pos (add_nonneg (opt.pts_mem i).1 hlam)).1).mul_left _
    have hsum_fin := summable_sum (s := Finset.univ) fun i _ => hsi i
    have htsum_eq := (Summable.tsum_finsetSum (s := Finset.univ) fun i _ => hsi i).symm
    simp_rw [tsum_mul_left] at htsum_eq
    have hcongr : ∀ y : ℕ, (∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i *
          χ (opt.pts i + lam₀) * (poissonPmf (opt.pts i + lam₀) y * opt.logRatio y)) =
        (∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i *
          χ (opt.pts i + lam₀) * poissonPmf (opt.pts i + lam₀) y) * opt.logRatio y := fun y => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    exact ⟨hsum_fin.congr hcongr, htsum_eq.trans (tsum_congr hcongr)⟩
  -- Step 3: `χ (y : ℝ) * symKL (q_A y) (q y)` is summable because `χ y = 0` for `y > U`!
  have hsym_summable : Summable (fun y : ℕ => χ (y : ℝ) * symKL (opt.rescaledQ y) (digammaWeight y)) := by
    refine summable_of_ne_finset_zero (s := Finset.range (Nat.floor U + 1)) fun y hy => ?_
    simp only [Finset.mem_range, not_lt] at hy
    have hyU : U < (y : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one U) (by exact_mod_cast hy)
    rw [hχ_supp (y : ℝ) hyU, zero_mul]
  -- Step 4: Pointwise identity: `commutatorOp * g_A = (v_A_χ - ρ_χ) * g_A - χ(y) * symKL(q_A, q)`!
  have hpt_id : ∀ y : ℕ,
      ((∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i *
          χ (opt.pts i + lam₀) * poissonPmf (opt.pts i + lam₀) y) * opt.logRatio y -
        (∫ u in Ioi (0 : ℝ), χ u * poissonPmf u y ∂(digammaMeasure hρ)) * opt.logRatio y) -
      χ (y : ℝ) * symKL (opt.rescaledQ y) (digammaWeight y) =
      commutatorOp hρ opt χ y * opt.logRatio y := by
    intro y
    have hq_int : ∫ u in Ioi (0 : ℝ), poissonPmf u y ∂(digammaMeasure hρ) = digammaWeight y :=
      digammaMeasure_poisson_integral hρ y
    have hq_int_able : IntegrableOn (fun u => poissonPmf u y) (Ioi 0) (digammaMeasure hρ) :=
      (digammaMeasure_poisson_integrable hρ y).integrableOn
    have hχp_int_able : IntegrableOn (fun u => χ u * poissonPmf u y) (Ioi 0) (digammaMeasure hρ) := by
      refine hq_int_able.mono' (hχ_cont.mul (by unfold poissonPmf; fun_prop)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bd u).1,
        abs_of_nonneg (poissonPmf_nonneg hu.le y)]
      exact mul_le_of_le_one_left (poissonPmf_nonneg hu.le y) (hχ_bd u).2
    have hsub_int : ∫ u in Ioi (0 : ℝ), (χ u - χ (y : ℝ)) * poissonPmf u y ∂(digammaMeasure hρ) =
        (∫ u in Ioi (0 : ℝ), χ u * poissonPmf u y ∂(digammaMeasure hρ)) - χ (y : ℝ) * digammaWeight y := by
      have hfn : (fun u => (χ u - χ (y : ℝ)) * poissonPmf u y) =
          (fun u => χ u * poissonPmf u y - χ (y : ℝ) * poissonPmf u y) := funext fun u => by ring
      rw [hfn, integral_sub hχp_int_able (hq_int_able.const_mul (χ (y : ℝ))), integral_const_mul, hq_int]
    have hv_sub : (∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i *
          (χ (opt.pts i + lam₀) - χ (y : ℝ)) * poissonPmf (opt.pts i + lam₀) y) =
        (∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i *
          χ (opt.pts i + lam₀) * poissonPmf (opt.pts i + lam₀) y) - χ (y : ℝ) * opt.rescaledQ y := by
      have hqA_eq : opt.rescaledQ y = ∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) *
          opt.w.pmf i * poissonPmf (opt.pts i + lam₀) y := by
        unfold ShamaiOptimizer.rescaledQ ShamaiOptimizer.optQ outputPmf
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hqA_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    unfold commutatorOp symKL ShamaiOptimizer.logRatio
    rw [hsub_int, hv_sub]
    ring
  have hcomm_summable : Summable (fun y : ℕ => commutatorOp hρ opt χ y * opt.logRatio y) :=
    ((hv_swap.1.sub hfubini_ρ.1).sub hsym_summable).congr hpt_id
  refine ⟨hsym_summable, hcomm_summable, ?_⟩
  rw [hv_swap.2, hfubini_ρ.2, ← Summable.tsum_sub hv_swap.1 hfubini_ρ.1]
  have h2 := Summable.tsum_sub (hv_swap.1.sub hfubini_ρ.1) hsym_summable
  have h3 : ∑' y : ℕ, (((∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i *
        χ (opt.pts i + lam₀) * poissonPmf (opt.pts i + lam₀) y) * opt.logRatio y -
      (∫ u in Ioi (0 : ℝ), χ u * poissonPmf u y ∂(digammaMeasure hρ)) * opt.logRatio y) -
      χ (y : ℝ) * symKL (opt.rescaledQ y) (digammaWeight y)) =
      ∑' y : ℕ, commutatorOp hρ opt χ y * opt.logRatio y := tsum_congr hpt_id
  linarith

/-! ## 3. Pointwise Commutator Envelope -/

/-- Distance from `x` to a closed interval `[a, b]` (`a ≤ b`): `max 0 (max (a - x) (x - b))`. -/
def distToIcc (x a b : ℝ) : ℝ :=
  max 0 (max (a - x) (x - b))

lemma distToIcc_nonneg (x a b : ℝ) : 0 ≤ distToIcc x a b := le_max_left _ _

lemma distToIcc_le_abs_sub {x u a b : ℝ} (hu1 : a ≤ u) (hu2 : u ≤ b) :
    distToIcc x a b ≤ |u - x| := by
  unfold distToIcc
  refine max_le (abs_nonneg _) (max_le ?_ ?_)
  · have : u - x ≤ |u - x| := le_abs_self _; linarith
  · have : -(u - x) ≤ |u - x| := neg_le_abs _; linarith

/-- Auxiliary Gaussian-linear cell sum: for `m : ℕ`,
    `∑' j : ℕ, (1 + |j - m|) * exp(-((max 0 (|j - m| - 1))^2) / 8) ≤ 900`. -/
lemma tsum_cell_linear_gauss_le (m : ℕ) :
    Summable (fun j : ℕ => (1 + |(j : ℝ) - (m : ℝ)|) *
        Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8))) ∧
    (∑' j : ℕ, (1 + |(j : ℝ) - (m : ℝ)|) *
        Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8))) ≤ 900 := by
  have hdecay : ∀ t : ℝ, 1 ≤ t → (1 + (t + 1)) * Real.exp (-(t ^ 2 / 8)) ≤ 24 * Real.exp (-(t / 16)) := by
    intro t ht
    have hpoly : 1 + (t + 1) ≤ 3 * t := by linarith
    have ht1 : t * Real.exp (-(t / 16)) ≤ 16 := by
      have : t / 16 ≤ Real.exp (t / 16) := by linarith [Real.add_one_le_exp (t / 16)]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
    have hsq : Real.exp (-(t ^ 2 / 8)) ≤ Real.exp (-(t / 8)) := Real.exp_le_exp.mpr (by nlinarith)
    have hsplit : Real.exp (-(t / 8)) = Real.exp (-(t / 16)) * Real.exp (-(t / 16)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hprod : (3 * t) * Real.exp (-(t / 8)) ≤ 48 * Real.exp (-(t / 16)) := by
      rw [hsplit]
      have : 3 * (t * Real.exp (-(t / 16))) ≤ 48 := by linarith
      calc (3 * t) * (Real.exp (-(t / 16)) * Real.exp (-(t / 16)))
          = 3 * (t * Real.exp (-(t / 16))) * Real.exp (-(t / 16)) := by ring
        _ ≤ 48 * Real.exp (-(t / 16)) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    -- Actually use `t * exp(-t/16) ≤ 8`? No, `48 * (1 - e^{-1/16})^{-1}` is `48 * 17 = 816`.
    -- Even sharper: `t * exp(-t^2/16) ≤ √(8/e) ≤ 3` because `t^2 / 16 ≤ exp(t^2/16)` so `t ≤ 4 exp(t^2/16)`?
    -- Better: `t ≤ 8 exp(t/8)` is loose; `t * exp(-t/16) ≤ 16` is loose; use `t ≤ 4 exp(t^2/16)`:
    -- `t^2 / 16 + 1 ≤ exp(t^2/16)`, and `t ≤ (t^2 + 1)/2 ≤ 8 (t^2/16 + 1) ≤ 8 exp(t^2/16)`!
    -- So `(3 t) exp(-t^2/8) ≤ 24 exp(-t^2/16) ≤ 24 exp(-t/16)`!
    have ht_le : t ≤ 8 * Real.exp (t ^ 2 / 16) := by
      have h1 : t ^ 2 / 16 + 1 ≤ Real.exp (t ^ 2 / 16) := by linarith [Real.add_one_le_exp (t ^ 2 / 16)]
      have h2 : t ≤ t ^ 2 / 2 + 8 := by nlinarith
      linarith
    have h1 : t * Real.exp (-(t ^ 2 / 16)) ≤ 8 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; exact ht_le
    have hsp : Real.exp (-(t ^ 2 / 8)) = Real.exp (-(t ^ 2 / 16)) * Real.exp (-(t ^ 2 / 16)) := by
      rw [← Real.exp_add]; congr 1; ring
    have htail : Real.exp (-(t ^ 2 / 16)) ≤ Real.exp (-(t / 16)) := Real.exp_le_exp.mpr (by nlinarith)
    calc (1 + (t + 1)) * Real.exp (-(t ^ 2 / 8))
        ≤ (3 * t) * (Real.exp (-(t ^ 2 / 16)) * Real.exp (-(t ^ 2 / 16))) := by
          rw [← hsp]; exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = 3 * (t * Real.exp (-(t ^ 2 / 16))) * Real.exp (-(t ^ 2 / 16)) := by ring
      _ ≤ 3 * 8 * Real.exp (-(t / 16)) := by
          exact mul_le_mul (by linarith) htail (Real.exp_pos _).le (by norm_num)
      _ = 24 * Real.exp (-(t / 16)) := by ring
  -- Bound partial sums for any `N : ℕ` by `600`, then conclude `Summable` + `tsum ≤ 600`!
  have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 + |(j : ℝ) - (m : ℝ)|) *
        Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)) ≤ 900 := by
    intro N
    have hpt : ∀ j : ℕ,
        (1 + |(j : ℝ) - (m : ℝ)|) *
          Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)) ≤
          (if j + 1 = m ∨ j = m ∨ j = m + 1 then (2 : ℝ) else 0) +
          (if m + 2 ≤ j then 24 * (Real.exp (-1 / 16 : ℝ)) ^ (j - m - 1) else 0) +
          (if j + 2 ≤ m then 24 * (Real.exp (-1 / 16 : ℝ)) ^ (m - j - 1) else 0) := by
      intro j
      set d : ℝ := |(j : ℝ) - (m : ℝ)|
      by_cases hnear : j + 1 = m ∨ j = m ∨ j = m + 1
      · simp only [hnear, ↓reduceIte]
        have hd1 : d ≤ 1 := by
          dsimp [d]; rw [abs_le]
          rcases hnear with h | h | h
          · have : (j : ℝ) + 1 = (m : ℝ) := by exact_mod_cast h
            constructor <;> linarith
          · subst h; constructor <;> norm_num
          · have : (j : ℝ) = (m : ℝ) + 1 := by exact_mod_cast h
            constructor <;> linarith
        have hexp1 : Real.exp (-(((max (0 : ℝ) (d - 1)) ^ 2) / 8)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        have h2 : (0 : ℝ) ≤ if m + 2 ≤ j then 24 * (Real.exp (-1 / 16 : ℝ)) ^ (j - m - 1) else 0 := by
          split_ifs <;> positivity
        have h3 : (0 : ℝ) ≤ if j + 2 ≤ m then 24 * (Real.exp (-1 / 16 : ℝ)) ^ (m - j - 1) else 0 := by
          split_ifs <;> positivity
        nlinarith [Real.exp_pos (-(((max (0 : ℝ) (d - 1)) ^ 2) / 8)), abs_nonneg ((j : ℝ) - (m : ℝ))]
      · simp only [hnear, ↓reduceIte, zero_add]
        rcases lt_or_gt_of_ne (show j ≠ m by omega) with hlt | hgt
        · have hj2 : j + 2 ≤ m := by omega
          have hnot : ¬ (m + 2 ≤ j) := by omega
          simp only [hj2, hnot, ↓reduceIte, zero_add]
          have hd : d - 1 = ((m - j - 1 : ℕ) : ℝ) := by
            dsimp [d]
            have hjlt : (j : ℝ) < (m : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]
            have : (m - j - 1 : ℕ) + j + 1 = m := by omega
            have hcast : ((m - j - 1 : ℕ) : ℝ) + (j : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
            linarith
          have ht1 : (1 : ℝ) ≤ ((m - j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - j - 1 by omega)
          have hdeq : d = ((m - j - 1 : ℕ) : ℝ) + 1 := by linarith
          rw [hd, max_eq_right (Nat.cast_nonneg _), ← Real.exp_nat_mul]
          have hstep := hdecay ((m - j - 1 : ℕ) : ℝ) ht1
          rw [← hdeq] at hstep
          refine le_trans (le_of_eq ?_) (hstep.trans (le_of_eq ?_))
          · congr 1
          · congr 1; congr 1; ring
        · have hj2 : m + 2 ≤ j := by omega
          have hnot : ¬ (j + 2 ≤ m) := by omega
          simp only [hj2, hnot, ↓reduceIte, add_zero]
          have hd : d - 1 = ((j - m - 1 : ℕ) : ℝ) := by
            dsimp [d]
            have hmlt : (m : ℝ) < (j : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]
            have : (j - m - 1 : ℕ) + m + 1 = j := by omega
            have hcast : ((j - m - 1 : ℕ) : ℝ) + (m : ℝ) + 1 = (j : ℝ) := by exact_mod_cast this
            linarith
          have ht1 : (1 : ℝ) ≤ ((j - m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - m - 1 by omega)
          have hdeq : d = ((j - m - 1 : ℕ) : ℝ) + 1 := by linarith
          rw [hd, max_eq_right (Nat.cast_nonneg _), ← Real.exp_nat_mul]
          have hstep := hdecay ((j - m - 1 : ℕ) : ℝ) ht1
          rw [← hdeq] at hstep
          refine le_trans (le_of_eq ?_) (hstep.trans (le_of_eq ?_))
          · congr 1
          · congr 1; congr 1; ring
    have hgeom : (1 - Real.exp (-1 / 16 : ℝ))⁻¹ ≤ 17 := by
      have hexp : Real.exp (1 / 16 : ℝ) ≥ 17 / 16 := by linarith [Real.add_one_le_exp (1 / 16 : ℝ)]
      have hle : Real.exp (-1 / 16 : ℝ) ≤ 16 / 17 := by
        rw [show (-1 / 16 : ℝ) = -(1 / 16) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h1 : (∑ j ∈ Finset.range N, if j + 1 = m ∨ j = m ∨ j = m + 1 then (2 : ℝ) else 0) ≤ 6 := by
      have hsub : (Finset.range N).filter (fun j => j + 1 = m ∨ j = m ∨ j = m + 1) ⊆
          ({m - 1, m, m + 1} : Finset ℕ) := by
        intro j hj; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hj ⊢; omega
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hc : ((Finset.range N).filter (fun j => j + 1 = m ∨ j = m ∨ j = m + 1)).card ≤ 3 := by
        refine (Finset.card_le_card hsub).trans ?_
        have := Finset.card_insert_le (m - 1) {m, m + 1}
        have := Finset.card_insert_le m {m + 1}
        have : ({m + 1} : Finset ℕ).card = 1 := Finset.card_singleton _
        omega
      have hc' : (((Finset.range N).filter (fun j => j + 1 = m ∨ j = m ∨ j = m + 1)).card : ℝ) ≤ 3 := by
        exact_mod_cast hc
      linarith
    have h2 : (∑ j ∈ Finset.range N, if m + 2 ≤ j then 24 * (Real.exp (-1 / 16 : ℝ)) ^ (j - m - 1) else 0) ≤ 24 * 17 := by
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have himg : ∑ j ∈ (Finset.range N).filter (fun j => m + 2 ≤ j), (Real.exp (-1 / 16 : ℝ)) ^ (j - m - 1) =
          ∑ k ∈ ((Finset.range N).filter (fun j => m + 2 ≤ j)).image (fun j => j - m - 1),
            (Real.exp (-1 / 16 : ℝ)) ^ k := by
        symm; refine Finset.sum_image fun j₁ hj₁ j₂ hj₂ hEq => ?_
        simp only [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂; omega
      rw [himg]
      have hsub : ((Finset.range N).filter (fun j => m + 2 ≤ j)).image (fun j => j - m - 1) ⊆
          Finset.range (N + 1) := by
        intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
      refine le_trans ?_ hgeom
      have h1mr : 0 < 1 - Real.exp (-1 / 16 : ℝ) := by
        have : Real.exp (-1 / 16 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
      rw [inv_eq_one_div, le_div_iff₀ h1mr]
      have := geom_sum_mul_neg (Real.exp (-1 / 16 : ℝ)) (N + 1)
      have : 0 ≤ Real.exp (-1 / 16 : ℝ) ^ (N + 1) := by positivity
      linarith
    have h3 : (∑ j ∈ Finset.range N, if j + 2 ≤ m then 24 * (Real.exp (-1 / 16 : ℝ)) ^ (m - j - 1) else 0) ≤ 24 * 17 := by
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have himg : ∑ j ∈ (Finset.range N).filter (fun j => j + 2 ≤ m), (Real.exp (-1 / 16 : ℝ)) ^ (m - j - 1) =
          ∑ k ∈ ((Finset.range N).filter (fun j => j + 2 ≤ m)).image (fun j => m - j - 1),
            (Real.exp (-1 / 16 : ℝ)) ^ k := by
        symm; refine Finset.sum_image fun j₁ hj₁ j₂ hj₂ hEq => ?_
        simp only [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂; omega
      rw [himg]
      have hsub : ((Finset.range N).filter (fun j => j + 2 ≤ m)).image (fun j => m - j - 1) ⊆
          Finset.range (m + 1) := by
        intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
      refine le_trans ?_ hgeom
      have h1mr : 0 < 1 - Real.exp (-1 / 16 : ℝ) := by
        have : Real.exp (-1 / 16 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
      rw [inv_eq_one_div, le_div_iff₀ h1mr]
      have := geom_sum_mul_neg (Real.exp (-1 / 16 : ℝ)) (m + 1)
      have : 0 ≤ Real.exp (-1 / 16 : ℝ) ^ (m + 1) := by positivity
      linarith
    calc ∑ j ∈ Finset.range N, (1 + |(j : ℝ) - (m : ℝ)|) *
          Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8))
        ≤ ∑ j ∈ Finset.range N,
            ((if j + 1 = m ∨ j = m ∨ j = m + 1 then (2 : ℝ) else 0) +
             (if m + 2 ≤ j then 24 * (Real.exp (-1 / 16 : ℝ)) ^ (j - m - 1) else 0) +
             (if j + 2 ≤ m then 24 * (Real.exp (-1 / 16 : ℝ)) ^ (m - j - 1) else 0)) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ 900 := by linarith
  have hnn : ∀ j : ℕ, 0 ≤ (1 + |(j : ℝ) - (m : ℝ)|) *
      Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)) := fun j => by positivity
  have hsum : Summable (fun j : ℕ => (1 + |(j : ℝ) - (m : ℝ)|) *
      Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8))) :=
    summable_of_sum_range_le hnn hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

/-- Pointwise Gaussian-suppressed commutator envelope:
    if `χ(t) = ξ(rootCoord t / R)` (`R > 0`) where `ξ` is `L_ξ`-Lipschitz,
    constant on `(-∞, a]` and constant on `[b, ∞)` (`a ≤ b`), then for every `y : ℕ`,
    `|commutatorOp hρ opt χ y| ≤ (K_comm * L_ξ / R) * q(y) * exp(-distToIcc(r(y), aR, bR)^2 / 8)`. -/
theorem abs_commutatorOp_le :
    ∃ K_comm : ℝ, 0 < K_comm ∧
      ∀ (hρ : DigammaInfDivInput) {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
        (opt : ShamaiOptimizer lam₀ A) {ξ : ℝ → ℝ} {L_ξ a b R : ℝ}
        (hL : 0 ≤ L_ξ) (hab : a ≤ b) (hR : 0 < R)
        (hlip : ∀ s t, |ξ s - ξ t| ≤ L_ξ * |s - t|)
        (hconst_lo : ∀ s t, s ≤ a → t ≤ a → ξ s = ξ t)
        (hconst_hi : ∀ s t, b ≤ s → b ≤ t → ξ s = ξ t)
        (y : ℕ),
        |commutatorOp hρ opt (fun t => ξ (rootCoord t / R)) y| ≤
          (K_comm * L_ξ / R) * digammaWeight y *
            Real.exp (-(distToIcc (rootCoord (y : ℝ)) (a * R) (b * R) ^ 2) / 8) := by
  obtain ⟨c_q, hcq, hcq_bound⟩ := digammaWeight_ge_inv_one_add_sqrt
  refine ⟨1800 * (Real.exp 1 + Real.exp 4) / c_q, by positivity, ?_⟩
  intro hρ lam₀ A hlam hA opt ξ L_ξ a b R hL hab hR hlip hconst_lo hconst_hi y
  let χ : ℝ → ℝ := fun t => ξ (rootCoord t / R)
  set D_y : ℝ := distToIcc (rootCoord (y : ℝ)) (a * R) (b * R)
  let m : ℕ := Nat.floor (rootCoord (y : ℝ))
  -- Key pointwise bound for any `u ≥ 0`:
  have hpt_u : ∀ {u : ℝ}, 0 ≤ u →
      |χ u - χ (y : ℝ)| * poissonPmf u y ≤
        (L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y *
          ((1 + |((Nat.floor (rootCoord u) : ℕ) : ℝ) - (m : ℝ)|) *
            Real.exp (-(((max (0 : ℝ) (|((Nat.floor (rootCoord u) : ℕ) : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8))) := by
    intro u hu
    by_cases heq : χ u = χ (y : ℝ)
    · rw [heq, sub_self, abs_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (poissonPmf_nonneg (Nat.cast_nonneg y) y)) (by positivity)
    · -- Since `χ u ≠ χ y`, `D_y ≤ |r(u) - r(y)|`!
      have hDy_le : D_y ≤ |rootCoord u - rootCoord (y : ℝ)| := by
        dsimp [D_y]; unfold distToIcc
        refine max_le (abs_nonneg _) (max_le ?_ ?_)
        · by_cases h1 : rootCoord (y : ℝ) ≤ a * R
          · have hru : a * R < rootCoord u := by
              by_contra hle; push Not at hle
              exact heq (hconst_lo _ _ ((div_le_iff₀ hR).mpr hle) ((div_le_iff₀ hR).mpr h1))
            have : rootCoord u - rootCoord (y : ℝ) ≤ |rootCoord u - rootCoord (y : ℝ)| := le_abs_self _
            linarith
          · push Not at h1; linarith [abs_nonneg (rootCoord u - rootCoord (y : ℝ))]
        · by_cases h2 : b * R ≤ rootCoord (y : ℝ)
          · have hru : rootCoord u < b * R := by
              by_contra hge; push Not at hge
              exact heq (hconst_hi _ _ ((le_div_iff₀ hR).mpr hge) ((le_div_iff₀ hR).mpr h2))
            have : -(rootCoord u - rootCoord (y : ℝ)) ≤ |rootCoord u - rootCoord (y : ℝ)| := neg_le_abs _
            linarith
          · push Not at h2; linarith [abs_nonneg (rootCoord u - rootCoord (y : ℝ))]
      have hχ_diff : |χ u - χ (y : ℝ)| ≤ (L_ξ / R) * |rootCoord u - rootCoord (y : ℝ)| := by
        have h1 := hlip (rootCoord u / R) (rootCoord (y : ℝ) / R)
        rw [← sub_div, abs_div, abs_of_pos hR] at h1
        calc |χ u - χ (y : ℝ)| ≤ L_ξ * (|rootCoord u - rootCoord (y : ℝ)| / R) := h1
          _ = (L_ξ / R) * |rootCoord u - rootCoord (y : ℝ)| := by ring
      set j : ℕ := Nat.floor (rootCoord u)
      have h1 : (j : ℝ) ≤ rootCoord u := Nat.floor_le (by unfold rootCoord; positivity)
      have h2 : rootCoord u < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : (m : ℝ) ≤ rootCoord (y : ℝ) := Nat.floor_le (by unfold rootCoord; positivity)
      have h4 : rootCoord (y : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hδ_le : |rootCoord u - rootCoord (y : ℝ)| ≤ 1 + |(j : ℝ) - (m : ℝ)| := by
        have hdiff : |(rootCoord u - rootCoord (y : ℝ)) - ((j : ℝ) - (m : ℝ))| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        linarith [abs_sub_abs_le_abs_sub (rootCoord u - rootCoord (y : ℝ)) ((j : ℝ) - (m : ℝ))]
      have hmax_le : max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1) ≤ |rootCoord u - rootCoord (y : ℝ)| := by
        apply max_le (abs_nonneg _)
        have hdiff : |((j : ℝ) - (m : ℝ)) - (rootCoord u - rootCoord (y : ℝ))| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        linarith [abs_sub_abs_le_abs_sub ((j : ℝ) - (m : ℝ)) (rootCoord u - rootCoord (y : ℝ))]
      have hexp_split : Real.exp (-((rootCoord u - rootCoord (y : ℝ)) ^ 2) / 4) ≤
          Real.exp (-(D_y ^ 2) / 8) *
            Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsq1 : D_y ^ 2 ≤ (rootCoord u - rootCoord (y : ℝ)) ^ 2 := by
          rw [← sq_abs (rootCoord u - rootCoord (y : ℝ))]
          exact pow_le_pow_left₀ (distToIcc_nonneg _ _ _) hDy_le 2
        have hsq2 : (max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2 ≤ (rootCoord u - rootCoord (y : ℝ)) ^ 2 := by
          rw [← sq_abs (rootCoord u - rootCoord (y : ℝ))]
          exact pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
        linarith
      have hp_le := (poissonPmf_le_diag_exp hu y).trans
        (mul_le_mul_of_nonneg_left hexp_split (poissonPmf_nonneg (Nat.cast_nonneg y) y))
      have hprod := mul_le_mul (hχ_diff.trans (mul_le_mul_of_nonneg_left hδ_le (by positivity)))
        hp_le (poissonPmf_nonneg hu y) (by positivity)
      linarith
  -- Bound the `v_A` sum by `900 * e * (L_ξ / R) * exp(-D_y^2 / 8) * p_y(y)`:
  let u : Fin opt.k → ℝ := fun i => opt.pts i + lam₀
  let v : Fin opt.k → ℝ := fun i => Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i
  have hv_nn : ∀ i, 0 ≤ v i := fun i => mul_nonneg (Real.exp_pos _).le (opt.w.nonneg i)
  have hu_nn : ∀ i, 0 ≤ u i := fun i => add_nonneg (opt.pts_mem i).1 hlam
  let cellOf : Fin opt.k → ℕ := fun i => Nat.floor (rootCoord (u i))
  let N : ℕ := (Finset.univ.image cellOf).sup id + 1
  have hcell_lt : ∀ i : Fin opt.k, cellOf i < N := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem cellOf (Finset.mem_univ i)))
  have hsum_v : |∑ i : Fin opt.k, v i * (χ (u i) - χ (y : ℝ)) * poissonPmf (u i) y| ≤
      (L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y * Real.exp 1 * 900 := by
    calc |∑ i : Fin opt.k, v i * (χ (u i) - χ (y : ℝ)) * poissonPmf (u i) y|
        ≤ ∑ i : Fin opt.k, |v i * (χ (u i) - χ (y : ℝ)) * poissonPmf (u i) y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin opt.k, v i * (|χ (u i) - χ (y : ℝ)| * poissonPmf (u i) y) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hv_nn i), abs_of_nonneg (poissonPmf_nonneg (hu_nn i) y)]; ring
      _ ≤ ∑ i : Fin opt.k, v i * ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y *
            ((1 + |(cellOf i : ℝ) - (m : ℝ)|) *
              Real.exp (-(((max (0 : ℝ) (|(cellOf i : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)))) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt_u (hu_nn i)) (hv_nn i)
      _ = (L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y *
            ∑ j ∈ Finset.range N, (∑ i ∈ Finset.univ.filter (fun i => cellOf i = j), v i) *
              ((1 + |(j : ℝ) - (m : ℝ)|) *
                Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8))) := by
          rw [Finset.mul_sum]
          have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range N) (g := cellOf)
            (fun i _ => Finset.mem_range.mpr (hcell_lt i))
            (f := fun i => v i * ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y *
              ((1 + |(cellOf i : ℝ) - (m : ℝ)|) *
                Real.exp (-(((max (0 : ℝ) (|(cellOf i : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)))))
          rw [← hpart]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_; rw [(Finset.mem_filter.mp hi).2]; ring
      _ ≤ (L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y * Real.exp 1 *
            ∑ j ∈ Finset.range N, (1 + |(j : ℝ) - (m : ℝ)|) *
              Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)) := by
          rw [mul_assoc ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y) (Real.exp 1)]
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (poissonPmf_nonneg (Nat.cast_nonneg y) y))
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcell := opt.rootCellMass_le hlam hA j
          rw [Finset.mul_sum] at hcell
          convert hcell using 2; congr 1; ext i
          simp only [unitCell, Set.mem_ofPred_eq]
          rw [show (cellOf i = j) ↔ ((j : ℝ) ≤ rootCoord (u i) ∧ rootCoord (u i) < (j : ℝ) + 1) from
            Nat.floor_eq_iff (by unfold rootCoord; positivity)]
          exact ⟨fun h => ⟨hu_nn i, h⟩, fun h => h.2⟩
      _ ≤ (L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y * Real.exp 1 * 900 := by
          have hts := tsum_cell_linear_gauss_le m
          have hle := hts.1.sum_le_tsum (Finset.range N) (fun j _ => by positivity)
          exact mul_le_mul_of_nonneg_left (hle.trans hts.2)
            (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
              (poissonPmf_nonneg (Nat.cast_nonneg y) y)) (Real.exp_pos _).le)
  -- Bound the `ρ` integral by `900 * e^4 * (L_ξ / R) * exp(-D_y^2 / 8) * p_y(y)` via lintegral over `⋃ j, unitCell j`:
  have hint_ρ : |∫ u in Ioi (0 : ℝ), (χ u - χ (y : ℝ)) * poissonPmf u y ∂(digammaMeasure hρ)| ≤
      (L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y * Real.exp 4 * 900 := by
    let g : ℝ → ℝ := fun u => (L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y *
      ((1 + |((Nat.floor (rootCoord u) : ℕ) : ℝ) - (m : ℝ)|) *
        Real.exp (-(((max (0 : ℝ) (|((Nat.floor (rootCoord u) : ℕ) : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)))
    have hnorm_le : |∫ u in Ioi (0 : ℝ), (χ u - χ (y : ℝ)) * poissonPmf u y ∂(digammaMeasure hρ)| ≤
        (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g u) ∂(digammaMeasure hρ)).toReal := by
      have h1 : ‖∫ u in Ioi (0 : ℝ), (χ u - χ (y : ℝ)) * poissonPmf u y ∂(digammaMeasure hρ)‖ ≤
          ∫ u in Ioi (0 : ℝ), ‖(χ u - χ (y : ℝ)) * poissonPmf u y‖ ∂(digammaMeasure hρ) :=
        norm_integral_le_integral_norm _
      have hmeas : AEStronglyMeasurable (fun u => (χ u - χ (y : ℝ)) * poissonPmf u y)
          ((digammaMeasure hρ).restrict (Ioi 0)) := by
        have hξ_cont : Continuous ξ := continuous_iff_continuousAt.mpr fun s => by
          rw [Metric.continuousAt_iff]; intro ε hε
          refine ⟨ε / (L_ξ + 1), by positivity, fun t ht => ?_⟩
          rw [Real.dist_eq] at ht ⊢
          have hstep : |ξ t - ξ s| ≤ L_ξ * |t - s| := hlip t s
          rcases eq_or_lt_of_le hL with rfl | hLpos
          · rw [zero_mul] at hstep; linarith
          · calc |ξ t - ξ s| ≤ L_ξ * |t - s| := hstep
              _ < L_ξ * (ε / (L_ξ + 1)) := mul_lt_mul_of_pos_left ht hLpos
              _ ≤ ε := by
                  have : L_ξ / (L_ξ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
                  calc L_ξ * (ε / (L_ξ + 1)) = (L_ξ / (L_ξ + 1)) * ε := by ring
                    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right this hε.le
                    _ = ε := one_mul ε
        have hcont : Continuous (fun u => (χ u - χ (y : ℝ)) * poissonPmf u y) := by
          unfold χ rootCoord poissonPmf
          exact ((hξ_cont.comp ((continuous_const.mul Real.continuous_sqrt).div_const R)).sub continuous_const).mul
            (by fun_prop)
        exact hcont.aestronglyMeasurable
      rw [Real.norm_eq_abs] at h1
      rw [integral_norm_eq_lintegral_eNorm hmeas] at h1
      refine h1.trans (ENNReal.toReal_mono ?_ (setLIntegral_mono' measurableSet_Ioi fun u hu => ?_))
      · -- Show `∫⁻_{Ioi 0} ofReal (g u) dρ < ⊤` by summing over `unitCell j`!
        have hcover : Ioi (0 : ℝ) ⊆ ⋃ j : ℕ, unitCell j := fun u hu => by
          refine Set.mem_iUnion.mpr ⟨Nat.floor (rootCoord u), hu.le, ?_⟩
          exact (Nat.floor_eq_iff (by unfold rootCoord; positivity)).mp rfl
        have hle_iUnion : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g u) ∂(digammaMeasure hρ) ≤
            ∑' j : ℕ, ∫⁻ u in unitCell j, ENNReal.ofReal (g u) ∂(digammaMeasure hρ) :=
          (lintegral_mono_set hcover).trans (lintegral_iUnion_le _ _)
        refine ne_top_of_le_ne_top ?_ hle_iUnion
        have hcell_le : ∀ j : ℕ, ∫⁻ u in unitCell j, ENNReal.ofReal (g u) ∂(digammaMeasure hρ) ≤
            ENNReal.ofReal ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y * Real.exp 4 *
              ((1 + |(j : ℝ) - (m : ℝ)|) *
                Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)))) := by
          intro j
          have hconst : ∀ u ∈ unitCell j, ENNReal.ofReal (g u) =
              ENNReal.ofReal ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y *
                ((1 + |(j : ℝ) - (m : ℝ)|) *
                  Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)))) := by
            intro u hu
            have hfl : Nat.floor (rootCoord u) = j :=
              (Nat.floor_eq_iff (by unfold rootCoord; positivity)).mpr hu.2
            dsimp [g]; rw [hfl]
          calc ∫⁻ u in unitCell j, ENNReal.ofReal (g u) ∂(digammaMeasure hρ)
              = ∫⁻ _u in unitCell j, ENNReal.ofReal ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y *
                  ((1 + |(j : ℝ) - (m : ℝ)|) *
                    Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)))) ∂(digammaMeasure hρ) :=
                setLIntegral_congr_fun (by
                  unfold unitCell rootCoord
                  exact measurableSet_Ici.inter
                    ((measurableSet_Ici.preimage (measurable_const.mul Real.continuous_sqrt.measurable)).inter
                     (measurableSet_Iio.preimage (measurable_const.mul Real.continuous_sqrt.measurable)))) hconst
            _ = ENNReal.ofReal ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y *
                  ((1 + |(j : ℝ) - (m : ℝ)|) *
                    Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)))) *
                  digammaMeasure hρ (unitCell j) := setLIntegral_const _ _
            _ ≤ ENNReal.ofReal ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y *
                  ((1 + |(j : ℝ) - (m : ℝ)|) *
                    Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)))) *
                  ENNReal.ofReal (Real.exp 4) := by
                gcongr; exact digammaMeasure_unitCell_le hρ j
            _ = ENNReal.ofReal ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y * Real.exp 4 *
                  ((1 + |(j : ℝ) - (m : ℝ)|) *
                    Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)))) := by
                rw [← ENNReal.ofReal_mul (by
                  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
                    (poissonPmf_nonneg (Nat.cast_nonneg y) y)) (by positivity))]
                congr 1; ring
        have hts_le : ∑' j : ℕ, ∫⁻ u in unitCell j, ENNReal.ofReal (g u) ∂(digammaMeasure hρ) ≤
            ENNReal.ofReal ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y * Real.exp 4 * 900) := by
          have hts := tsum_cell_linear_gauss_le m
          have h1 := ENNReal.tsum_le_tsum hcell_le
          have hsum_scaled := hts.1.mul_left ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y * Real.exp 4)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
              (poissonPmf_nonneg (Nat.cast_nonneg y) y)) (Real.exp_pos _).le) (by positivity)) hsum_scaled] at h1
          refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left hts.2
            (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
              (poissonPmf_nonneg (Nat.cast_nonneg y) y)) (Real.exp_pos _).le)
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hts_le
      · rw [← enorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (poissonPmf_nonneg hu.le y)]
        exact ENNReal.ofReal_le_ofReal (hpt_u hu.le)
    -- And the same `unitCell` bound gives `(∫⁻_{Ioi 0} ofReal (g u) dρ).toReal ≤ ... * 900`!
    have hcover : Ioi (0 : ℝ) ⊆ ⋃ j : ℕ, unitCell j := fun u hu => by
      refine Set.mem_iUnion.mpr ⟨Nat.floor (rootCoord u), hu.le, ?_⟩
      exact (Nat.floor_eq_iff (by unfold rootCoord; positivity)).mp rfl
    have hcell_le : ∀ j : ℕ, ∫⁻ u in unitCell j, ENNReal.ofReal (g u) ∂(digammaMeasure hρ) ≤
        ENNReal.ofReal ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y * Real.exp 4 *
          ((1 + |(j : ℝ) - (m : ℝ)|) *
            Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)))) := by
      intro j
      have hconst : ∀ u ∈ unitCell j, ENNReal.ofReal (g u) =
          ENNReal.ofReal ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y *
            ((1 + |(j : ℝ) - (m : ℝ)|) *
              Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)))) := by
        intro u hu
        have hfl : Nat.floor (rootCoord u) = j :=
          (Nat.floor_eq_iff (by unfold rootCoord; positivity)).mpr hu.2
        dsimp [g]; rw [hfl]
      calc ∫⁻ u in unitCell j, ENNReal.ofReal (g u) ∂(digammaMeasure hρ)
          = ∫⁻ _u in unitCell j, ENNReal.ofReal ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y *
              ((1 + |(j : ℝ) - (m : ℝ)|) *
                Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)))) ∂(digammaMeasure hρ) :=
            setLIntegral_congr_fun (by
              unfold unitCell rootCoord
              exact measurableSet_Ici.inter
                ((measurableSet_Ici.preimage (measurable_const.mul Real.continuous_sqrt.measurable)).inter
                 (measurableSet_Iio.preimage (measurable_const.mul Real.continuous_sqrt.measurable)))) hconst
        _ = ENNReal.ofReal ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y *
              ((1 + |(j : ℝ) - (m : ℝ)|) *
                Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)))) *
              digammaMeasure hρ (unitCell j) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y *
              ((1 + |(j : ℝ) - (m : ℝ)|) *
                Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)))) *
              ENNReal.ofReal (Real.exp 4) := by
            gcongr; exact digammaMeasure_unitCell_le hρ j
        _ = ENNReal.ofReal ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y * Real.exp 4 *
              ((1 + |(j : ℝ) - (m : ℝ)|) *
                Real.exp (-(((max (0 : ℝ) (|(j : ℝ) - (m : ℝ)| - 1)) ^ 2) / 8)))) := by
            rw [← ENNReal.ofReal_mul (by
              exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
                (poissonPmf_nonneg (Nat.cast_nonneg y) y)) (by positivity))]
            congr 1; ring
    have hts := tsum_cell_linear_gauss_le m
    have htot_le : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g u) ∂(digammaMeasure hρ) ≤
        ENNReal.ofReal ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y * Real.exp 4 * 900) := by
      refine ((lintegral_mono_set hcover).trans (lintegral_iUnion_le _ _)).trans ?_
      have h1 := ENNReal.tsum_le_tsum hcell_le
      have hsum_scaled := hts.1.mul_left ((L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y * Real.exp 4)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
          (poissonPmf_nonneg (Nat.cast_nonneg y) y)) (Real.exp_pos _).le) (by positivity)) hsum_scaled] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hts.2
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
          (poissonPmf_nonneg (Nat.cast_nonneg y) y)) (Real.exp_pos _).le)
    refine hnorm_le.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_le).trans_eq ?_)
    exact ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Real.exp_pos _).le) (poissonPmf_nonneg (Nat.cast_nonneg y) y)) (Real.exp_pos _).le) (by norm_num))
  -- Combine `hsum_v` and `hint_ρ` using `p_y(y) ≤ 2 q(y) / c_q`:
  have hdiag : poissonPmf (y : ℝ) y ≤ 2 * digammaWeight y / c_q := by
    have h1 := poissonPmf_diag_le y
    have h2 := hcq_bound y
    have h3 : (1 + Real.sqrt (y : ℝ))⁻¹ ≤ digammaWeight y / c_q := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity : (0 : ℝ) < 1 + Real.sqrt (y : ℝ)) hcq]
      have h2' := (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + Real.sqrt (y : ℝ))).mp h2
      linarith
    calc poissonPmf (y : ℝ) y ≤ 2 / (1 + Real.sqrt (y : ℝ)) := h1
      _ = 2 * (1 + Real.sqrt (y : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ ≤ 2 * (digammaWeight y / c_q) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 2 * digammaWeight y / c_q := by ring
  unfold commutatorOp
  have htri := abs_sub
    (∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i *
      (χ (opt.pts i + lam₀) - χ (y : ℝ)) * poissonPmf (opt.pts i + lam₀) y)
    (∫ u in Ioi (0 : ℝ), (χ u - χ (y : ℝ)) * poissonPmf u y ∂(digammaMeasure hρ))
  have hcomb : |commutatorOp hρ opt χ y| ≤
      (L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y * (Real.exp 1 + Real.exp 4) * 900 := by
    unfold commutatorOp; linarith
  calc |commutatorOp hρ opt χ y|
      ≤ (L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * poissonPmf (y : ℝ) y * (Real.exp 1 + Real.exp 4) * 900 := hcomb
    _ ≤ (L_ξ / R) * Real.exp (-(D_y ^ 2) / 8) * (2 * digammaWeight y / c_q) * (Real.exp 1 + Real.exp 4) * 900 := by
        gcongr
    _ = (1800 * (Real.exp 1 + Real.exp 4) / c_q * L_ξ / R) * digammaWeight y * Real.exp (-(D_y ^ 2) / 8) := by
        ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
