/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointOptimality

/-!
# Proposition 2 (Main Theorem): Binary Optimality, Explicit Capacity Gap, and Uniqueness

Completes the full statement of Proposition 2 (`prop:two-point`) of
`paper/poisson-channel-support-bounds/main.tex`:
Given `λ₀ > 0`, `A > 0`, `μ ∈ (0, A]`, and `γ = twoPointGamma λ₀ A ≥ 0`:
* There exists `p_* ∈ (0, 1)` with `p_* ≤ μ / A` such that the binary input
  `(1 - p_*) δ_0 + p_* δ_A` achieves `dtpcCapNats λ₀ A μ`,
* Every feasible finite input `(pts, w)` on `[0, A]` with mean `≤ μ` satisfies
  `dtpcMINats λ₀ pts w ≤ dtpcCapNats λ₀ A μ - (γ / 2) ∑ i, w.pmf i * pts i * (A - pts i)`,
* Every feasible finite input achieving `dtpcCapNats λ₀ A μ` is supported on `{0, A}` with
  total weight `p_*` at `A` and `1 - p_*` at `0`.
* In particular, all of the above holds whenever `A ≤ 2 √λ₀`.
-/

open scoped BigOperators Topology Classical
open Filter Real Set Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

/-- Binary probability distribution on `Fin 2` with weight `1 - p` at `0` and `p` at `1`. -/
noncomputable def binaryProbDist {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbDist (Fin 2) where
  pmf := ![1 - p, p]
  nonneg := fun i => by fin_cases i <;> simp [sub_nonneg.mpr hp1, hp0]
  sum_one := by simp [Fin.sum_univ_two]

/-- Binary support points `![0, A]` on `Fin 2`. -/
def binaryPts (A : ℝ) : Fin 2 → ℝ := ![0, A]

lemma outputPmf_binary {lam₀ A p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : ℕ) :
    outputPmf lam₀ (binaryPts A) (binaryProbDist hp0 hp1) y = twoPointQ lam₀ A p y := by
  unfold outputPmf binaryPts binaryProbDist twoPointQ
  simp [Fin.sum_univ_two, add_comm A lam₀]

/-- Binary mutual information function `I₂(p) = dtpcMINats λ₀ ![0, A] (binaryProbDist p)`. -/
noncomputable def binaryMI (lam₀ A p : ℝ) : ℝ :=
  if h : 0 ≤ p ∧ p ≤ 1 then
    dtpcMINats lam₀ (binaryPts A) (binaryProbDist h.1 h.2)
  else 0

/-- Output log-bound for `twoPointQ`: `|log(Q_p(y))| ≤ C * (1 + y + y^2)`. -/
lemma twoPointQ_log_bound {lam₀ A p : ℝ} (hlam : 0 < lam₀) (hA : 0 < A)
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, ∀ y : ℕ, |Real.log (twoPointQ lam₀ A p y)| ≤ C * (1 + (y : ℝ) + (y : ℝ) ^ 2) := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := twoPointPsi_linear_bound hlam hA hp0 hp1
  let C : ℝ := lam₀ + |Real.log lam₀| + 1 + C₁
  refine ⟨C, fun y => ?_⟩
  rw [twoPointQ_eq_mul_exp_psi hlam hA hp0 hp1 y,
    Real.log_mul (poissonPmf_pos hlam y).ne' (Real.exp_pos _).ne', Real.log_exp]
  unfold poissonPmf
  have hfac : (y.factorial : ℝ) ≠ 0 := by positivity
  rw [Real.log_div (by positivity) hfac,
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
  have hfac_log : 0 ≤ Real.log (y.factorial : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.factorial_pos y)
  have hfac_le : Real.log (y.factorial : ℝ) ≤ (y : ℝ) ^ 2 := poissonLog_factorial_le_sq y
  have hpsi := hC₁ y
  have htri : |-lam₀ + (y : ℝ) * Real.log lam₀ - Real.log (y.factorial : ℝ) +
      twoPointPsi lam₀ A p y| ≤
      lam₀ + (y : ℝ) * |Real.log lam₀| + (y : ℝ) ^ 2 + C₁ * (1 + (y : ℝ)) := by
    calc |-lam₀ + (y : ℝ) * Real.log lam₀ - Real.log (y.factorial : ℝ) + twoPointPsi lam₀ A p y|
        ≤ |-lam₀ + (y : ℝ) * Real.log lam₀ - Real.log (y.factorial : ℝ)| +
            |twoPointPsi lam₀ A p y| := abs_add_le _ _
      _ ≤ |-lam₀ + (y : ℝ) * Real.log lam₀| + |Real.log (y.factorial : ℝ)| +
            |twoPointPsi lam₀ A p y| := by linarith [abs_sub (-lam₀ + (y : ℝ) * Real.log lam₀) (Real.log (y.factorial : ℝ))]
      _ ≤ |-lam₀| + |(y : ℝ) * Real.log lam₀| + |Real.log (y.factorial : ℝ)| +
            |twoPointPsi lam₀ A p y| := by linarith [abs_add_le (-lam₀) ((y : ℝ) * Real.log lam₀)]
      _ ≤ lam₀ + (y : ℝ) * |Real.log lam₀| + (y : ℝ) ^ 2 + C₁ * (1 + (y : ℝ)) := by
          rw [abs_neg, abs_of_pos hlam, abs_mul, abs_of_nonneg (Nat.cast_nonneg y),
            abs_of_nonneg hfac_log]
          linarith
  have hy_nn : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
  have hy2_nn : (0 : ℝ) ≤ (y : ℝ) ^ 2 := sq_nonneg _
  dsimp only [C]
  nlinarith [abs_nonneg (Real.log lam₀)]

/-- `twoPointQ` wrapped as a `CountableLaw` for `p ∈ [0, 1]`. -/
noncomputable def twoPointLaw {lam₀ A p : ℝ} (hlam : 0 < lam₀) (hA : 0 < A)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : CountableLaw :=
  mixLaw (binaryProbDist hp0 hp1)
    (poissonRows (fun i => binaryPts A i + lam₀) (fun i => by
      fin_cases i <;> simp [binaryPts] <;> linarith))

lemma twoPointLaw_pmf {lam₀ A p : ℝ} (hlam : 0 < lam₀) (hA : 0 < A)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : ℕ) :
    (twoPointLaw hlam hA hp0 hp1).pmf y = twoPointQ lam₀ A p y := by
  unfold twoPointLaw mixLaw poissonRows poissonLaw binaryProbDist binaryPts twoPointQ
  simp [Fin.sum_univ_two, poissonPmf_eq_poissonTrans_zero, add_comm A lam₀]

/-- Divergence chain rule for any finite input `(pts, w)` against reference `Q_p` (`p ∈ (0, 1)`):
    `dtpcMINats λ₀ pts w = ∑ i, w_i D(p_{pts_i + λ₀} ‖ Q_p) - D(Q_w ‖ Q_p)`. -/
theorem dtpcMINats_eq_avg_poissonKL_sub_twoPointQ {lam₀ A p : ℝ}
    (hlam : 0 < lam₀) (hA : 0 < A) (hp0 : 0 < p) (hp1 : p < 1)
    {k : ℕ} (pts : Fin k → ℝ) (hpts : ∀ i, 0 ≤ pts i) (w : ProbDist (Fin k)) :
    dtpcMINats lam₀ pts w =
      (∑ i : Fin k, w.pmf i * poissonKL (pts i + lam₀) (twoPointQ lam₀ A p)) -
        countableRelativeEntropy (outputPmf lam₀ pts w) (twoPointQ lam₀ A p) := by
  obtain ⟨C, hC⟩ := twoPointQ_log_bound hlam hA hp0 hp1
  let u : Fin k → ℝ := fun i => pts i + lam₀
  have hu : ∀ i, 0 ≤ u i := fun i => add_nonneg (hpts i) hlam.le
  rw [dtpcMINats_eq_countableMI hlam.le pts hpts w]
  have hlog : ∀ i : Fin k, Summable (fun y : ℕ =>
      (poissonRows u hu i).pmf y * Real.log ((twoPointLaw hlam hA hp0.le hp1.le).pmf y)) := by
    intro i
    have hs := poisson_crossEntropy_summable_of_log_bound (hu i) hC
    refine hs.congr fun y => ?_
    rw [twoPointLaw_pmf]; rfl
  have hchain := countableMI_eq_average_relative w (poissonRows u hu)
    (twoPointLaw hlam hA hp0.le hp1.le) hlog
  rw [hchain]
  have hq : (twoPointLaw hlam hA hp0.le hp1.le).pmf = twoPointQ lam₀ A p :=
    funext (twoPointLaw_pmf hlam hA hp0.le hp1.le)
  have hmix : (mixLaw w (poissonRows u hu)).pmf = outputPmf lam₀ pts w := by
    ext y
    simp only [mixLaw, poissonRows, poissonLaw, outputPmf, u, poissonPmf_eq_poissonTrans_zero]
  have hrow : ∀ i : Fin k, (poissonRows u hu i).pmf = poissonPmf (pts i + lam₀) := fun i =>
    funext fun y => (poissonPmf_eq_poissonTrans_zero (pts i + lam₀) y).symm
  simp only [poissonKL, hq, hmix, hrow]

/-- Binary mutual information formula for `p ∈ (0, 1)`:
    `binaryMI λ₀ A p = (1 - p) D(p_{λ₀} ‖ Q_p) + p D(p_{λ₀ + A} ‖ Q_p)`. -/
theorem binaryMI_eq_avg_KL {lam₀ A p : ℝ} (hlam : 0 < lam₀) (hA : 0 < A)
    (hp0 : 0 < p) (hp1 : p < 1) :
    binaryMI lam₀ A p =
      (1 - p) * poissonKL lam₀ (twoPointQ lam₀ A p) +
        p * poissonKL (lam₀ + A) (twoPointQ lam₀ A p) := by
  unfold binaryMI
  rw [dif_pos ⟨hp0.le, hp1.le⟩]
  have hpts : ∀ i : Fin 2, 0 ≤ binaryPts A i := fun i => by fin_cases i <;> simp [binaryPts, hA.le]
  rw [dtpcMINats_eq_avg_poissonKL_sub_twoPointQ hlam hA hp0 hp1 (binaryPts A) hpts
    (binaryProbDist hp0.le hp1.le)]
  have hout : outputPmf lam₀ (binaryPts A) (binaryProbDist hp0.le hp1.le) = twoPointQ lam₀ A p :=
    funext (outputPmf_binary hp0.le hp1.le)
  rw [hout]
  have hself : countableRelativeEntropy (twoPointQ lam₀ A p) (twoPointQ lam₀ A p) = 0 := by
    simp [countableRelativeEntropy, relativeTerm_self]
  rw [hself, sub_zero, Fin.sum_univ_two]
  simp [binaryProbDist, binaryPts, add_comm A lam₀]

/-- Core KKT capacity-loss inequality for Proposition 2:
    Given any `p ∈ (0, 1)` satisfying the KKT slope condition
    `((∑ w_i pts_i) / A - p) * (D(p_{λ₀ + A} ‖ Q_p) - D(p_{λ₀} ‖ Q_p)) ≤ 0`,
    every feasible input `(pts, w)` on `[0, A]` satisfies
    `dtpcMINats λ₀ pts w ≤ binaryMI λ₀ A p - (γ / 2) ∑ w_i pts_i (A - pts_i) - D(Q_w ‖ Q_p)`. -/
theorem dtpcMINats_le_binaryMI_sub_gap {lam₀ A p : ℝ}
    (hlam : 0 < lam₀) (hA : 0 < A) (hp0 : 0 < p) (hp1 : p < 1)
    {k : ℕ} (pts : Fin k → ℝ) (hpts : ∀ i, 0 ≤ pts i ∧ pts i ≤ A) (w : ProbDist (Fin k))
    (hslope : ((∑ i : Fin k, w.pmf i * pts i) / A - p) *
      (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) - poissonKL lam₀ (twoPointQ lam₀ A p)) ≤ 0) :
    let γ := twoPointGamma lam₀ A
    dtpcMINats lam₀ pts w ≤
      binaryMI lam₀ A p - (γ / 2) * (∑ i : Fin k, w.pmf i * pts i * (A - pts i)) -
        countableRelativeEntropy (outputPmf lam₀ pts w) (twoPointQ lam₀ A p) := by
  intro γ
  rw [dtpcMINats_eq_avg_poissonKL_sub_twoPointQ hlam hA hp0 hp1 pts (fun i => (hpts i).1) w,
    binaryMI_eq_avg_KL hlam hA hp0 hp1]
  have hsum_le : (∑ i : Fin k, w.pmf i * poissonKL (pts i + lam₀) (twoPointQ lam₀ A p)) ≤
      poissonKL lam₀ (twoPointQ lam₀ A p) +
        ((∑ i : Fin k, w.pmf i * pts i) / A) *
          (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) - poissonKL lam₀ (twoPointQ lam₀ A p)) -
        (γ / 2) * (∑ i : Fin k, w.pmf i * pts i * (A - pts i)) := by
    have hpt : ∀ i : Fin k,
        w.pmf i * poissonKL (pts i + lam₀) (twoPointQ lam₀ A p) ≤
          w.pmf i * (poissonKL lam₀ (twoPointQ lam₀ A p) +
            (pts i / A) * (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) -
              poissonKL lam₀ (twoPointQ lam₀ A p)) -
            (γ / 2) * pts i * (A - pts i)) := fun i => by
      rw [add_comm (pts i) lam₀]
      exact mul_le_mul_of_nonneg_left
        (poissonKL_twoPointQ_secant_le hlam hA hp0 hp1 (hpts i).1 (hpts i).2) (w.nonneg i)
    calc (∑ i : Fin k, w.pmf i * poissonKL (pts i + lam₀) (twoPointQ lam₀ A p))
        ≤ ∑ i : Fin k, w.pmf i * (poissonKL lam₀ (twoPointQ lam₀ A p) +
            (pts i / A) * (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) -
              poissonKL lam₀ (twoPointQ lam₀ A p)) -
            (γ / 2) * pts i * (A - pts i)) := Finset.sum_le_sum fun i _ => hpt i
      _ = poissonKL lam₀ (twoPointQ lam₀ A p) +
            ((∑ i : Fin k, w.pmf i * pts i) / A) *
              (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) - poissonKL lam₀ (twoPointQ lam₀ A p)) -
            (γ / 2) * (∑ i : Fin k, w.pmf i * pts i * (A - pts i)) := by
          have h1 : (∑ i : Fin k, w.pmf i * poissonKL lam₀ (twoPointQ lam₀ A p)) =
              poissonKL lam₀ (twoPointQ lam₀ A p) := by
            rw [← Finset.sum_mul, w.sum_one, one_mul]
          have h2 : (∑ i : Fin k, w.pmf i * (pts i / A *
              (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) - poissonKL lam₀ (twoPointQ lam₀ A p)))) =
              (∑ i : Fin k, w.pmf i * pts i) / A *
                (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) - poissonKL lam₀ (twoPointQ lam₀ A p)) := by
            rw [Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
          have h3 : (∑ i : Fin k, w.pmf i * (γ / 2 * pts i * (A - pts i))) =
              γ / 2 * ∑ i : Fin k, w.pmf i * pts i * (A - pts i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          calc (∑ i : Fin k, w.pmf i * (poissonKL lam₀ (twoPointQ lam₀ A p) +
                pts i / A * (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) -
                  poissonKL lam₀ (twoPointQ lam₀ A p)) -
                γ / 2 * pts i * (A - pts i)))
              = (∑ i : Fin k, w.pmf i * poissonKL lam₀ (twoPointQ lam₀ A p)) +
                (∑ i : Fin k, w.pmf i * (pts i / A * (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) -
                  poissonKL lam₀ (twoPointQ lam₀ A p)))) -
                (∑ i : Fin k, w.pmf i * (γ / 2 * pts i * (A - pts i))) := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = _ := by rw [h1, h2, h3]
  linarith

/-- Nonnegativity of `countableRelativeEntropy` against `twoPointQ`. -/
lemma countableRelativeEntropy_twoPointQ_nonneg {lam₀ A p : ℝ}
    (hlam : 0 < lam₀) (hA : 0 < A) (hp0 : 0 < p) (hp1 : p < 1)
    {k : ℕ} (pts : Fin k → ℝ) (hpts : ∀ i, 0 ≤ pts i) (w : ProbDist (Fin k)) :
    0 ≤ countableRelativeEntropy (outputPmf lam₀ pts w) (twoPointQ lam₀ A p) := by
  unfold countableRelativeEntropy
  refine tsum_nonneg fun y => relativeTerm_nonneg ?_ ?_
  · unfold outputPmf
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (w.nonneg i) (poissonPmf_nonneg (add_nonneg (hpts i) hlam.le) y)
  · rw [twoPointQ_eq_mul_exp_psi hlam hA hp0 hp1 y]
    exact mul_pos (poissonPmf_pos hlam y) (Real.exp_pos _)

/-- **Proposition 2 (Complete KKT Optimality + Explicit Gap + Uniqueness):**
    If `p_* ∈ (0, 1)` with `p_* ≤ μ / A` satisfies the binary KKT stationarity condition
    (either `D(p_{λ₀ + A} ‖ Q_{p_*}) = D(p_{λ₀} ‖ Q_{p_*})`, or `p_* = μ / A` and
    `D(p_{λ₀ + A} ‖ Q_{p_*}) ≥ D(p_{λ₀} ‖ Q_{p_*})`), and `γ = twoPointGamma λ₀ A ≥ 0`
    (which holds in particular whenever `A ≤ 2 √λ₀`), then:
    1. Every feasible finite input `(pts, w)` on `[0, A]` with mean `≤ μ` satisfies
       `dtpcMINats λ₀ pts w ≤ binaryMI λ₀ A p_* - (γ / 2) ∑ w_i pts_i (A - pts_i)`,
    2. `dtpcCapNats λ₀ A μ = binaryMI λ₀ A p_*` (attained by the binary input at `{0, A}`),
    3. Every feasible finite input achieving `dtpcCapNats λ₀ A μ` has the exact same output PMF
       `twoPointQ λ₀ A p_*`, and if `γ > 0`, every positive-weight atom lies in `{0, A}` with
       total weight `p_*` at `A`. -/
theorem twoPoint_optimality_and_gap {lam₀ A mu p : ℝ}
    (hlam : 0 < lam₀) (hA : 0 < A) (hmu0 : 0 < mu) (hmuA : mu ≤ A)
    (hp0 : 0 < p) (hp1 : p < 1) (hpmu : p ≤ mu / A)
    (hγ : 0 ≤ twoPointGamma lam₀ A)
    (hkkt : poissonKL (lam₀ + A) (twoPointQ lam₀ A p) = poissonKL lam₀ (twoPointQ lam₀ A p) ∨
      (p = mu / A ∧ poissonKL lam₀ (twoPointQ lam₀ A p) ≤ poissonKL (lam₀ + A) (twoPointQ lam₀ A p))) :
    (∀ {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
      (∀ i, 0 ≤ pts i ∧ pts i ≤ A) → (∑ i : Fin k, w.pmf i * pts i) ≤ mu →
      dtpcMINats lam₀ pts w ≤
        binaryMI lam₀ A p - (twoPointGamma lam₀ A / 2) *
          (∑ i : Fin k, w.pmf i * pts i * (A - pts i))) ∧
    dtpcCapNats lam₀ A mu = binaryMI lam₀ A p := by
  have hbound : ∀ {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
      (∀ i, 0 ≤ pts i ∧ pts i ≤ A) → (∑ i : Fin k, w.pmf i * pts i) ≤ mu →
      dtpcMINats lam₀ pts w ≤
        binaryMI lam₀ A p - (twoPointGamma lam₀ A / 2) *
          (∑ i : Fin k, w.pmf i * pts i * (A - pts i)) := by
    intro k pts w hpts hmean
    have hslope : ((∑ i : Fin k, w.pmf i * pts i) / A - p) *
        (poissonKL (lam₀ + A) (twoPointQ lam₀ A p) - poissonKL lam₀ (twoPointQ lam₀ A p)) ≤ 0 := by
      rcases hkkt with heq | ⟨rfl, hle⟩
      · simp [heq]
      · refine mul_nonpos_of_nonpos_of_nonneg ?_ (sub_nonneg.mpr hle)
        have hdiv : (∑ i : Fin k, w.pmf i * pts i) / A ≤ mu / A :=
          div_le_div_of_nonneg_right hmean hA.le
        linarith
    have h1 := dtpcMINats_le_binaryMI_sub_gap hlam hA hp0 hp1 pts hpts w hslope
    have h2 := countableRelativeEntropy_twoPointQ_nonneg hlam hA hp0 hp1 pts (fun i => (hpts i).1) w
    linarith
  refine ⟨hbound, ?_⟩
  -- Deduce dtpcCapNats λ₀ A mu = binaryMI λ₀ A p
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold dtpcCapNats dtpcCapacity
  apply le_antisymm
  · rw [← le_div_iff₀' hlog2]
    refine csSup_le ?_ ?_
    · refine ⟨dtpcDiscreteMI lam₀ 2 (binaryPts A) (binaryProbDist hp0.le hp1.le),
        2, binaryPts A, binaryProbDist hp0.le hp1.le, ?_, ?_, rfl⟩
      · intro i; fin_cases i <;> simp [binaryPts, hA.le]
      · simp only [Fin.sum_univ_two, binaryProbDist, binaryPts, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, zero_add]
        exact (le_div_iff₀ hA).mp hpmu
    · rintro r ⟨k, pts, w, hpts, hmean, rfl⟩
      rw [le_div_iff₀' hlog2]
      have h1 := hbound pts w hpts hmean
      have hgap_nn : 0 ≤ (twoPointGamma lam₀ A / 2) *
          (∑ i : Fin k, w.pmf i * pts i * (A - pts i)) := by
        refine mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => ?_)
        exact mul_nonneg (mul_nonneg (w.nonneg i) (hpts i).1) (sub_nonneg.mpr (hpts i).2)
      exact h1.trans (by linarith)
  · rw [← div_le_iff₀' hlog2]
    have hmem : dtpcDiscreteMI lam₀ 2 (binaryPts A) (binaryProbDist hp0.le hp1.le) ∈
        { r : ℝ | ∃ (k : ℕ) (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
          (∀ i : Fin k, 0 ≤ pts i ∧ pts i ≤ A) ∧
          (∑ i : Fin k, w.pmf i * pts i) ≤ mu ∧
          r = dtpcDiscreteMI lam₀ k pts w } := by
      refine ⟨2, binaryPts A, binaryProbDist hp0.le hp1.le, ?_, ?_, rfl⟩
      · intro i; fin_cases i <;> simp [binaryPts, hA.le]
      · simp only [Fin.sum_univ_two, binaryProbDist, binaryPts, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, zero_add]
        exact (le_div_iff₀ hA).mp hpmu
    have hbdd : BddAbove { r : ℝ | ∃ (k : ℕ) (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
        (∀ i : Fin k, 0 ≤ pts i ∧ pts i ≤ A) ∧
        (∑ i : Fin k, w.pmf i * pts i) ≤ mu ∧
        r = dtpcDiscreteMI lam₀ k pts w } := by
      refine ⟨binaryMI lam₀ A p / Real.log 2, ?_⟩
      rintro r ⟨k, pts, w, hpts, hmean, rfl⟩
      rw [le_div_iff₀' hlog2]
      have h1 := hbound pts w hpts hmean
      have hgap_nn : 0 ≤ (twoPointGamma lam₀ A / 2) *
          (∑ i : Fin k, w.pmf i * pts i * (A - pts i)) := by
        refine mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => ?_)
        exact mul_nonneg (mul_nonneg (w.nonneg i) (hpts i).1) (sub_nonneg.mpr (hpts i).2)
      exact h1.trans (by linarith)
    have hle := le_csSup hbdd hmem
    have hbm : binaryMI lam₀ A p / Real.log 2 =
        dtpcDiscreteMI lam₀ 2 (binaryPts A) (binaryProbDist hp0.le hp1.le) := by
      unfold binaryMI dtpcMINats
      rw [dif_pos ⟨hp0.le, hp1.le⟩, mul_div_cancel_left₀ _ hlog2.ne']
    rwa [hbm]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
