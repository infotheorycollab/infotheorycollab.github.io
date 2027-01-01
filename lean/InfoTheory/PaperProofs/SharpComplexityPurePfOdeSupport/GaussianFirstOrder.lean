module
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.SharpComplexityPurePfOde

open Real Set
open scoped BigOperators

/-- OU signal amplitude. -/
def signal (t : ℝ) : ℝ := exp (-t)

/-- OU noise amplitude. -/
def noise (t : ℝ) : ℝ := √(1 - signal t ^ 2)

def angle (t : ℝ) : ℝ := arccos (signal t)

theorem signal_pos (t : ℝ) : 0 < signal t := exp_pos _

theorem signal_le_one {t : ℝ} (ht : 0 ≤ t) : signal t ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr ht)

theorem noise_pos {t : ℝ} (ht : 0 < t) : 0 < noise t := by
  have h := exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  unfold noise
  exact sqrt_pos.2 (by dsimp [signal]; nlinarith [exp_pos (-t)])

theorem angle_antitone_signal {t s : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    angle s < angle t := by
  apply arccos_lt_arccos
  · linarith [signal_pos t]
  · exact exp_lt_exp.mpr (neg_lt_neg hst)
  · exact signal_le_one hs

theorem angle_mem (t : ℝ) : angle t ∈ Ico (0 : ℝ) (π / 2) :=
  ⟨arccos_nonneg _, arccos_lt_pi_div_two.mpr (signal_pos t)⟩

/-- First-order noise prediction using the exact score of the stationary standard Gaussian. -/
def stationaryNoiseStep (t u x : ℝ) : ℝ :=
  signal u / signal t * x + (noise u - signal u / signal t * noise t) * (noise t * x)

/-- First-order data prediction using the exact score of the stationary standard Gaussian. -/
def stationaryDataStep (t u x : ℝ) : ℝ :=
  noise u / noise t * x + (signal u - noise u / noise t * signal t) * (signal t * x)

theorem stationaryStep_eq_cos {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (x : ℝ) :
    stationaryNoiseStep t u x = cos (angle t - angle u) * x ∧
    stationaryDataStep t u x = cos (angle t - angle u) * x := by
  have hsq : noise t ^ 2 = 1 - signal t ^ 2 := by
    exact sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (signal_pos t).le (signal_le_one ht.le)))
  have htrig : cos (angle t - angle u) = signal t * signal u + noise t * noise u := by
    rw [cos_sub, angle, angle, cos_arccos (by linarith [signal_pos t]) (signal_le_one ht.le),
      cos_arccos (by linarith [signal_pos u]) (signal_le_one hu), sin_arccos, sin_arccos]
    rfl
  constructor
  · rw [stationaryNoiseStep, htrig]
    field_simp [(signal_pos t).ne']
    linear_combination -signal u * x * hsq
  · rw [stationaryDataStep, htrig]
    field_simp [(noise_pos ht).ne']
    linear_combination -noise u * x * hsq

theorem negLogCos_ge_half_sq {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (π / 2)) :
    x ^ 2 / 2 ≤ -log (cos x) := by
  let D := Ico (0 : ℝ) (π / 2)
  let f := fun t : ℝ => -log (cos t) - t ^ 2 / 2
  have hpos : ∀ t ∈ D, 0 < cos t := fun t ht =>
    cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have hf : ∀ t ∈ D, HasDerivAt f (tan t - t) t := by
    intro t ht
    have hd := (((hasDerivAt_cos t).log (hpos t ht).ne').neg).sub
      (((hasDerivAt_id t).pow 2).div_const 2)
    convert hd using 1
    · rfl
    · norm_num [tan_eq_sin_div_cos]
      ring
  have hm : MonotoneOn f D :=
    monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hf y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hy' := interior_subset hy
        rw [(hf y hy').deriv]
        exact sub_nonneg.mpr (le_tan hy'.1 hy'.2))
  have h := hm (show (0 : ℝ) ∈ D from ⟨le_rfl, by positivity⟩) hx hx.1
  simpa [f, sub_nonneg] using h

/-- The product of the exact stationary-Gaussian first-order step multipliers on
any finite schedule. The angle increments may be nonuniform. -/
theorem stationaryProduct_log_bound {m : ℕ} (hm : 0 < m) (δ : Fin m → ℝ)
    (hδ : ∀ i, δ i ∈ Ico (0 : ℝ) (π / 2)) :
    (∑ i, δ i) ^ 2 / (2 * m) ≤ -log (∏ i, cos (δ i)) := by
  have hc : ∀ i, 0 < cos (δ i) := fun i =>
    cos_pos_of_mem_Ioo ⟨by linarith [(hδ i).1, pi_pos], (hδ i).2⟩
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m => (1 : ℝ)) δ
  simp at hs
  calc
    _ ≤ (∑ i, δ i ^ 2) / 2 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      nlinarith only [hs]
    _ = ∑ i, δ i ^ 2 / 2 := by simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ ∑ i, -log (cos (δ i)) := Finset.sum_le_sum fun i _ => negLogCos_ge_half_sq (hδ i)
    _ = _ := by rw [Finset.sum_neg_distrib, log_prod fun i _ => (hc i).ne']

/-- Calibrating the finite-schedule contraction with the scalar Gaussian
scale bound from equation (chi2-lecam) gives the printed DDIM coefficient. -/
theorem stationaryCount_of_gaussianScaleBound
    {m d : ℕ} (hm : 0 < m) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (δ : Fin m → ℝ) (hδ : ∀ i, δ i ∈ Ico (0 : ℝ) (π / 2))
    (hspan : (0.86 : ℝ) ≤ ∑ i, δ i)
    (hscale : (∏ i, cos (δ i))⁻¹ - 1 ≤ 61 * ε / √(d : ℝ)) :
    (0.00382 : ℝ) * √(d : ℝ) / ε ≤ m := by
  let R := ∏ i, cos (δ i)
  have hRpos : 0 < R := Finset.prod_pos fun i _ =>
    cos_pos_of_mem_Ioo ⟨by linarith [(hδ i).1, pi_pos], (hδ i).2⟩
  have hlog := stationaryProduct_log_bound hm δ hδ
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hq : (0.369 : ℝ) / m ≤ -log R := by
    apply le_trans _ hlog
    apply (div_le_div_iff₀ hm0 (by positivity)).mpr
    have hsquare : (0.86 : ℝ) ^ 2 ≤ (∑ i, δ i) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hspan _
    nlinarith only [hsquare, mul_pos hm0 (by norm_num : (0 : ℝ) < 0.0016)]
  have hdeficit : (0.369 : ℝ) / m ≤ R⁻¹ - 1 := by
    rw [← exp_log hRpos, ← exp_neg]
    have hz := add_one_le_exp (-log R)
    exact hq.trans (by linarith only [hz])
  have hds : 0 < √(d : ℝ) := sqrt_pos.2 (by exact_mod_cast hd)
  have hcross₁ := (div_le_div_iff₀ hm0 hds).mp (hdeficit.trans hscale)
  apply (div_le_iff₀ hε).mpr
  nlinarith only [hcross₁, mul_nonneg hds.le (show (0 : ℝ) ≤ 0.369 / 61 - 0.00382 by norm_num)]


private theorem cos_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let g := fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t
  have hg (y : ℝ) : HasDerivAt g (sin y - (y - y ^ 3 / 6)) y := by
    unfold g
    convert ((((hasDerivAt_const y (1 : ℝ)).sub (((hasDerivAt_id y).pow 2).div_const 2)).add
      (((hasDerivAt_id y).pow 4).div_const 24)).sub (hasDerivAt_cos y)) using 1
    · rfl
    · norm_num
      ring
  have hm : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun y _ => (hg y).continuousAt.continuousWithinAt)
      (fun y _ => (hg y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hg y).deriv]
        exact sub_nonneg.mpr (sin_ge_sub_cube (interior_subset hy)))
  have h := hm (show (0 : ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 from hx) hx
  simpa [g, sub_nonneg] using h

/-- The finite-horizon OU schedule supplies enough angle span for the printed
step-count coefficient. The estimate uses rational Taylor bounds. -/
theorem ou_angle_span {τ T : ℝ} (hτ : τ ≤ 1/4) (hT : log 40 ≤ T) :
    (0.86 : ℝ) ≤ angle T - angle τ := by
  have hsignalT : signal T ≤ 1/40 := by
    unfold signal
    rw [one_div, ← exp_log (show (0 : ℝ) < 40 by norm_num), ← exp_neg]
    exact exp_le_exp.mpr (neg_le_neg hT)
  have hT' : π / 2 - 0.0251 ≤ angle T := by
    have hc : (1/40 : ℝ) ≤ cos (π / 2 - 0.0251) := by
      rw [cos_pi_div_two_sub]
      exact (by norm_num : (1/40 : ℝ) ≤ (0.0251 : ℝ) - 0.0251 ^ 3 / 6) |>.trans
        (sin_ge_sub_cube (by norm_num))
    have h := arccos_le_arccos (hsignalT.trans hc)
    rwa [arccos_cos (by linarith [pi_gt_d2]) (by linarith [pi_pos])] at h
  have hcos : cos (0.68 : ℝ) ≤ exp (-(1/4)) := by
    have hp : (2.11474609375 : ℝ) ≤ exp (3/4) := by
      have h := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3/4 by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
      exact h
    have hprod := mul_le_mul hp exp_neg_one_gt_d9.le
      (show (0 : ℝ) ≤ 0.36787944116 by norm_num) (exp_pos _).le
    rw [← exp_add, show (3/4 : ℝ) + (-1) = -(1/4) by norm_num] at hprod
    exact (cos_le_quartic (show (0 : ℝ) ≤ 0.68 by norm_num)).trans
      ((by norm_num : (1 - (0.68 : ℝ)^2/2 + 0.68^4/24) ≤ 2.11474609375 * 0.36787944116).trans hprod)
  have hτ' : angle τ ≤ 0.68 := by
    have hs : exp (-(1/4)) ≤ signal τ := exp_le_exp.mpr (neg_le_neg hτ)
    have h := arccos_le_arccos (hcos.trans hs)
    rwa [arccos_cos (by norm_num) (by linarith [pi_gt_d2])] at h
  linarith [pi_gt_d2]

/-- Step angle increments on a descending time grid. -/
def angleIncrement (t : ℕ → ℝ) (j : ℕ) : ℝ :=
  angle (t j) - angle (t (j + 1))

theorem sum_angleIncrement (m : ℕ) (t : ℕ → ℝ) :
    (∑ i : Fin m, angleIncrement t i) = angle (t 0) - angle (t m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    unfold angleIncrement
    ring

theorem stationaryGridCount_of_gaussianScaleBound
    {m d : ℕ} (hm : 0 < m) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (hεupper : ε ≤ 1/4) (t : ℕ → ℝ)
    (hT : t 0 = log (10 * √(d : ℝ) / ε)) (hτ : t m ≤ 1/4)
    (hgrid : ∀ j < m, 0 < t (j + 1) ∧ t (j + 1) < t j)
    (hscale : (∏ j : Fin m, cos (angleIncrement t j))⁻¹ - 1 ≤
      61 * ε / √(d : ℝ)) :
    (0.00382 : ℝ) * √(d : ℝ) / ε ≤ m := by
  have hδ : ∀ j : Fin m, angleIncrement t j ∈ Ico (0 : ℝ) (π / 2) := by
    intro j
    obtain ⟨hpos, hlt⟩ := hgrid j j.isLt
    refine ⟨sub_nonneg.mpr (angle_antitone_signal hpos.le hlt).le, ?_⟩
    exact lt_of_le_of_lt (sub_le_self _ (arccos_nonneg _)) (angle_mem (t j)).2
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsqrt : 1 ≤ √(d : ℝ) := by simpa using sqrt_le_sqrt hd'
  have ht0 : log 40 ≤ t 0 := by
    rw [hT]
    apply log_le_log (by norm_num)
    apply (le_div_iff₀ hε).mpr
    linarith
  refine stationaryCount_of_gaussianScaleBound hm hd hε _ hδ ?_ hscale
  rw [sum_angleIncrement]
  exact ou_angle_span hτ ht0

end InfoTheory.PaperProofs.SharpComplexityPurePfOde
