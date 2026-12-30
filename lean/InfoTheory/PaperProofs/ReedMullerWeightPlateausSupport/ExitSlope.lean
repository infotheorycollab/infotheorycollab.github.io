import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Lean.Util.CollectAxioms

/-! Scalar estimates for extracting a polynomial erasure-decay bound from
the symmetric specialization of Talagrand's variance inequality. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set
open scoped Topology

noncomputable def exitSlopeConstant (K : ℝ) : ℝ := min (1 / 2) (1 / (8 * K))

theorem exitSlopeConstant_pos {K : ℝ} (hK : 0 < K) :
    0 < exitSlopeConstant K := by
  unfold exitSlopeConstant
  positivity

/-- The two total-influence regimes in the EXIT-curve argument. The
constant `2 * K` is obtained from the biased variance inequality using
`u * log (2 / u) ≤ 2` for `u = p * (1 - p)`. -/
theorem symmetric_influence_slope {K M I h : ℝ}
    (hK : 0 < K) (hM : 1 ≤ M) (hI : 0 < I) (_hIM : I ≤ M)
    (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (htar : h * (1 - h) * (1 + Real.log (M / I) / 2) ≤ 2 * K * I) :
    (exitSlopeConstant K * Real.log M) * (h * (1 - h)) ≤ I := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hv : 0 ≤ h * (1 - h) := mul_nonneg hh (sub_nonneg.mpr hh1)
  have hv1 : h * (1 - h) ≤ 1 := by nlinarith [sq_nonneg h]
  have hlog : 0 ≤ Real.log M := Real.log_nonneg hM
  have hc : 0 < exitSlopeConstant K := exitSlopeConstant_pos hK
  by_cases hlarge : Real.sqrt M ≤ I
  · have hs : 0 < Real.sqrt M := Real.sqrt_pos.2 hMpos
    have hls := Real.log_le_sub_one_of_pos hs
    have hlogeq : Real.log M = 2 * Real.log (Real.sqrt M) := by
      rw [Real.log_sqrt hMpos.le]; ring
    have hbound : exitSlopeConstant K * Real.log M ≤ Real.sqrt M := by
      calc
        exitSlopeConstant K * Real.log M ≤ (1 / 2) * Real.log M :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hlog
        _ ≤ Real.sqrt M := by linarith
    calc
      _ ≤ (exitSlopeConstant K * Real.log M) * 1 :=
        mul_le_mul_of_nonneg_left hv1 (mul_nonneg hc.le hlog)
      _ ≤ I := by simpa only [mul_one] using hbound.trans hlarge
  · have hs : 0 < Real.sqrt M := Real.sqrt_pos.2 hMpos
    have hlogeq : Real.log M = 2 * Real.log (Real.sqrt M) := by
      rw [Real.log_sqrt hMpos.le]; ring
    have hsmall := (Real.log_le_log hI (le_of_not_ge hlarge))
    have hden : Real.log M / 4 ≤ 1 + Real.log (M / I) / 2 := by
      rw [Real.log_div hMpos.ne' hI.ne']
      linarith
    have hu := (mul_le_mul_of_nonneg_left hden hv).trans htar
    have hcl : exitSlopeConstant K * (8 * K) ≤ 1 := by
      apply (le_div_iff₀ (by positivity : 0 < 8 * K)).mp
      exact min_le_right _ _
    have h1 : Real.log M * (h * (1 - h)) ≤ 8 * K * I := by linarith only [hu]
    calc
      _ = exitSlopeConstant K * (Real.log M * (h * (1 - h))) := by ring
      _ ≤ exitSlopeConstant K * (8 * K * I) := mul_le_mul_of_nonneg_left h1 hc.le
      _ = (exitSlopeConstant K * (8 * K)) * I := by ring
      _ ≤ I := by simpa using mul_le_mul_of_nonneg_right hcl hI.le

/-- Integrating a relative lower bound on the derivative, including the
case when the value at the left endpoint is zero. -/
theorem exit_exp_decay {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hs : ∀ x ∈ Icc a b, c * f x ≤ deriv f x) :
    f a ≤ f b * Real.exp (-(c * (b - a))) := by
  let g := fun x : ℝ => Real.exp (-(c * x)) * f x
  have hg (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt g (Real.exp (-(c * x)) * (deriv f x - c * f x)) x := by
    have he := (((hasDerivAt_id x).const_mul c).neg.exp).mul (hf x hx).hasDerivAt
    convert he using 1
    · rfl
    · simp only [Pi.neg_apply, id_eq, mul_one]
      ring
  have hmono : MonotoneOn g (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => (hg x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hg x (interior_subset hx)).deriv]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hs x (interior_subset hx)))
  have hp := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp [g] at hp
  have hdiv : f a ≤ Real.exp (-(c*b)) * f b / Real.exp (-(c*a)) :=
    (le_div_iff₀ (Real.exp_pos (-(c*a)))).2 (by rwa [mul_comm (f a)])
  calc
    f a ≤ Real.exp (-(c*b)) * f b / Real.exp (-(c*a)) := hdiv
    _ = f b * (Real.exp (-(c*b)) / Real.exp (-(c*a))) := by ring
    _ = f b * Real.exp (-(c*(b-a))) := by
      rw [← Real.exp_sub, show -(c*b) - -(c*a) = -(c*(b-a)) by ring]

/-- Finite analytic step from the symmetric derivative bound and a
nontrivial upper bound on the EXIT curve to polynomial decay. -/
theorem exit_power_decay {h : ℝ → ℝ} {a b M c η : ℝ} (hab : a ≤ b) (hM : 1 ≤ M)
    (hc : 0 ≤ c) (hη : 0 ≤ η) (_hη1 : η ≤ 1)
    (hf : ∀ p ∈ Icc a b, DifferentiableAt ℝ h p)
    (hrange : ∀ p ∈ Icc a b, h p ∈ Icc 0 (1 - η))
    (hs : ∀ p ∈ Icc a b, (c * Real.log M) * (h p * (1-h p)) ≤ deriv h p) :
    h a ≤ M ^ (-(c * η * (b-a))) := by
  have hp (p : ℝ) (hpm : p ∈ Icc a b) : (c * Real.log M * η) * h p ≤ deriv h p := by
    have hh := hrange p hpm
    have h1 : η ≤ 1 - h p := by linarith [hh.2]
    calc
      _ = (c * Real.log M) * (h p * η) := by ring
      _ ≤ (c * Real.log M) * (h p * (1-h p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hh.1)
          (mul_nonneg hc (Real.log_nonneg hM))
      _ ≤ _ := hs p hpm
  have hdec := exit_exp_decay hab hf hp
  calc
    _ ≤ h b * Real.exp (-(c * Real.log M * η * (b-a))) := hdec
    _ ≤ 1 * Real.exp (-(c * Real.log M * η * (b-a))) :=
      mul_le_mul_of_nonneg_right (by linarith [(hrange b ⟨hab, le_rfl⟩).2]) (Real.exp_pos _).le
    _ = M ^ (-(c * η * (b-a))) := by
      rw [one_mul, Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hM)]
      congr 1
      ring

open Lean in
run_cmd do
  for name in #[``exitSlopeConstant_pos, ``symmetric_influence_slope,
      ``exit_exp_decay, ``exit_power_decay] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
