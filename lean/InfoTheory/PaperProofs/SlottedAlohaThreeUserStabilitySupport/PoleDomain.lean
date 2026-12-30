import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PoleFree

/-! The pole of the actual kernel expression cannot lie in the admissible
outer band. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

variable {P : Params3}

private lemma arrivalPGF_ofReal (law : ArrivalLaw) (lam z : ℝ) :
    arrivalPGF law lam (z : ℂ) = (arrivalPGFReal law lam z : ℂ) := by
  cases law <;> unfold arrivalPGF arrivalPGFReal <;> push_cast <;> rfl

private lemma real_kernel_dual_quadratic (law : ArrivalLaw) {x y : ℝ} (hy : y ≠ 0)
    (hphi3 : arrivalPGFReal law P.lam3 y ≠ 0)
    (hR : (arrivalPGFReal law P.lam2 x * arrivalPGFReal law P.lam3 y)⁻¹ =
      1 + P.s2 * (x⁻¹ - 1) + P.s3 * (y⁻¹ - 1)) :
    P.coeffAy law x * y ^ 2 + P.coeffBy law x * y + P.coeffCy law x = 0 := by
  cases law
  · have hbalance : (arrivalPGFReal .bernoulli P.lam2 x)⁻¹ =
        arrivalPGFReal .bernoulli P.lam3 y *
          (1 + P.s2 * (x⁻¹ - 1) + P.s3 * (y⁻¹ - 1)) := by
      rw [← hR, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hphi3, one_mul]
    unfold coeffAy coeffBy coeffCy coeffA coeffB coeffC
    change P.lam3 * (1 - P.s3 + P.s2 * (x⁻¹ - 1)) * y ^ 2 +
      ((1 - P.lam3) * (1 - P.s3 + P.s2 * (x⁻¹ - 1)) + P.lam3 * P.s3 -
        (arrivalPGFReal .bernoulli P.lam2 x)⁻¹) * y + (1 - P.lam3) * P.s3 = 0
    unfold arrivalPGFReal at hbalance
    have hmul : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
    unfold arrivalPGFReal
    linear_combination -y * hbalance - P.s3 * (1 - P.lam3 + P.lam3 * y) * hmul
  · simp only [arrivalPGFReal, mul_inv_rev, inv_inv] at hR
    unfold coeffAy coeffBy coeffCy coeffA coeffB coeffC
    change P.lam3 * (1 + P.lam2 * (1 - x)) * y ^ 2 +
      (1 - P.s3 + P.s2 * (x⁻¹ - 1) -
        (1 + P.lam3) * (1 + P.lam2 * (1 - x))) * y + P.s3 = 0
    have hmul : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
    linear_combination -y * hR - P.s3 * hmul

/-- Assuming the real endpoints of the analytic band, any solution of the
uncleared kernel and pole equations in the outer band contradicts the unit
disk bound on the continued root. -/
theorem lemma2_no_complex_pole_in_band (hB1 : P.Branch1) (law : ArrivalLaw)
    {x y : ℂ} {x1 : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x ≠ 1)
    (hxnorm : 1 ≤ ‖x‖) (hynorm : ‖y‖ < 1) (hband : x.re ∈ Set.Ico x1 (P.xEq law))
    (hphi2_x1 : law = .bernoulli → 0 < arrivalPGFReal .bernoulli P.lam2 x1)
    (hpgf : arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 y ≠ 0)
    (hR : kernelR P law x y = 0)
    (hpole : (P.c : ℂ) * (x⁻¹ - 1) = (P.s3 : ℂ) * (y⁻¹ - 1)) : False := by
  have hreal := P.lemma2_pole_coordinates_real hB1 law hx hy hpgf hR hpole
  have hxr : (x.re : ℂ) = x := Complex.ext (by simp) (by simpa using hreal.1.symm)
  have hyr : (y.re : ℂ) = y := Complex.ext (by simp) (by simpa using hreal.2.symm)
  have hlin := (P.pole_eq_p3_indep _ _).mp hpole
  have hsum := (P.pole_sum_eq _ _ hlin).2
  have hR_prod :
      (arrivalPGFReal law P.lam2 x.re * arrivalPGFReal law P.lam3 y.re) ≠ 0 := by
    rw [← hxr, ← hyr, arrivalPGF_ofReal, arrivalPGF_ofReal, ← Complex.ofReal_mul] at hpgf
    exact_mod_cast hpgf
  have hk :
      (arrivalPGFReal law P.lam2 x.re * arrivalPGFReal law P.lam3 y.re)⁻¹ =
        1 + P.s2 * (x.re⁻¹ - 1) + P.s3 * (y.re⁻¹ - 1) := by
    unfold kernelR at hR
    rw [← hxr, ← hyr, arrivalPGF_ofReal, arrivalPGF_ofReal] at hR
    have h : (((arrivalPGFReal law P.lam2 x.re * arrivalPGFReal law P.lam3 y.re)⁻¹ :
        ℝ) : ℂ) = ((1 + P.s2 * (x.re⁻¹ - 1) + P.s3 * (y.re⁻¹ - 1) : ℝ) : ℂ) := by
      push_cast
      linear_combination hR
    exact_mod_cast h
  have hk_prod :
      arrivalPGFReal law P.lam2 x.re * arrivalPGFReal law P.lam3 y.re *
        (1 + P.q1 * P.p2 * (x.re⁻¹ - 1)) = 1 := by
    have hs :
        P.s2 * (x.re⁻¹ - 1) + P.s3 * (y.re⁻¹ - 1) = P.q1 * P.p2 * (x.re⁻¹ - 1) := by
      rw [← hxr, ← hyr] at hsum
      exact_mod_cast hsum
    rw [show 1 + P.q1 * P.p2 * (x.re⁻¹ - 1) =
      (arrivalPGFReal law P.lam2 x.re * arrivalPGFReal law P.lam3 y.re)⁻¹ by
        linear_combination -hk - hs]
    exact mul_inv_cancel₀ hR_prod
  rw [← hxr] at hx hx1 hxnorm
  rw [← hyr] at hy hynorm
  rw [Complex.norm_real, Real.norm_eq_abs] at hxnorm hynorm
  have hy_real : y.re ≠ 0 := by exact_mod_cast hy
  have hlin_real : P.p2 * (x.re⁻¹ - 1) = (1 - P.p2) * (y.re⁻¹ - 1) := by
    rw [← hxr, ← hyr] at hlin
    exact_mod_cast hlin
  have hdual := real_kernel_dual_quadratic law hy_real (right_ne_zero_of_mul hR_prod) hk
  have hout := P.lemma2_no_real_pole_in_domain hB1 law
    (by exact_mod_cast hx) hy_real hynorm hxnorm (by exact_mod_cast hx1)
    hphi2_x1 hlin_real hk_prod hdual
  exact hout.elim hband.1.not_gt hband.2.not_ge

end

open Lean Elab Command in
run_cmd do
  let n := ``lemma2_no_complex_pole_in_band
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
