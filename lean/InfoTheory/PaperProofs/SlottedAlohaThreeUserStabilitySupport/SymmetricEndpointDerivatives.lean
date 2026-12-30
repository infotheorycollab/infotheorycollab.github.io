import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricBarrierEndpoints
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Lean.Util.CollectAxioms

/-! The exact real-axis transversality of the symmetric ALOHA kernel
at the two contour endpoints. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable def reciprocalArrivalNormSq (law : SymmetricArrivalLaw) (lam X Y : ℝ) : ℝ :=
  match law with
  | .poisson => Real.exp (2*lam*(1-X))
  | .bernoulli => ((1-lam+lam*X)^2+lam^2*Y^2)⁻¹
  | .geometric => (1+lam*(1-X))^2+lam^2*Y^2

noncomputable def symmetricKernelContour (law : SymmetricArrivalLaw) (lam s X Y : ℝ) : ℝ :=
  (X^2+Y^2)*(reciprocalArrivalNormSq law lam X Y-1)-2*s*(X-X^2-Y^2)

private theorem contour_axis_arrival (law : SymmetricArrivalLaw) {lam : ℝ} (hl : lam < 1) :
    let J := fun x : ℝ => reciprocalArrivalNormSq law lam x 0
    J 1=1 ∧ DifferentiableAt ℝ J 0 ∧ HasDerivAt J (-2*lam) 1 := by
  have hdel (x : ℝ) : HasDerivAt (fun t : ℝ => 1-t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hlin (x : ℝ) : HasDerivAt (fun t : ℝ => 1-lam+lam*t) lam x := by
    simpa using ((hasDerivAt_id x).const_mul lam).const_add (1-lam)
  have hgeom (x : ℝ) : HasDerivAt (fun t : ℝ => 1+lam*(1-t)) (-lam) x := by
    simpa using ((hdel x).const_mul lam).const_add (1 : ℝ)
  cases law
  · dsimp only [reciprocalArrivalNormSq]
    refine ⟨by simp, ?_, ?_⟩
    · exact (((hdel 0).const_mul (2*lam)).exp).differentiableAt
    · simpa using (((hdel 1).const_mul (2*lam)).exp)
  · simp only [reciprocalArrivalNormSq, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    refine ⟨by ring_nf, ?_, ?_⟩
    · apply ((hlin 0).pow 2).differentiableAt.inv
      have h0 : 1-lam ≠ 0 := (sub_pos.mpr hl).ne'
      simpa using pow_ne_zero 2 h0
    · have h0 : (1-lam+lam*(1 : ℝ))^2 ≠ 0 := by
        have he : 1-lam+lam*(1 : ℝ) = 1 := by ring
        simp [he]
      convert ((hlin 1).pow 2).inv h0 using 1
      have he : 1-lam+lam*(1 : ℝ) = 1 := by ring
      norm_num [Pi.pow_apply,he]
  · simp only [reciprocalArrivalNormSq, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    refine ⟨by simp, ((hgeom 0).pow 2).differentiableAt, ?_⟩
    convert (hgeom 1).pow 2 using 1
    norm_num [Pi.pow_apply]


/-- The symmetric kernel meets the real axis transversally at zero and
one. The endpoint partial derivatives in the real direction have the
two printed opposite signs under strict stability. -/
theorem symmetric_contour_endpoint_real_derivative (law : SymmetricArrivalLaw) {lam s : ℝ}
    (hl : lam < 1) :
    HasDerivAt (fun x => symmetricKernelContour law lam s x 0) (-2*s) 0 ∧
    HasDerivAt (fun x => symmetricKernelContour law lam s x 0) (2*(s-lam)) 1 := by
  obtain ⟨hval,hzero,hone⟩ := contour_axis_arrival law hl
  let J := fun x : ℝ => reciprocalArrivalNormSq law lam x 0
  have hF : (fun x => symmetricKernelContour law lam s x 0) =
      fun x => x^2*(J x-1)-2*s*(x-x^2) := by
    funext x
    simp [symmetricKernelContour,J]
  rw [hF]
  have hF_at (x J' : ℝ) (hJ : HasDerivAt J J' x) :
      HasDerivAt (fun x => x^2*(J x-1)-2*s*(x-x^2))
        ((2*x)*(J x-1)+x^2*J'-2*s*(1-2*x)) x := by
    have hx := hasDerivAt_id x
    have hD := ((hx.pow 2).mul (hJ.sub_const 1)).sub ((hx.sub (hx.pow 2)).const_mul (2*s))
    convert hD using 1
    · funext t
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    · simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  refine ⟨?_,?_⟩
  · simpa using hF_at 0 (deriv J 0) hzero.hasDerivAt
  · have hh := hF_at 1 (-2*lam) hone
    change J 1=1 at hval
    convert hh using 1
    rw [hval]
    ring

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_contour_endpoint_real_derivative
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
