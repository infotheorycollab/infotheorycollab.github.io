import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BranchTransfer

/-! Local Taylor coefficients under scalar dilation, without global differentiability assumptions. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Gevrey Filter
open scoped Topology

variable {f g : ℂ → ℂ} {s z : ℂ}

theorem local_dilate (h : AnalyticAt ℂ f (s*z)) (m : ℕ) :
    iteratedDeriv m (fun x => f (s*x)) z = s^m * iteratedDeriv m f (s*z) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    have he : iteratedDeriv m (fun x => f (s*x)) =ᶠ[𝓝 z]
        (fun x => s^m*iteratedDeriv m f (s*x)) := by
      have hc : ContinuousAt (fun x => s*x) z := by fun_prop
      filter_upwards [hc.eventually h.eventually_analyticAt] with x hx
      exact ih hx
    have hh : AnalyticAt ℂ (iteratedDeriv m f) (s*z) := by
      rw [iteratedDeriv_eq_iterate]
      exact h.iterated_deriv _
    have hd := (hasDerivAt_id' z).const_mul s
    have hs := (hh.differentiableAt.hasDerivAt.comp z hd).const_mul (s^m)
    rw [iteratedDeriv_succ,iteratedDeriv_succ,he.deriv_eq]
    refine hs.deriv.trans ?_
    simp only [pow_succ]
    ring

theorem signed_dilate {u v : ℝ} (hu : 0 < u) (hf : AnalyticAt ℂ f 0)
    (he : (fun z : ℂ => f ((u:ℂ)*z)) =ᶠ[𝓝 0] (fun z => (v:ℂ)*g z)) (m : ℕ) :
    signedCoeff f m = (v * (u⁻¹)^m) * signedCoeff g m := by
  have hh := he.iteratedDeriv_eq m
  rw [local_dilate (s:=(u:ℂ)) (z:=0) (by simpa using hf : AnalyticAt ℂ f ((u:ℂ)*0)),mul_zero] at hh
  change _ = iteratedDeriv m ((v:ℂ) • g) 0 at hh
  rw [iteratedDeriv_const_smul_field,smul_eq_mul] at hh
  have hz : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have ht : coefficient f m * (-1:ℂ)^m =
      ((v * (u⁻¹)^m:ℝ):ℂ) * (coefficient g m * (-1:ℂ)^m) := by
    unfold coefficient
    push_cast
    apply mul_left_cancel₀ (pow_ne_zero m hz)
    calc
      _ = (m.factorial:ℂ)⁻¹ * ((u:ℂ)^m * iteratedDeriv m f 0) * (-1)^m := by ring
      _ = _ := by rw [hh,inv_pow]; field_simp
  rw [signedCoeff,ht,signedCoeff]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

open Lean in
run_cmd do
  for nm in #[``local_dilate,``signed_dilate] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
