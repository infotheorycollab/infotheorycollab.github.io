import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BranchFactor
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LocalScaling

/-! Pass a factorization at a negative zero to signed coefficients of the original unscaled information contribution. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Gevrey Filter
open scoped Topology

def weighted (G F : ℂ → ℂ) (v : ℝ) := fun z => G z * ((v:ℂ)*F z*Complex.log (F z))

theorem log_split {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    Complex.log (x*y) = Complex.log x + Complex.log y := by
  have hu := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hx))
  have hv := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hy))
  apply (Complex.log_mul_eq_add_log_iff _ _).mpr
  · exact ⟨by linarith,by linarith⟩
  · intro h
    simp [h] at hx
  intro h
  simp [h] at hy

variable {G F H : ℂ → ℂ} {c s : ℝ}

theorem scaled_branch (h : NearUnit H) (ha : NearScale (fun z => G (s*z)) c)
    (hs : 0 < s) (hg : AnalyticAt ℂ G 0) (hf : AnalyticAt ℂ F 0)
    (he : (fun z : ℂ => F (s*z)) =ᶠ[𝓝 0] (fun z => (z+1)*H z)) (v : ℝ) :
    ∃ M L : ℂ → ℂ, DiskBound M 2 (capFactor c) ∧ DiskBound L 2 (capFactor c) ∧
      c/2 ≤ (M (-1)).re ∧ ∀ m,
      signedCoeff (weighted G F v) m = (v*(s⁻¹)^m) * signedCoeff (M*branch+L) m := by
  let R := fun z : ℂ => G (s*z)
  obtain ⟨hm,hl,hp⟩ := ha.bounds h
  refine ⟨R*H,background R H,hm,hl,hp,fun m => ?_⟩
  have hz : F 0 = 1 := by simpa [h.value] using he.self_of_nhds
  have hw : AnalyticAt ℂ (weighted G F v) 0 :=
    hg.mul ((analyticAt_const.mul hf).mul (hf.clog (by simp [hz])))
  refine signed_dilate hs hw ?_ m
  have hn : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hn,he] with z hz' hg'
  have hx : 0 < (z+1).re := by
    rw [Complex.add_re,Complex.one_re]
    linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
  have hy : 0 < (H z).re :=
    lt_of_lt_of_le (by norm_num) (h.control z (show ‖z‖ ≤ 2 by linarith)).2
  simp only [weighted,hg',log_split hx hy,Pi.add_apply,Pi.mul_apply,branch,background,R]
  ring

open Lean in
run_cmd do
  for nm in #[``log_split,``scaled_branch] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
