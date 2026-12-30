import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierRapidDiskWeight
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierCanonicalDiskPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Lean.Util.CollectAxioms

/-! The smooth disk chart is an explicit Kellogg–Warschawski input.
The normalized canonical weight on the symmetric domain is constructed
from the Fourier series of the odd boundary phase. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Metric Set
open scoped ContDiff

/-- Smooth closed-disk coordinates supplied by the cited boundary
regularity theorem, with the comparison points allowed on the frontier. -/
structure SymmetricSmoothBarrierChart (Ω : Set ℂ) where
  toDomain : ℂ → ℂ
  fromDomain : ℂ → ℂ
  toDomain_holomorphic : DifferentiableOn ℂ toDomain (ball 0 1)
  fromDomain_holomorphic : DifferentiableOn ℂ fromDomain Ω
  toDomain_smooth : ContDiffOn ℝ ∞ toDomain (closedBall 0 1)
  fromDomain_smooth : ContDiffOn ℝ ∞ fromDomain (closure Ω)
  toDomain_open : MapsTo toDomain (ball 0 1) Ω
  fromDomain_open : MapsTo fromDomain Ω (ball 0 1)
  fromDomain_closed : MapsTo fromDomain (closure Ω) (closedBall 0 1)
  toDomain_frontier : MapsTo toDomain (sphere 0 1) (frontier Ω)
  fromDomain_frontier : MapsTo fromDomain (frontier Ω) (sphere 0 1)
  left_inverse : LeftInvOn fromDomain toDomain (closedBall 0 1)
  right_inverse : RightInvOn fromDomain toDomain (closure Ω)
  conjugate_toDomain : ∀ z ∈ closedBall (0 : ℂ) 1,
    toDomain (starRingEnd ℂ z) = starRingEnd ℂ (toDomain z)

theorem SymmetricSmoothBarrierChart.toDomain_real {Ω : Set ℂ}
    (C : SymmetricSmoothBarrierChart Ω) {t : ℝ} (ht : (t : ℂ) ∈ closedBall 0 1) :
    (C.toDomain (t : ℂ)).im = 0 := by
  have he := congrArg Complex.im (C.conjugate_toDomain _ ht)
  simp only [Complex.conj_ofReal, Complex.conj_im] at he
  linarith

theorem SymmetricSmoothBarrierChart.fromDomain_real {Ω : Set ℂ}
    (C : SymmetricSmoothBarrierChart Ω) {t : ℝ} (ht : (t : ℂ) ∈ closure Ω) :
    (C.fromDomain (t : ℂ)).im = 0 := by
  let z := C.fromDomain (t : ℂ)
  have hz : z ∈ closedBall (0 : ℂ) 1 := C.fromDomain_closed ht
  have hc : starRingEnd ℂ z ∈ closedBall (0 : ℂ) 1 := by
    simpa only [mem_closedBall_zero_iff, Complex.norm_conj] using hz
  have he : C.toDomain (starRingEnd ℂ z) = C.toDomain z := by
    rw [C.conjugate_toDomain z hz]
    change starRingEnd ℂ (C.toDomain (C.fromDomain (t : ℂ))) = _
    rw [C.right_inverse ht, Complex.conj_ofReal]
  have hi := congrArg Complex.im (C.left_inverse.injOn hc hz he)
  simp only [Complex.conj_im] at hi
  exact neg_eq_self.mp hi

/-- The canonical weight of the printed symmetric oblique barrier,
constructed with the exact phase and normalized at one. -/
theorem symmetric_smooth_barrier_weight {Ω : Set ℂ}
    (C : SymmetricSmoothBarrierChart Ω) (h1 : (1 : ℂ) ∈ closure Ω) (p : ℝ) (κ : ℂ → ℝ)
    (hκodd : ∀ z ∈ frontier Ω, κ (starRingEnd ℂ z) = -κ z)
    (hκsmooth : ContDiff ℝ ∞ (fun t : ℝ => κ (C.toDomain (fourier 1 (t : AddCircle (1 : ℝ)))))) :
    ∃ W : ℂ → ℂ,
      DifferentiableOn ℂ W Ω ∧ ContDiffOn ℝ ∞ W (closure Ω) ∧
      (∀ z ∈ closure Ω, W z ≠ 0) ∧ W 1 = 1 ∧
      (∀ t : ℝ, (t : ℂ) ∈ closure Ω → (W (t : ℂ)).im = 0 ∧ 0 < (W (t : ℂ)).re) ∧
      (∀ z ∈ frontier Ω, Complex.arg (W z) = Real.arctan ((2*p-1)*κ z)) ∧
      (∀ z ∈ frontier Ω, ∃ scale : ℝ, 0 < scale ∧
        W z = (scale : ℂ) * (1 + (((2*p-1)*κ z : ℝ) : ℂ) * I)) := by
  let β : ℂ → ℝ := fun w => Real.arctan ((2*p-1)*κ (C.toDomain w))
  have hodd (w : ℂ) (hw : ‖w‖ = 1) : β (starRingEnd ℂ w) = -β w := by
    have hws : w ∈ sphere (0 : ℂ) 1 := by simpa only [mem_sphere, dist_zero_right] using hw
    change Real.arctan ((2*p-1)*κ (C.toDomain (starRingEnd ℂ w))) = _
    rw [C.conjugate_toDomain w (sphere_subset_closedBall hws),
      hκodd _ (C.toDomain_frontier hws), mul_neg, Real.arctan_neg]
  have hsmooth : ContDiff ℝ ∞ (fun t : ℝ => (β (fourier 1 (t : AddCircle (1 : ℝ))) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_arctan.comp (contDiff_const.mul hκsmooth))
  let g := C.fromDomain
  let r := (g 1).re
  obtain ⟨w, hwc, hwd, hwn, hwr, hwrP, hwb, hwa⟩ :=
    disk_barrier_weight_of_cinfty_phase β hodd hsmooth r
  let W := fun z : ℂ => w (g z)
  have hgReal (t : ℝ) (ht : (t : ℂ) ∈ closure Ω) : g t = ((g t).re : ℂ) :=
    Complex.ext (by simp) (by simpa using C.fromDomain_real ht)
  have hg1 : g 1 = (r : ℂ) := by simpa only [r, ofReal_one] using hgReal 1 (by simpa using h1)
  have hphase (z : ℂ) (hz : z ∈ frontier Ω) : β (g z) = Real.arctan ((2*p-1)*κ z) := by
    change Real.arctan ((2*p-1)*κ (C.toDomain (C.fromDomain z))) = _
    rw [C.right_inverse (frontier_subset_closure hz)]
  have hfreq (z : ℂ) (hz : z ∈ frontier Ω) : ‖g z‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using C.fromDomain_frontier hz
  refine ⟨W, hwd.comp C.fromDomain_holomorphic C.fromDomain_open,
    hwc.comp C.fromDomain_smooth C.fromDomain_closed, fun z _ => hwn (g z),
    (congrArg w hg1).trans hwr, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨scale, hscale, hs⟩ := hwrP (g t).re
    have hW : W t = (scale : ℂ) := (congrArg w (hgReal t ht)).trans hs
    simp [hW, hscale]
  · intro z hz
    have hRange : β (g z) ∈ Ioc (-Real.pi) Real.pi := by
      rw [hphase z hz]
      have hlo := Real.neg_pi_div_two_lt_arctan ((2*p-1)*κ z)
      have hhi := Real.arctan_lt_pi_div_two ((2*p-1)*κ z)
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact (hwa _ (hfreq z hz) hRange).trans (hphase z hz)
  · intro z hz
    let c : ℂ := 1 + (((2*p-1)*κ z : ℝ) : ℂ) * I
    have hc : 0 < c.re := by simp [c, Complex.mul_re]
    have hArg : Complex.arg c = Real.arctan ((2*p-1)*κ z) := by
      rw [barrier_arg_of_positive_real_part hc]
      simp [c, Complex.mul_re, Complex.mul_im]
    have hc0 : c ≠ 0 := by
      intro he
      simp [he] at hc
    have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have hexp : Complex.exp ((Complex.arg c : ℂ)*I) = c/(‖c‖ : ℂ) :=
      (eq_div_iff (ofReal_ne_zero.mpr hn.ne')).2
        (by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I c)
    obtain ⟨s,hs,hsw⟩ := hwb _ (hfreq z hz)
    refine ⟨s/‖c‖, div_pos hs hn, ?_⟩
    change w (g z) = ((s/‖c‖ : ℝ) : ℂ)*c
    rw [hsw, hphase z hz, ← hArg, hexp, ofReal_div]
    ring

open Lean Elab Command in
run_cmd do
  for n in [``SymmetricSmoothBarrierChart, ``SymmetricSmoothBarrierChart.toDomain_real,
      ``SymmetricSmoothBarrierChart.fromDomain_real, ``symmetric_smooth_barrier_weight] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
