import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierDiskAutomorphism
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierHolomorphicRoot
import Lean.Util.CollectAxioms

/-! An omitted disk value lets us use a holomorphic square root to
increase the derivative of a normalized injection. -/

open Complex Filter Metric Set
open scoped Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private theorem shift_derivative_at_center {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) :
    HasDerivAt (barrierDiskShift b) (1 / ((1-‖b‖^2 : ℝ) : ℂ)) b := by
  have h := barrier_disk_shift_hasDerivAt hb hb
  have he : (starRingEnd ℂ b)*b = ((‖b‖^2 : ℝ) : ℂ) := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hp : 0 < 1-‖b‖^2 := by
    have hb' := mem_ball_zero_iff.mp hb
    nlinarith only [hb', norm_nonneg b, mul_nonneg (norm_nonneg b) (sub_nonneg.mpr hb'.le)]
  rw [he, ← Complex.ofReal_one, ← Complex.ofReal_sub] at h
  convert h using 1
  have hn : ((1-‖b‖^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp [hn]

theorem barrier_increase_disk_derivative {Ω : Set ℂ} (ho : IsOpen Ω)
    (hs : IsSimplyConnected Ω) {a : ℂ} (ha : a ∈ Ω)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hmap : MapsTo f Ω (ball 0 1))
    (hinj : InjOn f Ω) (hfa : f a = 0) (hderiv : deriv f a ≠ 0)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (homit : ∀ x ∈ Ω, f x ≠ w) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g Ω ∧ MapsTo g Ω (ball 0 1) ∧
      InjOn g Ω ∧ g a = 0 ∧ ‖deriv f a‖ < ‖deriv g a‖ := by
  let k := barrierDiskShift w ∘ f
  have hKmap : MapsTo k Ω (ball 0 1) := (barrier_disk_shift_mapsTo hw).1.comp hmap
  have hKinj : InjOn k Ω := (barrier_disk_shift_injOn hw).comp hinj hmap
  have hKd : DifferentiableOn ℂ k Ω := (barrier_disk_shift_differentiable hw).comp hf hmap
  have hKne : ∀ z ∈ Ω, k z ≠ 0 := by
    intro z hz h
    have he : barrierDiskShift w (f z) = barrierDiskShift w w :=
      h.trans (barrier_disk_shift_mapsTo hw).2.symm
    exact homit z hz (barrier_disk_shift_injOn hw (hmap hz) hw he)
  obtain ⟨j,hjd,hje⟩ := barrier_holomorphic_square_root ho hs ha hKd hKne
  have hJmap : MapsTo j Ω (ball 0 1) := by
    intro x hx
    have he := congrArg norm (hje x hx)
    rw [norm_pow] at he
    have hd := mem_ball_zero_iff.mp (hKmap hx)
    apply mem_ball_zero_iff.mpr
    by_contra! hh
    norm_num at hh
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hh 2
    nlinarith only [he,hd,hp]
  have hJinj : InjOn j Ω := by
    intro x hx y hy he
    apply hKinj hx hy
    rw [← hje x hx,← hje y hy,he]
  let b := j a
  let g := barrierDiskShift b ∘ j
  have hb := hJmap ha
  have hWne : w ≠ 0 := by simpa only [hfa, ne_comm] using homit a ha
  have hbsq : b^2 = -w := by
    change (j a)^2 = -w
    rw [hje a ha]
    simp [k,barrierDiskShift,hfa]
  have hB : ‖b‖^2 = ‖w‖ := by
    simpa only [norm_pow,norm_neg] using congrArg norm hbsq
  have hb0 : b ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0)] at hbsq
    exact hWne (by simpa using hbsq.symm)
  have hd₀ := (hf.differentiableAt (ho.mem_nhds ha)).hasDerivAt
  have hd₁ : HasDerivAt (barrierDiskShift w) (1-(starRingEnd ℂ w)*w) 0 := by
    simpa using barrier_disk_shift_hasDerivAt hw (mem_ball_self (zero_lt_one : (0 : ℝ) < 1))
  have hkderiv : HasDerivAt k ((1-(starRingEnd ℂ w)*w)*deriv f a) a := by
    simpa only [k] using (hfa ▸ hd₁ : HasDerivAt (barrierDiskShift w) _ (f a)).comp a hd₀
  have hjDeriv := (hjd.differentiableAt (ho.mem_nhds ha)).hasDerivAt
  have hMem : ∀ᶠ x in 𝓝 a, x ∈ Ω := ho.mem_nhds ha
  have hpoint : (fun z => (j z)^2) =ᶠ[𝓝 a] k := hMem.mono fun x hx => hje x hx
  have heq : 2*b*deriv j a = (1-(starRingEnd ℂ w)*w)*deriv f a := by
    have hp := (hjDeriv.pow 2).congr_of_eventuallyEq hpoint.symm
    simpa [b] using hp.unique hkderiv
  have hgd : HasDerivAt g ((1 / ((1-‖b‖^2 : ℝ) : ℂ))*deriv j a) a :=
    (shift_derivative_at_center hb).comp a hjDeriv
  have hw_norm : 0 < 1-‖w‖^2 := by
    have hw' := mem_ball_zero_iff.mp hw
    nlinarith only [hw', norm_nonneg w, mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hw'.le)]
  have hb_norm : 0 < 1-‖b‖^2 := by rwa [hB,sub_pos,← mem_ball_zero_iff]
  have hstar : (starRingEnd ℂ w)*w = ((‖w‖^2 : ℝ) : ℂ) := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hn := congrArg norm heq
  rw [hstar, ← Complex.ofReal_one, ← Complex.ofReal_sub] at hn
  simp only [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw_norm] at hn
  have hdj : ‖deriv j a‖ = (1-‖w‖^2)*‖deriv f a‖/(2*‖b‖) :=
    (eq_div_iff (mul_pos (by norm_num) (norm_pos_iff.mpr hb0)).ne').2 (by
      linarith only [show ‖deriv j a‖*(2*‖b‖) = 2*‖b‖*‖deriv j a‖ by ring,hn])
  have hgain : ‖deriv g a‖ = ((1+‖b‖^2)/(2*‖b‖))*‖deriv f a‖ := by
    rw [hgd.deriv,norm_mul,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hb_norm,hdj,← hB]
    field_simp [hb_norm.ne',norm_ne_zero_iff.mpr hb0]
    ring
  have hb₁ := mem_ball_zero_iff.mp hb
  have hsquare : 0 < (1-‖b‖)^2 := sq_pos_of_pos (sub_pos.mpr hb₁)
  have hgt : 1 < (1+‖b‖^2)/(2*‖b‖) :=
    (lt_div_iff₀ (mul_pos (by norm_num) (norm_pos_iff.mpr hb0))).2 (by nlinarith only [hsquare])
  refine ⟨g,(barrier_disk_shift_differentiable hb).comp hjd hJmap,
    (barrier_disk_shift_mapsTo hb).1.comp hJmap,(barrier_disk_shift_injOn hb).comp hJinj hJmap,
    (barrier_disk_shift_mapsTo hb).2,?_⟩
  rw [hgain]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hgt (norm_pos_iff.mpr hderiv)

open Lean Elab Command in
run_cmd do
  let n := ``barrier_increase_disk_derivative
  let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless axioms.isEmpty do
    throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
