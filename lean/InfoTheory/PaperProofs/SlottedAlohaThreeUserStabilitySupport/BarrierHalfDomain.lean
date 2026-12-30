import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Lean.Util.CollectAxioms

/-! Real-axis comparison for a holomorphic function on an upper half
domain whose boundary imaginary part is nonnegative. -/

open Complex Filter Metric Set
open scoped Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- The maximum modulus principle for `exp (I*g)` gives the imaginary
minimum principle without requiring a conformal chart. -/
theorem barrier_im_nonneg {U : Set ℂ} (hU : Bornology.IsBounded U) {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g U) (hc : ContinuousOn g (closure U))
    (hb : ∀ z ∈ frontier U, 0 ≤ (g z).im) : ∀ z ∈ closure U, 0 ≤ (g z).im := by
  let f := fun z => Complex.exp (Complex.I*g z)
  have hnorm (z : ℂ) : ‖f z‖ = Real.exp (-(g z).im) := by
    simp [f, Complex.norm_exp, Complex.mul_re]
  have hdf : DifferentiableOn ℂ f U :=
    Complex.differentiable_exp.comp_differentiableOn (DifferentiableOn.mul (differentiableOn_const Complex.I) hd)
  have hcf : ContinuousOn f (closure U) :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hc)
  intro z hz
  have h : ‖f z‖ ≤ 1 := Complex.norm_le_of_forall_mem_frontier_norm_le hU ⟨hdf,hcf⟩
    (fun w hw => by rw [hnorm, Real.exp_le_one_iff]; exact neg_nonpos.mpr (hb w hw)) hz
  rw [hnorm, Real.exp_le_one_iff] at h
  exact neg_nonpos.mp h

private theorem of_real_horizontal (g : ℂ → ℂ) (x : ℝ) (a : ℂ)
    (hg : HasDerivAt g a (x : ℂ)) : HasDerivAt (fun t : ℝ => (g t).re) a.re x := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hg.comp_ofReal
  simpa only [Function.comp_def, Complex.reCLM_apply] using hr

private theorem of_real_vertical (g : ℂ → ℂ) (x : ℝ) (a : ℂ)
    (hg : HasDerivAt g a (x : ℂ)) :
    HasDerivAt (fun t : ℝ => (g ((x : ℂ) + (t : ℂ)*Complex.I)).im) a.re 0 := by
  have hv : HasDerivAt (fun t : ℂ => (x : ℂ)+t*Complex.I) Complex.I 0 := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℂ)).mul_const Complex.I).const_add (x : ℂ)
  have h0 : HasDerivAt g a ((x : ℂ)+(0 : ℂ)*Complex.I) := by simpa using hg
  have h := h0.comp (0 : ℂ) hv
  have hr := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h.comp_ofReal
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.mul_im, Complex.I_im,
    Complex.I_re, zero_mul, one_mul, mul_zero, mul_one, add_zero] using hr

/-- Nonnegative imaginary part above the real interval forces the real trace
of a holomorphic function to be nondecreasing along that interval. -/
theorem barrier_real_trace_monotone {Ω : Set ℂ} (ho : IsOpen Ω) {a b : ℝ} {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g Ω)
    (hc : ContinuousOn g (closure Ω))
    (hinside : ∀ x ∈ Ioo a b, (x : ℂ) ∈ Ω)
    (hclose : ∀ x ∈ Icc a b, (x : ℂ) ∈ closure Ω)
    (hr : ∀ x ∈ Icc a b, (g x).im = 0)
    (hn : ∀ z ∈ Ω, 0 < z.im → 0 ≤ (g z).im) :
    MonotoneOn (fun t : ℝ => (g t).re) (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · exact Complex.continuous_re.comp_continuousOn
      (hc.comp Complex.continuous_ofReal.continuousOn hclose)
  · intro x hx
    rw [interior_Icc] at hx
    have h := (hd (x : ℂ) (hinside x hx)).differentiableAt (ho.mem_nhds (hinside x hx))
    exact (of_real_horizontal g x _ h.hasDerivAt).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hg := (hd (x : ℂ) (hinside x hx)).differentiableAt (ho.mem_nhds (hinside x hx))
    rw [(of_real_horizontal g x _ hg.hasDerivAt).deriv]
    let f := fun t : ℝ => (g ((x : ℂ) + (t : ℂ)*Complex.I)).im
    have hf : HasDerivAt f (deriv g (x : ℂ)).re 0 := of_real_vertical g x _ hg.hasDerivAt
    have hf0 : f 0 = 0 := by simpa [f] using hr x ⟨hx.1.le,hx.2.le⟩
    let v := fun t : ℝ => (x : ℂ)+(t : ℂ)*Complex.I
    have hv : Continuous v := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hv0 : v 0 = (x : ℂ) := by simp [v]
    have hvN : Ω ∈ 𝓝 (v 0) := by rw [hv0]; exact ho.mem_nhds (hinside x hx)
    have hnear₀ : ∀ᶠ t in 𝓝 (0 : ℝ), v t ∈ Ω := hv.continuousAt.preimage_mem_nhds hvN
    have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), v t ∈ Ω := hnear₀.filter_mono nhdsWithin_le_nhds
    have hlim := (hasDerivWithinAt_iff_tendsto_slope.mp
      (hf.hasDerivWithinAt (s := Ioi (0 : ℝ))))
    have hset : Ioi (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by ext t; simp
    rw [hset] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, hnear] with t ht htΩ
    have htpos : 0 < t := ht
    have him : (v t).im = t := by simp [v, Complex.mul_im]
    have hnon : 0 ≤ f t := hn (v t) htΩ (by rwa [him])
    simpa only [slope_def_field, hf0, sub_zero] using div_nonneg hnon htpos.le

open Lean Elab Command in
run_cmd do
  for n in [``barrier_im_nonneg, ``barrier_real_trace_monotone] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
