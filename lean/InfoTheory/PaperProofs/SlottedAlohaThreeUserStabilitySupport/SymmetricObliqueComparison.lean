import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierDomainComparison

/-! Comparison with an oblique majorant on the symmetric contour. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Set

theorem symmetric_oblique_compare {Ω : Set ℂ} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hi : ∀ t ∈ Ioo (0 : ℝ) 1, (t : ℂ) ∈ Ω)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ∈ closure Ω)
    (hreal : ∀ z ∈ closure Ω, z.im = 0 → z.re ∈ Icc (0 : ℝ) 1)
    {p : ℝ} {κ : ℂ → ℝ} {W H Ψ : ℂ → ℂ}
    (hWd : DifferentiableOn ℂ W Ω) (hWc : ContinuousOn W (closure Ω))
    (hW1 : W 1 = 1) (hWr : ∀ t ∈ Icc (0 : ℝ) 1, (W t).im = 0)
    (hWb : ∀ z ∈ frontier Ω, 0 < z.im → ∃ s : ℝ, 0 < s ∧
      W z = (s : ℂ) * (1 + (((2*p-1)*κ z : ℝ) : ℂ) * I))
    (hHd : DifferentiableOn ℂ H Ω) (hHc : ContinuousOn H (closure Ω))
    (hH0 : H 0 = 0) (hHr : ∀ t ∈ Icc (0 : ℝ) 1, (H t).im = 0)
    (hH : ∀ z ∈ frontier Ω, 0 < z.im →
      (H z).im + (2*p-1)*κ z*(H z).re = (1-p)*κ z)
    (hΨd : DifferentiableOn ℂ Ψ Ω) (hΨc : ContinuousOn Ψ (closure Ω))
    (hΨ0 : Ψ 0 = 0) (hΨr : ∀ t ∈ Icc (0 : ℝ) 1, (Ψ t).im = 0)
    (hΨ : ∀ z ∈ frontier Ω, 0 < z.im →
      (1-p)*κ z ≤ (Ψ z).im + (2*p-1)*κ z*(Ψ z).re) :
    (H 1).re ≤ (Ψ 1).re := by
  let g := fun z => W z * (Ψ z-H z)
  have hgd : DifferentiableOn ℂ g Ω := hWd.mul (hΨd.sub hHd)
  have hgc : ContinuousOn g (closure Ω) := hWc.mul (hΨc.sub hHc)
  have hr (z : ℂ) (hz : z ∈ closure Ω) (hzi : z.im = 0) : (g z).im = 0 := by
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hzi)
    have hh := hreal z hz hzi
    rw [hz']
    simp [g, Complex.mul_im, Complex.sub_im, hWr _ hh, hHr _ hh, hΨr _ hh]
  have hbd (z : ℂ) (hz : z ∈ frontier Ω) (hzi : 0 < z.im) : 0 ≤ (g z).im := by
    obtain ⟨s, hs, hW⟩ := hWb z hz hzi
    have he := hH z hz hzi
    have hΨz := hΨ z hz hzi
    have hsign : 0 ≤ s * (((Ψ z).im + (2*p-1)*κ z*(Ψ z).re) -
        ((H z).im + (2*p-1)*κ z*(H z).re)) :=
      mul_nonneg hs.le (sub_nonneg.mpr (he.trans_le hΨz))
    change 0 ≤ (W z * (Ψ z-H z)).im
    rw [hW]
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re, Complex.add_re,
      Complex.add_im, ofReal_re, ofReal_im, one_re, one_im, I_re, I_im, mul_zero, zero_mul,
      add_zero, zero_add, mul_one, sub_zero]
    nlinarith only [hsign]
  have hm := barrier_compare_on_domain ho hb hgd hgc hi hc hr hbd
  have hh := hm (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩) zero_le_one
  have h0 : g 0 = 0 := by simp [g, hΨ0, hH0]
  have h1 : g 1 = Ψ 1-H 1 := by simp [g, hW1]
  simp only [ofReal_zero, ofReal_one, h0, h1, zero_re, Complex.sub_re] at hh
  linarith

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_oblique_compare
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
