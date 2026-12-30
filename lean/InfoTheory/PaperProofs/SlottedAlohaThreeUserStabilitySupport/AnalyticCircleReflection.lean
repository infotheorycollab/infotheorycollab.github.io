import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AnalyticTraceGluing
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Circle reflection from a one-sided modulus limit. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Set
open scoped ComplexConjugate NNReal Topology

private theorem circle_reflection_difference_le {w : ℂ}
    (hw₀ : (1 / 2 : ℝ) ≤ ‖w‖) (hw₁ : ‖w‖ ≤ 1) :
    ‖w - (conj w)⁻¹‖ ≤ 4 * (1 - ‖w‖) := by
  have hp : 0 < ‖w‖ := lt_of_lt_of_le (by norm_num) hw₀
  have hc : conj w ≠ 0 := by simpa using hp.ne'
  have he : w - (conj w)⁻¹ = (w * conj w - 1) / conj w := by field_simp
  rw [he, Complex.mul_conj', norm_div, Complex.norm_conj]
  have hs : ‖(‖w‖ : ℂ) ^ 2 - 1‖ = 1 - ‖w‖ ^ 2 := by
    have hnonpos : ‖w‖ ^ 2 - 1 ≤ 0 := by nlinarith
    rw [show (‖w‖ : ℂ) ^ 2 - 1 = ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hnonpos]
    ring
  rw [hs, div_le_iff₀ hp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hw₁) (show 0 ≤ 3 * ‖w‖ - 1 by linarith)]

/-- A holomorphic map into the unit disk over an upper rectangle extends
by circle reflection if its modulus tends uniformly to one at the
base. The fixed bound away from zero is obtained by shrinking the
rectangle in applications. -/
theorem aloha_circle_reflection {a b r : ℝ} (hab : a < b) (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo 0 r))
    (hnorm : ∀ z ∈ Ioo a b ×ℂ Ioo 0 r, (1 / 2 : ℝ) ≤ ‖f z‖ ∧ ‖f z‖ < 1)
    (hlimit : ∀ ε > (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x : ℝ, x ∈ Ioo a b →
      1 - ε ≤ ‖f ((x : ℂ) + (t : ℂ) * I)‖) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Ioo a b ×ℂ Ioo (-r) r) ∧
      EqOn H f (Ioo a b ×ℂ Ioo 0 r) ∧
      EqOn H (fun z => (conj (f (conj z)))⁻¹) (Ioo a b ×ℂ Ioo (-r) 0) ∧
      (∀ x : ℝ, x ∈ Ioo a b → ‖H (x : ℂ)‖ = 1) := by
  let g := fun z : ℂ => (conj (f (conj z)))⁻¹
  have hn {z : ℂ} (hz : z ∈ Ioo a b ×ℂ Ioo (-r) 0) : conj z ∈ Ioo a b ×ℂ Ioo 0 r :=
    ⟨by simpa using hz.1, by
      change (conj z).im ∈ Ioo 0 r
      rw [Complex.conj_im]
      exact ⟨neg_pos.mpr hz.2.2, neg_lt.mpr hz.2.1⟩⟩
  have hgp : DifferentiableOn ℂ g (Ioo a b ×ℂ Ioo (-r) 0) := by
    intro z hz
    have hDz := hf.differentiableAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds (hn hz))
    have hDc := hDz.conj_conj
    simp only [Complex.conj_conj] at hDc
    have h0 : conj (f (conj z)) ≠ 0 := by
      have hpos : 0 < ‖f (conj z)‖ := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le (hnorm _ (hn hz)).1
      simpa using hpos.ne'
    exact (hDc.inv h0).differentiableWithinAt
  have hgN (z : ℂ) (hz : z ∈ Ioo a b ×ℂ Ioo (-r) 0) : ‖g z‖₊ ≤ (2 : ℝ≥0) := by
    have hm := (hnorm _ (hn hz)).1
    change ‖g z‖ ≤ (2 : ℝ)
    rw [show g z = (conj (f (conj z)))⁻¹ from rfl, norm_inv, Complex.norm_conj]
    rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) hm) (by norm_num)]
    convert hm using 1 <;> norm_num
  have hfM (z : ℂ) (hz : z ∈ Ioo a b ×ℂ Ioo 0 r) : ‖f z‖₊ ≤ (1 : ℝ≥0) := (hnorm _ hz).2.le
  have hm (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x : ℝ, x ∈ Ioo a b →
        ‖f ((x : ℂ) + (t : ℂ) * I) - g ((x : ℂ) - (t : ℂ) * I)‖ ≤ ε := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr), hlimit (ε / 4) (by positivity)]
      with t ht₀ htr hlim
    intro x hx
    let w := (x : ℂ) + (t : ℂ) * I
    have hw : w ∈ Ioo a b ×ℂ Ioo 0 r := by
      exact ⟨by simpa [w, Complex.add_re, Complex.mul_re] using hx,
        by simpa [w, Complex.add_im, Complex.mul_im] using (show t ∈ Ioo 0 r from ⟨ht₀, htr⟩)⟩
    have he : conj ((x : ℂ) - (t : ℂ) * I) = w := by simp [w, sub_eq_add_neg]
    rw [show g ((x : ℂ) - (t : ℂ) * I) = (conj (f w))⁻¹ by
      change (conj (f (conj ((x : ℂ) - (t : ℂ) * I))))⁻¹ = _
      rw [he]]
    exact (circle_reflection_difference_le (hnorm w hw).1 (hnorm w hw).2.le).trans (by
      linarith [hlim x hx])
  obtain ⟨H, hH, hfH, hgH⟩ := aloha_analytic_trace_glue hab hr hf hgp hfM hgN hm
  refine ⟨H, hH, hfH, hgH, fun x hx => ?_⟩
  have hxU : (x : ℂ) ∈ Ioo a b ×ℂ Ioo (-r) r := ⟨by simpa using hx, by simpa using hr⟩
  have hAc := (hH.differentiableAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hxU)).continuousAt
  let A := fun t : ℝ => (x : ℂ) + (t : ℂ) * I
  have hA : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
    have hc : Continuous A := by dsimp [A]; fun_prop
    simpa [A] using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have ht := (hAc.tendsto.comp hA).norm
  have htU : ∀ᶠ t in 𝓝[>] (0 : ℝ), A t ∈ Ioo a b ×ℂ Ioo 0 r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr)] with t h0 h1
    exact ⟨by simpa [A, Complex.add_re, Complex.mul_re] using hx,
      by simpa [A, Complex.add_im, Complex.mul_im] using (show t ∈ Ioo 0 r from ⟨h0, h1⟩)⟩
  have hle : ‖H (x : ℂ)‖ ≤ 1 := le_of_tendsto ht (htU.mono fun t h => by
    change ‖H (A t)‖ ≤ 1
    rw [hfH h]
    exact (hnorm _ h).2.le)
  refine le_antisymm hle (by
    by_contra! hn
    have hp : 0 < (1 - ‖H (x : ℂ)‖) / 2 := by linarith
    have hh : 1 - (1 - ‖H (x : ℂ)‖) / 2 ≤ ‖H (x : ℂ)‖ :=
      ge_of_tendsto ht (by
        filter_upwards [htU, hlimit _ hp] with t h hlim
        change 1 - (1 - ‖H (x : ℂ)‖) / 2 ≤ ‖H (A t)‖
        rw [hfH h]
        exact hlim x hx)
    linarith)

open Lean Elab Command in
run_cmd do
  let n := ``aloha_circle_reflection
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
