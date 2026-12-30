import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingAsymptotics

/-! Passing from the normalized no-LSI envelope to a finite-side denominator. -/

open Asymptotics Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

/-- The finite-side relative loss in the no-LSI baseline contributes an
additive `24/m` to the small-`p` ratio bound. -/
theorem fadingThroughput_ratio_finiteSide {m : ℕ} (hm : 6 ≤ m) (throughput baseline : ℝ → ℝ)
    (hs : ∀ᶠ p in 𝓝[>] (0 : ℝ), fadingLeafSquareBound p ≤ throughput p ∧ throughput p ≤ fadingUpperBound p)
    (hnonneg : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 ≤ throughput p)
    (hb : ∀ᶠ p in 𝓝[>] (0 : ℝ), (((m : ℝ)-1)*((m : ℝ)-2)/(m : ℝ)^2) * fadingNoLsiEnvelope p ≤ baseline p ∧
      baseline p ≤ fadingNoLsiEnvelope p) :
    ∃ C : ℝ, ∀ᶠ p in 𝓝[>] (0 : ℝ),
      fadingRatioTaylor p - C*p^4 ≤ throughput p / baseline p ∧
        throughput p / baseline p ≤ fadingRatioTaylor p + C*p^4 + 24/(m : ℝ) := by
  let q := fun p => throughput p / fadingNoLsiEnvelope p
  let c := (((m : ℝ)-1)*((m : ℝ)-2)/(m : ℝ)^2)
  have hm' : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := by linarith
  have hm₃ : (3 : ℝ)/m ≤ 1/2 := (div_le_iff₀ hm₀).mpr (by linarith)
  have hc : 1-3/(m : ℝ) ≤ c := by
    apply (le_div_iff₀ (sq_pos_of_pos hm₀)).mpr
    have hf : (1-3/(m : ℝ))*(m : ℝ)^2 = (m : ℝ)^2-3*m := by field_simp [hm₀.ne'] <;> ring
    rw [hf]
    nlinarith only []
  have hcHalf : 1/2 ≤ c := by linarith only [hc, hm₃]
  have hc₀ : 0 < c := by linarith
  have hBigO : (fun p => q p - fadingRatioTaylor p) =O[𝓝[>] (0 : ℝ)] (fun p => p^4) :=
    fadingThroughput_ratio_expansion throughput fadingNoLsiEnvelope hs .rfl
  obtain ⟨C,hC⟩ := isBigO_iff.mp hBigO
  have hpow : Tendsto (fun p : ℝ => p^4) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have h : Continuous (fun p : ℝ => p^4) := by fun_prop
    simpa using h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
  have hrem : Tendsto (fun p => q p - fadingRatioTaylor p) (𝓝[>] 0) (𝓝 0) := hBigO.trans_tendsto hpow
  have hTaylor : Tendsto fadingRatioTaylor (𝓝[>] 0) (𝓝 (5/2 : ℝ)) := by
    have h : Continuous fadingRatioTaylor := by unfold fadingRatioTaylor; fun_prop
    simpa [fadingRatioTaylor] using h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
  have hq : Tendsto q (𝓝[>] 0) (𝓝 (5/2 : ℝ)) := by
    have hs := hrem.add hTaylor
    simpa only [sub_add_cancel, zero_add] using hs
  refine ⟨C, ?_⟩
  filter_upwards [hC, hnonneg, hb, hq.eventually_lt_const (show (5/2 : ℝ) < 4 by norm_num),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1/16 by norm_num)] with p hC hnon hb hq4 hp
  have henv : 0 < fadingNoLsiEnvelope p := by
    rw [fadingNoLsiEnvelope_small hp.1.le hp.2.le]
    have hbelow : 0 < 1-p := by linarith only [hp.2]
    have hpositive : 0 < p := hp.1
    positivity
  have hbase : 0 < baseline p := (mul_pos hc₀ henv).trans_le hb.1
  have hq₀ : 0 ≤ q p := div_nonneg hnon henv.le
  have hqLower : q p ≤ throughput p / baseline p := by
    exact div_le_div_of_nonneg_left hnon hbase hb.2
  have hqUpper : throughput p / baseline p ≤ q p/c := by
    rw [show q p/c = throughput p/(c*fadingNoLsiEnvelope p) from by
      dsimp [q]
      field_simp [hc₀.ne', henv.ne']]
    exact div_le_div_of_nonneg_left hnon (mul_pos hc₀ henv) hb.1
  have hc₁ : c ≤ 1 := by
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hb.1.trans hb.2) henv
  have hprod : q p*(1-c) ≤ (24/(m : ℝ))*c := by
    calc
      q p*(1-c) ≤ 4*((3 : ℝ)/m) := mul_le_mul hq4.le (by linarith only [hc]) (sub_nonneg.mpr hc₁) (by norm_num)
      _ = (24/(m : ℝ))*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcHalf (by positivity)
  have hfinite : q p/c ≤ q p+24/(m : ℝ) := (div_le_iff₀ hc₀).mpr (by nlinarith only [hprod])
  have hTaylorBound : |q p-fadingRatioTaylor p| ≤ C*p^4 := by
    simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos hp.1 4)] using hC
  have ⟨hlo, hhi⟩ := abs_le.mp hTaylorBound
  exact ⟨(show fadingRatioTaylor p-C*p^4 ≤ q p by linarith only [hlo]).trans hqLower,
    (hqUpper.trans hfinite).trans (by linarith only [hhi])⟩

open Lean Elab Command in
run_cmd do
  let n := ``fadingThroughput_ratio_finiteSide
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
