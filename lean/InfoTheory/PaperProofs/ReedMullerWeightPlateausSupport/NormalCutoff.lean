import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.BinomialShift

/-! The moving-cutoff and inverse-cutoff forms of the binomial normal limit. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set Finset
open scoped Topology BigOperators
open ReedMullerGeneralDmc

noncomputable def standardizedBinomialCutoff (m r : ℕ) : ℝ :=
  (2 * (r:ℝ) - m) / Real.sqrt (m:ℝ)

noncomputable def standardizedBinomialCdf (m : ℕ) (q : ℝ) : ℝ := by
  classical
  exact (∑ r ∈ Finset.range (m+1),
    if standardizedBinomialCutoff m r ≤ q then (m.choose r:ℝ) else 0) / (2:ℝ)^m

theorem standardizedBinomialCdf_monotone (m : ℕ) : Monotone (standardizedBinomialCdf m) := by
  classical
  intro a b hab
  unfold standardizedBinomialCdf
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases ha : standardizedBinomialCutoff m r ≤ a
  · rw [ite_eq_left ha,ite_eq_left (ha.trans hab)]
  · rw [ite_eq_right ha]
    split_ifs <;> positivity

theorem standardizedBinomialCdf_eq_rate {m r : ℕ} (hm : 0 < m) (hr : r ≤ m) :
    standardizedBinomialCdf m (standardizedBinomialCutoff m r) = binomialRate m r := by
  classical
  have hpos : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have he (j : ℕ) : standardizedBinomialCutoff m j ≤ standardizedBinomialCutoff m r ↔ j ≤ r := by
    unfold standardizedBinomialCutoff
    rw [div_le_div_iff_of_pos_right hpos]
    constructor
    · intro h
      exact_mod_cast (show (j:ℝ) ≤ r by linarith)
    · intro h
      have h' : (j:ℝ) ≤ r := by exact_mod_cast h
      linarith
  have hfilter : (Finset.range (m+1)).filter (fun j => j ≤ r) = Finset.range (r+1) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  unfold standardizedBinomialCdf binomialRate
  simp_rw [he]
  rw [← Finset.sum_filter,hfilter]

theorem standardized_cutoff_from_rate {Φ : ℝ → ℝ} (hΦ : StrictMono Φ)
    (hCLT : ∀ a, Tendsto (fun m => standardizedBinomialCdf m a) atTop (𝓝 (Φ a)))
    {m r : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hr : ∀ᶠ i in atTop, r i ≤ m i) {q : ℝ}
    (hRate : Tendsto (fun i => binomialRate (m i) (r i)) atTop (𝓝 (Φ q))) :
    Tendsto (fun i => standardizedBinomialCutoff (m i) (r i)) atTop (𝓝 q) := by
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  have hb : Φ (q-ε) < Φ q := hΦ (by linarith)
  have ht : Φ q < Φ (q+ε) := hΦ (by linarith)
  have hbl := (((hCLT (q-ε)).comp hm).sub hRate).eventually (eventually_lt_nhds (sub_neg.2 hb))
  have htl := (hRate.sub ((hCLT (q+ε)).comp hm)).eventually (eventually_lt_nhds (sub_neg.2 ht))
  filter_upwards [hm.eventually_ge_atTop 1,hr,hbl,htl] with i hi hr' hlow hupp
  simp only [Function.comp_apply] at hlow hupp
  rw [Real.dist_eq,abs_lt]
  have he := standardizedBinomialCdf_eq_rate hi hr'
  constructor
  · by_contra! h
    have hc := standardizedBinomialCdf_monotone (m i) (show standardizedBinomialCutoff (m i) (r i) ≤ q-ε by linarith)
    rw [he] at hc
    linarith
  · by_contra! h
    have hc := standardizedBinomialCdf_monotone (m i) (show q+ε ≤ standardizedBinomialCutoff (m i) (r i) by linarith)
    rw [he] at hc
    linarith

theorem moving_binomial_rate {Φ : ℝ → ℝ} {m r : ℕ → ℕ} {q : ℝ}
    (hΦ : ContinuousAt Φ q)
    (hCLT : ∀ a, Tendsto (fun k => standardizedBinomialCdf k a) atTop (𝓝 (Φ a)))
    (hm : Tendsto m atTop atTop) (hr : ∀ᶠ k in atTop, r k ≤ m k)
    (hq : Tendsto (fun k => standardizedBinomialCutoff (m k) (r k)) atTop (𝓝 q)) :
    Tendsto (fun k => binomialRate (m k) (r k)) atTop (𝓝 (Φ q)) := by
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  obtain ⟨δ,hδ,hδspec⟩ := (Metric.continuousAt_iff.1 hΦ) (ε/2) (half_pos hε)
  have hl : dist (Φ (q-δ/2)) (Φ q) < ε/2 := hδspec (by
    rw [Real.dist_eq,show q-δ/2-q = -(δ/2) by ring,abs_neg,abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  have hu : dist (Φ (q+δ/2)) (Φ q) < ε/2 := hδspec (by
    rw [Real.dist_eq,show q+δ/2-q = δ/2 by ring,abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  have hL := (Metric.tendsto_nhds.1 ((hCLT (q-δ/2)).comp hm)) (ε/2) (half_pos hε)
  have hU := (Metric.tendsto_nhds.1 ((hCLT (q+δ/2)).comp hm)) (ε/2) (half_pos hε)
  filter_upwards [hm.eventually_ge_atTop 1,hr,hL,hU,
    (Metric.tendsto_nhds.1 hq) (δ/2) (half_pos hδ)] with k hmk hrk hLk hUk hqk
  simp only [Real.dist_eq,abs_lt,Function.comp_apply] at hl hu hLk hUk hqk ⊢
  have he := standardizedBinomialCdf_eq_rate hmk hrk
  have hL' := standardizedBinomialCdf_monotone (m k)
    (show q-δ/2 ≤ standardizedBinomialCutoff (m k) (r k) by linarith [hqk.1])
  have hU' := standardizedBinomialCdf_monotone (m k)
    (show standardizedBinomialCutoff (m k) (r k) ≤ q+δ/2 by linarith [hqk.2])
  rw [he] at hL' hU'
  exact ⟨by linarith [hl.1,hLk.1],by linarith [hu.2,hUk.2]⟩

open Lean in
run_cmd do
  for name in #[``standardizedBinomialCdf_monotone, ``standardizedBinomialCdf_eq_rate,
      ``standardized_cutoff_from_rate, ``moving_binomial_rate] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
