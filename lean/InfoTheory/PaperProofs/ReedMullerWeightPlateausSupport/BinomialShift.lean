import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.RateLocalization

/-! Fixed coordinate and degree changes preserve the limiting binomial rate. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Finset
open scoped Topology BigOperators
open ReedMullerGeneralDmc

private theorem binomialRate_cutoff_succ (n r : ℕ) :
    0 ≤ binomialRate n (r+1) - binomialRate n r ∧
      binomialRate n (r+1) - binomialRate n r ≤ 1/Real.sqrt ((n:ℝ)+1) := by
  have he : binomialRate n (r+1) - binomialRate n r = (n.choose (r+1):ℝ)/(2:ℝ)^n := by
    unfold binomialRate
    rw [Finset.sum_range_succ (n := r+1), add_div, add_sub_cancel_left]
  rw [he]
  constructor
  · positivity
  · have hpos : 0 < (2:ℝ)^n := by positivity
    have h := choose_le_two_pow_div_sqrt n (r+1)
    apply (div_le_iff₀ hpos).2
    convert h using 1 <;> ring

theorem binomialRate_cutoff_drift (n r u : ℕ) :
    0 ≤ binomialRate n (r+u) - binomialRate n r ∧
      binomialRate n (r+u) - binomialRate n r ≤ (u:ℝ)/Real.sqrt ((n:ℝ)+1) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h := binomialRate_cutoff_succ n (r+u)
    rw [Nat.add_succ, Nat.cast_succ,add_div]
    exact ⟨by linarith [h.1,ih.1], by linarith [h.2,ih.2]⟩

private theorem binomialRate_dimension_antitone (n r t : ℕ) :
    binomialRate (n+t) r ≤ binomialRate n r := by
  induction t with
  | zero => simp
  | succ t ht =>
    have hus := (binomialRate_pascal_step (n+t) r).1
    rw [Nat.add_succ]
    exact (sub_nonneg.1 hus).trans ht

theorem binomialRate_fixed_shifts_tendsto {r : ℕ → ℕ} {R : ℝ}
    (hR : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R)) (t u : ℕ) :
    Tendsto (fun m => binomialRate (m-t) (r m-u)) atTop (𝓝 R) := by
  have hshift : Tendsto (fun m : ℕ => m-t) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+t)] with m hm
    omega
  have hsqrt : Tendsto (fun m : ℕ => Real.sqrt ((m-t:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hshift)
  have hvan : Tendsto (fun m : ℕ => ((t+u:ℕ):ℝ) / Real.sqrt ((m-t:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have habs : ∀ᶠ m in atTop,
      |binomialRate (m-t) (r m-u) - binomialRate m (r m)| ≤
        ((t+u:ℕ):ℝ) / Real.sqrt ((m-t:ℕ):ℝ) := by
    filter_upwards [eventually_ge_atTop (t+1)] with m hm
    let n := m-t
    have hn : 0 < n := by dsimp [n]; omega
    have hsum : n+t = m := by dsimp [n]; omega
    have hnpos : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hdim0 := binomialRate_dimension_antitone n (r m) t
    have hdim := binomialRate_drift n (r m) t hn
    rw [hsum] at hdim0 hdim
    have hc := binomialRate_cutoff_drift n (r m-u) (min (r m) u)
    rw [show (r m-u)+min (r m) u = r m by omega] at hc
    have hmin : (↑(min (r m) u):ℝ) ≤ (u:ℝ) := by
      exact_mod_cast min_le_right (r m) u
    have hcut := hc.2.trans (div_le_div_of_nonneg_right hmin (Real.sqrt_nonneg _))
    have hs : Real.sqrt (n:ℝ) ≤ Real.sqrt ((n:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have habs' := abs_sub_le (binomialRate n (r m-u)) (binomialRate n (r m)) (binomialRate m (r m))
    rw [abs_of_nonpos (sub_nonpos.2 (sub_nonneg.1 hc.1)),
      abs_of_nonneg (sub_nonneg.2 hdim0)] at habs'
    have hcut' := hcut.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg u) hnpos hs)
    have hdim' := hdim.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg t) hnpos (by linarith))
    change |binomialRate n (r m-u) - binomialRate m (r m)| ≤ _
    push_cast
    rw [add_div]
    linarith
  apply Metric.tendsto_nhds.2
  intro δ hδ
  filter_upwards [habs,hvan.eventually (eventually_lt_nhds (half_pos hδ)),
    (Metric.tendsto_nhds.1 hR) (δ/2) (half_pos hδ)] with m h hm hr
  rw [Real.dist_eq] at hr ⊢
  have ht := abs_sub_le (binomialRate (m-t) (r m-u)) (binomialRate m (r m)) R
  linarith

open Lean in
run_cmd do
  for name in #[``binomialRate_cutoff_drift, ``binomialRate_fixed_shifts_tendsto] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
