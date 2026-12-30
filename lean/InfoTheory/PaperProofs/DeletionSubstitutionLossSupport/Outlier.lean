import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Typical
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Real Filter Topology
variable {T a c : ℝ}

/-- Any eventual assertion stable along all asymptotically typical count
sequences is uniform on each fixed displacement window. -/
theorem typical_window (p : Path) (hT : 0 < T) (G : ℕ → ℕ → Prop)
    (hG : ∀ k : ℕ → ℕ,
      Tendsto (fun j => (k j:ℝ)/((sites p T j:ℝ)*p.q j)) atTop (𝓝 1) →
        ∀ᶠ j in atTop, G j (k j)) {b : ℝ} (hb : 1 ≤ b) :
    ∀ᶠ j in atTop, ∀ k : ℕ, |((k:ℝ)-(sites p T j:ℝ)*p.q j)/w p j| ≤ b → G j k := by
  classical
  let bad (j k : ℕ) := |((k:ℝ)-(sites p T j:ℝ)*p.q j)/w p j| ≤ b ∧ ¬ G j k
  let k (j : ℕ) := if h : ∃ l, bad j l then h.choose else ⌊(sites p T j:ℝ)*p.q j⌋₊
  have ht : 0 < T/2 := by positivity
  have hm : Tendsto (fun j => (b/(T/2))/w p j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (physical_scales p).1
  have he : ∀ᶠ j in atTop, |(k j:ℝ)/((sites p T j:ℝ)*p.q j)-1| ≤ (b/(T/2))/w p j := by
    filter_upwards [p.survival,(physical_scales p).1.eventually (eventually_gt_atTop 1),
      (sites_top p hT).eventually (eventually_gt_atTop 0),
      (variance_scale p hT).eventually (lt_mem_nhds (show T/2 < T by linarith))]
      with j hq hw hn hl
    have hn' : 0 < (sites p T j:ℝ) := by exact_mod_cast hn
    have hw' : 0 < w p j := by linarith
    refine (ratio_bound hn' hq hw' ht hl (by linarith : 0 ≤ b) ?_).1
    unfold k
    split
    next h => exact h.choose_spec.1
    next =>
      have hv := mul_nonneg hn'.le hq.1.le
      rw [abs_div, abs_of_pos hw', abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hv)),
        div_le_iff₀ hw']
      nlinarith [Nat.lt_floor_add_one ((sites p T j:ℝ)*p.q j)]
  have lim : Tendsto (fun j => (k j:ℝ)/((sites p T j:ℝ)*p.q j)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro z hz
    filter_upwards [he, hm.eventually (gt_mem_nhds hz)] with j h1 h2
    rw [Real.dist_eq]
    exact h1.trans_lt h2
  filter_upwards [hG k lim] with j hj
  intro l he'
  by_contra H
  have hx : ∃ l, bad j l := ⟨l,he',H⟩
  exact hx.choose_spec.2 (by simpa only [k,dif_pos hx] using hj)

noncomputable def outlier (p : Path) (T c : ℝ) (j k : ℕ) :=
  c * (((k:ℝ)-(sites p T j:ℝ)*p.q j)/w p j)^2

theorem typical_outlier (p : Path) (hT : 0 < T) (G : ℕ → ℕ → Prop)
    (hG : ∀ k : ℕ → ℕ,
      Tendsto (fun j => (k j:ℝ)/((sites p T j:ℝ)*p.q j)) atTop (𝓝 1) →
        ∀ᶠ j in atTop, G j (k j)) (hc : 0 < c) (ha : 0 ≤ a) :
    ∀ᶠ j in atTop, ∀ k : ℕ, G j k ∨ a ≤ outlier p T c j k := by
  filter_upwards [typical_window p hT G hG (le_max_left 1 (√(a/c)))] with j hj
  intro k
  by_cases h : G j k
  · exact Or.inl h
  right
  have hv := (le_max_right 1 (√(a/c))).trans (not_le.mp (mt (hj k) h)).le
  have hh := pow_le_pow_left₀ (sqrt_nonneg _) hv 2
  rw [sq_sqrt (div_nonneg ha hc.le),sq_abs,div_le_iff₀ hc,mul_comm] at hh
  exact hh

theorem outlier_mean (p : Path) (hT : 0 < T) (hc : 0 < c) :
    ∀ᶠ j in atTop, ∀ hq : p.q j ∈ Interior,
      ∑ u, (masks hq (sites p T j)).pmf u * outlier p T c j (count u) ≤ c * (2*T) := by
  filter_upwards [(variance_scale p hT).eventually (gt_mem_nhds (show T < 2*T by linarith))]
    with j hj
  intro hq
  simp only [outlier,mul_left_comm ((masks hq _).pmf _) c,← Finset.mul_sum,
    div_pow,← mul_div_assoc,← Finset.sum_div,count_variance]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hj.le hc.le

run_cmd do
  for result in #[``typical_window, ``typical_outlier, ``outlier_mean] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
