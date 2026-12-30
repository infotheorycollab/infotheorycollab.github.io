import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Penalty

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem variance_scale (p : Path) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun j => (sites p T j:ℝ)*p.q j*(1-p.q j)/(w p j)^2) atTop (𝓝 T) := by
  apply (expected_length p hT).congr'
  filter_upwards [p.survival,(physical_scales p).2.eventually (eventually_gt_atTop 0)]
    with j hj hm
  have hd := sub_pos.mpr hj.2
  have hw : w p j ^ 2 = (1-p.q j)*M p j := Real.sq_sqrt (mul_nonneg hd.le hm.le)
  rw [hw]
  field_simp

theorem ratio_bound {n k q w b t : ℝ} (hn : 0 < n) (hq : q ∈ Interior) (hw : 0 < w)
    (ht : 0 < t) (hl : t < n*q*(1-q)/w^2) (hb : 0 ≤ b) (he : |(k-n*q)/w| ≤ b) :
    |k/(n*q)-1| ≤ (b/t)/w ∧ |(n-k)/(n*(1-q))-1| ≤ (b/t)/w := by
  have hq0 := hq.1
  have hd := sub_pos.mpr hq.2
  rw [lt_div_iff₀ (by positivity)] at hl
  rw [abs_div,abs_of_pos hw,div_le_iff₀ hw] at he
  have aux (d : ℝ) (hd' : 0 < d) (h : n*q*(1-q) ≤ d) :
      |k-n*q|/d ≤ (b/t)/w := by
    rw [div_div, div_le_div_iff₀ hd' (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right he (mul_pos ht hw).le,
      mul_le_mul_of_nonneg_left (hl.le.trans h) hb]
  have h₁ : 0 < n*q := by positivity
  have h₂ : 0 < n*(1-q) := by positivity
  rw [div_sub_one h₁.ne',div_sub_one h₂.ne',abs_div,abs_div,abs_of_pos h₁,abs_of_pos h₂,
    show n-k-n*(1-q) = -(k-n*q) by ring,abs_neg]
  exact ⟨aux _ h₁ (mul_le_of_le_one_right h₁.le (by linarith)),
    aux _ h₂ (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hn.le hq.2.le) hd.le)⟩

set_option maxHeartbeats 600000 in
theorem typical_coupling (p : Path) {T : ℝ} (hT : 0 < T) (u : ι → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc 0 T) {b ε : ℝ} (hb : 1 ≤ b) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ k ≤ sites p T j,
      |((k:ℝ)-(sites p T j:ℝ)*p.q j)/w p j| ≤ b →
      SmallCost (slice p hT u j k) (multivariateGaussian 0 (covMatrix T u)) ε := by
  classical
  let bad (j k : ℕ) := k ≤ sites p T j ∧ |((k:ℝ)-(sites p T j:ℝ)*p.q j)/w p j| ≤ b ∧
    ¬ SmallCost (slice p hT u j k) (multivariateGaussian 0 (covMatrix T u)) ε
  let k (j : ℕ) := if h : ∃ l, bad j l then h.choose else
    min ⌊(sites p T j:ℝ)*p.q j⌋₊ (sites p T j)
  have hk (j : ℕ) : k j ≤ sites p T j := by
    unfold k
    split
    next h => exact h.choose_spec.1
    next => exact min_le_right _ _
  have ht : 0 < T/2 := by positivity
  have hm : Tendsto (fun j => (b/(T/2))/w p j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (physical_scales p).1
  have he : ∀ᶠ j in atTop,
      |(k j:ℝ)/((sites p T j:ℝ)*p.q j)-1| ≤ (b/(T/2))/w p j ∧
      |((sites p T j:ℝ)-k j)/((sites p T j:ℝ)*(1-p.q j))-1| ≤ (b/(T/2))/w p j := by
    filter_upwards [p.survival,(physical_scales p).1.eventually (eventually_gt_atTop 1),
      (sites_top p hT).eventually (eventually_gt_atTop 0),
      (variance_scale p hT).eventually (lt_mem_nhds (show T/2 < T by linarith))]
      with j hq hw hn hl
    have hn' : 0 < (sites p T j:ℝ) := by exact_mod_cast hn
    have hw' : 0 < w p j := by linarith
    apply ratio_bound hn' hq hw' ht hl (by linarith)
    unfold k
    split
    next h => exact h.choose_spec.2.1
    next =>
      have hv := mul_nonneg hn'.le hq.1.le
      rw [min_eq_left (Nat.floor_le_of_le (mul_le_of_le_one_right hn'.le hq.2.le)),
        abs_div, abs_of_pos hw', abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hv)),
        div_le_iff₀ hw']
      nlinarith [Nat.lt_floor_add_one ((sites p T j:ℝ)*p.q j)]
  have lim {f : ℕ → ℝ} (hf : ∀ᶠ j in atTop, |f j-1| ≤ (b/(T/2))/w p j) :
      Tendsto f atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro z hz
    filter_upwards [hf, hm.eventually (gt_mem_nhds hz)] with j h1 h2
    rw [Real.dist_eq]
    exact h1.trans_lt h2
  have h := conditional_coupling p hT u hu hk
    (lim (he.mono fun j hj => hj.1)) (lim (he.mono fun j hj => hj.2)) hε
  filter_upwards [h] with j hj
  intro l hl he'
  by_contra H
  have hx : ∃ l, bad j l := ⟨l,hl,he',H⟩
  exact hx.choose_spec.2.2 (by simpa only [k,dif_pos hx] using hj)

run_cmd do
  for result in #[``variance_scale, ``ratio_bound, ``typical_coupling] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
