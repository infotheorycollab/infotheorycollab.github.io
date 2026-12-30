import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MixtureInverse

/-! The strict parameter choices in the final average-error achievability limit. -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

private theorem padding_fraction_tendsto (ε : ℝ) :
    Tendsto (fun k : ℕ => (1-ε)/(1-ε/(2+(k : ℝ)))) atTop (𝓝 (1-ε)) := by
  have hd : Tendsto (fun k : ℕ => 2+(k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ 2 tendsto_natCast_atTop_atTop
  have he : Tendsto (fun k : ℕ => ε/(2+(k : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hd).const_mul ε
  have hden : Tendsto (fun k : ℕ => 1-ε/(2+(k : ℝ))) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub he
  have hnum : Tendsto (fun _ : ℕ => 1-ε) atTop (𝓝 (1-ε)) := tendsto_const_nhds
  have h := hnum.div hden one_ne_zero
  change Tendsto (fun k : ℕ => (1-ε)/(1-ε/(2+(k : ℝ)))) atTop (𝓝 ((1-ε)/1)) at h
  rwa [div_one] at h

private theorem phi_eventually_lt_fixed {v : ℕ → ℝ} {m a δ : ℝ}
    (hm : m ∈ Ioc (0 : ℝ) 1) (ha : 0 ≤ a)
    (hv : ∀ k, v k ∈ Ioc (0 : ℝ) 1) (hlim : Tendsto v atTop (𝓝 m))
    (hcost : phiMu m a < δ) : ∀ᶠ k in atTop, phiMu (v k) a < δ := by
  have hp : (m,a) ∈ Ioc (0 : ℝ) 1 ×ˢ Ici 0 := ⟨hm,ha⟩
  obtain ⟨r, hr, hdist⟩ := Metric.continuousWithinAt_iff.mp (phi_continuous (m,a) hp)
    (δ-phiMu m a) (sub_pos.mpr hcost)
  filter_upwards [Metric.tendsto_nhds.mp hlim r hr] with k hk
  have hs : (v k,a) ∈ Ioc (0 : ℝ) 1 ×ˢ Ici 0 := ⟨hv k,ha⟩
  have hd : dist (v k,a) (m,a) < r := by simpa only [dist_prod_same_right] using hk
  have h := hdist hs hd
  change dist (phiMu (v k) a) (phiMu m a) < δ-phiMu m a at h
  rw [Real.dist_eq] at h
  have hb := (le_abs_self _).trans_lt h
  exact (sub_lt_sub_iff_right (phiMu m a)).mp hb

private theorem exists_padding_error {ε δ a : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (ha : 0 ≤ a) (hcost : phiMu (1-ε) a < δ) :
    ∃ ε' ∈ Ioo (0 : ℝ) ε,
      let μ := (1-ε)/(1-ε')
      μ ∈ Ioo (0 : ℝ) 1 ∧ 1-μ*(1-ε') = ε ∧ phiMu μ a < δ := by
  let μ₀ := 1-ε
  have hm₀ : μ₀ ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr hε₁, sub_le_self 1 hε₀.le⟩
  let e := fun k : ℕ => ε / (2 + (k : ℝ))
  have he (k : ℕ) : e k ∈ Ioo (0 : ℝ) ε := by
    have hk : 1 < 2 + (k : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) k]
    have hpos : 0 < 2 + (k : ℝ) := zero_lt_one.trans hk
    exact ⟨div_pos hε₀ hpos, (div_lt_iff₀ hpos).mpr (lt_mul_of_one_lt_right hε₀ hk)⟩
  let v := fun k => μ₀/(1-e k)
  have hv (k : ℕ) : v k ∈ Ioo (0 : ℝ) 1 := by
    have h : 0 < 1-e k := sub_pos.mpr ((he k).2.trans hε₁)
    exact ⟨div_pos hm₀.1 h, (div_lt_one h).mpr (sub_lt_sub_left (he k).2 1)⟩
  have hvlim : Tendsto v atTop (𝓝 μ₀) := padding_fraction_tendsto ε
  have hv' (k : ℕ) : v k ∈ Ioc (0 : ℝ) 1 := ⟨(hv k).1,(hv k).2.le⟩
  have hcost' : phiMu μ₀ a < δ := hcost
  have hless := phi_eventually_lt_fixed hm₀ ha hv' hvlim hcost'
  obtain ⟨k,hk⟩ := hless.exists
  have hExact : 1-v k*(1-e k) = ε := by
    have h : 1-e k ≠ 0 := (sub_pos.mpr ((he k).2.trans hε₁)).ne'
    dsimp only [v]
    rw [div_mul_cancel₀ _ h]
    dsimp only [μ₀]
    ring
  refine ⟨e k, he k, ?_⟩
  change v k ∈ Ioo (0 : ℝ) 1 ∧ 1-v k*(1-e k) = ε ∧ phiMu (v k) a < δ
  exact And.intro (hv k) (And.intro hExact hk)

/-- Every shift strictly below the limiting root can be approached using
a smaller active-message error and a strict KL budget. -/
theorem average_achievable_parameters {ε δ b : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hδ : 0 < δ) (hb : b < phiRoot (1-ε) δ) :
    ∃ a > 0, b < a ∧ ∃ ε' ∈ Ioo (0 : ℝ) ε,
      let μ := (1-ε)/(1-ε')
      μ ∈ Ioo (0 : ℝ) 1 ∧ 1-μ*(1-ε') = ε ∧ phiMu μ a < δ := by
  have hm₀ : 1-ε ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr hε₁, sub_le_self 1 hε₀.le⟩
  obtain ⟨hpos,hroot⟩ := phiRoot_spec hm₀ hδ
  let a := (max 0 b + phiRoot (1-ε) δ)/2
  have htop : max 0 b < phiRoot (1-ε) δ := max_lt hpos hb
  have ha : 0 < a := half_pos (add_pos_of_nonneg_of_pos (le_max_left 0 b) hpos)
  have hba : b < a := by dsimp only [a]; linarith only [htop, le_max_right (0 : ℝ) b]
  have harp : a < phiRoot (1-ε) δ := by dsimp only [a]; linarith only [htop]
  have hcost : phiMu (1-ε) a < δ := (phi_strictMono hm₀ ha.le hpos.le harp).trans_eq hroot
  exact ⟨a, ha, hba, exists_padding_error hε₀ hε₁ ha.le hcost⟩

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``average_achievable_parameters
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "average_achievable_parameters depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
