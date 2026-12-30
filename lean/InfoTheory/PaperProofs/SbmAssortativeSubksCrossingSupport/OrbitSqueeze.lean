import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitDominance

/-! Recover the limiting root by bracketing with two fixed slopes. -/
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology Real
variable {q : ℕ} {t c x p d : ℝ}

theorem threshold_squeeze {k : ℝ} (hq : 3 ≤ q) (hc : 0 ≤ c) (r : ℝ → ℝ)
    (hr : StrictMonoOn r (Ioi 0)) (hk : 0 < k) (he : r k = 1)
    (hl : ∀ z : ℝ, 0 < z → Tendsto (fun ε => pathValue q c (exp (-ε)) (1+z*ε))
      (𝓝[>] 0) (𝓝 (r z))) :
    Tendsto (fun ε => (pathThreshold q c (exp (-ε))-1)/ε) (𝓝[>] 0) (𝓝 k) := by
  have ht {ε : ℝ} (hε : 0 < ε) : exp (-ε) ∈ domain q ∧ exp (-ε) < 1 := by
    have h := exp_lt_one_iff.mpr (neg_neg_of_pos hε)
    exact ⟨unit_domain hq ⟨(exp_pos _).le,h.le⟩, h⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨z,hz,hzk⟩ := exists_between (max_lt ha hk)
    have hz' := (le_max_right a 0).trans_lt hz
    have h₁ := (hr hz' hk hzk).trans_eq he
    filter_upwards [self_mem_nhdsWithin, (hl z hz').eventually (gt_mem_nhds h₁)] with ε hε h
    have hε' : 0 < ε := hε
    obtain ⟨hs,hu⟩ := ht hε'
    have hspec := pathThreshold_spec hq hc hs hu (exp_pos _).ne'
    have hd : 1 < 1 + z*ε := lt_add_of_pos_right _ (mul_pos hz' hε')
    have hx := ((pathValue_strict hq hc hs hu (exp_pos _).ne').lt_iff_lt hd hspec.1).mp
      (lt_of_lt_of_eq h hspec.2.symm)
    apply ((le_max_left a 0).trans_lt hz).trans
    rw [lt_div_iff₀ hε']
    change 1 + z*ε < pathThreshold q c (exp (-ε)) at hx
    linarith only [hx]
  · intro b hb
    have hb' := hk.trans hb
    have h₁ := he.symm.trans_lt (hr hk hb' hb)
    filter_upwards [self_mem_nhdsWithin, (hl b hb').eventually (lt_mem_nhds h₁)] with ε hε h
    have hε' : 0 < ε := hε
    obtain ⟨hs,hu⟩ := ht hε'
    have hspec := pathThreshold_spec hq hc hs hu (exp_pos _).ne'
    have hd : 1 < 1 + b*ε := lt_add_of_pos_right _ (mul_pos hb' hε')
    have hx := ((pathValue_strict hq hc hs hu (exp_pos _).ne').lt_iff_lt hspec.1 hd).mp
      (lt_of_eq_of_lt hspec.2 h)
    rw [div_lt_iff₀ hε']
    change pathThreshold q c (exp (-ε)) < 1 + b*ε at hx
    linarith only [hx]
run_cmd do
  for result in #[``threshold_squeeze] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
