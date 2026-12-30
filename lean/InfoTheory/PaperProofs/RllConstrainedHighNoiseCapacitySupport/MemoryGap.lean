import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.OrderGap

/-! Corollary 2. The two channels share the same positive constants
for a given fractional shortfall in memory. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

def lengthFactor (J : ℝ) := (2*biasOpt J)⁻¹

lemma ideal_length_factor (J t : ℝ) : idealLength J t = lengthFactor J*corrScale t := by
  unfold idealLength lengthFactor
  rw [div_eq_mul_inv,mul_comm]

lemma length_factor_bounds {F : ℝ → ℝ} {J l u : ℝ} (hF : StableProfile F J)
    (hu : 0 < u)
    (h1 : 8*profileC J*l^2 < 3) (h2 : 3 < 8*profileC J*u^2) :
    l < lengthFactor J ∧ lengthFactor J < u := by
  obtain ⟨ha,_,_,he⟩ := biasOpt_bounds J hF.lower hF.upper
  have hp : 0 < biasOpt J := by linarith
  have h : 8*profileC J*(lengthFactor J)^2 = 3 := by
    unfold lengthFactor
    rw [he]
    field_simp
    ring
  have h0 : 0 < lengthFactor J := by unfold lengthFactor; positivity
  have hc : 0 ≤ 8*profileC J := by rw [he]; positivity
  constructor
  · by_contra! hb
    exact h1.not_ge (h.symm.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h0.le hb 2) hc))
  by_contra! hb
  exact h2.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hb 2) hc).trans_eq h)

theorem length_factor_decimals :
    (1.0898 < lengthFactor (Real.log 2-1/2) ∧ lengthFactor (Real.log 2-1/2) < 1.0899) ∧
    (1.1447 < lengthFactor (1/6) ∧ lengthFactor (1/6) < 1.1448) := by
  obtain ⟨h1,h2,h3,h4⟩ := profileC_decimals
  constructor
  · exact length_factor_bounds stable_bec (by norm_num) (by linarith) (by linarith)
  exact length_factor_bounds stable_bsc (by norm_num) (by linarith) (by linarith)

theorem markov_capacity_gap {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧
    (∀ t : ℝ, ∀ (ht : 0 ≤ t) (hu : t ≤ 1), t ≤ t₀ →
      ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ (1-η)*idealLength (Real.log 2-1/2) t →
      c*t^(5/3:ℝ) ≤ constrainedCapacity (erasureDmc t ht hu) -
        markovCapacity (erasureDmc t ht hu) m) ∧
    (∀ p : ℝ, ∀ (hp : 0 ≤ p) (hu : p ≤ 1), (1-2*p)^2 ≤ t₀ →
      ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ (1-η)*idealLength (1/6) ((1-2*p)^2) →
      c*((1-2*p)^2)^(5/3:ℝ) ≤ constrainedCapacity (bsc p hp hu) -
        markovCapacity (bsc p hp hu) m) := by
  have hq : 0 ≤ 1-η := by linarith
  have hq' : 1-η < 1 := by linarith
  obtain ⟨a,s,ha,hs,hs',hea⟩ := order_gap stable_bec hq hq'
  obtain ⟨b,u,hb,hu,hu',heb⟩ := order_gap stable_bsc hq hq'
  refine ⟨min a b,min s u,by positivity,by positivity,?_,?_⟩
  · intro t ht ht' hsmall m _ hm
    have hw := bec_stationary_reduction t ht ht'
    rcases ht.eq_or_lt with hz|hp
    · have h := sub_nonneg.mpr (markov_capacity_le _ hw m)
      exact le_trans (by rw [← hz,Real.zero_rpow (by norm_num : (5/3:ℝ) ≠ 0),mul_zero]) h
    have hts := hsmall.trans (min_le_left _ _)
    have hc := (high_noise_capacity.1 t hp (hts.trans hs')).2
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ht _)).trans
      (hea _ hw t (t*Real.log 2) hp hts hc (fun S _ => bec_witness S t ht ht') m hm)
  intro p hp hp' hsmall m _ hm
  have hw := bsc_stationary_reduction p hp hp'
  rcases (sq_nonneg (1-2*p)).eq_or_lt with hz|ht
  · have h := sub_nonneg.mpr (markov_capacity_le _ hw m)
    exact le_trans (by rw [← hz,Real.zero_rpow (by norm_num : (5/3:ℝ) ≠ 0),mul_zero]) h
  have htu := hsmall.trans (min_le_right _ _)
  have hc := (high_noise_capacity.2 p hp hp' ht (htu.trans hu')).2
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ht.le _)).trans
    (heb _ hw _ _ ht htu hc (fun S _ => bsc_witness S p hp hp') m hm)

end
run_cmd do
  for result in #[``ideal_length_factor, ``length_factor_bounds, ``length_factor_decimals, ``markov_capacity_gap] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
