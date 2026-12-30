import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BinomialBandLower
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SpectralBandWeights
import Mathlib.Data.Nat.Choose.Sum

/-! The weighted square-root obstruction on a central Hamming band. -/

open Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def centralBandLo (C : ℝ) (n : ℕ) : ℕ :=
  ⌈(n : ℝ) / 2 - C * Real.sqrt n⌉₊

noncomputable def centralBandHi (C : ℝ) (n : ℕ) : ℕ :=
  ⌊(n : ℝ) / 2 + C * Real.sqrt n⌋₊

noncomputable def binomialWordWeight (n j : ℕ) : ℝ :=
  (n.choose j : ℝ) / 2 ^ n

private theorem binomialWordWeight_band_sum_le_one (n lo hi : ℕ) (hhi : hi ≤ n) :
    (∑ j ∈ Finset.Icc lo hi, binomialWordWeight n j) ≤ 1 := by
  have hsub : Finset.Icc lo hi ⊆ Finset.range (n + 1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hj).2.trans hhi))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by
    unfold binomialWordWeight; positivity)).trans_eq ?_
  simp only [binomialWordWeight, ← Finset.sum_div]
  rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

private theorem centralBand_estimates {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      0 < Real.sqrt n ∧ 0 < centralBandLo C n ∧ centralBandHi C n < n ∧
      C * Real.sqrt n ≤ ((centralBandHi C n - centralBandLo C n : ℕ) : ℝ) ∧
      ∀ j ∈ Finset.Icc (centralBandLo C n) (centralBandHi C n),
        ((j : ℝ) - (n - j : ℕ)) ^ 2 ≤ (4 * C ^ 2) * n := by
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop (max (4 * C + 2) (2 / C))] with n hn
  let r := Real.sqrt (n : ℝ)
  let lo := centralBandLo C n
  let hi := centralBandHi C n
  have hr : 0 < r := by
    have h := (le_max_left (4 * C + 2) (2 / C)).trans hn
    linarith
  have hr2 : r ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hquarter : C * r ≤ (n : ℝ) / 4 := by
    have hb : 0 ≤ r - 4 * C := by
      have h := (le_max_left (4 * C + 2) (2 / C)).trans hn
      linarith
    nlinarith only [mul_nonneg hr.le hb, hr2]
  have har : (2 : ℝ) ≤ C * r := by
    have h := (div_le_iff₀ hC).1 ((le_max_right (4 * C + 2) (2 / C)).trans hn)
    linarith
  have hnpos : (0 : ℝ) < n := by nlinarith only [hr2, pow_pos hr 2]
  have hlo_nonneg : 0 ≤ (n : ℝ) / 2 - C * r := by linarith
  have hhi_nonneg : 0 ≤ (n : ℝ) / 2 + C * r := by positivity
  have hlo₁ : (n : ℝ) / 2 - C * r ≤ lo := Nat.le_ceil _
  have hlo₂ : (lo : ℝ) < (n : ℝ) / 2 - C * r + 1 := Nat.ceil_lt_add_one hlo_nonneg
  have hhi₁ : (n : ℝ) / 2 + C * r - 1 < hi := Nat.sub_one_lt_floor _
  have hhi₂ : (hi : ℝ) ≤ (n : ℝ) / 2 + C * r := Nat.floor_le hhi_nonneg
  have hlo : 0 < lo := by
    exact_mod_cast (show (0 : ℝ) < lo by linarith)
  have hhi : hi < n := by
    exact_mod_cast (show (hi : ℝ) < n by linarith)
  have horder : lo ≤ hi := by
    exact_mod_cast (show (lo : ℝ) ≤ hi by linarith)
  have hwidth : C * r ≤ ((hi - lo : ℕ) : ℝ) := by
    rw [Nat.cast_sub horder]
    linarith
  refine ⟨hr, hlo, hhi, hwidth, fun j hj => ?_⟩
  obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
  have hjlo : (lo : ℝ) ≤ j := by exact_mod_cast hj₁
  have hjhi : (j : ℝ) ≤ hi := by exact_mod_cast hj₂
  have hshift : |(j : ℝ) - (n : ℝ) / 2| ≤ C * r := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC.le hr.le)).2 hshift
  rw [sq_abs, mul_pow, hr2] at hsq
  rw [Nat.cast_sub (hj₂.trans hhi.le)]
  nlinarith only [hsq]

/-- Matching a near-total fraction of words in the central Hamming band
requires at least a constant times its number of integer weight layers. -/
theorem spectral_centralBand_thresholds_atTop {F : Type*} [Field F] [DecidableEq F]
    {C : ℝ} (hC : 0 < C) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (α : F) (K : Finset ℕ) (c : ℕ → F) (β : ℝ), α ≠ 0 → α ≠ 1 → 0 < β → β ≤ β₀ →
      let lo := centralBandLo C n
      let hi := centralBandHi C n
      let bad := (Finset.Icc lo hi).filter fun j => (∑ k ∈ K, if j ≤ k then c k else 0) ≠ α ^ j
      (∑ j ∈ bad, binomialWordWeight n j) ≤ β * ∑ j ∈ Finset.Icc lo hi, binomialWordWeight n j →
      (C / 2) * Real.sqrt n ≤ K.card := by
  let a := Real.sqrt Real.pi / (Stirling.stirlingSeq 1 ^ 2 * Real.exp (4 * C ^ 2)) / 2
  have ha : 0 < a := by
    have hp := Real.pi_pos
    have hu := Stirling.stirlingSeq'_pos 0
    dsimp [a]
    positivity
  refine ⟨a * C / 4, by positivity, ?_⟩
  filter_upwards [centralBand_estimates hC] with n h
  obtain ⟨hr, hlo, hhi, hwidth, hcenter⟩ := h
  intro α K c β hα₀ hα₁ hβ hβ₀
  let lo := centralBandLo C n
  let hi := centralBandHi C n
  let bad := (Finset.Icc lo hi).filter fun j => (∑ k ∈ K, if j ≤ k then c k else 0) ≠ α ^ j
  change (∑ j ∈ bad, binomialWordWeight n j) ≤ β * ∑ j ∈ Finset.Icc lo hi, binomialWordWeight n j →
      (C / 2) * Real.sqrt n ≤ (K.card : ℝ)
  intro hmatch
  have hw (j : ℕ) (hj : j ∈ Finset.Icc lo hi) : a / Real.sqrt n ≤ binomialWordWeight n j := by
    obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj
    have hj' : 0 < j := hlo.trans_le hjlo
    have hk' : 0 < n - j := Nat.sub_pos_of_lt (hjhi.trans_lt hhi)
    have hsum : j + (n - j) = n := Nat.add_sub_of_le (hjhi.trans hhi.le)
    have hcenter' : ((j : ℝ) - (n - j : ℕ)) ^ 2 ≤
        (4 * C ^ 2) * ((j : ℝ) + (n - j : ℕ)) := by
      rw [← Nat.cast_add, hsum]
      exact hcenter j hj
    have hbound := binomial_mass_lower_near_center hj' hk' hcenter'
    rw [← Nat.cast_add, hsum] at hbound
    refine le_trans ?_ hbound
    have hsqrt : Real.sqrt (2 * (n : ℝ)) ≤ 2 * Real.sqrt n := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [Nat.cast_nonneg (α := ℝ) n]
    unfold a
    rw [div_div]
    have hnpos : (0 : ℝ) < n := Real.sqrt_pos.mp hr
    exact div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr (mul_pos (by norm_num) hnpos)) hsqrt
  have hweighted : (∑ j ∈ bad, binomialWordWeight n j) ≤ β :=
    hmatch.trans ((mul_le_mul_of_nonneg_left (binomialWordWeight_band_sum_le_one n lo hi hhi.le) hβ.le).trans_eq
      (mul_one β))
  have hband := thresholdBand_weighted_card_bound α hα₀ hα₁ K c lo hi (binomialWordWeight n)
    (show 0 < a / Real.sqrt n by positivity) hw hweighted
  have herr : β / (a / Real.sqrt n) ≤ C / 4 * Real.sqrt n := by
    rw [div_div_eq_mul_div]
    apply (div_le_iff₀ ha).2
    nlinarith only [mul_le_mul_of_nonneg_right hβ₀ hr.le]
  linarith only [hwidth, hband, herr]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
