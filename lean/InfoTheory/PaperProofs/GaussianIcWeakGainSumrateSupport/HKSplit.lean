import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.HKRegion

/-!
# Theorem 5(b): the explicit single-phase power split that attains the maximum
-/

noncomputable section
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open Real Set
open InfoTheory.Problems.GaussianInterferenceChannel
open InfoTheory.Known.Certificates.GaussianInterferenceChannel (cap basic_mem_region)

/-- The seven constraints of the region for one phase with common powers `c₁, c₂` and private
powers `u, v`. -/
def PhaseRates (a b c₁ u c₂ v R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧ 0 ≤ c₁ ∧ 0 ≤ u ∧ 0 ≤ c₂ ∧ 0 ≤ v ∧
  R₁ ≤ cap ((c₁ + u) / (1 + a ^ 2 * v)) ∧
  R₂ ≤ cap ((c₂ + v) / (1 + b ^ 2 * u)) ∧
  R₁ + R₂ ≤ cap ((c₁ + u + a ^ 2 * c₂) / (1 + a ^ 2 * v)) + cap (v / (1 + b ^ 2 * u)) ∧
  R₁ + R₂ ≤ cap (u / (1 + a ^ 2 * v)) + cap ((c₂ + v + b ^ 2 * c₁) / (1 + b ^ 2 * u)) ∧
  R₁ + R₂ ≤ cap ((u + a ^ 2 * c₂) / (1 + a ^ 2 * v)) + cap ((v + b ^ 2 * c₁) / (1 + b ^ 2 * u)) ∧
  2 * R₁ + R₂ ≤ cap ((c₁ + u + a ^ 2 * c₂) / (1 + a ^ 2 * v)) + cap (u / (1 + a ^ 2 * v)) +
    cap ((v + b ^ 2 * c₁) / (1 + b ^ 2 * u)) ∧
  R₁ + 2 * R₂ ≤ cap ((c₂ + v + b ^ 2 * c₁) / (1 + b ^ 2 * u)) + cap (v / (1 + b ^ 2 * u)) +
    cap ((u + a ^ 2 * c₂) / (1 + a ^ 2 * v))

/-- One phase is part of the region with coded time sharing. -/
theorem PhaseRates.mem {a b c₁ u c₂ v R₁ R₂ : ℝ} (h : PhaseRates a b c₁ u c₂ v R₁ R₂) :
    InGaussianHKRegion a b (c₁ + u) (c₂ + v) R₁ R₂ := by
  obtain ⟨r1, r2, n1, n2, n3, n4, h⟩ := h
  exact basic_mem_region ⟨r1, r2, c₁, u, c₂, v, n1, n2, le_rfl, n3, n4, le_rfl, h⟩

private lemma log2_nn {x : ℝ} (h : 1 ≤ x) : 0 ≤ log2 x := by
  have := log2_le one_pos h
  simpa [log2] using this

private lemma cap_ratio {X N Y : ℝ} (hN : 0 < N) (hY : 0 < Y) (h : N + X = Y) :
    cap (X / N) = (log2 Y - log2 N) / 2 := by
  rw [cap_div hN (by rw [h]; exact hY), h]; ring

/-- **Theorem 5(b), optimal split.**  For `P ≥ P₀(g)` one phase with private powers
`s* = (1-g)/(g(1+g))` and common powers `P - s*` supports the equal-rate pair of sum
`C((1+g)P) + ½ log₂ K(g)`. -/
theorem hk_split {a P : ℝ} (hg0 : 0 < a ^ 2) (hg1 : a ^ 2 < 1)
    (hP : (1 - (a ^ 2) ^ 3) / ((a ^ 2) ^ 3 * (1 + a ^ 2)) ≤ P) :
    PhaseRates a a (P - (1 - a ^ 2) / (a ^ 2 * (1 + a ^ 2))) ((1 - a ^ 2) / (a ^ 2 * (1 + a ^ 2)))
      (P - (1 - a ^ 2) / (a ^ 2 * (1 + a ^ 2))) ((1 - a ^ 2) / (a ^ 2 * (1 + a ^ 2)))
      ((cap ((1 + a ^ 2) * P) + 1 / 2 * log2 ((1 + a ^ 2) ^ 2 / (4 * a ^ 2))) / 2)
      ((cap ((1 + a ^ 2) * P) + 1 / 2 * log2 ((1 + a ^ 2) ^ 2 / (4 * a ^ 2))) / 2) := by
  have E : cap ((1 + a ^ 2) * P) + 1 / 2 * log2 ((1 + a ^ 2) ^ 2 / (4 * a ^ 2)) =
      GaussianICSymmetricHKSumRate.sumRateK (a ^ 2) P := by
    rw [GaussianICSymmetricHKSumRate.sumRateK, show P + a ^ 2 * P = (1 + a ^ 2) * P by ring]; ring
  rw [E]
  set g := a ^ 2 with hg
  set s : ℝ := (1 - g) / (g * (1 + g)) with hs
  set N : ℝ := 1 + g * s with hN
  set K : ℝ := (1 + g) ^ 2 / (4 * g) with hK
  have hs0 : 0 ≤ s := by positivity
  have hNp : 0 < N := by positivity
  have hKp : 0 < K := by positivity
  have hK1 : 1 ≤ K := by rw [hK, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (1 - g)]
  -- `N + s = K N²` (Gaussian private value) and `P ≥ s`
  have hNs : N + s = K * N ^ 2 := by simp only [hN, hs, hK]; field_simp; ring
  have hsP : s ≤ P := by
    refine le_trans ?_ hP
    rw [hs, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ g ^ 2 * (1 - g ^ 2) * (g * (1 + g)) := by
      have : 0 ≤ 1 - g ^ 2 := by nlinarith
      positivity
    nlinarith
  -- the key polynomial inequality `(1 + (1+g)P) K N² ≤ (1 + s + gP)²`
  set P₀ : ℝ := (1 - g ^ 3) / (g ^ 3 * (1 + g)) with hP₀
  have hfac : g * (1 + s + g * P) ^ 2 - (1 + (1 + g) * P) = g ^ 3 * (P - s) * (P - P₀) := by
    simp only [hs, hP₀]; field_simp; ring
  have hKN : K * N ^ 2 = 1 / g := by
    rw [← hNs]; simp only [hN, hs]; field_simp; ring
  have hpoly : (1 + (P + g * P)) * (K * N ^ 2) ≤ (1 + s + g * P) ^ 2 := by
    rw [hKN]
    have h1 : 0 ≤ g ^ 3 * (P - s) * (P - P₀) := by
      have : 0 ≤ P - s := by linarith
      have : 0 ≤ P - P₀ := by linarith
      positivity
    rw [mul_one_div, div_le_iff₀ hg0]
    nlinarith
  -- logarithmic facts
  have hA : 0 < 1 + (P + g * P) := by nlinarith
  have hB : 0 < 1 + s + g * P := by nlinarith
  have F1 : log2 (N + s) = log2 K + 2 * log2 N := by
    rw [hNs, log2_mul' hKp (by positivity), pow_two, log2_mul' hNp hNp]; ring
  have F2 : log2 (1 + (P + g * P)) + log2 K + 2 * log2 N ≤ 2 * log2 (1 + s + g * P) := by
    have := log2_le (by positivity) hpoly
    rw [log2_mul' hA (by positivity), log2_mul' hKp (by positivity), pow_two, log2_mul' hNp hNp,
      pow_two, log2_mul' hB hB] at this
    linarith
  have F3 : log2 (1 + s + g * P) ≤ log2 (N + P) :=
    log2_le hB (by simp only [hN]; nlinarith)
  have FK : 0 ≤ log2 K := log2_nn hK1
  have FA : 0 ≤ log2 (1 + (P + g * P)) := log2_nn (by nlinarith)
  -- the four distinct cap terms
  have cI : cap ((P - s + s) / (1 + a ^ 2 * s)) = (log2 (N + P) - log2 N) / 2 :=
    cap_ratio hNp (by linarith) (by simp only [hN, hg]; ring)
  have cF : cap ((P - s + s + a ^ 2 * (P - s)) / (1 + a ^ 2 * s)) =
      (log2 (1 + (P + g * P)) - log2 N) / 2 :=
    cap_ratio hNp hA (by simp only [hg]; ring)
  have cS : cap (s / (1 + a ^ 2 * s)) = (log2 (N + s) - log2 N) / 2 :=
    cap_ratio hNp (by linarith) (by simp only [hN, hg])
  have cX : cap ((s + a ^ 2 * (P - s)) / (1 + a ^ 2 * s)) =
      (log2 (1 + s + g * P) - log2 N) / 2 :=
    cap_ratio hNp hB (by simp only [hg]; ring)
  have hU : GaussianICSymmetricHKSumRate.sumRateK g P = log2 (1 + (P + g * P)) / 2 + log2 K / 2 := by
    unfold GaussianICSymmetricHKSumRate.sumRateK cap; ring
  have hU0 : 0 ≤ GaussianICSymmetricHKSumRate.sumRateK g P := by rw [hU]; positivity
  refine ⟨by linarith, by linarith, by linarith, hs0, by linarith, hs0, ?_⟩
  rw [cI, cF, cS, cX, hU]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The threshold `g*`: the unique root of `g³ + 5g² + 11g = 1` in `(0,1)`, its bracket, and the
two equivalent descriptions of the branch `g ≤ g*`. -/
theorem gstar_spec : ∃ gs ∈ Ioo (0.0873780253 : ℝ) 0.0873780255,
    gs ^ 3 + 5 * gs ^ 2 + 11 * gs = 1 ∧
    (∀ g ∈ Ioo (0 : ℝ) 1, g ^ 3 + 5 * g ^ 2 + 11 * g = 1 → g = gs) ∧
    (∀ g ∈ Ioo (0 : ℝ) 1, g ≤ gs ↔ g ^ 3 + 5 * g ^ 2 + 11 * g ≤ 1) ∧
    (∀ g ∈ Ioo (0 : ℝ) 1, g ≤ gs ↔ 1 / g ≤ ((1 + g) ^ 2 / (4 * g)) ^ 2) := by
  have hc : ContinuousOn (fun g : ℝ => g ^ 3 + 5 * g ^ 2 + 11 * g)
      (Icc 0.0873780253 0.0873780255) := by fun_prop
  obtain ⟨gs, h1, h2⟩ := intermediate_value_Ioo (by norm_num) hc
    (show (1 : ℝ) ∈ Ioo _ _ by constructor <;> norm_num)
  simp only at h2
  have g0 : 0 < gs := lt_trans (by norm_num) h1.1
  have key (g : ℝ) (hg : g ∈ Ioo (0 : ℝ) 1) :
      g ^ 3 + 5 * g ^ 2 + 11 * g - 1 = (g - gs) * (g ^ 2 + g * gs + gs ^ 2 + 5 * (g + gs) + 11) := by
    linear_combination h2
  have pos (g : ℝ) (hg : g ∈ Ioo (0 : ℝ) 1) :
      0 < g ^ 2 + g * gs + gs ^ 2 + 5 * (g + gs) + 11 := by
    have := hg.1; positivity
  have iff1 (g : ℝ) (hg : g ∈ Ioo (0 : ℝ) 1) : g ≤ gs ↔ g ^ 3 + 5 * g ^ 2 + 11 * g ≤ 1 := by
    have k := key g hg
    have p := pos g hg
    constructor <;> intro h
    · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) p.le
      linarith
    · by_contra hh
      have := mul_pos (sub_pos.2 (not_le.1 hh)) p
      linarith
  exact ⟨gs, h1, h2, fun g hg h => by
    have := key g hg
    rw [h, sub_self, eq_comm, mul_eq_zero] at this
    rcases this with h | h
    · linarith
    · exact absurd h (pos g hg).ne', iff1, fun g hg => by
    have fac : g ^ 2 * (((1 + g) ^ 2 / (4 * g)) ^ 2 - 1 / g) =
        (1 - g) * (1 - (g ^ 3 + 5 * g ^ 2 + 11 * g)) / 16 := by
      have := hg.1; field_simp; ring
    have g2 : 0 < g ^ 2 := by have := hg.1; positivity
    have d : 0 < 1 - g := sub_pos.2 hg.2
    rw [iff1 g hg]
    constructor <;> intro h
    · have : 0 ≤ g ^ 2 * (((1 + g) ^ 2 / (4 * g)) ^ 2 - 1 / g) := by
        rw [fac]; have := mul_nonneg d.le (sub_nonneg.2 h); linarith
      have := (mul_nonneg_iff_of_pos_left g2).1 this
      linarith
    · by_contra hh
      rw [not_le] at hh
      have a1 := mul_nonneg g2.le (sub_nonneg.2 h)
      rw [fac] at a1
      have := mul_pos d (sub_pos.2 hh)
      linarith⟩

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
