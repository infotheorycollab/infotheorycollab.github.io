import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Prop1

/-!
# Lemma 9(iii): the sharp constant near equilibrium (real-variable core)

If the side marginals `a, b` are within `ρ` of `q` and the covariance `c` is small, the lower bound
of Lemma 1(d) gives `c² ≤ (1+η)² q² I`, i.e. `|c| ≤ (1+η) √(I_r/K)` with `I = ln 2 · I_r`.
Explicit thresholds: `ρ ≤ min(q/2, sη/16)` and `|c| ≤ η q²/44`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real

/-- `x(1-x) ≤ s/2 + ρ` and `x ≥ q/2`, `1 - x ≥ 1/2` when `|x - q| ≤ ρ ≤ q/2`. -/
lemma near_q_facts (x ρ : ℝ) (hρq : ρ ≤ qC / 2) (hx : |x - qC| ≤ ρ) :
    qC / 2 ≤ x ∧ 1 / 2 ≤ 1 - x ∧ x * (1 - x) ≤ sC / 2 + ρ := by
  have hq := qC_bounds
  have h := abs_le.mp hx
  refine ⟨by linarith, by linarith, ?_⟩
  have e : x * (1 - x) - sC / 2 = (x - qC) * (1 - x - qC) := by
    have := two_q_one_sub_q; linear_combination (1 / 2 : ℝ) * this
  have h1 : (x - qC) * (1 - x - qC) ≤ |x - qC| * |1 - x - qC| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 : |1 - x - qC| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h3 : |x - qC| * |1 - x - qC| ≤ ρ * 1 :=
    mul_le_mul hx h2 (abs_nonneg _) (le_trans (abs_nonneg _) hx)
  linarith

/-- **Lemma 9(iii), real core.** -/
theorem near_eq (η ρ a b c I : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hρ0 : 0 ≤ ρ)
    (hρq : ρ ≤ qC / 2) (hρs : ρ ≤ sC * η / 16) (ha : |a - qC| ≤ ρ) (hb : |b - qC| ≤ ρ)
    (hc : |c| ≤ η * qC ^ 2 / 44)
    (hI : c ^ 2 / (2 * (a * (1 - a) * (b * (1 - b))))
      - |c| ^ 3 / 6 * (1 / (a * b) ^ 2 + 1 / (a * (1 - b)) ^ 2 + 1 / ((1 - a) * b) ^ 2
        + 1 / ((1 - a) * (1 - b)) ^ 2) ≤ I) :
    c ^ 2 ≤ (1 + η) ^ 2 * qC ^ 2 * I := by
  have hq := qC_bounds
  have hs := sC_bounds
  have hq0 : 0 < qC := qC_pos
  have hs0 : 0 < sC := sC_pos
  obtain ⟨ha1, ha2, ha3⟩ := near_q_facts a ρ hρq ha
  obtain ⟨hb1, hb2, hb3⟩ := near_q_facts b ρ hρq hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hA0 : 0 < a * (1 - a) := mul_pos ha0 (by linarith)
  have hB0 : 0 < b * (1 - b) := mul_pos hb0 (by linarith)
  set V := a * (1 - a) * (b * (1 - b)) with hV
  have hV0 : 0 < V := mul_pos hA0 hB0
  have hVle : V ≤ (sC / 2 + ρ) ^ 2 := by
    rw [hV, sq]; exact mul_le_mul ha3 hb3 hB0.le (by linarith)
  -- `2 (s/2 + ρ)² (1 - η/4) ≤ q²`
  have hsq : sC ^ 2 = 2 * qC ^ 2 := s_sq_eq
  have hη4 : 0 ≤ 1 - η / 4 := by linarith
  have hkey : 2 * (sC / 2 + ρ) ^ 2 * (1 - η / 4) ≤ qC ^ 2 := by
    have h1 : sC / 2 + ρ ≤ sC / 2 * (1 + η / 8) := by linarith
    have h2 : (sC / 2 + ρ) ^ 2 ≤ (sC / 2 * (1 + η / 8)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 2 * (sC / 2 * (1 + η / 8)) ^ 2 * (1 - η / 4)
        = qC ^ 2 * (1 - (3 * η ^ 2 / 64 + η ^ 3 / 256)) := by
      rw [mul_pow, div_pow, hsq]; ring
    have h4 : 0 ≤ qC ^ 2 * (3 * η ^ 2 / 64 + η ^ 3 / 256) := by positivity
    calc 2 * (sC / 2 + ρ) ^ 2 * (1 - η / 4)
        ≤ 2 * (sC / 2 * (1 + η / 8)) ^ 2 * (1 - η / 4) := by
          apply mul_le_mul_of_nonneg_right _ hη4; linarith
      _ = qC ^ 2 * (1 - (3 * η ^ 2 / 64 + η ^ 3 / 256)) := h3
      _ ≤ qC ^ 2 := by linarith
  have hc2 := sq_nonneg c
  -- first term: `c²/(2V) ≥ c² (1 - η/4)/q²`
  have hT1 : c ^ 2 * (1 - η / 4) / qC ^ 2 ≤ c ^ 2 / (2 * V) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : 2 * V * (1 - η / 4) ≤ qC ^ 2 := by
      have := mul_le_mul_of_nonneg_right hVle hη4
      linarith
    have := mul_le_mul_of_nonneg_left h5 hc2
    linarith
  -- second term: `|c|³/6 · S ≤ c² η/(4 q²)`
  have hcell : ∀ x y : ℝ, qC / 2 ≤ x → qC / 2 ≤ y → 1 / (x * y) ^ 2 ≤ 16 / qC ^ 4 := by
    intro x y hx hy
    have hxy : (qC / 2) ^ 2 ≤ x * y := by rw [sq]; exact mul_le_mul hx hy (by linarith) (by linarith)
    have : ((qC / 2) ^ 2) ^ 2 ≤ (x * y) ^ 2 := pow_le_pow_left₀ (by positivity) hxy 2
    have hxy0 : 0 < x * y := lt_of_lt_of_le (by positivity) hxy
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hS : 1 / (a * b) ^ 2 + 1 / (a * (1 - b)) ^ 2 + 1 / ((1 - a) * b) ^ 2
      + 1 / ((1 - a) * (1 - b)) ^ 2 ≤ 64 / qC ^ 4 := by
    have x1 := hcell a b ha1 hb1
    have x2 := hcell a (1 - b) ha1 (by linarith)
    have x3 := hcell (1 - a) b (by linarith) hb1
    have x4 := hcell (1 - a) (1 - b) (by linarith) (by linarith)
    have e : (64 : ℝ) / qC ^ 4 = 16 / qC ^ 4 + 16 / qC ^ 4 + 16 / qC ^ 4 + 16 / qC ^ 4 := by ring
    rw [e]
    exact add_le_add (add_le_add (add_le_add x1 x2) x3) x4
  have hk : |c| * 32 / (3 * qC ^ 4) ≤ η / (4 * qC ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 128 * qC ^ 2)
    have : 0 ≤ η * qC ^ 4 := by positivity
    linarith
  have hT2 : |c| ^ 3 / 6 * (1 / (a * b) ^ 2 + 1 / (a * (1 - b)) ^ 2 + 1 / ((1 - a) * b) ^ 2
        + 1 / ((1 - a) * (1 - b)) ^ 2) ≤ c ^ 2 * η / (4 * qC ^ 2) := by
    have h1 : |c| ^ 3 / 6 * (1 / (a * b) ^ 2 + 1 / (a * (1 - b)) ^ 2 + 1 / ((1 - a) * b) ^ 2
        + 1 / ((1 - a) * (1 - b)) ^ 2) ≤ |c| ^ 3 / 6 * (64 / qC ^ 4) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    have e : |c| ^ 3 / 6 * (64 / qC ^ 4) = c ^ 2 * (|c| * 32 / (3 * qC ^ 4)) := by
      rw [← sq_abs c]; field_simp; ring
    have h2 := mul_le_mul_of_nonneg_left hk hc2
    have e2 : c ^ 2 * (η / (4 * qC ^ 2)) = c ^ 2 * η / (4 * qC ^ 2) := by ring
    linarith
  -- combine
  have hI2 : c ^ 2 * (1 - η / 2) / qC ^ 2 ≤ I := by
    have e : c ^ 2 * (1 - η / 2) / qC ^ 2 = c ^ 2 * (1 - η / 4) / qC ^ 2 - c ^ 2 * η / (4 * qC ^ 2) := by
      field_simp; ring
    rw [e]; linarith
  have hI3 : c ^ 2 * (1 - η / 2) ≤ qC ^ 2 * I := by
    rw [div_le_iff₀ (by positivity)] at hI2; linarith
  have hpoly : 1 ≤ (1 + η) ^ 2 * (1 - η / 2) := by
    have e : (1 + η) ^ 2 * (1 - η / 2) = 1 + η / 2 * (3 - η ^ 2) := by ring
    have h1 : η ^ 2 ≤ 1 := pow_le_one₀ hη0.le hη1
    have h2 : 0 ≤ η / 2 * (3 - η ^ 2) := mul_nonneg (by linarith only [hη0]) (by linarith only [h1])
    rw [e]; linarith only [h2]
  have h3 := mul_le_mul_of_nonneg_left hpoly hc2
  have h4 : (1 + η) ^ 2 * (c ^ 2 * (1 - η / 2)) ≤ (1 + η) ^ 2 * (qC ^ 2 * I) :=
    mul_le_mul_of_nonneg_left hI3 (by positivity)
  have e3 : c ^ 2 * ((1 + η) ^ 2 * (1 - η / 2)) = (1 + η) ^ 2 * (c ^ 2 * (1 - η / 2)) := by ring
  have e4 : (1 + η) ^ 2 * (qC ^ 2 * I) = (1 + η) ^ 2 * qC ^ 2 * I := by ring
  linarith only [h3, h4, e3, e4]

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
