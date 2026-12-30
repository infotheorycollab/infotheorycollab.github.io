import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.Region

/-!
# The minimum-distortion trichotomy on the Gaussian Berger–Tung sum-rate face

At target rates `(-½ log₂ p, -½ log₂ q)` the sum-rate face is the hyperbola
`u w = α/(pq) + r²` in `(u, w) = (1 + α b₁, 1 + α b₂)`.  Either corner `A` is active
(`E₁₁ ≥ c² E₂₂` there), or corner `B` is active, or the interior balance point
`u = √K / c`, `w = c √K` is feasible.
-/

open Real

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- Lemma 2(b) in usable form: to put `(-½ log₂ p, -½ log₂ q)` into `gaussBTPoints r c d` it
suffices to bound the corner-`A` distortion when corner `A` is active, the corner-`B` distortion
when corner `B` is active, and the balance distortion. -/
theorem mem_of_trichotomy {r c d p q : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (hA : c ^ 2 * q * ((1 - r ^ 2) + r ^ 2 * p * q) ≤ p * ((1 - r ^ 2) + r ^ 2 * q) ^ 2 →
      dCornerA r c p q ≤ d)
    (hB : p * ((1 - r ^ 2) + r ^ 2 * p * q) ≤ c ^ 2 * q * ((1 - r ^ 2) + r ^ 2 * p) ^ 2 →
      dCornerB r c p q ≤ d)
    (hBal : dBalance r c p q ≤ d) :
    ((-(1 / 2)) * log2 p, (-(1 / 2)) * log2 q) ∈ gaussBTPoints r c d := by
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  have hpq : 0 < p * q := mul_pos hp hq
  by_cases cA : c ^ 2 * q * ((1 - r ^ 2) + r ^ 2 * p * q) ≤ p * ((1 - r ^ 2) + r ^ 2 * q) ^ 2
  · exact mem_cornerA hr0 hr1 hp hp1 hq hq1 (hA cA)
  by_cases cB : p * ((1 - r ^ 2) + r ^ 2 * p * q) ≤ c ^ 2 * q * ((1 - r ^ 2) + r ^ 2 * p) ^ 2
  · exact mem_cornerB hr0 hr1 hp hp1 hq hq1 (hB cB)
  push_neg at cA cB
  set K := (1 - r ^ 2) / (p * q) + r ^ 2 with hK
  have hKpos : 0 < K := by positivity
  set s := Real.sqrt K with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hKpos
  have hss : s ^ 2 = K := Real.sq_sqrt hKpos.le
  have hKpq : K * (p * q) = (1 - r ^ 2) + r ^ 2 * p * q := by rw [hK]; field_simp; try ring
  refine mem_of_face (u := s / c) (w := c * s) hr0 hr1 hp hp1 hq hq1 ?_ ?_ ?_ ?_
  · -- `u_min = h_p / p < √K / c` because corner `B` is inactive.
    have hu : 1 + (1 - r ^ 2) * (1 / p - 1) = ((1 - r ^ 2) + r ^ 2 * p) / p := by
      field_simp; ring
    rw [hu, div_le_div_iff₀ hp hc]
    have hhp : 0 < (1 - r ^ 2) + r ^ 2 * p := by positivity
    -- square both sides
    have h2 : (((1 - r ^ 2) + r ^ 2 * p) * c) ^ 2 ≤ (s * p) ^ 2 := by
      have : (s * p) ^ 2 * q = p * ((1 - r ^ 2) + r ^ 2 * p * q) := by
        rw [mul_pow, hss, ← hKpq]; ring
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2
  · have hw : 1 + (1 - r ^ 2) * (1 / q - 1) = ((1 - r ^ 2) + r ^ 2 * q) / q := by
      field_simp; ring
    rw [hw, div_le_iff₀ hq]
    have hhq : 0 < (1 - r ^ 2) + r ^ 2 * q := by positivity
    have h2 : ((1 - r ^ 2) + r ^ 2 * q) ^ 2 ≤ (c * s * q) ^ 2 := by
      have : (c * s * q) ^ 2 * p = c ^ 2 * q * ((1 - r ^ 2) + r ^ 2 * p * q) := by
        rw [mul_pow, mul_pow, hss, ← hKpq]; ring
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2
  · field_simp; rw [hss]; linarith [hKpq, show K * p * q = K * (p * q) by ring]
  · have : (c * s + c ^ 2 * (s / c) - 2 * c * r) * (p * q) = dBalance r c p q := by
      unfold dBalance
      have hsq : Real.sqrt ((1 - r ^ 2) * p * q + r ^ 2 * p ^ 2 * q ^ 2) = s * (p * q) := by
        rw [hs, ← Real.sqrt_sq hpq.le, ← Real.sqrt_mul hKpos.le]
        congr 1; rw [hK]; field_simp; try ring
      rw [hsq]; field_simp; ring
    rw [this]; exact hBal

/-- Sensor exchange: corner `B` at `(c, p, q)` is `c²` times corner `A` at `(1/c, q, p)`. -/
theorem dCornerB_eq (r c p q : ℝ) (hc : 0 < c) :
    dCornerB r c p q = c ^ 2 * dCornerA r (1 / c) q p := by
  unfold dCornerA dCornerB
  have : (1 - r ^ 2) + r ^ 2 * q * p = (1 - r ^ 2) + r ^ 2 * p * q := by ring
  rw [this]
  field_simp
  try ring

/-- `√(α p q + r² p² q²) - r p q ≤ √(α p q)`, so the balance distortion is at most `2 c √(α p q)`. -/
theorem dBalance_le {r c p q : ℝ} (hc : 0 < c) (hr0 : 0 < r) (hα : 0 ≤ 1 - r ^ 2)
    (hp : 0 < p) (hq : 0 < q) :
    dBalance r c p q ≤ 2 * c * Real.sqrt ((1 - r ^ 2) * p * q) := by
  unfold dBalance
  have hA : 0 ≤ (1 - r ^ 2) * p * q := by positivity
  have key : Real.sqrt ((1 - r ^ 2) * p * q + r ^ 2 * p ^ 2 * q ^ 2) ≤
      Real.sqrt ((1 - r ^ 2) * p * q) + r * p * q := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hA, Real.sqrt_nonneg ((1 - r ^ 2) * p * q),
      mul_nonneg (Real.sqrt_nonneg ((1 - r ^ 2) * p * q)) (by positivity : (0 : ℝ) ≤ r * p * q)]
  nlinarith

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
