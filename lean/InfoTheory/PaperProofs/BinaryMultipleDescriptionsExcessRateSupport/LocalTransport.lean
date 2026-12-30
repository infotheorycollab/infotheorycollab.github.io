import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Transport

/-!
# Lemma 9 (local transport), parts (i)–(ii)

For a law of `(Y₀, Y₁, Y₂) ∈ {0,1}³` write `t = P(Y₀=1) - ½`, `m_j = P(Y_j = 1)`,
`c = P(Y₁=Y₂=1) - m₁m₂`, `u = (m₁+m₂)/2 - q`, `y = (m₁-m₂)/2`, `d_Y = P(Y₀≠Y₁) + P(Y₀≠Y₂)` and
`δ_Y = (s - d_Y)/2`.  Then (i) `δ_Y ≤ c - s u + u² - y²` and `δ_Y ≤ u - t` (and the complemented
`δ_Y ≤ (s - u) + t`), and (ii) if `δ_Y ≥ 0`, `√2 δ_Y ≤ |c| + s|t| + 8c²/s² + 2t²`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real

/-- Bit value as a real number. -/
def bv (b : Bool) : ℝ := if b then 1 else 0

/-- Real core of Lemma 9(ii) in the reduced case `u ≤ s/2`. -/
theorem local_core (δ c u t : ℝ) (hu : u ≤ sC / 2) (hδ0 : 0 ≤ δ)
    (h1 : δ ≤ c - sC * u + u ^ 2) (h2 : δ ≤ u - t) :
    Real.sqrt 2 * δ ≤ |c| + sC * |t| + 8 * c ^ 2 / sC ^ 2 + 2 * t ^ 2 := by
  have hs := sC_pos
  have huc : u * (sC - u) ≤ c := by nlinarith
  have habs : |u| ≤ 2 * |c| / sC + |t| := by
    rcases le_or_gt 0 u with h | h
    · have : u * (sC / 2) ≤ c := by nlinarith
      have hu' : u ≤ 2 * |c| / sC := by
        rw [le_div_iff₀ hs]; nlinarith [le_abs_self c]
      rw [abs_of_nonneg h]; linarith [abs_nonneg t]
    · rw [abs_of_neg h]
      have : -t ≤ |t| := neg_le_abs t
      have : 0 ≤ 2 * |c| / sC := by positivity
      linarith
  have hu2 : u ^ 2 ≤ 8 * c ^ 2 / sC ^ 2 + 2 * t ^ 2 := by
    have hsq : u ^ 2 ≤ (2 * |c| / sC + |t|) ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) habs 2
    have : (2 * |c| / sC + |t|) ^ 2 ≤ 2 * (2 * |c| / sC) ^ 2 + 2 * |t| ^ 2 := by
      nlinarith [sq_nonneg (2 * |c| / sC - |t|)]
    have e1 : (2 * |c| / sC) ^ 2 = 4 * c ^ 2 / sC ^ 2 := by
      rw [div_pow, mul_pow, sq_abs]; ring
    rw [e1, sq_abs] at this
    have e2 : 2 * (4 * c ^ 2 / sC ^ 2) = 8 * c ^ 2 / sC ^ 2 := by ring
    linarith
  have hsqrt : Real.sqrt 2 = 1 + sC := by unfold sC; ring
  rw [hsqrt]
  have hst : -sC * t ≤ sC * |t| := by nlinarith [neg_abs_le t]
  nlinarith [le_abs_self c]

/-- Expectation under a law `p` of `(Y₀, Y₁, Y₂)` on `{0,1}³`. -/
def triE (p : Bool → Bool → Bool → ℝ) (f : Bool → Bool → Bool → ℝ) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, ∑ e : Bool, p a b e * f a b e

/-- **Lemma 9 (i)–(ii).**  For every law of `(Y₀,Y₁,Y₂)` on `{0,1}³`, the two transport bounds
(and the complemented one) hold, and if `δ_Y ≥ 0` then
`√2 δ_Y ≤ |c| + s|t| + 8c²/s² + 2t²`. -/
theorem local_transport_ii (p : Bool → Bool → Bool → ℝ) (hp : ∀ a b e, 0 ≤ p a b e)
    (hsum : triE p (fun _ _ _ => 1) = 1) :
    let t := triE p (fun y₀ _ _ => bv y₀) - 1 / 2
    let m₁ := triE p (fun _ y₁ _ => bv y₁)
    let m₂ := triE p (fun _ _ y₂ => bv y₂)
    let c := triE p (fun _ y₁ y₂ => bv y₁ * bv y₂) - m₁ * m₂
    let u := (m₁ + m₂) / 2 - qC
    let y := (m₁ - m₂) / 2
    let dY := triE p (fun y₀ y₁ y₂ => ind y₀ y₁ + ind y₀ y₂)
    let δY := (sC - dY) / 2
    (δY ≤ c - sC * u + u ^ 2 - y ^ 2 ∧ δY ≤ u - t ∧ δY ≤ (sC - u) + t) ∧
    (0 ≤ δY → Real.sqrt 2 * δY ≤ |c| + sC * |t| + 8 * c ^ 2 / sC ^ 2 + 2 * t ^ 2) := by
  intro t m₁ m₂ c u y dY δY
  have hq1 : sC / 2 - qC + qC ^ 2 = 0 := by linear_combination (-1 / 2 : ℝ) * two_q_one_sub_q
  have hq2 : sC / 2 - 1 / 2 + qC = 0 := by linear_combination (-1 / 2 : ℝ) * one_sub_two_q
  have hd1 : m₁ + m₂ - 2 * (c + m₁ * m₂) ≤ dY := by
    simp only [c, m₁, m₂, dY, triE, bv, ind, Fintype.sum_bool]
    simp only [triE, Fintype.sum_bool] at hsum
    have := hp true true true; have := hp true true false; have := hp true false true
    have := hp true false false; have := hp false true true; have := hp false true false
    have := hp false false true; have := hp false false false
    norm_num; linarith
  have hd2 : 1 - m₁ - m₂ + 2 * t ≤ dY := by
    simp only [t, m₁, m₂, dY, triE, bv, ind, Fintype.sum_bool]
    simp only [triE, Fintype.sum_bool] at hsum
    have := hp true true true; have := hp true true false; have := hp true false true
    have := hp true false false; have := hp false true true; have := hp false true false
    have := hp false false true; have := hp false false false
    norm_num; linarith
  have hd3 : m₁ + m₂ - 1 - 2 * t ≤ dY := by
    simp only [t, m₁, m₂, dY, triE, bv, ind, Fintype.sum_bool]
    simp only [triE, Fintype.sum_bool] at hsum
    have := hp true true true; have := hp true true false; have := hp true false true
    have := hp true false false; have := hp false true true; have := hp false true false
    have := hp false false true; have := hp false false false
    norm_num; linarith
  have hm1 : m₁ = qC + u + y := by simp only [u, y]; ring
  have hm2 : m₂ = qC + u - y := by simp only [u, y]; ring
  have b1 : δY ≤ c - sC * u + u ^ 2 - y ^ 2 := by
    simp only [δY]; rw [hm1, hm2] at hd1
    have h12 := one_sub_two_q
    have hqu : 2 * qC * u - u = -(sC * u) := by linear_combination (-u) * h12
    nlinarith [hd1, hq1, hqu]
  have b2 : δY ≤ u - t := by
    simp only [δY]; rw [hm1, hm2] at hd2; linarith
  have b3 : δY ≤ (sC - u) + t := by
    simp only [δY]; rw [hm1, hm2] at hd3; linarith
  refine ⟨⟨b1, b2, b3⟩, fun hδ => ?_⟩
  have b1' : δY ≤ c - sC * u + u ^ 2 := by nlinarith [sq_nonneg y]
  rcases le_or_gt u (sC / 2) with hu | hu
  · exact local_core δY c u t hu hδ b1' b2
  · have h := local_core δY c (sC - u) (-t) (by linarith) hδ (by nlinarith) (by linarith)
    simpa [abs_neg, neg_sq] using h

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
