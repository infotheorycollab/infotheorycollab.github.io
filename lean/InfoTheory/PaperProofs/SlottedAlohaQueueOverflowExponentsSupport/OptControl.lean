import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Basic
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.TwoUserMpr

/-!
# Theorem 4: Global Optimality of `(p*, p*)` Over All Asymmetric Controls

Formalization of Theorem 4 (`thm:global-opt`, Section IV) of
`Queue-Overflow Exponents and Effective Buffer Capacity of Slotted ALOHA`:
For symmetric steep light-tailed arrivals `A` with mean `λ ∈ (0, μ*(q))` over a symmetric
two-user minimum-correlation MPR channel (`q_{1|1} = q_{2|2} = 1`, `q_{1|12} = q_{2|12} = q ∈ [0, 1]`,
`q_{12} = max(0, 2q - 1)`), the symmetric control `(p*, p*)` with `p* = min(1, 1 / (2(1 - q)))`
is the unique global maximizer of `I_{max}(λ, λ, p₁, p₂)` over `[0, 1]²`:
whenever `p₁ ≥ p₂` and `(p₁, p₂) ≠ (p*, p*)`, the slower user satisfies `I₂(p₁, p₂) < I_{max}(p*, p*)`.
-/

noncomputable section

open Real

namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents

/-- Optimal symmetric transmission probability `p*(q) = min(1, 1 / (2(1 - q)))` (eq:pstar-mpr). -/
def pStarMpr (q : ℝ) : ℝ := min 1 (1 / (2 * (1 - q)))

/-- Maximum symmetric stable load `μ*(q)`: `q` if `q ≥ 1/2`, `1 / (4(1 - q))` if `q < 1/2`. -/
def muStarMpr (q : ℝ) : ℝ := if 1 / 2 ≤ q then q else 1 / (4 * (1 - q))

set_option maxHeartbeats 800000 in
/-- **Theorem 4, Case 1 (`q ≤ 1/2`, `q₁₂ = 0`, `p* = 1/(2(1-q))`, `μ* = 1/(4(1-q))`)**:
Given any asymmetric control `(p₁, p₂) ∈ [0, 1]² \ {(p*, p*)}` with `0 < p₂ ≤ p₁` and
a witness `(x₀, y₀) ∈ [1, R_A) × (1, R_A)` with `Φ₁₂(x₀, y₀; p₁, p₂) ≤ 1` and `Φ₂(x₀, y₀; p₂) ≤ 1`:
1. `(x₀, y₀) ∈ Γ̄(p*, p*)` (so `y₀ ≤ X₀`, where `(X₀, Y₀)` is the rightmost point of `Γ̄(p*, p*)`),
2. Either `Φ₁₂(x₀, y₀; p*, p*) < 1` strictly, OR (`p₂ = p* < p₁` and `α* > 0` and
   `Φ₁₂(x₀, y₀; p*, p*) ≤ (1 - α*) * 1 + α* * Φ₂(x₀, y₀; p*)`),
3. Consequently, `y₀ < X₀` strictly whenever `(Y₀, X₀)` is the unique top extreme point of
   `Γ̄(p*, p*)` with `Φ₂(Y₀, X₀; p*) < 1`. -/
theorem thm4_case1_strict_dominance (A : ArrivalLaw) {q p1 p2 x0 y0 X0 Y0 : ℝ}
    (hq0 : 0 ≤ q) (hq_half : q ≤ 1 / 2)
    (hp2_pos : 0 < p2) (hp2_le : p2 ≤ p1) (hp1_le : p1 ≤ 1)
    (hne : ¬ (p1 = pStarMpr q ∧ p2 = pStarMpr q))
    (hx0_ge1 : 1 ≤ x0) (hx0_rad : (↑x0 : WithTop ℝ) < A.radius)
    (hy0_gt1 : 1 < y0) (hy0_rad : (↑y0 : WithTop ℝ) < A.radius)
    (hPhi12 : phi12 A A (minCorrSymMpr q hq0 (by linarith)) p1 p2 x0 y0 ≤ 1)
    (hPhi2 : phi2 A A (minCorrSymMpr q hq0 (by linarith)) p2 x0 y0 ≤ 1)
    (hX0_ge : ∀ p ∈ GammaBar A A (minCorrSymMpr q hq0 (by linarith)) (pStarMpr q) (pStarMpr q), p.2 ≤ X0)
    (hstrict_int : ∀ p ∈ GammaBar A A (minCorrSymMpr q hq0 (by linarith)) (pStarMpr q) (pStarMpr q),
      phi12 A A (minCorrSymMpr q hq0 (by linarith)) (pStarMpr q) (pStarMpr q) p.1 p.2 < 1 → p.2 < X0)
    (huniq_top : ∀ p ∈ GammaBar A A (minCorrSymMpr q hq0 (by linarith)) (pStarMpr q) (pStarMpr q),
      p.2 = X0 → p.1 = Y0)
    (hPhi2_top : phi2 A A (minCorrSymMpr q hq0 (by linarith)) (pStarMpr q) Y0 X0 < 1) :
    y0 < X0 := by
  set ch := minCorrSymMpr q hq0 (by linarith)
  set r := 1 - q
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_ge : 1 / 2 ≤ r := by dsimp only [r]; linarith
  have hr_le : r ≤ 1 := by dsimp only [r]; linarith
  have hpstar_eq : pStarMpr q = 1 / (2 * r) := by
    unfold pStarMpr
    have hle : 1 / (2 * r) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact min_eq_right hle
  have hq12_zero : ch.q12 = 0 := by
    dsimp only [ch, minCorrSymMpr, symMprChannel]
    exact max_eq_left (by linarith)
  set u1 := r * p1
  set u2 := r * p2
  have hu2_pos : 0 < u2 := mul_pos hr_pos hp2_pos
  have hu2_le_u1 : u2 ≤ u1 := mul_le_mul_of_nonneg_left hp2_le hr_pos.le
  have hu1_le_r : u1 ≤ r := by dsimp only [u1]; nlinarith
  have hu1_le1 : u1 ≤ 1 := hu1_le_r.trans hr_le
  have hu2_lt1 : u2 < 1 := by
    by_cases h1 : u2 = 1
    · have hp1_eq1 : p1 = 1 := by nlinarith
      have hp2_eq1 : p2 = 1 := by nlinarith
      have hr_eq1 : r = 1 := by nlinarith
      -- Wait: if u2 = 1, then r = 1 (so q = 0) and p1 = p2 = 1, so Φ₁₂(x₀, y₀; 1, 1) = M(x₀) M(y₀) > 1,
      -- contradicting hPhi12 ≤ 1!
      have hM1 : 1 ≤ A.mgf x0 := by
        rcases eq_or_lt_of_le hx0_ge1 with rfl | hgt
        · rw [A.mgf_one]
        · exact (A.mgf_gt_one hgt hx0_rad).le
      have hM2 : 1 < A.mgf y0 := A.mgf_gt_one hy0_gt1 hy0_rad
      have hmu1_0 : ch.mu1 p1 p2 = 0 := by
        unfold TwoUserMprChannel.mu1
        dsimp only [ch, minCorrSymMpr, symMprChannel]
        rw [hp1_eq1, hp2_eq1]; have : q = 0 := by linarith
        rw [this]; ring
      have hmu2_0 : ch.mu2 p1 p2 = 0 := by
        unfold TwoUserMprChannel.mu2
        dsimp only [ch, minCorrSymMpr, symMprChannel]
        rw [hp1_eq1, hp2_eq1]; have : q = 0 := by linarith
        rw [this]; ring
      have hphi_gt : 1 < phi12 A A ch p1 p2 x0 y0 := by
        unfold phi12 phi12Gen TwoUserMprChannel.mu12
        rw [hmu1_0, hmu2_0, hq12_zero]; nlinarith
      linarith
    · exact lt_of_le_of_ne (hu2_le_u1.trans hu1_le1) h1
  have hu_ne : ¬ (u1 = 1 / 2 ∧ u2 = 1 / 2) := by
    rintro ⟨h1, h2⟩
    apply hne
    rw [hpstar_eq]
    constructor <;> field_simp [hr_pos.ne'] <;> linarith
  -- Express μ₁, μ₂, ν₂, μ* in terms of u₁, u₂, r
  have hmu1_eq : r * ch.mu1 p1 p2 = u1 * (1 - u2) := by
    unfold TwoUserMprChannel.mu1; dsimp only [ch, minCorrSymMpr, symMprChannel, r, u1, u2]; ring
  have hmu2_eq : r * ch.mu2 p1 p2 = u2 * (1 - u1) := by
    unfold TwoUserMprChannel.mu2; dsimp only [ch, minCorrSymMpr, symMprChannel, r, u1, u2]; ring
  have hnu2_eq : r * ch.nu2 p2 = u2 := by
    unfold TwoUserMprChannel.nu2; dsimp only [ch, minCorrSymMpr, symMprChannel, r, u2]; ring
  have hmustar_eq : r * ch.mu1 (pStarMpr q) (pStarMpr q) = 1 / 4 := by
    unfold TwoUserMprChannel.mu1; dsimp only [ch, minCorrSymMpr, symMprChannel]
    rw [hpstar_eq]; dsimp only [r]
    have h1mq : 1 - q ≠ 0 := by linarith
    field_simp [h1mq]; ring
  have hmustar2_eq : ch.mu2 (pStarMpr q) (pStarMpr q) = ch.mu1 (pStarMpr q) (pStarMpr q) := by
    unfold TwoUserMprChannel.mu1 TwoUserMprChannel.mu2; dsimp only [ch, minCorrSymMpr, symMprChannel]; ring
  set a0 := 1 - x0⁻¹
  set b0 := 1 - y0⁻¹
  have ha0_nn : 0 ≤ a0 := by dsimp only [a0]; have := inv_le_one_of_one_le₀ hx0_ge1; linarith
  have hb0_pos : 0 < b0 := by dsimp only [b0]; have := inv_lt_one_of_one_lt₀ hy0_gt1; linarith
  have hM1_pos : 0 < A.mgf x0 := A.mgf_pos (by linarith) hx0_rad
  have hM2_pos : 0 < A.mgf y0 := A.mgf_pos (by linarith) hy0_rad
  have hM_pos : 0 < A.mgf x0 * A.mgf y0 := mul_pos hM1_pos hM2_pos
  -- Define α* = 0 if u1(1 - u2) ≤ 1/4 else 1 - 1 / (4 u1 (1 - u2))
  set alpha := if u1 * (1 - u2) ≤ 1 / 4 then (0 : ℝ) else 1 - 1 / (4 * u1 * (1 - u2))
  have halpha_nn : 0 ≤ alpha := by
    dsimp only [alpha]; split_ifs with h
    · exact le_rfl
    · push Not at h
      have hden : 0 < 4 * u1 * (1 - u2) := by nlinarith
      rw [sub_nonneg, div_le_one hden]; linarith
  have halpha_lt1 : alpha < 1 := by
    dsimp only [alpha]; split_ifs with h
    · norm_num
    · push Not at h
      have hden : 0 < 4 * u1 * (1 - u2) := by nlinarith
      have hpos : 0 < 1 / (4 * u1 * (1 - u2)) := by positivity
      linarith
  set ca := (1 - alpha) * ch.mu1 p1 p2
  set cb := (1 - alpha) * ch.mu2 p1 p2 + alpha * ch.nu2 p2
  have hcomb_eq : (1 - alpha) * phi12 A A ch p1 p2 x0 y0 + alpha * phi2 A A ch p2 x0 y0 =
      A.mgf x0 * A.mgf y0 * (1 - ca * a0 - cb * b0) := by
    unfold phi12 phi12Gen phi2 phi2Gen TwoUserMprChannel.mu12
    rw [hq12_zero]
    dsimp only [ca, cb, a0, b0]; ring
  have hcomb_le1 : A.mgf x0 * A.mgf y0 * (1 - ca * a0 - cb * b0) ≤ 1 := by
    rw [← hcomb_eq]; nlinarith
  have hrca_le : r * ca ≤ 1 / 4 := by
    have h1 : r * ca = (1 - alpha) * (u1 * (1 - u2)) := by
      dsimp only [ca]; rw [← hmu1_eq]; ring
    rw [h1]; dsimp only [alpha]; split_ifs with h
    · linarith
    · push Not at h
      have hden : 0 < 4 * u1 * (1 - u2) := by
        have : 0 < u1 := by linarith
        have : 0 < 1 - u2 := by linarith
        positivity
      have heq : (1 - (1 - 1 / (4 * u1 * (1 - u2)))) * (u1 * (1 - u2)) = 1 / 4 := by
        rw [sub_sub_cancel]
        have hu1_ne : u1 ≠ 0 := by linarith
        have h1u2_ne : 1 - u2 ≠ 0 := by linarith
        field_simp [hu1_ne, h1u2_ne]
      linarith
  have hrcb_le : r * cb ≤ 1 / 4 := by
    have h1 : r * cb = (1 - alpha) * (u2 * (1 - u1)) + alpha * u2 := by
      dsimp only [cb]; linear_combination (1 - alpha) * hmu2_eq + alpha * hnu2_eq
    rw [h1]; dsimp only [alpha]; split_ifs with h
    · have hle1 : u2 * (1 - u1) ≤ u2 * (1 - u2) :=
        mul_le_mul_of_nonneg_left (by linarith) hu2_pos.le
      have hsq : 0 ≤ (u2 - 1 / 2) ^ 2 := sq_nonneg _
      have hident : 1 / 4 - u2 * (1 - u2) = (u2 - 1 / 2) ^ 2 := by ring
      linarith
    · push Not at h
      have h1u2 : 0 < 1 - u2 := by linarith
      have hu1_pos : 0 < u1 := by linarith
      have hcalc : (1 - (1 - 1 / (4 * u1 * (1 - u2)))) * (u2 * (1 - u1)) +
          (1 - 1 / (4 * u1 * (1 - u2))) * u2 =
          1 / 4 - (1 - 2 * u2) ^ 2 / (4 * (1 - u2)) := by
        field_simp [hu1_pos.ne', h1u2.ne']; ring
      rw [hcalc]
      have hsq : 0 ≤ (1 - 2 * u2) ^ 2 / (4 * (1 - u2)) := div_nonneg (sq_nonneg _) (by linarith)
      linarith
  have hca_le : ca ≤ ch.mu1 (pStarMpr q) (pStarMpr q) := by nlinarith
  have hcb_le : cb ≤ ch.mu2 (pStarMpr q) (pStarMpr q) := by rw [hmustar2_eq]; nlinarith
  have hPhi_star_le : phi12 A A ch (pStarMpr q) (pStarMpr q) x0 y0 ≤
      A.mgf x0 * A.mgf y0 * (1 - ca * a0 - cb * b0) := by
    unfold phi12 phi12Gen TwoUserMprChannel.mu12
    rw [hq12_zero]
    dsimp only [a0, b0]
    have hdiff : (1 - ca * (1 - x0⁻¹) - cb * (1 - y0⁻¹)) -
        (1 - ch.mu1 (pStarMpr q) (pStarMpr q) * (1 - x0⁻¹) -
          ch.mu2 (pStarMpr q) (pStarMpr q) * (1 - y0⁻¹) + 0 * (1 - x0⁻¹) * (1 - y0⁻¹)) =
        (ch.mu1 (pStarMpr q) (pStarMpr q) - ca) * a0 + (ch.mu2 (pStarMpr q) (pStarMpr q) - cb) * b0 := by
      dsimp only [a0, b0]; ring
    have hnn : 0 ≤ (ch.mu1 (pStarMpr q) (pStarMpr q) - ca) * a0 +
        (ch.mu2 (pStarMpr q) (pStarMpr q) - cb) * b0 :=
      add_nonneg (mul_nonneg (by linarith) ha0_nn) (mul_nonneg (by linarith) hb0_pos.le)
    nlinarith
  have hmem_star : (x0, y0) ∈ GammaBar A A ch (pStarMpr q) (pStarMpr q) :=
    ⟨by linarith, hx0_rad, by linarith, hy0_rad, hPhi_star_le.trans hcomb_le1⟩
  by_cases hcb_lt : cb < ch.mu2 (pStarMpr q) (pStarMpr q)
  · -- Strict inequality: Φ₁₂(x₀, y₀; p*, p*) < 1, hence y₀ < X₀
    have hPhi_star_lt : phi12 A A ch (pStarMpr q) (pStarMpr q) x0 y0 < 1 := by
      unfold phi12 phi12Gen TwoUserMprChannel.mu12
      rw [hq12_zero]
      have hpos_gap : 0 < (ch.mu1 (pStarMpr q) (pStarMpr q) - ca) * a0 +
          (ch.mu2 (pStarMpr q) (pStarMpr q) - cb) * b0 := by
        have h1 : 0 ≤ (ch.mu1 (pStarMpr q) (pStarMpr q) - ca) * a0 := mul_nonneg (by linarith) ha0_nn
        have h2 : 0 < (ch.mu2 (pStarMpr q) (pStarMpr q) - cb) * b0 := mul_pos (by linarith) hb0_pos
        linarith
      have hdiff : A.mgf x0 * A.mgf y0 * (1 - ca * a0 - cb * b0) -
          A.mgf x0 * A.mgf y0 * (1 - ch.mu1 (pStarMpr q) (pStarMpr q) * (1 - x0⁻¹) -
            ch.mu2 (pStarMpr q) (pStarMpr q) * (1 - y0⁻¹) + 0 * (1 - x0⁻¹) * (1 - y0⁻¹)) =
          A.mgf x0 * A.mgf y0 * ((ch.mu1 (pStarMpr q) (pStarMpr q) - ca) * a0 +
            (ch.mu2 (pStarMpr q) (pStarMpr q) - cb) * b0) := by
        dsimp only [a0, b0]; ring
      nlinarith [mul_pos hM_pos hpos_gap]
    exact hstrict_int _ hmem_star hPhi_star_lt
  · -- Equality case: cb = μ*, which forces u₂ = 1/2 < u₁, α* > 0, and p₂ = p*
    have hcb_eq : r * cb = 1 / 4 := by
      have : cb = ch.mu2 (pStarMpr q) (pStarMpr q) := le_antisymm hcb_le (not_lt.mp hcb_lt)
      rw [this, hmustar2_eq, hmustar_eq]
    have h1 : r * cb = (1 - alpha) * (u2 * (1 - u1)) + alpha * u2 := by
      dsimp only [cb]; linear_combination (1 - alpha) * hmu2_eq + alpha * hnu2_eq
    have hnot_le : ¬ u1 * (1 - u2) ≤ 1 / 4 := by
      intro hle
      have hal : alpha = 0 := if_pos hle
      rw [hal] at h1
      have hprod : u2 * (1 - u1) = 1 / 4 := by linarith
      have hle_u2 : u2 * (1 - u1) ≤ u2 * (1 - u2) :=
        mul_le_mul_of_nonneg_left (by linarith) hu2_pos.le
      have hsq_zero : (u2 - 1 / 2) ^ 2 = 0 := by
        have hsq_nn : 0 ≤ (u2 - 1 / 2) ^ 2 := sq_nonneg _
        have hident : 1 / 4 - u2 * (1 - u2) = (u2 - 1 / 2) ^ 2 := by ring
        linarith
      have hu2_eq : u2 = 1 / 2 := by linarith [sq_eq_zero_iff.mp hsq_zero]
      have hu1_eq : u1 = 1 / 2 := by rw [hu2_eq] at hprod; linarith
      exact hu_ne ⟨hu1_eq, hu2_eq⟩
    have h1u2 : 0 < 1 - u2 := by linarith
    have hu1_pos : 0 < u1 := by linarith
    have halpha_pos : 0 < alpha := by
      dsimp only [alpha]; simp only [hnot_le, ↓reduceIte]
      have hgt : 1 / 4 < u1 * (1 - u2) := not_le.mp hnot_le
      have hden : 0 < 4 * u1 * (1 - u2) := by nlinarith
      rw [sub_pos, div_lt_one hden]; linarith
    have hu2_half : u2 = 1 / 2 := by
      have hcalc : r * cb = 1 / 4 - (1 - 2 * u2) ^ 2 / (4 * (1 - u2)) := by
        rw [h1]; dsimp only [alpha]; simp only [hnot_le, ↓reduceIte]
        field_simp [hu1_pos.ne', h1u2.ne']; ring
      have hsq0 : (1 - 2 * u2) ^ 2 / (4 * (1 - u2)) = 0 := by linarith
      have hsq : (1 - 2 * u2) ^ 2 = 0 := (div_eq_zero_iff.mp hsq0).resolve_right (by linarith)
      have := sq_eq_zero_iff.mp hsq
      linarith
    have hp2_eq_star : p2 = pStarMpr q := by
      rw [hpstar_eq]; dsimp only [u2] at hu2_half; field_simp [hr_pos.ne']; linarith
    -- Suppose y₀ = X₀; then uniqueness of top extreme point forces x₀ = Y₀,
    -- contradicting Φ₂(Y₀, X₀; p*) < 1 with α* > 0!
    have hy0_le : y0 ≤ X0 := hX0_ge _ hmem_star
    rcases eq_or_lt_of_le hy0_le with hy0_eq | hy0_lt
    · exfalso
      have hx0_eq : x0 = Y0 := huniq_top _ hmem_star hy0_eq
      have hcomb_lt1 : A.mgf x0 * A.mgf y0 * (1 - ca * a0 - cb * b0) < 1 := by
        rw [← hcomb_eq, hx0_eq, hy0_eq, hp2_eq_star]
        have hPhi12' : phi12 A A ch p1 (pStarMpr q) Y0 X0 ≤ 1 := by
          rwa [hx0_eq, hy0_eq, hp2_eq_star] at hPhi12
        have h1 : (1 - alpha) * phi12 A A ch p1 (pStarMpr q) Y0 X0 ≤ (1 - alpha) * 1 :=
          mul_le_mul_of_nonneg_left hPhi12' (by linarith)
        have h2 : alpha * phi2 A A ch (pStarMpr q) Y0 X0 < alpha * 1 :=
          mul_lt_mul_of_pos_left hPhi2_top halpha_pos
        linarith
      have hPhi_star_lt : phi12 A A ch (pStarMpr q) (pStarMpr q) x0 y0 < 1 :=
        lt_of_le_of_lt hPhi_star_le hcomb_lt1
      exact (lt_irrefl X0) (hy0_eq ▸ hstrict_int _ hmem_star hPhi_star_lt)
    · exact hy0_lt

/-- **Theorem 4, Case 2 (`q ≥ 1/2`, `q₁₂ = 2q - 1`, `p* = 1`)**:
For any `(p₁, p₂) ∈ [0, 1]² \ {(1, 1)}` with `0 < p₂ ≤ p₁` (hence `p₂ < 1`) and any witness
`(x₀, y₀) ∈ [1, R_A) × (1, R_A)` with `Φ₁₂(x₀, y₀; p₁, p₂) ≤ 1` and `Φ₂(x₀, y₀; p₂) ≤ 1`,
we strictly have `Φ₁₂(x₀, y₀; 1, 1) < 1` AND `Φ₂(x₀, y₀; 1) < 1`, placing `(x₀, y₀)` strictly
in the interior of `Γ̄(1, 1) ∩ Γ̄₂(1)`. -/
theorem thm4_case2_strict_interior (A : ArrivalLaw) {q p1 p2 x0 y0 : ℝ}
    (hq_half : 1 / 2 ≤ q) (hq1 : q ≤ 1)
    (hp2_pos : 0 < p2) (hp2_le : p2 ≤ p1) (hp1_le : p1 ≤ 1)
    (hne : ¬ (p1 = 1 ∧ p2 = 1))
    (hx0_ge1 : 1 ≤ x0) (hx0_rad : (↑x0 : WithTop ℝ) < A.radius)
    (hy0_gt1 : 1 < y0) (hy0_rad : (↑y0 : WithTop ℝ) < A.radius)
    (hPhi12 : phi12 A A (minCorrSymMpr q (by linarith) hq1) p1 p2 x0 y0 ≤ 1)
    (hPhi2 : phi2 A A (minCorrSymMpr q (by linarith) hq1) p2 x0 y0 ≤ 1) :
    phi12 A A (minCorrSymMpr q (by linarith) hq1) 1 1 x0 y0 < 1 ∧
    phi2 A A (minCorrSymMpr q (by linarith) hq1) 1 x0 y0 < 1 := by
  set ch := minCorrSymMpr q (by linarith) hq1
  have hp2_lt1 : p2 < 1 := by
    by_contra h
    have hp2_eq : p2 = 1 := le_antisymm (hp2_le.trans hp1_le) (not_lt.mp h)
    have hp1_eq : p1 = 1 := le_antisymm hp1_le (hp2_eq ▸ hp2_le)
    exact hne ⟨hp1_eq, hp2_eq⟩
  have hp1_pos : 0 < p1 := hp2_pos.trans_le hp2_le
  have hq12_eq : ch.q12 = 2 * q - 1 := by
    dsimp only [ch, minCorrSymMpr, symMprChannel]
    exact max_eq_right (by linarith)
  set a0 := 1 - x0⁻¹
  set b0 := 1 - y0⁻¹
  have ha0_nn : 0 ≤ a0 := by dsimp only [a0]; have := inv_le_one_of_one_le₀ hx0_ge1; linarith
  have ha0_lt1 : a0 < 1 := by dsimp only [a0]; have : 0 < x0⁻¹ := inv_pos.mpr (by linarith); linarith
  have hb0_pos : 0 < b0 := by dsimp only [b0]; have := inv_lt_one_of_one_lt₀ hy0_gt1; linarith
  have hb0_lt1 : b0 < 1 := by dsimp only [b0]; have : 0 < y0⁻¹ := inv_pos.mpr (by linarith); linarith
  have hM1_pos : 0 < A.mgf x0 := A.mgf_pos (by linarith) hx0_rad
  have hM2_pos : 0 < A.mgf y0 := A.mgf_pos (by linarith) hy0_rad
  have hM_pos : 0 < A.mgf x0 * A.mgf y0 := mul_pos hM1_pos hM2_pos
  -- Part 2: Φ₂(x₀, y₀; 1) < Φ₂(x₀, y₀; p₂) ≤ 1
  have hPhi2_lt : phi2 A A ch 1 x0 y0 < 1 := by
    have hlt : phi2 A A ch 1 x0 y0 < phi2 A A ch p2 x0 y0 := by
      unfold phi2 phi2Gen TwoUserMprChannel.nu2
      dsimp only [ch, minCorrSymMpr, symMprChannel]
      have hdiff : A.mgf x0 * A.mgf y0 * (1 - p2 * 1 * (1 - y0⁻¹)) -
          A.mgf x0 * A.mgf y0 * (1 - 1 * 1 * (1 - y0⁻¹)) =
          A.mgf x0 * A.mgf y0 * (1 - p2) * b0 := by dsimp only [b0]; ring
      have hpos : 0 < A.mgf x0 * A.mgf y0 * (1 - p2) * b0 := by
        have : 0 < 1 - p2 := by linarith
        positivity
      linarith
    exact hlt.trans_le hPhi2
  -- Part 1: Bilinear convex combination Δ(a, b) > 0 at (a₀, b₀)
  have hden_pos : 0 < 1 - (1 - q) * p2 := by nlinarith
  set u := min p1 (q / (1 - (1 - q) * p2))
  have hu_pos : 0 < u := lt_min hp1_pos (div_pos (by linarith) hden_pos)
  have hu_le_p1 : u ≤ p1 := min_le_left _ _
  have hu_le1 : u ≤ 1 := hu_le_p1.trans hp1_le
  have hu_le_frac : u ≤ q / (1 - (1 - q) * p2) := min_le_right _ _
  set alpha := 1 - u / p1
  have halpha_nn : 0 ≤ alpha := by
    dsimp only [alpha]; rw [sub_nonneg, div_le_one hp1_pos]; exact hu_le_p1
  have halpha_lt1 : alpha < 1 := by
    dsimp only [alpha]; have : 0 < u / p1 := div_pos hu_pos hp1_pos; linarith
  -- Corner values of Δ(a, b) = (1 - a)(1 - b) Δ(0,0) + a(1 - b) Δ(1,0) + (1 - a)b Δ(0,1) + a b Δ(1,1)
  set D10 := q - u * (1 - (1 - q) * p2)
  set D01 := q - p2 + u * (1 - q) * p2
  set D11 := (1 - p2) * (1 - u)
  have hD10_nn : 0 ≤ D10 := by
    dsimp only [D10]
    have := (le_div_iff₀ hden_pos).mp hu_le_frac
    linarith
  have hD11_nn : 0 ≤ D11 := mul_nonneg (by linarith) (by linarith)
  have hD01_pos : 0 < D01 := by
    dsimp only [D01]
    have hqp2 : 0 < q - (1 - q) * p2 := by nlinarith
    rcases le_total p1 (q / (1 - (1 - q) * p2)) with hle | hge
    · have hu_eq : u = p1 := min_eq_left hle
      rw [hu_eq]
      have hdiff : (q - p2 + p1 * (1 - q) * p2) - (1 - p2) * (q - (1 - q) * p2) =
          (1 - q) * p2 * (p1 - p2) := by ring
      have hnn : 0 ≤ (1 - q) * p2 * (p1 - p2) :=
        mul_nonneg (mul_nonneg (by linarith) hp2_pos.le) (by linarith)
      have hpos : 0 < (1 - p2) * (q - (1 - q) * p2) := mul_pos (by linarith) hqp2
      linarith
    · have hu_eq : u = q / (1 - (1 - q) * p2) := min_eq_right hge
      rw [hu_eq]
      have hcalc : q - p2 + q / (1 - (1 - q) * p2) * (1 - q) * p2 =
          (1 - p2) * (q - (1 - q) * p2) / (1 - (1 - q) * p2) := by
        rw [eq_div_iff hden_pos.ne']
        have hc : q / (1 - (1 - q) * p2) * (1 - q) * p2 * (1 - (1 - q) * p2) =
            q * (1 - q) * p2 := by
          calc q / (1 - (1 - q) * p2) * (1 - q) * p2 * (1 - (1 - q) * p2)
              = (q / (1 - (1 - q) * p2) * (1 - (1 - q) * p2)) * ((1 - q) * p2) := by ring
            _ = q * ((1 - q) * p2) := by rw [div_mul_cancel₀ _ hden_pos.ne']
            _ = q * (1 - q) * p2 := by ring
        linear_combination hc
      rw [hcalc]
      exact div_pos (mul_pos (by linarith) hqp2) hden_pos
  -- Verify the exact bilinear identity
  have hbilin :
      (1 - alpha) * phi12 A A ch p1 p2 x0 y0 + alpha * phi2 A A ch p2 x0 y0 -
        phi12 A A ch 1 1 x0 y0 =
      A.mgf x0 * A.mgf y0 * (a0 * (1 - b0) * D10 + (1 - a0) * b0 * D01 + a0 * b0 * D11) := by
    unfold phi12 phi12Gen phi2 phi2Gen TwoUserMprChannel.mu1 TwoUserMprChannel.mu2
      TwoUserMprChannel.mu12 TwoUserMprChannel.nu2
    rw [hq12_eq]
    dsimp only [ch, minCorrSymMpr, symMprChannel, alpha, D10, D01, D11, a0, b0]
    field_simp [hp1_pos.ne']
    ring
  have hDelta_pos : 0 < a0 * (1 - b0) * D10 + (1 - a0) * b0 * D01 + a0 * b0 * D11 := by
    have t1 : 0 ≤ a0 * (1 - b0) * D10 := mul_nonneg (mul_nonneg ha0_nn (by linarith)) hD10_nn
    have t2 : 0 < (1 - a0) * b0 * D01 := mul_pos (mul_pos (by linarith) hb0_pos) hD01_pos
    have t3 : 0 ≤ a0 * b0 * D11 := mul_nonneg (mul_nonneg ha0_nn hb0_pos.le) hD11_nn
    linarith
  have hPhi12_lt : phi12 A A ch 1 1 x0 y0 < 1 := by
    have hcomb_le1 : (1 - alpha) * phi12 A A ch p1 p2 x0 y0 + alpha * phi2 A A ch p2 x0 y0 ≤ 1 := by
      nlinarith
    have hgap : 0 < A.mgf x0 * A.mgf y0 * (a0 * (1 - b0) * D10 + (1 - a0) * b0 * D01 + a0 * b0 * D11) :=
      mul_pos hM_pos hDelta_pos
    linarith
  exact ⟨hPhi12_lt, hPhi2_lt⟩

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
