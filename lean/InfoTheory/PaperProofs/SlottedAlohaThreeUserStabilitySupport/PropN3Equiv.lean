import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs

/-!
# Proposition 1: Unconditional Three-User Covariance Equivalence

Complete formalization of Proposition 1 (`prop:n3-equiv`) of
`paper/slotted-aloha-three-user-stability/main.tex`:
- Part 1: Stationary rate balance (`a₂ = p₂ ρ₂ - x`, `a₃ = p₃ ρ₃ - x`,
  `μ₁ / p₁ = 1 - a₂ - a₃ - x`, `f(x) = -c_cov`).
- Part 2: Branch-1 upper bound `x ≤ x_B`, `f(x_B) < 0`, `(a₂, a₃) ∈ int(M₂)`,
  `0 < x_-^ind < x_B < x_+^ind`, `0 < q₂ < p₂`, `0 < q₃ < p₃`,
  `a₂ = q₂(1 - q₃)`, `a₃ = q₃(1 - q₂)`, and `μ₁^ind = p₁(1 - q₂)(1 - q₃)`
  (plus symmetric Branch-2 version).
- Part 3: Unconditional equivalence `μ₁ < μ₁^ind ↔ Cov(I₂, I₃) > 0`
  (and `≤ ↔ ≥`), and boundary ratio criterion
  `Cov(I₂, I₃) > 0 ↔ π₁₀ / π₀₀ < r₂^ind / (1 - r₂^ind) = q₂ / (p₂ - q₂)`
  on Branch 1 (and symmetrically on Branch 2).
- Part 4: Refutation criterion at `p₁* ∈ (0, t_max) ⊂ (0, 1)` achieving
  `max {λ₁ : (λ₁, λ₂, λ₃) ∈ M₃}`, monotonicity equivalences in `p₂`, and
  boundary-saturation implication `ρ₂(p₂) → 1 ⇒ μ₁ ≤ μ₁^ind`.
-/

noncomputable section

open Real Set Filter Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-! ### Part 1: Stationary Rate Balance and Quadratic Identity -/

theorem prop1_part1 {P : Params3} (S : StationaryQuadrants P) :
    P.a2 = P.p2 * S.rho2 - S.xColl ∧
    P.a3 = P.p3 * S.rho3 - S.xColl ∧
    (0 < P.p1 → S.mu1 / P.p1 = 1 - P.a2 - P.a3 - S.xColl) ∧
    S.mu1 = P.p1 * (1 - P.a2 - P.a3 - S.xColl) ∧
    P.quadF S.xColl = -(P.p2 * P.p3 * S.covI2I3) := by
  have h1 : P.a2 = P.p2 * S.rho2 - S.xColl := by
    unfold StationaryQuadrants.rho2 StationaryQuadrants.xColl; exact S.hbal2
  have h2 : P.a3 = P.p3 * S.rho3 - S.xColl := by
    unfold StationaryQuadrants.rho3 StationaryQuadrants.xColl; exact S.hbal3
  have hmu : S.mu1 = P.p1 * (1 - P.a2 - P.a3 - S.xColl) := by
    unfold StationaryQuadrants.mu1 StationaryQuadrants.xColl
    linear_combination P.p1 * S.hsum + P.p1 * S.hbal2 + P.p1 * S.hbal3
  have hdiv : 0 < P.p1 → S.mu1 / P.p1 = 1 - P.a2 - P.a3 - S.xColl := by
    intro hp1
    rw [hmu, mul_div_cancel_left₀ _ hp1.ne']
  have hquad : P.quadF S.xColl = -(P.p2 * P.p3 * S.covI2I3) := by
    unfold Params3.quadF StationaryQuadrants.covI2I3 StationaryQuadrants.xColl
    have hρ2 : P.p2 * S.rho2 = P.a2 + P.p2 * P.p3 * S.pi11 := by
      unfold StationaryQuadrants.xColl at h1; linarith
    have hρ3 : P.p3 * S.rho3 = P.a3 + P.p2 * P.p3 * S.pi11 := by
      unfold StationaryQuadrants.xColl at h2; linarith
    have hprod : P.p2 * P.p3 * (S.rho2 * S.rho3) =
        (P.p2 * S.rho2) * (P.p3 * S.rho3) := by ring
    rw [mul_sub, hprod, hρ2, hρ3]
    ring
  exact ⟨h1, h2, hdiv, hmu, hquad⟩

/-! ### Part 2: Branch-1 Root Separation and Independent-Queue Parameters -/

lemma quadF_xB_eq (P : Params3) :
    P.quadF P.xB = (P.a2 * P.p3 / (1 - P.p3)) * (P.a2 / (1 - P.p3) + P.a3 / P.p3 - 1) := by
  unfold Params3.quadF Params3.xB
  have h1 : 1 - P.p3 ≠ 0 := by linarith [P.hp3_lt]
  have h2 : P.p3 ≠ 0 := P.hp3_pos.ne'
  field_simp [h1, h2]
  ring

lemma quadF_xB_neg {P : Params3} (hB1 : P.Branch1) : P.quadF P.xB < 0 := by
  rw [quadF_xB_eq]
  have hpos : 0 < P.a2 * P.p3 / (1 - P.p3) :=
    div_pos (mul_pos P.a2_pos P.hp3_pos) (by linarith [P.hp3_lt])
  have hneg : P.a2 / (1 - P.p3) + P.a3 / P.p3 - 1 < 0 := by linarith [hB1.2]
  exact mul_neg_of_pos_of_neg hpos hneg

lemma discDelta_pos_of_branch1 {P : Params3} (hB1 : P.Branch1) : 0 < P.discDelta := by
  have hfxB := quadF_xB_neg hB1
  unfold Params3.quadF at hfxB
  unfold Params3.discDelta
  nlinarith [sq_nonneg (2 * P.xB - (1 - P.a2 - P.a3))]

lemma inIntM2_of_branch1 {P : Params3} (hB1 : P.Branch1) : inIntM2 P.a2 P.a3 := by
  refine ⟨P.a2_pos, P.a3_pos, ?_⟩
  have hΔ := discDelta_pos_of_branch1 hB1
  have hsum := P.a2_add_a3_lt_one hB1
  unfold Params3.discDelta at hΔ
  have hsq : (Real.sqrt P.a2 + Real.sqrt P.a3) ^ 2 < 1 := by
    have h1 : (Real.sqrt P.a2 + Real.sqrt P.a3) ^ 2 =
        P.a2 + P.a3 + 2 * Real.sqrt (P.a2 * P.a3) := by
      rw [add_sq, Real.sq_sqrt P.a2_pos.le, Real.sq_sqrt P.a3_pos.le,
        Real.sqrt_mul P.a2_pos.le]
      ring
    rw [h1]
    have h2 : 2 * Real.sqrt (P.a2 * P.a3) < 1 - P.a2 - P.a3 := by
      have hpos : 0 < 1 - P.a2 - P.a3 := by linarith
      nlinarith [Real.sq_sqrt (mul_pos P.a2_pos P.a3_pos).le,
        Real.sqrt_nonneg (P.a2 * P.a3)]
    linarith
  nlinarith [Real.sqrt_nonneg P.a2, Real.sqrt_nonneg P.a3]

lemma xColl_le_xB {P : Params3} (S : StationaryQuadrants P) : S.xColl ≤ P.xB := by
  unfold StationaryQuadrants.xColl Params3.xB
  have h1 : 0 < 1 - P.p3 := by linarith [P.hp3_lt]
  rw [le_div_iff₀ h1]
  have hid : P.p2 * P.p3 * S.pi11 * (1 - P.p3) = P.p3 * P.a2 - P.p2 * P.p3 * S.pi10 := by
    linear_combination -P.p3 * S.hbal2
  have hnn : 0 ≤ P.p2 * P.p3 * S.pi10 :=
    mul_nonneg (mul_nonneg P.hp2_pos.le P.hp3_pos.le) S.hpi10_nonneg
  linarith

lemma quadF_roots {P : Params3} (hΔ : 0 < P.discDelta) :
    P.quadF P.xMinusInd = 0 ∧ P.quadF P.xPlusInd = 0 ∧
    ∀ x : ℝ, P.quadF x = (x - P.xMinusInd) * (x - P.xPlusInd) := by
  have hsq : Real.sqrt P.discDelta ^ 2 = (1 - P.a2 - P.a3) ^ 2 - 4 * P.a2 * P.a3 :=
    Real.sq_sqrt hΔ.le
  refine ⟨?_, ?_, ?_⟩
  · unfold Params3.quadF Params3.xMinusInd
    linear_combination (1 / 4 : ℝ) * hsq
  · unfold Params3.quadF Params3.xPlusInd
    linear_combination (1 / 4 : ℝ) * hsq
  · intro x
    unfold Params3.quadF Params3.xMinusInd Params3.xPlusInd
    linear_combination (1 / 4 : ℝ) * hsq

theorem prop1_part2 {P : Params3} (hB1 : P.Branch1) (S : StationaryQuadrants P) :
    S.xColl ≤ P.xB ∧
    P.quadF P.xB = (P.a2 * P.p3 / (1 - P.p3)) * (P.a2 / (1 - P.p3) + P.a3 / P.p3 - 1) ∧
    P.quadF P.xB < 0 ∧
    inIntM2 P.a2 P.a3 ∧
    0 < P.discDelta ∧
    0 < P.xMinusInd ∧ P.xMinusInd < P.xB ∧ P.xB < P.xPlusInd ∧
    0 < P.q2Ind ∧ P.q2Ind < P.p2 ∧
    0 < P.q3Ind ∧ P.q3Ind < P.p3 ∧
    P.a2 = P.q2Ind * (1 - P.q3Ind) ∧
    P.a3 = P.q3Ind * (1 - P.q2Ind) ∧
    0 < P.r2Ind ∧ P.r2Ind < 1 ∧
    0 < P.r3Ind ∧ P.r3Ind < 1 ∧
    P.mu1Ind = P.p1 * (1 - P.q2Ind) * (1 - P.q3Ind) := by
  have hxle := xColl_le_xB S
  have hfxBeq := quadF_xB_eq P
  have hfxB := quadF_xB_neg hB1
  have hM2 := inIntM2_of_branch1 hB1
  have hΔ := discDelta_pos_of_branch1 hB1
  have ⟨hrm, _, hfac⟩ := quadF_roots hΔ
  have hlt : P.xMinusInd < P.xPlusInd := by
    unfold Params3.xMinusInd Params3.xPlusInd
    linarith [Real.sqrt_pos.mpr hΔ]
  have hprod_neg : (P.xB - P.xMinusInd) * (P.xB - P.xPlusInd) < 0 := by
    rw [← hfac]; exact hfxB
  have hxm_lt_xB : P.xMinusInd < P.xB := by
    by_contra h
    push_neg at h
    have : P.xB - P.xPlusInd < 0 := by linarith
    nlinarith
  have hxB_lt_xp : P.xB < P.xPlusInd := by
    by_contra h
    push_neg at h
    nlinarith
  have hxm_pos : 0 < P.xMinusInd := by
    have h0 : P.quadF 0 = P.a2 * P.a3 := by unfold Params3.quadF; ring
    have hpos0 : 0 < P.a2 * P.a3 := mul_pos P.a2_pos P.a3_pos
    have hsum_pos : 0 < 1 - P.a2 - P.a3 := by linarith [P.a2_add_a3_lt_one hB1]
    have hxp_pos : 0 < P.xPlusInd := by
      unfold Params3.xPlusInd; linarith [Real.sqrt_pos.mpr hΔ]
    have : (0 - P.xMinusInd) * (0 - P.xPlusInd) = P.a2 * P.a3 := by
      rw [← hfac, h0]
    nlinarith
  have hq2_pos : 0 < P.q2Ind := by unfold Params3.q2Ind; linarith [P.a2_pos]
  have hq3_pos : 0 < P.q3Ind := by unfold Params3.q3Ind; linarith [P.a3_pos]
  have hq2_lt : P.q2Ind < P.p2 := by
    unfold Params3.q2Ind
    have h1 : P.a2 + P.xB = P.a2 / (1 - P.p3) := by
      unfold Params3.xB
      have hne : 1 - P.p3 ≠ 0 := by linarith [P.hp3_lt]
      field_simp [hne]; ring
    have h2 : P.a2 / (1 - P.p3) < P.p2 := by
      rw [div_lt_iff₀ (by linarith [P.hp3_lt])]
      exact hB1.1
    linarith
  have hq3_lt : P.q3Ind < P.p3 := by
    unfold Params3.q3Ind
    have h1 : P.a3 + P.xB = P.p3 * (P.a2 / (1 - P.p3) + P.a3 / P.p3) := by
      unfold Params3.xB
      have hne1 : 1 - P.p3 ≠ 0 := by linarith [P.hp3_lt]
      have hne2 : P.p3 ≠ 0 := P.hp3_pos.ne'
      field_simp [hne1, hne2]; ring
    have h2 : P.p3 * (P.a2 / (1 - P.p3) + P.a3 / P.p3) < P.p3 := by
      nlinarith [hB1.2, P.hp3_pos]
    linarith
  have hq2q3 : P.q2Ind * P.q3Ind = P.xMinusInd := by
    unfold Params3.q2Ind Params3.q3Ind
    unfold Params3.quadF at hrm
    nlinarith
  have ha2_eq : P.a2 = P.q2Ind * (1 - P.q3Ind) := by
    unfold Params3.q2Ind at hq2q3 ⊢; linarith
  have ha3_eq : P.a3 = P.q3Ind * (1 - P.q2Ind) := by
    unfold Params3.q3Ind at hq2q3 ⊢; linarith
  have hr2_pos : 0 < P.r2Ind := div_pos hq2_pos P.hp2_pos
  have hr2_lt : P.r2Ind < 1 := (div_lt_one P.hp2_pos).mpr hq2_lt
  have hr3_pos : 0 < P.r3Ind := div_pos hq3_pos P.hp3_pos
  have hr3_lt : P.r3Ind < 1 := (div_lt_one P.hp3_pos).mpr hq3_lt
  have hmu1_eq : P.mu1Ind = P.p1 * (1 - P.q2Ind) * (1 - P.q3Ind) := by
    unfold Params3.mu1Ind Params3.q2Ind Params3.q3Ind at hq2q3 ⊢
    linear_combination -P.p1 * hq2q3
  exact ⟨hxle, hfxBeq, hfxB, hM2, hΔ, hxm_pos, hxm_lt_xB, hxB_lt_xp,
    hq2_pos, hq2_lt, hq3_pos, hq3_lt, ha2_eq, ha3_eq,
    hr2_pos, hr2_lt, hr3_pos, hr3_lt, hmu1_eq⟩

/-- Swap-23 invariant of `StationaryQuadrants`. -/
def StationaryQuadrants.swap23 {P : Params3} (S : StationaryQuadrants P) :
    StationaryQuadrants P.swap23 where
  pi00 := S.pi00
  pi10 := S.pi01
  pi01 := S.pi10
  pi11 := S.pi11
  hpi00_pos := S.hpi00_pos
  hpi10_nonneg := S.hpi01_nonneg
  hpi01_nonneg := S.hpi10_nonneg
  hpi11_nonneg := S.hpi11_nonneg
  hsum := by linarith [S.hsum]
  hbal2 := by
    unfold Params3.swap23 Params3.a2 Params3.q1
    have h := S.hbal3
    unfold Params3.a3 Params3.q1 at h
    linarith
  hbal3 := by
    unfold Params3.swap23 Params3.a3 Params3.q1
    have h := S.hbal2
    unfold Params3.a2 Params3.q1 at h
    linarith

lemma swap23_discDelta (P : Params3) : P.swap23.discDelta = P.discDelta := by
  unfold Params3.discDelta Params3.swap23 Params3.a2 Params3.a3 Params3.q1; ring

lemma swap23_xMinusInd (P : Params3) : P.swap23.xMinusInd = P.xMinusInd := by
  unfold Params3.xMinusInd
  rw [swap23_discDelta]
  unfold Params3.swap23 Params3.a2 Params3.a3 Params3.q1; ring

lemma swap23_xPlusInd (P : Params3) : P.swap23.xPlusInd = P.xPlusInd := by
  unfold Params3.xPlusInd
  rw [swap23_discDelta]
  unfold Params3.swap23 Params3.a2 Params3.a3 Params3.q1; ring

lemma swap23_mu1Ind (P : Params3) : P.swap23.mu1Ind = P.mu1Ind := by
  unfold Params3.mu1Ind
  rw [swap23_xMinusInd]
  unfold Params3.swap23 Params3.a2 Params3.a3 Params3.q1; ring

/-! ### Part 3: Unconditional Covariance Equivalence and Boundary Ratio Criterion -/

theorem prop1_part3_cov_iff_mu1 {P : Params3} (hp1 : 0 < P.p1)
    (hB : P.Branch1 ∨ P.Branch2) (S : StationaryQuadrants P) :
    (S.mu1 < P.mu1Ind ↔ 0 < S.covI2I3) ∧
    (S.mu1 ≤ P.mu1Ind ↔ 0 ≤ S.covI2I3) := by
  have hx_lt_xp : S.xColl < P.xPlusInd ∧ 0 < P.discDelta := by
    rcases hB with hB1 | hB2
    · rcases prop1_part2 hB1 S with ⟨hxle, _, _, _, hΔ, _, _, hxB_lt_xp, _⟩
      exact ⟨lt_of_le_of_lt hxle hxB_lt_xp, hΔ⟩
    · have hB1' : P.swap23.Branch1 := P.branch1_swap23.mpr hB2
      rcases prop1_part2 hB1' S.swap23 with ⟨hxle, _, _, _, hΔ, _, _, hxB_lt_xp, _⟩
      have hx' : S.swap23.xColl = S.xColl := by
        unfold StationaryQuadrants.xColl StationaryQuadrants.swap23 Params3.swap23; ring
      rw [hx'] at hxle
      rw [swap23_xPlusInd] at hxB_lt_xp
      rw [swap23_discDelta] at hΔ
      exact ⟨lt_of_le_of_lt hxle hxB_lt_xp, hΔ⟩
  have ⟨_, _, _, hmu, hquad⟩ := prop1_part1 S
  have ⟨_, _, hfac⟩ := quadF_roots hx_lt_xp.2
  have hdiff : P.mu1Ind - S.mu1 = P.p1 * (S.xColl - P.xMinusInd) := by
    unfold Params3.mu1Ind; rw [hmu]; ring
  have hcov : P.p2 * P.p3 * S.covI2I3 = (S.xColl - P.xMinusInd) * (P.xPlusInd - S.xColl) := by
    rw [hfac S.xColl] at hquad
    linear_combination hquad
  have hp23 : 0 < P.p2 * P.p3 := mul_pos P.hp2_pos P.hp3_pos
  have hxp_pos : 0 < P.xPlusInd - S.xColl := by linarith [hx_lt_xp.1]
  constructor
  · constructor
    · intro hlt
      have hxm : 0 < S.xColl - P.xMinusInd := by nlinarith
      have : 0 < P.p2 * P.p3 * S.covI2I3 := by rw [hcov]; exact mul_pos hxm hxp_pos
      nlinarith
    · intro hcov_pos
      have : 0 < (S.xColl - P.xMinusInd) * (P.xPlusInd - S.xColl) := by
        rw [← hcov]; exact mul_pos hp23 hcov_pos
      have hxm : 0 < S.xColl - P.xMinusInd := by nlinarith
      nlinarith
  · constructor
    · intro hle
      have hxm : 0 ≤ S.xColl - P.xMinusInd := by nlinarith
      have : 0 ≤ P.p2 * P.p3 * S.covI2I3 := by rw [hcov]; exact mul_nonneg hxm hxp_pos.le
      nlinarith
    · intro hcov_nonneg
      have : 0 ≤ (S.xColl - P.xMinusInd) * (P.xPlusInd - S.xColl) := by
        rw [← hcov]; exact mul_nonneg hp23.le hcov_nonneg
      have hxm : 0 ≤ S.xColl - P.xMinusInd := by nlinarith
      nlinarith

/-- Boundary ratio criterion on Branch 1 (eq. (18) / Prop. 1(3)):
`Cov(I₂, I₃) > 0 ↔ π₁₀ / π₀₀ < q₂ / (p₂ - q₂)` (and `≥ ↔ ≤`). -/
theorem prop1_part3_ratio_iff {P : Params3} (hB1 : P.Branch1) (S : StationaryQuadrants P) :
    P.r2Ind / (1 - P.r2Ind) = P.q2Ind / (P.p2 - P.q2Ind) ∧
    (0 < S.covI2I3 ↔ S.pi10 / S.pi00 < P.q2Ind / (P.p2 - P.q2Ind)) ∧
    (0 ≤ S.covI2I3 ↔ S.pi10 / S.pi00 ≤ P.q2Ind / (P.p2 - P.q2Ind)) := by
  rcases prop1_part2 hB1 S with ⟨hxle, _, _, _, hΔ, _, _, hxB_lt_xp, _, hq2_lt, _, hq3_lt, ha2_eq, ha3_eq, _⟩
  have hx_lt_xp : S.xColl < P.xPlusInd := lt_of_le_of_lt hxle hxB_lt_xp
  have hr_eq : P.r2Ind / (1 - P.r2Ind) = P.q2Ind / (P.p2 - P.q2Ind) := by
    unfold Params3.r2Ind
    have hp2 : P.p2 ≠ 0 := P.hp2_pos.ne'
    have hden : P.p2 - P.q2Ind ≠ 0 := by linarith
    field_simp [hp2, hden]
  have hpi10 : P.p2 * P.p3 * S.pi10 = P.p3 * P.a2 - (1 - P.p3) * S.xColl := by
    unfold StationaryQuadrants.xColl
    linear_combination -P.p3 * S.hbal2
  have hpi00 : P.p2 * P.p3 * S.pi00 =
      P.p2 * P.p3 - P.p3 * P.a2 - P.p2 * P.a3 + (1 - P.p2 - P.p3) * S.xColl := by
    unfold StationaryQuadrants.xColl
    linear_combination P.p2 * P.p3 * S.hsum + P.p3 * S.hbal2 + P.p2 * S.hbal3
  have hxm_eq : P.xMinusInd = P.q2Ind * P.q3Ind := by
    have h1 : P.q2Ind * (1 - P.q3Ind) = P.a2 + P.xMinusInd - P.q2Ind * P.q3Ind := by
      unfold Params3.q2Ind; ring
    linarith
  have hcross : P.p2 * P.p3 * (S.pi00 * P.q2Ind - S.pi10 * (P.p2 - P.q2Ind)) =
      P.p2 * (1 - P.p3 - P.q2Ind) * (S.xColl - P.xMinusInd) := by
    have h2' : P.p2 * P.p3 * (S.pi00 * P.q2Ind - S.pi10 * (P.p2 - P.q2Ind)) =
        (P.p2 * P.p3 * S.pi00) * P.q2Ind - (P.p2 * P.p3 * S.pi10) * (P.p2 - P.q2Ind) := by ring
    rw [h2', hpi00, hpi10, ha2_eq, ha3_eq, hxm_eq]
    ring
  have hcoef_pos : 0 < P.p2 * (1 - P.p3 - P.q2Ind) := by
    have hfac_b1 : (P.p3 - P.q3Ind) * (1 - P.p3 - P.q2Ind) =
        P.p3 * (1 - P.p3) * (1 - P.a2 / (1 - P.p3) - P.a3 / P.p3) := by
      rw [ha2_eq, ha3_eq]
      field_simp [P.hp3_pos.ne', (by linarith [P.hp3_lt] : 1 - P.p3 ≠ 0)]
      ring
    have hrhs_pos : 0 < P.p3 * (1 - P.p3) * (1 - P.a2 / (1 - P.p3) - P.a3 / P.p3) :=
      mul_pos (mul_pos P.hp3_pos (by linarith [P.hp3_lt])) (by linarith [hB1.2])
    have h1 : 0 < 1 - P.p3 - P.q2Ind := by nlinarith
    exact mul_pos P.hp2_pos h1
  have ⟨_, _, _, _, hquad⟩ := prop1_part1 S
  have ⟨_, _, hfac⟩ := quadF_roots hΔ
  have hcov_eq : P.p2 * P.p3 * S.covI2I3 = (S.xColl - P.xMinusInd) * (P.xPlusInd - S.xColl) := by
    rw [hfac S.xColl] at hquad; linear_combination hquad
  have hp23 : 0 < P.p2 * P.p3 := mul_pos P.hp2_pos P.hp3_pos
  have hxp_pos : 0 < P.xPlusInd - S.xColl := by linarith
  have hden_pos : 0 < P.p2 - P.q2Ind := by linarith
  refine ⟨hr_eq, ?_, ?_⟩
  · rw [div_lt_div_iff₀ S.hpi00_pos hden_pos]
    constructor
    · intro hcov
      have hcov_p : 0 < (S.xColl - P.xMinusInd) * (P.xPlusInd - S.xColl) := by
        rw [← hcov_eq]; exact mul_pos hp23 hcov
      have hxm : 0 < S.xColl - P.xMinusInd := pos_of_mul_pos_left hcov_p hxp_pos.le
      have hmul : 0 < P.p2 * P.p3 * (S.pi00 * P.q2Ind - S.pi10 * (P.p2 - P.q2Ind)) := by
        rw [hcross]; exact mul_pos hcoef_pos hxm
      have hsub : 0 < S.pi00 * P.q2Ind - S.pi10 * (P.p2 - P.q2Ind) := pos_of_mul_pos_right hmul hp23.le
      linarith
    · intro hlt
      have hmul : 0 < P.p2 * P.p3 * (S.pi00 * P.q2Ind - S.pi10 * (P.p2 - P.q2Ind)) :=
        mul_pos hp23 (by linarith)
      rw [hcross] at hmul
      have hxm : 0 < S.xColl - P.xMinusInd := pos_of_mul_pos_right hmul hcoef_pos.le
      have hcov_p : 0 < P.p2 * P.p3 * S.covI2I3 := by rw [hcov_eq]; exact mul_pos hxm hxp_pos
      exact pos_of_mul_pos_right hcov_p hp23.le
  · rw [div_le_div_iff₀ S.hpi00_pos hden_pos]
    constructor
    · intro hcov
      have hcov_p : 0 ≤ (S.xColl - P.xMinusInd) * (P.xPlusInd - S.xColl) := by
        rw [← hcov_eq]; exact mul_nonneg hp23.le hcov
      have hxm : 0 ≤ S.xColl - P.xMinusInd := nonneg_of_mul_nonneg_left hcov_p hxp_pos
      have hmul : 0 ≤ P.p2 * P.p3 * (S.pi00 * P.q2Ind - S.pi10 * (P.p2 - P.q2Ind)) := by
        rw [hcross]; exact mul_nonneg hcoef_pos.le hxm
      have hsub : 0 ≤ S.pi00 * P.q2Ind - S.pi10 * (P.p2 - P.q2Ind) := nonneg_of_mul_nonneg_right hmul hp23
      linarith
    · intro hle
      have hmul : 0 ≤ P.p2 * P.p3 * (S.pi00 * P.q2Ind - S.pi10 * (P.p2 - P.q2Ind)) :=
        mul_nonneg hp23.le (by linarith)
      rw [hcross] at hmul
      have hxm : 0 ≤ S.xColl - P.xMinusInd := nonneg_of_mul_nonneg_right hmul hcoef_pos
      have hcov_p : 0 ≤ P.p2 * P.p3 * S.covI2I3 := by rw [hcov_eq]; exact mul_nonneg hxm hxp_pos.le
      exact nonneg_of_mul_nonneg_right hcov_p hp23

/-! ### Part 4: Refutation Criterion and Monotonicity Equivalences -/

/-- `P_max(a₂, a₃) = (1 - a₂ - a₃ + √((1 - a₂ - a₃)² - 4 a₂ a₃)) / 2` for `(a₂, a₃) ∈ M₂`. -/
def Pmax2 (a2 a3 : ℝ) : ℝ :=
  (1 - a2 - a3 + Real.sqrt ((1 - a2 - a3) ^ 2 - 4 * a2 * a3)) / 2

lemma Pmax2_eq_one_sub {P : Params3} :
    Pmax2 P.a2 P.a3 = 1 - P.a2 - P.a3 - P.xMinusInd := by
  unfold Pmax2 Params3.xMinusInd Params3.discDelta; ring

lemma Pmax2_mem_M3 {lam2 lam3 t : ℝ} (hlam2 : 0 < lam2) (hlam3 : 0 < lam3)
    (ht0 : 0 ≤ t) (ht : t ≤ 1 - (Real.sqrt lam2 + Real.sqrt lam3) ^ 2) :
    (fun i : Fin 3 => ![t * Pmax2 (lam2 / (1 - t)) (lam3 / (1 - t)), lam2, lam3] i) ∈
      regionM 3 := by
  have hs_pos : 0 < Real.sqrt lam2 + Real.sqrt lam3 :=
    add_pos (Real.sqrt_pos.mpr hlam2) (Real.sqrt_pos.mpr hlam3)
  have h1mt : 0 < 1 - t := by nlinarith
  set a2 := lam2 / (1 - t)
  set a3 := lam3 / (1 - t)
  have ha2 : 0 < a2 := div_pos hlam2 h1mt
  have ha3 : 0 < a3 := div_pos hlam3 h1mt
  have hsq_le : (Real.sqrt a2 + Real.sqrt a3) ^ 2 ≤ 1 := by
    have : Real.sqrt a2 + Real.sqrt a3 = (Real.sqrt lam2 + Real.sqrt lam3) / Real.sqrt (1 - t) := by
      rw [Real.sqrt_div hlam2.le, Real.sqrt_div hlam3.le, add_div]
    rw [this, div_pow, Real.sq_sqrt h1mt.le, div_le_one h1mt]
    linarith
  have hsum_le : a2 + a3 ≤ 1 := by
    have : a2 + a3 ≤ (Real.sqrt a2 + Real.sqrt a3) ^ 2 := by
      rw [add_sq, Real.sq_sqrt ha2.le, Real.sq_sqrt ha3.le]
      nlinarith [Real.sqrt_nonneg a2, Real.sqrt_nonneg a3]
    linarith
  have hΔ : 0 ≤ (1 - a2 - a3) ^ 2 - 4 * a2 * a3 := by
    have h2 : 2 * Real.sqrt (a2 * a3) ≤ 1 - a2 - a3 := by
      have h1 : (Real.sqrt a2 + Real.sqrt a3) ^ 2 = a2 + a3 + 2 * Real.sqrt (a2 * a3) := by
        rw [add_sq, Real.sq_sqrt ha2.le, Real.sq_sqrt ha3.le, Real.sqrt_mul ha2.le]; ring
      linarith
    nlinarith [Real.sq_sqrt (mul_pos ha2 ha3).le, Real.sqrt_nonneg (a2 * a3)]
  set xm := (1 - a2 - a3 - Real.sqrt ((1 - a2 - a3) ^ 2 - 4 * a2 * a3)) / 2
  set q2 := a2 + xm
  set q3 := a3 + xm
  have hsq : Real.sqrt ((1 - a2 - a3) ^ 2 - 4 * a2 * a3) ^ 2 =
      (1 - a2 - a3) ^ 2 - 4 * a2 * a3 := Real.sq_sqrt hΔ
  have hxm_eq : xm ^ 2 - (1 - a2 - a3) * xm + a2 * a3 = 0 := by
    dsimp only [xm]; linear_combination (1 / 4 : ℝ) * hsq
  have hq2q3 : q2 * q3 = xm := by dsimp only [q2, q3]; linear_combination hxm_eq
  have hxm_nonneg : 0 ≤ xm := by
    dsimp only [xm]
    have hpos : 0 ≤ 1 - a2 - a3 := by linarith
    have hle_sq : Real.sqrt ((1 - a2 - a3) ^ 2 - 4 * a2 * a3) ≤ 1 - a2 - a3 := by
      nlinarith [hsq, Real.sqrt_nonneg ((1 - a2 - a3) ^ 2 - 4 * a2 * a3), mul_pos ha2 ha3]
    linarith
  have hq2_nonneg : 0 ≤ q2 := by dsimp only [q2]; linarith
  have hq3_nonneg : 0 ≤ q3 := by dsimp only [q3]; linarith
  have hq2_le : q2 ≤ 1 := by
    dsimp only [q2, xm]
    have : 0 ≤ Real.sqrt ((1 - a2 - a3) ^ 2 - 4 * a2 * a3) := Real.sqrt_nonneg _
    nlinarith
  have hq3_le : q3 ≤ 1 := by
    dsimp only [q3, xm]
    have : 0 ≤ Real.sqrt ((1 - a2 - a3) ^ 2 - 4 * a2 * a3) := Real.sqrt_nonneg _
    nlinarith
  have hPmax_eq : Pmax2 a2 a3 = (1 - q2) * (1 - q3) := by
    unfold Pmax2; dsimp only [q2, q3, xm] at hq2q3 ⊢; linear_combination -hq2q3
  have hPmax_nonneg : 0 ≤ Pmax2 a2 a3 := by
    rw [hPmax_eq]; exact mul_nonneg (by linarith) (by linarith)
  refine ⟨fun i => by fin_cases i <;> dsimp <;> first | exact mul_nonneg ht0 hPmax_nonneg | exact hlam2.le | exact hlam3.le,
    ![t, q2, q3], ?_, ?_⟩
  · intro i
    fin_cases i
    · dsimp; exact ⟨ht0, by linarith⟩
    · dsimp; exact ⟨hq2_nonneg, hq2_le⟩
    · dsimp; exact ⟨hq3_nonneg, hq3_le⟩
  · intro i
    fin_cases i
    · change t * Pmax2 a2 a3 ≤ ![t, q2, q3] 0 * ∏ j ∈ Finset.univ.erase (0 : Fin 3), (1 - ![t, q2, q3] j)
      rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide, Finset.prod_pair (by decide)]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      rw [hPmax_eq]
    · change lam2 ≤ ![t, q2, q3] 1 * ∏ j ∈ Finset.univ.erase (1 : Fin 3), (1 - ![t, q2, q3] j)
      rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide, Finset.prod_pair (by decide)]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      have ha2' : a2 = q2 * (1 - q3) := by dsimp only [q2] at hq2q3 ⊢; linarith
      have : lam2 = (1 - t) * a2 := by dsimp only [a2]; field_simp [h1mt.ne']
      rw [this, ha2']; ring_nf; exact le_rfl
    · change lam3 ≤ ![t, q2, q3] 2 * ∏ j ∈ Finset.univ.erase (2 : Fin 3), (1 - ![t, q2, q3] j)
      rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide, Finset.prod_pair (by decide)]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      have ha3' : a3 = q3 * (1 - q2) := by dsimp only [q3] at hq2q3 ⊢; linarith
      have : lam3 = (1 - t) * a3 := by dsimp only [a3]; field_simp [h1mt.ne']
      rw [this, ha3']; ring_nf; exact le_rfl

/-- Every `(λ₁, λ₂, λ₃) ∈ M₃` with `λ₂, λ₃ > 0` satisfies
`λ₁ ≤ t * Pmax2 (λ₂/(1-t)) (λ₃/(1-t))` for some `t ∈ [0, t_max]`. -/
lemma mem_M3_le_t_Pmax2 {lam1 lam2 lam3 : ℝ} (hlam2 : 0 < lam2) (hlam3 : 0 < lam3)
    (hmem : (fun i : Fin 3 => ![lam1, lam2, lam3] i) ∈ regionM 3) :
    ∃ t ∈ Set.Icc (0 : ℝ) (1 - (Real.sqrt lam2 + Real.sqrt lam3) ^ 2),
      lam1 ≤ t * Pmax2 (lam2 / (1 - t)) (lam3 / (1 - t)) := by
  rcases hmem with ⟨_, q, hq, hle⟩
  set t := q 0
  set q2 := q 1
  set q3 := q 2
  have ht0 : 0 ≤ t := (hq 0).1
  have ht1 : t ≤ 1 := (hq 0).2
  have hq20 : 0 ≤ q2 := (hq 1).1
  have hq21 : q2 ≤ 1 := (hq 1).2
  have hq30 : 0 ≤ q3 := (hq 2).1
  have hq31 : q3 ≤ 1 := (hq 2).2
  have h1 : lam1 ≤ t * (1 - q2) * (1 - q3) := by
    have := hle 0
    unfold alohaThroughput at this
    rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide, Finset.prod_pair (by decide)] at this
    simp at this
    linarith
  have h2 : lam2 ≤ q2 * (1 - t) * (1 - q3) := by
    have := hle 1
    unfold alohaThroughput at this
    rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide, Finset.prod_pair (by decide)] at this
    simp at this
    linarith
  have h3 : lam3 ≤ q3 * (1 - t) * (1 - q2) := by
    have := hle 2
    unfold alohaThroughput at this
    rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide, Finset.prod_pair (by decide)] at this
    simp at this
    linarith
  have h1mt : 0 < 1 - t := by
    by_contra h; push Not at h
    have ht1' : 1 - t = 0 := by linarith
    have : q2 * (1 - t) * (1 - q3) = 0 := by rw [ht1']; ring
    linarith
  set a2 := lam2 / (1 - t)
  set a3 := lam3 / (1 - t)
  have ha2_le : a2 ≤ q2 * (1 - q3) := (div_le_iff₀ h1mt).mpr (by linarith)
  have ha3_le : a3 ≤ q3 * (1 - q2) := (div_le_iff₀ h1mt).mpr (by linarith)
  -- `√a₂ + √a₃ ≤ √(q₂(1-q₃)) + √(q₃(1-q₂)) ≤ 1` by Cauchy-Schwarz
  have hcs : Real.sqrt (q2 * (1 - q3)) + Real.sqrt (q3 * (1 - q2)) ≤ 1 := by
    have hsq : (Real.sqrt (q2 * (1 - q3)) + Real.sqrt (q3 * (1 - q2))) ^ 2 ≤ 1 := by
      rw [add_sq, Real.sq_sqrt (mul_nonneg hq20 (by linarith)),
        Real.sq_sqrt (mul_nonneg hq30 (by linarith))]
      have hmul : 2 * (Real.sqrt (q2 * (1 - q3)) * Real.sqrt (q3 * (1 - q2))) ≤
          q2 * q3 + (1 - q2) * (1 - q3) := by
        have h' : Real.sqrt (q2 * (1 - q3)) * Real.sqrt (q3 * (1 - q2)) =
            Real.sqrt ((q2 * q3) * ((1 - q2) * (1 - q3))) := by
          rw [← Real.sqrt_mul (mul_nonneg hq20 (by linarith))]; congr 1; ring
        rw [h']
        nlinarith [sq_nonneg (Real.sqrt (q2 * q3) - Real.sqrt ((1 - q2) * (1 - q3))),
          Real.sq_sqrt (mul_nonneg hq20 hq30),
          Real.sq_sqrt (mul_nonneg (show 0 ≤ 1 - q2 by linarith) (show 0 ≤ 1 - q3 by linarith)),
          Real.sqrt_mul (mul_nonneg hq20 hq30) ((1 - q2) * (1 - q3))]
      linarith
    nlinarith [Real.sqrt_nonneg (q2 * (1 - q3)), Real.sqrt_nonneg (q3 * (1 - q2))]
  have hsqrt_le : Real.sqrt a2 + Real.sqrt a3 ≤ 1 :=
    le_trans (add_le_add (Real.sqrt_le_sqrt ha2_le) (Real.sqrt_le_sqrt ha3_le)) hcs
  have ht_le : t ≤ 1 - (Real.sqrt lam2 + Real.sqrt lam3) ^ 2 := by
    have hrew : Real.sqrt lam2 + Real.sqrt lam3 = (Real.sqrt a2 + Real.sqrt a3) * Real.sqrt (1 - t) := by
      dsimp only [a2, a3]
      rw [Real.sqrt_div hlam2.le, Real.sqrt_div hlam3.le, ← add_div,
        div_mul_cancel₀ _ (Real.sqrt_pos.mpr h1mt).ne']
    rw [hrew, mul_pow, Real.sq_sqrt h1mt.le]
    have hsq : (Real.sqrt a2 + Real.sqrt a3) ^ 2 ≤ 1 := by
      nlinarith [Real.sqrt_nonneg a2, Real.sqrt_nonneg a3]
    nlinarith
  -- Also `(1 - q₂)(1 - q₃) ≤ Pmax2 a₂ a₃`
  have hP_le : (1 - q2) * (1 - q3) ≤ Pmax2 a2 a3 := by
    set P0 := (1 - q2) * (1 - q3)
    have hquad_le : P0 ^ 2 - (1 - a2 - a3) * P0 + a2 * a3 ≤ 0 := by
      have h2' : (P0 + q2 * (1 - q3)) * (P0 + q3 * (1 - q2)) = P0 := by
        dsimp only [P0]; ring
      have hP0_nonneg : 0 ≤ P0 := mul_nonneg (by linarith) (by linarith)
      have ha2_nonneg : 0 ≤ a2 := (div_pos hlam2 h1mt).le
      have ha3_nonneg : 0 ≤ a3 := (div_pos hlam3 h1mt).le
      have h3' : (P0 + a2) * (P0 + a3) ≤ (P0 + q2 * (1 - q3)) * (P0 + q3 * (1 - q2)) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
    unfold Pmax2
    have hΔ : 0 ≤ (1 - a2 - a3) ^ 2 - 4 * a2 * a3 := by
      nlinarith [sq_nonneg (2 * P0 - (1 - a2 - a3))]
    have hsq := Real.sq_sqrt hΔ
    have h1' : (2 * P0 - (1 - a2 - a3)) ^ 2 ≤ Real.sqrt ((1 - a2 - a3) ^ 2 - 4 * a2 * a3) ^ 2 := by
      rw [hsq]; nlinarith
    nlinarith [Real.sqrt_nonneg ((1 - a2 - a3) ^ 2 - 4 * a2 * a3)]
  refine ⟨t, ⟨ht0, ht_le⟩, ?_⟩
  exact le_trans h1 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP_le ht0)

/-- Existence of the interior maximizer `p₁* ∈ (0, t_max) ⊂ (0, 1)` for Proposition 1(4). -/
theorem prop1_part4_maximizer {lam2 lam3 : ℝ} (hM2 : inIntM2 lam2 lam3) :
    let tmax := 1 - (Real.sqrt lam2 + Real.sqrt lam3) ^ 2
    0 < tmax ∧ tmax < 1 ∧
    ∃ p1star ∈ Set.Ioo (0 : ℝ) tmax,
      (∀ t ∈ Set.Icc (0 : ℝ) tmax,
        t * Pmax2 (lam2 / (1 - t)) (lam3 / (1 - t)) ≤
        p1star * Pmax2 (lam2 / (1 - p1star)) (lam3 / (1 - p1star))) ∧
      (∀ lam1 : ℝ,
        (fun i : Fin 3 => ![lam1, lam2, lam3] i) ∈ regionM 3 →
        lam1 ≤ p1star * Pmax2 (lam2 / (1 - p1star)) (lam3 / (1 - p1star))) := by
  rcases hM2 with ⟨hlam2, hlam3, hsqrt_lt⟩
  set s := Real.sqrt lam2 + Real.sqrt lam3
  have hs_pos : 0 < s := add_pos (Real.sqrt_pos.mpr hlam2) (Real.sqrt_pos.mpr hlam3)
  set tmax := 1 - s ^ 2
  have htmax_pos : 0 < tmax := by dsimp only [tmax]; nlinarith
  have htmax_lt : tmax < 1 := by dsimp only [tmax]; nlinarith
  let h : ℝ → ℝ := fun t => t * Pmax2 (lam2 / (1 - t)) (lam3 / (1 - t))
  have hcont : ContinuousOn h (Set.Icc 0 tmax) := by
    have h1mt_ne : ∀ t ∈ Set.Icc 0 tmax, (1 - t : ℝ) ≠ 0 := fun t ht => by linarith [ht.2, htmax_lt]
    refine continuousOn_id.mul ?_
    change ContinuousOn (fun t =>
      (1 - lam2 / (1 - t) - lam3 / (1 - t) +
        Real.sqrt ((1 - lam2 / (1 - t) - lam3 / (1 - t)) ^ 2 -
          4 * (lam2 / (1 - t)) * (lam3 / (1 - t)))) / 2) (Set.Icc 0 tmax)
    refine ContinuousOn.div_const ?_ 2
    have ha2 : ContinuousOn (fun t => lam2 / (1 - t)) (Set.Icc 0 tmax) :=
      continuousOn_const.div (continuousOn_const.sub continuousOn_id) h1mt_ne
    have ha3 : ContinuousOn (fun t => lam3 / (1 - t)) (Set.Icc 0 tmax) :=
      continuousOn_const.div (continuousOn_const.sub continuousOn_id) h1mt_ne
    refine ((continuousOn_const.sub ha2).sub ha3).add ?_
    exact (((continuousOn_const.sub ha2).sub ha3).pow 2 |>.sub
      ((continuousOn_const.mul ha2).mul ha3)).sqrt
  have hne : (Set.Icc (0 : ℝ) tmax).Nonempty := ⟨0, le_rfl, htmax_pos.le⟩
  rcases isCompact_Icc.exists_isMaxOn hne hcont with ⟨p1star, hp1_mem, hp1_max⟩
  -- Show `p1star ≠ 0` (since `h(0) = 0 < h(tmax/2)`)
  have h0_eq : h 0 = 0 := by simp [h]
  have htmax_pos_val : 0 < h tmax := by
    dsimp only [h, Pmax2]
    have h1mt : 1 - tmax = s ^ 2 := by dsimp only [tmax]; ring
    have hsum : 1 - lam2 / (1 - tmax) - lam3 / (1 - tmax) =
        2 * Real.sqrt (lam2 * lam3) / s ^ 2 := by
      rw [h1mt]
      have hsq : s ^ 2 = lam2 + lam3 + 2 * Real.sqrt (lam2 * lam3) := by
        dsimp only [s]
        rw [add_sq, Real.sq_sqrt hlam2.le, Real.sq_sqrt hlam3.le, Real.sqrt_mul hlam2.le]; ring
      field_simp [hs_pos.ne']
      linarith
    have hΔ0 : (1 - lam2 / (1 - tmax) - lam3 / (1 - tmax)) ^ 2 -
        4 * (lam2 / (1 - tmax)) * (lam3 / (1 - tmax)) = 0 := by
      rw [hsum, h1mt]
      have hsq : Real.sqrt (lam2 * lam3) ^ 2 = lam2 * lam3 := Real.sq_sqrt (mul_pos hlam2 hlam3).le
      field_simp [hs_pos.ne']
      linear_combination 4 * hsq
    rw [hΔ0, Real.sqrt_zero, add_zero, hsum]
    positivity
  have hp1_pos : 0 < p1star := by
    by_contra hle
    have h0 : p1star = 0 := le_antisymm (not_lt.mp hle) hp1_mem.1
    have hmax0 : h tmax ≤ h p1star := hp1_max ⟨htmax_pos.le, le_rfl⟩
    rw [h0, h0_eq] at hmax0
    linarith
  -- Show `p1star < tmax` by exhibiting `t = tmax - δ` with `h(tmax - δ) > h(tmax)`!
  -- Specifically, let `u = tmax - t > 0` small; `1 - t = s² + u`.
  -- Then `Δ(t) = u * (u + 4 √(λ₂ λ₃)) / (s² + u)²`? Let's check exact identity!
  -- `(1 - a₂ - a₃)² - 4 a₂ a₃ = (s² + u - λ₂ - λ₃)² - 4 λ₂ λ₃` divided by `(s² + u)²`
  -- Since `s² - λ₂ - λ₃ = 2 √(λ₂ λ₃)`, this is `(u + 2√(λ₂λ₃))² - 4λ₂λ₃ = u(u + 4√(λ₂λ₃))`!
  -- So `√Δ(t) = √(u(u + 4√(λ₂λ₃))) / (s² + u) ≥ 2 (λ₂λ₃)^{1/4} √u / (s² + u)`, which beats `O(u)`!
  have hp1_lt : p1star < tmax := by
    by_contra hge
    have hEq : p1star = tmax := le_antisymm hp1_mem.2 (not_lt.mp hge)
    set r := Real.sqrt (lam2 * lam3)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos hlam2 hlam3)
    have hs2 : s ^ 2 = lam2 + lam3 + 2 * r := by
      dsimp only [s, r]
      rw [add_sq, Real.sq_sqrt hlam2.le, Real.sq_sqrt hlam3.le, Real.sqrt_mul hlam2.le]; ring
    have h_tmax_val : h tmax = tmax * r / s ^ 2 := by
      dsimp only [h, Pmax2]
      have h1mt : 1 - tmax = s ^ 2 := by dsimp only [tmax]; ring
      rw [h1mt]
      have h1 : 1 - lam2 / s ^ 2 - lam3 / s ^ 2 = 2 * r / s ^ 2 := by
        field_simp [hs_pos.ne']; linarith
      have h2 : (2 * r / s ^ 2) ^ 2 - 4 * (lam2 / s ^ 2) * (lam3 / s ^ 2) = 0 := by
        have hr2 : r ^ 2 = lam2 * lam3 := Real.sq_sqrt (mul_pos hlam2 hlam3).le
        field_simp [hs_pos.ne']; nlinarith
      rw [h1, h2, Real.sqrt_zero, add_zero]; ring
    -- Pick `u > 0` small enough that `u < tmax` and `2 √(r u) * (tmax - u) > 2 u * (r + ...)`
    -- Compute `2 * (s² + u) * s² * (h(tmax - u) - h(tmax))` directly:
    -- `h(tmax - u) = (tmax - u) * (2 r + u + √(u(u + 4 r))) / (2(s² + u))`
    -- `h(tmax - u) - h(tmax) = [(tmax - u) s² (2 r + u + √(u(u + 4r))) - 2 tmax r (s² + u)] / (2 s² (s² + u))`
    -- Numerator = `s² (tmax - u) √(u(u+4r)) + u * [s²(tmax - u) - 2 r (s² + tmax)]`
    -- Since `√(u(u+4r)) > 2 √(r u)`, for `u` small enough the `√u` term dominates `u`!
    set C := 2 * r * (s ^ 2 + tmax) + s ^ 2 * tmax + 1
    have hC_pos : 0 < C := by positivity
    set u := min (tmax / 2) ((s ^ 2 * (tmax / 2) * (2 * Real.sqrt r) / (2 * C)) ^ 2)
    have hu_pos : 0 < u := lt_min (by linarith) (sq_pos_of_pos (by positivity))
    have hu_le1 : u ≤ tmax / 2 := min_le_left _ _
    have hu_le2 : u ≤ (s ^ 2 * (tmax / 2) * (2 * Real.sqrt r) / (2 * C)) ^ 2 := min_le_right _ _
    have hsqrt_u : Real.sqrt u ≤ s ^ 2 * (tmax / 2) * (2 * Real.sqrt r) / (2 * C) := by
      have hpos : 0 ≤ s ^ 2 * (tmax / 2) * (2 * Real.sqrt r) / (2 * C) := by positivity
      exact (Real.sqrt_le_iff).mpr ⟨hpos, hu_le2⟩
    have ht_mem : tmax - u ∈ Set.Icc (0 : ℝ) tmax := ⟨by linarith, by linarith⟩
    have h_val : h (tmax - u) =
        (tmax - u) * (2 * r + u + Real.sqrt (u * (u + 4 * r))) / (2 * (s ^ 2 + u)) := by
      dsimp only [h, Pmax2]
      have h1mt : 1 - (tmax - u) = s ^ 2 + u := by dsimp only [tmax]; ring
      rw [h1mt]
      have hpos : 0 < s ^ 2 + u := by positivity
      have h1 : 1 - lam2 / (s ^ 2 + u) - lam3 / (s ^ 2 + u) = (2 * r + u) / (s ^ 2 + u) := by
        field_simp [hpos.ne']; linarith
      have h2 : ((2 * r + u) / (s ^ 2 + u)) ^ 2 - 4 * (lam2 / (s ^ 2 + u)) * (lam3 / (s ^ 2 + u)) =
          u * (u + 4 * r) / (s ^ 2 + u) ^ 2 := by
        have hr2 : r ^ 2 = lam2 * lam3 := Real.sq_sqrt (mul_pos hlam2 hlam3).le
        field_simp [hpos.ne']; nlinarith
      rw [h1, h2, Real.sqrt_div (by positivity), Real.sqrt_sq hpos.le]
      field_simp [hpos.ne']
    have hgt : h tmax < h (tmax - u) := by
      rw [h_tmax_val, h_val]
      have hden1 : 0 < s ^ 2 := sq_pos_of_pos hs_pos
      have hden2 : 0 < 2 * (s ^ 2 + u) := by positivity
      rw [div_lt_div_iff₀ hden1 hden2]
      have hsq_lb : 2 * Real.sqrt r * Real.sqrt u ≤ Real.sqrt (u * (u + 4 * r)) := by
        have : (2 * Real.sqrt r * Real.sqrt u) ^ 2 ≤ u * (u + 4 * r) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hr_pos.le, Real.sq_sqrt hu_pos.le]
          nlinarith
        exact (Real.le_sqrt (by positivity) (by positivity)).mpr this
      have h1 : s ^ 2 * (tmax - u) * Real.sqrt (u * (u + 4 * r)) ≥
          s ^ 2 * (tmax / 2) * (2 * Real.sqrt r * Real.sqrt u) := by
        have htm : tmax / 2 ≤ tmax - u := by linarith
        have h1a : s ^ 2 * (tmax / 2) ≤ s ^ 2 * (tmax - u) :=
          mul_le_mul_of_nonneg_left htm (sq_nonneg s)
        exact mul_le_mul h1a hsq_lb (by positivity) (mul_nonneg (sq_nonneg s) (by linarith))
      have h2 : 2 * C * u ≤ s ^ 2 * (tmax / 2) * (2 * Real.sqrt r) * Real.sqrt u := by
        have h3 : 2 * C * Real.sqrt u ≤ s ^ 2 * (tmax / 2) * (2 * Real.sqrt r) := by
          rwa [le_div_iff₀' (by positivity : 0 < 2 * C)] at hsqrt_u
        have := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg u)
        rw [mul_assoc, Real.mul_self_sqrt hu_pos.le] at this
        exact this
      have hdiff_id : (tmax - u) * (2 * r + u + Real.sqrt (u * (u + 4 * r))) * s ^ 2 -
          tmax * r * (2 * (s ^ 2 + u)) =
          s ^ 2 * (tmax - u) * Real.sqrt (u * (u + 4 * r)) +
          u * (s ^ 2 * (tmax - u) - 2 * r * (s ^ 2 + tmax)) := by ring
      have hC_ge : 2 * r * (s ^ 2 + tmax) - s ^ 2 * (tmax - u) < 2 * C := by
        dsimp only [C]; nlinarith [sq_nonneg s]
      have hterm : u * (2 * r * (s ^ 2 + tmax) - s ^ 2 * (tmax - u)) < 2 * C * u := by
        have := mul_lt_mul_of_pos_left hC_ge hu_pos
        linarith
      linarith
    have hmax : h (tmax - u) ≤ h p1star := hp1_max ht_mem
    rw [hEq] at hmax
    linarith
  refine ⟨htmax_pos, htmax_lt, p1star, ⟨hp1_pos, hp1_lt⟩, fun t ht => hp1_max ht, ?_⟩
  intro lam1 hmem
  rcases mem_M3_le_t_Pmax2 hlam2 hlam3 hmem with ⟨t, ht, hle⟩
  exact le_trans hle (hp1_max ht)

/-- Monotonicity equivalences and saturation-limit implication in Proposition 1(4). -/
theorem prop1_part4_monotonicity
    {p1 p3 lam2 lam3 : ℝ} (hp1 : 0 < p1) (hp1_lt : p1 < 1)
    (hp3_pos : 0 < p3) (hp3_lt : p3 < 1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3)
    (p2sat : ℝ) (hp2sat_lt : p2sat < 1)
    (mu1 x rho2 rho3 : ℝ → ℝ)
    (hmu1 : ∀ p2 ∈ Set.Ioo p2sat 1, mu1 p2 = p1 * (1 - lam2 / (1 - p1) - lam3 / (1 - p1) - x p2))
    (hrho2 : ∀ p2 ∈ Set.Ioo p2sat 1, p2 * rho2 p2 = lam2 / (1 - p1) + x p2)
    (hrho3 : ∀ p2 ∈ Set.Ioo p2sat 1, rho3 p2 = (lam3 / (1 - p1) + x p2) / p3) :
    (AntitoneOn mu1 (Set.Ioo p2sat 1) ↔ MonotoneOn x (Set.Ioo p2sat 1)) ∧
    (MonotoneOn x (Set.Ioo p2sat 1) ↔ MonotoneOn rho3 (Set.Ioo p2sat 1)) ∧
    (MonotoneOn x (Set.Ioo p2sat 1) ↔ MonotoneOn (fun p2 => p2 * rho2 p2) (Set.Ioo p2sat 1)) ∧
    (∀ xm : ℝ, p2sat = lam2 / (1 - p1) + xm →
      MonotoneOn x (Set.Ioo p2sat 1) →
      Tendsto rho2 (𝓝[>] p2sat) (𝓝 1) →
      ∀ p2 ∈ Set.Ioo p2sat 1, mu1 p2 ≤ p1 * (1 - lam2 / (1 - p1) - lam3 / (1 - p1) - xm)) := by
  have h1 : AntitoneOn mu1 (Set.Ioo p2sat 1) ↔ MonotoneOn x (Set.Ioo p2sat 1) := by
    constructor <;> intro h a ha b hb hab
    · have := h ha hb hab
      rw [hmu1 a ha, hmu1 b hb] at this; nlinarith
    · have := h ha hb hab
      rw [hmu1 a ha, hmu1 b hb]; nlinarith
  have h2 : MonotoneOn x (Set.Ioo p2sat 1) ↔ MonotoneOn rho3 (Set.Ioo p2sat 1) := by
    constructor <;> intro h a ha b hb hab
    · have := h ha hb hab
      rw [hrho3 a ha, hrho3 b hb]
      exact div_le_div_of_nonneg_right (by linarith) hp3_pos.le
    · have := h ha hb hab
      rw [hrho3 a ha, hrho3 b hb, div_le_div_iff_of_pos_right hp3_pos] at this
      linarith
  have h3 : MonotoneOn x (Set.Ioo p2sat 1) ↔ MonotoneOn (fun p2 => p2 * rho2 p2) (Set.Ioo p2sat 1) := by
    constructor <;> intro h a ha b hb hab
    · have := h ha hb hab
      dsimp only; rw [hrho2 a ha, hrho2 b hb]; linarith
    · have := h ha hb hab
      dsimp only at this; rw [hrho2 a ha, hrho2 b hb] at this; linarith
  refine ⟨h1, h2, h3, ?_⟩
  intro xm hsat hx_mono hlim p2 hp2
  rw [hmu1 p2 hp2]
  have hx_ge : xm ≤ x p2 := by
    have hx_lim : Tendsto x (𝓝[>] p2sat) (𝓝 xm) := by
      have hprod : Tendsto (fun q => q * rho2 q - lam2 / (1 - p1)) (𝓝[>] p2sat)
          (𝓝 (p2sat * 1 - lam2 / (1 - p1))) :=
        ((continuous_id.tendsto p2sat).mono_left nhdsWithin_le_nhds |>.mul hlim).sub
          tendsto_const_nhds
      have hval : p2sat * 1 - lam2 / (1 - p1) = xm := by linarith
      rw [hval] at hprod
      refine hprod.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hp2sat_lt] with q hq
      have := hrho2 q hq
      linarith
    have hev : ∀ᶠ q in 𝓝[>] p2sat, x q ≤ x p2 := by
      filter_upwards [Ioo_mem_nhdsGT hp2.1] with q hq
      exact hx_mono ⟨hq.1, lt_trans hq.2 hp2.2⟩ hp2 hq.2.le
    exact le_of_tendsto hx_lim hev
  nlinarith

/-- The covariance comparison in Branch 2 uses the boundary with queue 3 busy. -/
theorem prop1_part3_ratio_iff_branch2 {P : Params3} (hB2 : P.Branch2)
    (S : StationaryQuadrants P) :
    P.r3Ind / (1 - P.r3Ind) = P.q3Ind / (P.p3 - P.q3Ind) ∧
    (0 < S.covI2I3 ↔ S.pi01 / S.pi00 < P.q3Ind / (P.p3 - P.q3Ind)) ∧
    (0 ≤ S.covI2I3 ↔ S.pi01 / S.pi00 ≤ P.q3Ind / (P.p3 - P.q3Ind)) := by
  have hq : P.swap23.q2Ind = P.q3Ind := by
    rw [Params3.q2Ind, swap23_xMinusInd]
    rfl
  have hr : P.swap23.r2Ind = P.r3Ind := by
    simp only [Params3.r2Ind, Params3.r3Ind, hq]
    rfl
  have hcov : S.swap23.covI2I3 = S.covI2I3 := by
    unfold StationaryQuadrants.covI2I3 StationaryQuadrants.rho2 StationaryQuadrants.rho3
      StationaryQuadrants.swap23
    ring
  have h := prop1_part3_ratio_iff (P.branch1_swap23.mpr hB2) S.swap23
  rw [hr, hq, hcov] at h
  exact h

open Lean Elab Command in
run_cmd do
  for n in [``prop1_part1, ``prop1_part2, ``prop1_part3_cov_iff_mu1,
      ``prop1_part3_ratio_iff, ``prop1_part3_ratio_iff_branch2,
      ``prop1_part4_maximizer, ``prop1_part4_monotonicity] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
