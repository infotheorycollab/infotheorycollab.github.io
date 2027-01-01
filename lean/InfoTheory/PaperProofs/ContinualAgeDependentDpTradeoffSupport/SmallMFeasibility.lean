import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Theorem3_ExactSmallM

/-!
# Three-user one-step infeasibility

The certificate's coordinate pairing uses exactly the user-level sufficiency constraints:
fix the other two users' previous and current bits, sum over the selected user's previous
bit, and compare the two values of the selected user's current bit.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff

/-- Insert one user's bit at position `i` among two other users' bits. -/
private def insertBit (i : Fin 3) (h : Fin 4) (b : Bool) : Fin 8 :=
  let n := if b then 1 else 0
  have hn : n ≤ 1 := by dsimp [n]; split <;> omega
  if i.val = 0 then ⟨h.val + 4 * n, by omega⟩
  else if i.val = 1 then ⟨4 * (h.val / 2) + 2 * n + h.val % 2, by omega⟩
  else ⟨2 * h.val + n, by omega⟩

/-- Deleting a named user's bit is a bijective reindexing by the remaining bits and that bit. -/
private def splitBit (i : Fin 3) : Fin 8 ≃ Fin 4 × Bool where
  toFun x := (
    if i.val = 0 then ⟨x.val % 4, by omega⟩
    else if i.val = 1 then ⟨2 * (x.val / 4) + x.val % 2, by omega⟩
    else ⟨x.val / 2, by omega⟩,
    fin8Bit x i = 1)
  invFun p := insertBit i p.1 p.2
  left_inv := by intro x; fin_cases i <;> fin_cases x <;> decide
  right_inv := by
    rintro ⟨x, b⟩
    fin_cases i <;> fin_cases x <;> cases b <;> decide

private def weight2 (h : Fin 4) : ℕ := h.val / 2 + h.val % 2

private def overlap2 (h₁ h₂ : Fin 4) : ℕ :=
  (h₁.val / 2) * (h₂.val / 2) + (h₁.val % 2) * (h₂.val % 2)

private lemma insertedBit (i : Fin 3) (h : Fin 4) (b : Bool) :
    fin8Bit (insertBit i h b) i = if b then 1 else 0 := by
  fin_cases i <;> fin_cases h <;> cases b <;> decide

private lemma insertedWeight (i : Fin 3) (h : Fin 4) (b : Bool) :
    fin8Weight (insertBit i h b) - fin8Bit (insertBit i h b) i = weight2 h := by
  fin_cases i <;> fin_cases h <;> cases b <;> decide

private lemma insertedOverlap (i : Fin 3) (h₁ h₂ : Fin 4) (b₁ b₂ : Bool) :
    fin8Overlap (insertBit i h₁ b₁) (insertBit i h₂ b₂) -
        fin8Bit (insertBit i h₁ b₁) i * fin8Bit (insertBit i h₂ b₂) i =
      overlap2 h₁ h₂ := by
  fin_cases i <;> fin_cases h₁ <;> fin_cases h₂ <;> cases b₁ <;> cases b₂ <;> decide

/-- The unnormalized $m=3$ sufficiency equations for the current label `y`. -/
def M3Sufficient (E : ℝ) (y : Fin 4) (W : Fin 8 → Fin 8 → ℝ) : Prop :=
  ∀ (i : Fin 3) (h₁ h₂ : Fin 4),
    W (insertBit i h₁ false) (insertBit i h₂ true) +
        W (insertBit i h₁ true) (insertBit i h₂ true) =
      geoOddsRatio E (weight2 h₂) y.val *
        (W (insertBit i h₁ false) (insertBit i h₂ false) +
          W (insertBit i h₁ true) (insertBit i h₂ false))

private lemma sum_insertBit {α : Type*} [AddCommMonoid α] (i : Fin 3) (f : Fin 8 → α) :
    ∑ x, f x = ∑ h : Fin 4, (f (insertBit i h false) + f (insertBit i h true)) := by
  rw [Fintype.sum_equiv (splitBit i) _ (fun p => f ((splitBit i).symm p)) (by simp),
    Fintype.sum_prod_type]
  simp [splitBit, add_comm]

/-- The dual correction has zero pairing with every sufficient matrix. -/
theorem m3_dual_correction_vanishes {E : ℝ} {y : Fin 4} {W : Fin 8 → Fin 8 → ℝ}
    (hW : M3Sufficient E y W) :
    ∑ x₁ : Fin 8, ∑ x₂ : Fin 8, m3STransposeMu E y x₁ x₂ * W x₁ x₂ = 0 := by
  let φ (i : Fin 3) (x₁ x₂ : Fin 8) : ℝ :=
    let b₁ := fin8Bit x₁ i
    let b₂ := fin8Bit x₂ i
    let wh₁ := fin8Weight x₁ - b₁
    let wh₂ := fin8Weight x₂ - b₂
    let uh := fin8Overlap x₁ x₂ - b₁ * b₂
    (if b₂ = 1 then 1 else -geoOddsRatio E wh₂ y.val) *
      m3DualMu E y wh₁ wh₂ uh * W x₁ x₂
  simp only [m3STransposeMu, Finset.sum_mul]
  change (∑ x₁, ∑ x₂, ∑ i, φ i x₁ x₂) = 0
  have hsum : (∑ x₁, ∑ x₂, ∑ i, φ i x₁ x₂) = ∑ i, ∑ x₁, ∑ x₂, φ i x₁ x₂ := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 8))) (t := (Finset.univ : Finset (Fin 3)))]
  rw [hsum, Finset.sum_eq_zero]
  intro i _
  rw [sum_insertBit i]
  refine Finset.sum_eq_zero fun h₁ _ => ?_
  rw [sum_insertBit i, sum_insertBit i, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun h₂ _ => ?_
  dsimp [φ]
  simp only [insertedWeight, insertedOverlap]
  simp only [insertedBit, Bool.false_eq_true, ite_false, ite_true,
    Nat.zero_ne_one, one_mul]
  have h := hW i h₁ h₂
  have hmul := congrArg (fun v : ℝ => m3DualMu E y (weight2 h₁) (weight2 h₂)
    (overlap2 h₁ h₂) * v) h
  linear_combination hmul

/-- The Farkas certificate rules out even the single previous-label block of the exact attainment
system whenever the mixing rate lies below the analytic curve. -/
theorem m3_no_sufficient_block {E γ : ℝ} (hE : 1 < E) (hγ : 0 < γ) (hcut : γ < m3gamma0 E) :
    ¬ ∃ W : Fin 4 → Fin 8 → Fin 8 → ℝ,
      (∀ y x₁ x₂, 0 ≤ W y x₁ x₂) ∧ (∀ y, M3Sufficient E y (W y)) ∧
      (∀ x₁ x₂, ∑ y, W y x₁ x₂ = m3B1 E γ x₁ x₂) := by
  rintro ⟨W, hW, hS, hB⟩
  have hpos (y : Fin 4) :
      0 ≤ ∑ x₁ : Fin 8, ∑ x₂ : Fin 8, m3FarkasLam E x₁ x₂ * W y x₁ x₂ := by
    have hdual := m3_dual_correction_vanishes (hS y)
    have hslack :
        0 ≤ ∑ x₁ : Fin 8, ∑ x₂ : Fin 8,
          (m3FarkasLam E x₁ x₂ + m3STransposeMu E y x₁ x₂) * W y x₁ x₂ :=
      Finset.sum_nonneg fun x₁ _ => Finset.sum_nonneg fun x₂ _ =>
        mul_nonneg (m3_farkas_dual_slacks_nonneg hE y x₁ x₂) (hW y x₁ x₂)
    simp only [add_mul, Finset.sum_add_distrib, hdual, add_zero] at hslack
    exact hslack
  have htab :
      0 ≤ ∑ x₁ : Fin 8, ∑ x₂ : Fin 8, m3FarkasLam E x₁ x₂ * m3B1 E γ x₁ x₂ := by
    simp_rw [← hB, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 8))) (t := (Finset.univ : Finset (Fin 4)))]
    exact Finset.sum_nonneg fun y _ => hpos y
  exact (not_lt_of_ge htab) (m3_farkas_poly_neg hE hγ hcut)

end InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff
