import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinHessianFactors

/-! # A three-term scalar stencil for an exact Bernstein Hessian entry -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinHessianFactors

open scoped BigOperators

def shiftedWeight (degree column shift : ℕ) (x : ℚ) : ℚ :=
  if shift ≤ column ∧ column - shift ≤ degree then bernsteinScalarWeight degree (column - shift) x else 0

def weightSum (degree : ℕ) (x : ℚ) : (ℕ → ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ q : Fin (degree + 1), f q.val * bernsteinScalarWeight degree q.val x
  map_add' f g := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

def indicator (column shift j : ℕ) : ℚ := if j + shift = column then 1 else 0

theorem weightSum_indicator (degree column shift : ℕ) (x : ℚ) :
    weightSum degree x (indicator column shift) = shiftedWeight degree column shift x := by
  change (∑ q : Fin (degree + 1), indicator column shift q.val * bernsteinScalarWeight degree q.val x) = _
  by_cases valid : shift ≤ column ∧ column - shift ≤ degree
  · let winner : Fin (degree + 1) := ⟨column - shift, by omega⟩
    rw [Finset.sum_eq_single winner]
    · have equal : winner.val + shift = column := by dsimp [winner]; omega
      simp [shiftedWeight, valid, indicator, equal, winner]
    · intro other _ different
      have unequal : other.val + shift ≠ column := by
        intro h
        apply different
        apply Fin.ext
        change other.val = column - shift
        omega
      simp [indicator, unequal]
    · exact fun absent => (absent (Finset.mem_univ _)).elim
  · rw [shiftedWeight, if_neg valid]
    apply Finset.sum_eq_zero
    intro q _
    have unequal : q.val + shift ≠ column := by
      have less := q.isLt
      omega
    simp [indicator, unequal]

private theorem weighted_difference (degree column : ℕ) (factor : ℚ) (x : ℚ) :
    weightSum degree x (fun q => factor * (indicator column 1 q - indicator column 0 q)) =
      factor * (shiftedWeight degree column 1 x - shiftedWeight degree column 0 x) := by
  change weightSum degree x (factor • (indicator column 1 - indicator column 0)) = _
  simp [weightSum_indicator, smul_eq_mul]

private theorem weighted_second (degree column : ℕ) (factor₁ factor₂ : ℚ) (x : ℚ) :
    weightSum degree x (fun q => factor₂ * (factor₁ * (indicator column 2 q - indicator column 1 q) -
      factor₁ * (indicator column 1 q - indicator column 0 q))) =
      factor₂ * factor₁ * (shiftedWeight degree column 2 x - 2 * shiftedWeight degree column 1 x +
        shiftedWeight degree column 0 x) := by
  change weightSum degree x (factor₂ • (factor₁ • (indicator column 2 - indicator column 1) -
    factor₁ • (indicator column 1 - indicator column 0))) = _
  simp only [map_smul, map_sub, weightSum_indicator, smul_eq_mul]
  ring

/-- At most three scalar basis evaluations are needed per coordinate, even
when both differentiations fall on the same coordinate. -/
def stencilWeight {d : ℕ} (n : ℕ) (r s i : Fin d) (column : ℕ) (x : ℚ) : ℚ :=
  let m₁ := n - 1
  let m₂ := if s = r then n - 2 else n - 1
  let weight := fun shift => shiftedWeight (secondDegrees n r s i) column shift x
  if i = s then
    if i = r then ((m₂ : ℚ) + 1) * ((m₁ : ℚ) + 1) * (weight 2 - 2 * weight 1 + weight 0)
    else ((m₂ : ℚ) + 1) * (weight 1 - weight 0)
  else if i = r then ((m₁ : ℚ) + 1) * (weight 1 - weight 0) else weight 0

theorem weightSum_double_difference {d n : ℕ} (r s i : Fin d) (column : BernsteinLPColumn d n) (x : ℚ) :
    weightSum (secondDegrees n r s i) x
      (difference s (if s = r then n - 2 else n - 1) (difference r (n - 1) (unitFactors column)) i) =
      stencilWeight n r s i (column i).val x := by
  let deg := secondDegrees n r s i
  let m₁ := n - 1
  let m₂ := if s = r then n - 2 else n - 1
  let j := (column i).val
  have expand₀ : unitFactors column i = indicator j 0 := by
    funext q
    simp [unitFactors, indicator, j]
  have expand₁ (q : ℕ) : unitFactors column i (q + 1) = indicator j 1 q := rfl
  have expand₂ (q : ℕ) : unitFactors column i (q + 1 + 1) = indicator j 2 q := rfl
  have variants := congrFun expand₀
  change weightSum deg x (fun q => difference s m₂ (difference r m₁ (unitFactors column)) i q) = _
  by_cases hs : i = s <;> by_cases hr : i = r
  · simp only [stencilWeight, difference, ite_eq_left hs, ite_eq_left hr]
    change weightSum deg x (fun q => ((m₂ : ℚ) + 1) * (((m₁ : ℚ) + 1) *
      (unitFactors column i (q + 1 + 1) - unitFactors column i (q + 1)) -
      ((m₁ : ℚ) + 1) * (unitFactors column i (q + 1) - unitFactors column i q))) = _
    simp only [expand₂, expand₁, variants]
    exact weighted_second deg j _ _ x
  · simp only [stencilWeight, difference, ite_eq_left hs, ite_eq_right hr]
    simp only [expand₁, variants]
    exact weighted_difference deg j _ x
  · simp only [stencilWeight, difference, ite_eq_right hs, ite_eq_left hr]
    simp only [expand₁, variants]
    exact weighted_difference deg j _ x
  · simpa only [stencilWeight, difference, ite_eq_right hs, ite_eq_right hr, variants] using
      weightSum_indicator deg j 0 x

/-- The finite fixed-alphabet implementation can compute each Hessian entry
as a product of small scalar stencils in the original column order. -/
theorem hessian_unit_stencil {d n : ℕ} (hn : 2 ≤ n) (r s : Fin d) (x : Fin d → ℚ)
    (column : BernsteinLPColumn d n) :
    bernsteinHessianMap n hn r s x (bernsteinUnitColumn column) =
      ∏ i, stencilWeight n r s i (column i).val (x i) := by
  rw [hessian_unit hn]
  apply Finset.prod_congr rfl
  intro i _
  exact weightSum_double_difference r s i column (x i)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinHessianFactors
