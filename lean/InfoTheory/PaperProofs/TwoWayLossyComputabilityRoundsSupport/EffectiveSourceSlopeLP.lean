import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceRationalTemplateWords
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPComputedCertificate
import Mathlib.Data.Fin.VecNotation

/-! # An exact source LP for the Bernstein slope -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceSlopeLP

open SourceRationalTemplate
open scoped BigOperators

def firstDistortion {k l : ℕ} (i : Fin (k * k)) : RationalField k l :=
  ⟨k * l + i.val, by unfold payloadCount; have := i.isLt; omega⟩

def secondDistortion {k l : ℕ} (i : Fin (l * l)) : RationalField k l :=
  ⟨k * l + k * k + i.val, by unfold payloadCount; have := i.isLt; omega⟩

private def scalar {k l : ℕ} (i : Fin 2) : RationalField k l :=
  ⟨k * l + k * k + l * l + i.val, by unfold payloadCount; have := i.isLt; omega⟩

private theorem fieldValue_option (I : RationalTwoWayInput) (i : RationalField I.k I.l) :
    (ArithmeticWork.sourcePayload I)[i.val]? = some (fieldValue I i) := by
  have hi : i.val < (ArithmeticWork.sourcePayload I).length := by
    rw [← payloadCount_eq]
    exact i.isLt
  exact List.getElem?_eq_getElem hi

theorem firstDistortion_value (I : RationalTwoWayInput) (i : Fin (I.k * I.k)) :
    fieldValue I (firstDistortion i) = I.d₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := by
  apply Option.some.inj
  rw [← fieldValue_option]
  simp only [ArithmeticWork.sourcePayload, firstDistortion, List.append_assoc]
  rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt),
    List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

theorem secondDistortion_value (I : RationalTwoWayInput) (i : Fin (I.l * I.l)) :
    fieldValue I (secondDistortion i) = I.d₂ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := by
  apply Option.some.inj
  rw [← fieldValue_option]
  simp only [ArithmeticWork.sourcePayload, secondDistortion, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega), List.length_ofFn]
  have h : I.k * I.l + I.k * I.k + i.val - I.k * I.l = I.k * I.k + i.val := by omega
  rw [h, List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt),
    List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

private theorem scalar_value (I : RationalTwoWayInput) (i : Fin 2) :
    fieldValue I (scalar i) = (![I.D.1, I.D.2] : Fin 2 → ℚ) i := by
  apply Option.some.inj
  rw [← fieldValue_option]
  simp only [ArithmeticWork.sourcePayload, scalar, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega), List.length_ofFn]
  have h₁ : I.k * I.l + I.k * I.k + I.l * I.l + i.val - I.k * I.l =
      I.k * I.k + I.l * I.l + i.val := by omega
  rw [h₁, List.getElem?_append_right (by simp; omega), List.length_ofFn]
  have h₂ : I.k * I.k + I.l * I.l + i.val - I.k * I.k = I.l * I.l + i.val := by omega
  rw [h₂, List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
  fin_cases i <;> rfl

/-- Fixed encoded coefficients for the source LP. -/
inductive Literal where
  | zero | one | negOne | alphabetLog

def Literal.value (k l : ℕ) : Literal → ℚ
  | .zero => 0
  | .one => 1
  | .negOne => -1
  | .alphabetLog => Nat.clog 2 (k * l)

/-- Each encoded entry is either a fixed literal or an original source word. -/
abbrev Field (k l : ℕ) := Literal ⊕ RationalField k l

abbrev Row (k l : ℕ) := Fin 2 ⊕ (Fin (k * k) ⊕ Fin (l * l))

def rowCount (k l : ℕ) : ℕ := 2 + (k * k + l * l)

def rowIndex (k l : ℕ) : Row k l ≃ Fin (rowCount k l) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

def field (I : RationalTwoWayInput) : Field I.k I.l → ℚ :=
  Sum.elim (Literal.value I.k I.l) (fieldValue I)

def objectiveFields (k l : ℕ) : Fin 3 → Field k l :=
  ![.inl .alphabetLog, .inr (scalar 0), .inr (scalar 1)]

def coefficientFields {k l : ℕ} : Row k l → Fin 3 → Field k l
  | .inl i => ![.inl (if i = 0 then .one else .negOne), .inl .zero, .inl .zero]
  | .inr (.inl i) => ![.inr (firstDistortion i), .inl .negOne, .inl .zero]
  | .inr (.inr i) => ![.inr (secondDistortion i), .inl .zero, .inl .negOne]

def boundField {k l : ℕ} : Row k l → Field k l
  | .inl i => .inl (if i = 0 then .one else .negOne)
  | .inr _ => .inl .zero

/-- The first variable is fixed to one. The other two variables majorize the
respective distortion tables. Input distortions are copied as coefficients. -/
def program (I : RationalTwoWayInput) : EncodedRationalLP where
  numVariables := 3
  numConstraints := rowCount I.k I.l
  coef i j := field I (coefficientFields ((rowIndex I.k I.l).symm i) j)
  rhs i := field I (boundField ((rowIndex I.k I.l).symm i))
  objective j := field I (objectiveFields I.k I.l j)

private theorem affine_three (a : Fin 3 → ℚ) (v : Fin 3 → ℝ) :
    EncodedRationalLP.affineValue a v =
      (a 0 : ℝ) * v 0 + (a 1 : ℝ) * v 1 + (a 2 : ℝ) * v 2 := by
  rw [EncodedRationalLP.affineValue, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [add_assoc]

private theorem feasible_iff (I : RationalTwoWayInput) (v : Fin 3 → ℝ) :
    (program I).feasible v ↔ v 0 = 1 ∧ (∀ x y, (I.d₁ x y : ℝ) ≤ v 1) ∧
      (∀ x y, (I.d₂ x y : ℝ) ≤ v 2) := by
  unfold EncodedRationalLP.feasible
  simp only [program, affine_three]
  constructor
  · intro h
    have h₁ := h (rowIndex I.k I.l (.inl 0))
    have h₂ := h (rowIndex I.k I.l (.inl 1))
    simp [coefficientFields, boundField, field, Literal.value] at h₁ h₂
    have ht : v 0 = 1 := by linarith only [h₁, h₂]
    refine ⟨ht, ?_, ?_⟩
    · intro x y
      have hr := h (rowIndex I.k I.l (.inr (.inl (finProdFinEquiv (x, y)))))
      simp [coefficientFields, boundField, field, Literal.value, firstDistortion_value, ht] at hr
      linarith only [hr]
    · intro x y
      have hr := h (rowIndex I.k I.l (.inr (.inr (finProdFinEquiv (x, y)))))
      simp [coefficientFields, boundField, field, Literal.value, secondDistortion_value, ht] at hr
      linarith only [hr]
  · rintro ⟨ht, h₁, h₂⟩ i
    cases h : (rowIndex I.k I.l).symm i with
    | inl pin =>
      fin_cases pin <;> simp [coefficientFields, boundField, field, Literal.value, ht]
    | inr table =>
      rcases table with j | j
      · simpa [coefficientFields, boundField, field, Literal.value, firstDistortion_value, ht, sub_eq_add_neg] using
          sub_nonpos.mpr (h₁ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
      · simpa [coefficientFields, boundField, field, Literal.value, secondDistortion_value, ht, sub_eq_add_neg] using
          sub_nonpos.mpr (h₂ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)

private theorem objective_value (I : RationalTwoWayInput) (v : Fin 3 → ℝ) (h : v 0 = 1) :
    EncodedRationalLP.affineValue (program I).objective v =
      (Nat.clog 2 (I.k * I.l) : ℝ) + (I.D.1 : ℝ) * v 1 + (I.D.2 : ℝ) * v 2 := by
  change EncodedRationalLP.affineValue (fun j => field I (objectiveFields I.k I.l j)) v = _
  rw [affine_three]
  simp [objectiveFields, field, Literal.value, scalar_value, h]

/-- The exact scalar used by the existing source-dependent mesh constructor. -/
def slope (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) : ℚ :=
  rationalBernsteinSlope I.k I.l (rationalBernsteinDistortionMax hk I.d₁)
    (rationalBernsteinDistortionMax hl I.d₂) I.D

private theorem max_cast_le {k : ℕ} (hk : 0 < k) (d : Fin k → Fin k → ℚ) {z : ℝ}
    (h : ∀ x y, (d x y : ℝ) ≤ z) :
    (rationalBernsteinDistortionMax hk d : ℝ) ≤ z := by
  obtain ⟨⟨x, y⟩, _, hx⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Fin k × Fin k)))
    ⟨(⟨0, hk⟩, ⟨0, hk⟩), Finset.mem_univ _⟩ (fun ij => d ij.1 ij.2)
  unfold rationalBernsteinDistortionMax
  rw [hx]
  exact h x y

theorem program_optimal (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (hlam : 0 ≤ I.D) : (program I).hasOptimalValue (slope I hk hl) := by
  let D₁ := rationalBernsteinDistortionMax hk I.d₁
  let D₂ := rationalBernsteinDistortionMax hl I.d₂
  let v : Fin 3 → ℝ := ![1, (D₁ : ℝ), (D₂ : ℝ)]
  constructor
  · refine ⟨v, (feasible_iff I v).mpr ⟨rfl, ?_, ?_⟩, ?_⟩
    · intro x y
      change (I.d₁ x y : ℝ) ≤ (D₁ : ℝ)
      exact_mod_cast le_rationalBernsteinDistortionMax hk I.d₁ x y
    · intro x y
      change (I.d₂ x y : ℝ) ≤ (D₂ : ℝ)
      exact_mod_cast le_rationalBernsteinDistortionMax hl I.d₂ x y
    · rw [objective_value I v rfl]
      simp [slope, rationalBernsteinSlope, v, D₁, D₂]
  · intro w hw
    obtain ⟨ht, h₁, h₂⟩ := (feasible_iff I w).mp hw
    have hD₁ := max_cast_le hk I.d₁ h₁
    have hD₂ := max_cast_le hl I.d₂ h₂
    have hLamOne : (0 : ℝ) ≤ (I.D.1 : ℝ) := by exact_mod_cast hlam.1
    have hLamTwo : (0 : ℝ) ≤ (I.D.2 : ℝ) := by exact_mod_cast hlam.2
    rw [objective_value I w ht]
    simp only [slope, rationalBernsteinSlope, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD₁ hLamOne))
      (mul_le_mul_of_nonneg_left hD₂ hLamTwo)

theorem program_feasible (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (hlam : 0 ≤ I.D) : ∃ v, (program I).feasible v := by
  obtain ⟨⟨v, hv, _⟩, _⟩ := program_optimal I hk hl hlam
  exact ⟨v, hv⟩

theorem program_bounded (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (hlam : 0 ≤ I.D) : (program I).objectiveBoundedBelow := by
  refine ⟨(slope I hk hl : ℝ), ?_⟩
  rintro v ⟨w, hw, rfl⟩
  exact (program_optimal I hk hl hlam).2 w hw

theorem solve_eq (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (hlam : 0 ≤ I.D) : solver.solve (program I) = slope I hk hl := by
  have h := solver.correct (program I) (program_feasible I hk hl hlam)
    (program_bounded I hk hl hlam)
  exact Rat.cast_injective ((EncodedRationalLP.optimalValue_eq_sInf h).trans
    (EncodedRationalLP.optimalValue_eq_sInf (program_optimal I hk hl hlam)).symm)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceSlopeLP
