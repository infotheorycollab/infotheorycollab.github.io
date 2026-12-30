import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedAsyncRayGrid

/-! A total primitive-recursive solver for arbitrary positive rational tolerances. -/

open scoped BigOperators
open InfoTheory.Problems.PartiallyAsynchronousMac (macOfWeights)
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant (decodeBudgetRational)

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-- Read the positive denominator from the redundant signed rational code. -/
private def asyncRayCodeDenominator (code : ℕ) : ℕ := (Nat.unpair (Nat.unpair code).2).2 + 1

private theorem asyncRayCodeDenominator_primrec : Primrec asyncRayCodeDenominator :=
  Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))

private theorem asyncRayCodeDenominator_pos (code : ℕ) : 0 < asyncRayCodeDenominator code :=
  Nat.succ_pos _

private theorem one_div_asyncRayCodeDenominator_le {code : ℕ}
    (h : 0 < (decodeBudgetRational code : ℝ)) :
    1 / (asyncRayCodeDenominator code : ℝ) ≤ (decodeBudgetRational code : ℝ) := by
  rcases ep : Nat.unpair code with ⟨sign, rest⟩
  rcases er : Nat.unpair rest with ⟨num, den⟩
  have hden : 0 < ((den : ℝ) + 1) := by positivity
  simp only [decodeBudgetRational, asyncRayCodeDenominator, ep, er, Rat.cast_div,
    Rat.cast_natCast, Nat.cast_add, Nat.cast_one, Rat.cast_add, Rat.cast_one] at h ⊢
  split_ifs at h ⊢ with hsign
  · simp only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at h ⊢
    have hnumR : (0 : ℝ) < num := by
      simpa only [zero_mul] using (lt_div_iff₀ hden).mp h
    have hnum : 1 ≤ num := by exact_mod_cast hnumR
    exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) hden.le
  · exfalso
    have hratio : 0 ≤ (num : ℝ) / ((den : ℝ) + 1) := by positivity
    simp only [Rat.cast_neg, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at h
    exact (not_lt_of_ge (neg_nonpos.mpr hratio)) h

/-- A sufficient stage can be computed from denominators alone when both
    weights and the tolerance are positive. -/
private def codedAsyncRayToleranceStage (x : CodedAsyncRayInput) (tol : ℕ) : ℕ :=
  2 * (asyncRayGridError x.1.2.1 x.1.2.2.1 x.1.2.2.2 + 4) *
    max (asyncRayCodeDenominator x.2.1) (asyncRayCodeDenominator x.2.2) *
    asyncRayCodeDenominator tol

private theorem codedAsyncRayToleranceStage_primrec : Primrec₂ codedAsyncRayToleranceStage := by
  let D := CodedAsyncRayInput × ℕ
  have hshape : Primrec (fun q : D => q.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have h₁ := Primrec.fst.comp hshape
  have h₂ := Primrec.fst.comp (Primrec.snd.comp hshape)
  have hY := Primrec.snd.comp (Primrec.snd.comp hshape)
  have hed := Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 24)
      (Primrec.nat_mul.comp (Primrec.const 8)
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp h₁ h₂) hY)))
    (Primrec.const 4)
  have hweights : Primrec (fun q : D => q.1.2) := Primrec.snd.comp Primrec.fst
  have hden := Primrec.nat_max.comp
    (asyncRayCodeDenominator_primrec.comp (Primrec.fst.comp hweights))
    (asyncRayCodeDenominator_primrec.comp (Primrec.snd.comp hweights))
  have htol := asyncRayCodeDenominator_primrec.comp (Primrec.snd : Primrec (Prod.snd : D → ℕ))
  exact (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hed) hden) htol).to₂

/-- Return coded lower and upper bounds at the requested coded tolerance. -/
def codedAsyncRaySolve (x : CodedAsyncRayInput) (tol : ℕ) : ℕ × ℕ :=
  codedAsyncRayBrackets x (codedAsyncRayToleranceStage x tol)

theorem codedAsyncRaySolve_primrec : Primrec₂ codedAsyncRaySolve :=
  (codedAsyncRayBrackets_primrec.comp Primrec.fst codedAsyncRayToleranceStage_primrec).to₂

/-- One primitive-recursive procedure handles all rationally specified
    stationary MACs and all positive rational errors, with a strictly narrower
    decoded bracket than requested. -/
theorem codedAsyncRaySolve_correct {k₁ k₂ kY : ℕ} [NeZero k₁] [NeZero k₂] [NeZero kY]
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ i j, 0 < ∑ y, v i j y)
    {w₁ w₂ tol : ℕ} (h₁ : 0 < (decodeBudgetRational w₁ : ℝ))
    (h₂ : 0 < (decodeBudgetRational w₂ : ℝ)) (htol : 0 < (decodeBudgetRational tol : ℝ)) :
    let result := codedAsyncRaySolve (encodeCodedAsyncRayInput v w₁ w₂) tol
    let c := cAsyncRay (macOfWeights v hv) (decodeBudgetRational w₁) (decodeBudgetRational w₂)
    (decodeBudgetRational result.1 : ℝ) ≤ c ∧ c ≤ (decodeBudgetRational result.2 : ℝ) ∧
      (decodeBudgetRational result.2 : ℝ) - (decodeBudgetRational result.1 : ℝ) <
        (decodeBudgetRational tol : ℝ) := by
  let x := encodeCodedAsyncRayInput v w₁ w₂
  let stage := codedAsyncRayToleranceStage x tol
  obtain ⟨hl, hu⟩ := codedAsyncRayBrackets_sound v hv h₁ h₂ stage
  refine ⟨hl, hu, ?_⟩
  change (decodeBudgetRational (codedAsyncRayBrackets x stage).2 : ℝ) -
      (decodeBudgetRational (codedAsyncRayBrackets x stage).1 : ℝ) < (decodeBudgetRational tol : ℝ)
  rw [codedAsyncRayBrackets_width]
  let D : ℝ := max (asyncRayCodeDenominator w₁) (asyncRayCodeDenominator w₂)
  let T : ℝ := asyncRayCodeDenominator tol
  let K : ℝ := 2 * ((asyncRayGridError k₁ k₂ kY : ℝ) + 4)
  let μ := min (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ)
  let ε := (decodeBudgetRational tol : ℝ)
  have hμ : 0 < μ := lt_min h₁ h₂
  have hD₁ : (asyncRayCodeDenominator w₁ : ℝ) ≤ D := le_max_left _ _
  have hD₂ : (asyncRayCodeDenominator w₂ : ℝ) ≤ D := le_max_right _ _
  have hD : 0 < D := (Nat.cast_pos.mpr (asyncRayCodeDenominator_pos w₁)).trans_le hD₁
  have hT : 0 < T := Nat.cast_pos.mpr (asyncRayCodeDenominator_pos tol)
  have hW : 1 / D ≤ μ := le_min
    ((one_div_le_one_div_of_le (Nat.cast_pos.mpr (asyncRayCodeDenominator_pos w₁)) hD₁).trans
      (one_div_asyncRayCodeDenominator_le h₁))
    ((one_div_le_one_div_of_le (Nat.cast_pos.mpr (asyncRayCodeDenominator_pos w₂)) hD₂).trans
      (one_div_asyncRayCodeDenominator_le h₂))
  have hprod := one_le_mul_of_one_le_of_one_le ((div_le_iff₀ hD).1 hW)
    ((div_le_iff₀ hT).1 (one_div_asyncRayCodeDenominator_le htol))
  have hK : 0 ≤ K := by unfold K; positivity
  have hmul := mul_le_mul_of_nonneg_left hprod hK
  have hn : ((stage + 1 : ℕ) : ℝ) = K * D * T + 1 := by
    unfold stage codedAsyncRayToleranceStage x encodeCodedAsyncRayInput K D T
    push_cast <;> rfl
  change K / (((stage + 1 : ℕ) : ℝ) * μ) < ε
  rw [div_lt_iff₀ (mul_pos (by positivity) hμ), hn]
  have hεμ : 0 < ε * μ := mul_pos htol hμ
  nlinarith only [hmul, hεμ]

open Lean in
run_cmd do
  for decl in [``codedAsyncRaySolve_primrec, ``codedAsyncRaySolve_correct] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
