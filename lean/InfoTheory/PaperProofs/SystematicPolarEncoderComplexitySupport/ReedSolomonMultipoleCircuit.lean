import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultipoleDyadicDownward
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultipoleGateBudget

/-! The five-stage circuit realizes the actual dyadic approximation matrix. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem reedSolomonDyadic_near_circuit {B D : ℕ} (hB : 0 < B)
    (S : Set ((Fin (dyadicLevelBoxes D * B) → ℂ) → ℂ))
    (hZero : (fun _ => (0 : ℂ)) ∈ S)
    (hIn : ∀ b, (fun v => v b) ∈ S) :
    ∃ n ≤ 5 * dyadicLevelBoxes D * B ^ 2, ∃ T, MultiplyAddSteps S n T ∧
      ∀ a, (fun v => reedSolomonDyadicNear hB v a) ∈ T := by
  classical
  let I := Fin (dyadicLevelBoxes D * B)
  let rows : Finset I := Finset.univ
  let support (a : I) := Finset.univ.filter (fun b => dyadicPairLevel hB a b = none)
  let coeff : Matrix I I ℂ := weightedCauchyMap reedSolomonGridTarget reedSolomonGridSource reedSolomonGridCharge
  obtain ⟨T,hT,hOut⟩ := MultiplyAddSteps.weightedLayer rows support (fun b v => v b) coeff
    (fun _ _ => 0) (fun _ _ => hZero) (fun _ _ b _ => hIn b)
  refine ⟨_, ?_, T, hT, ?_⟩
  · calc
      _ ≤ ∑ _a ∈ rows, 5 * B := Finset.sum_le_sum fun a _ => dyadicPairLevel_near_card_le hB a
      _ = _ := by
        simp only [rows, I, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change (dyadicLevelBoxes D * B) * (5 * B) = 5 * dyadicLevelBoxes D * B ^ 2
        ring
  · intro a
    simpa only [reedSolomonDyadicNear, support, coeff, add_zero] using hOut a (Finset.mem_univ _)

/-- The actual far-field circuit uses shared translations rather than
    expanding each box-pair separately. Its total cost is at most 27kp. -/
theorem reedSolomonDyadic_has_circuit {B D p : ℕ} (hp : 1 ≤ p) (hLo : p ≤ B) (hHi : B ≤ 2 * p) :
    let hB : 0 < B := (lt_of_lt_of_le Nat.zero_lt_one hp).trans_le hLo
    let k := dyadicLevelBoxes D * B
    ∃ n ≤ 27 * k * p, HasMultiplyAddCircuit
      (fun v : Fin k → ℂ => reedSolomonDyadicApproximation (D := D) p hB *ᵥ v) n := by
  classical
  dsimp only
  let hB : 0 < B := (lt_of_lt_of_le Nat.zero_lt_one hp).trans_le hLo
  let k := dyadicLevelBoxes D * B
  let I := Fin k
  let P := (∑ j ∈ Finset.range D, dyadicLevelBoxes j) * (p * (p + 1))
  let L := 5 * (∑ j ∈ Finset.range (D + 1), dyadicLevelBoxes j) * p ^ 2
  let Q := 5 * dyadicLevelBoxes D * B ^ 2
  obtain ⟨nM,hM,S,hS,hMoments⟩ := reedSolomonDyadic_moment_circuit (D := D) p hB
  have hZero : (fun _ : I → ℂ => (0 : ℂ)) ∈ S := hS.available (Set.mem_insert _ _)
  obtain ⟨nL,hL,T,hT,hLocals⟩ := reedSolomonDyadic_local_circuit p hB S hZero hMoments
  obtain ⟨nD,hD,U,hU,hDown⟩ := reedSolomonDyadic_downward_circuit p hB T hLocals
  have hFirst := (hS.append hT).append hU
  have hZero' : (fun _ : I → ℂ => (0 : ℂ)) ∈ U := hFirst.available (Set.mem_insert _ _)
  have hInput (b : I) : (fun v => v b) ∈ U := hFirst.available (Set.mem_insert_of_mem _ ⟨b,rfl⟩)
  obtain ⟨nN,hN,V,hV,hNear⟩ := reedSolomonDyadic_near_circuit hB U hZero' hInput
  let containing (a : I) := dyadicLevelBoxOf hB le_rfl a
  let offset (a : I) := reedSolomonGridTarget a - dyadicLevelCenter hB (Fin.last D) a
  obtain ⟨W,hW,hEval⟩ := multipole_local_evaluate_circuit (p := p) V containing offset
    (fun z => reedSolomonDyadicAccumulated p hB D z.1 z.2.val) (fun a v => reedSolomonDyadicNear hB v a)
    (fun z => hV.available (hDown z.1 z.2)) hNear
  have hLast : MultiplyAddSteps V (k * p) W := by simpa only [I, Fintype.card_fin] using hW
  have hBudget : k + 2 * k * p + Q + 2 * P + L ≤ 27 * k * p := by
    simpa only [k, Q, P, L, dyadicLevelBoxes, Nat.mul_assoc] using
      multipole_dyadic_budget_le D B p hp hLo hHi
  change nM ≤ k * p + P at hM
  change nL ≤ L at hL
  change nD ≤ P at hD
  change nN ≤ Q at hN
  refine ⟨nM + nL + nD + nN + k * p, ?_, W, (hFirst.append hV).append hLast, ?_⟩
  · calc
      _ ≤ k * p + P + L + P + Q + k * p := by omega
      _ = 2 * k * p + Q + 2 * P + L := by ring
      _ ≤ k + (2 * k * p + Q + 2 * P + L) := Nat.le_add_left _ _
      _ = k + 2 * k * p + Q + 2 * P + L := by ring
      _ ≤ _ := hBudget
  · intro a
    have he : (fun v : I → ℂ => (∑ r : Fin p, offset a ^ r.val *
        reedSolomonDyadicAccumulated p hB D (containing a) r.val v) + reedSolomonDyadicNear hB v a) =
        fun v => (reedSolomonDyadicApproximation p hB *ᵥ v) a := by
      funext v
      rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => offset a ^ r *
          reedSolomonDyadicAccumulated p hB D (containing a) r v) p]
      exact reedSolomonDyadicApproximation_apply p hB v a
    rw [← he]
    exact hEval a

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
