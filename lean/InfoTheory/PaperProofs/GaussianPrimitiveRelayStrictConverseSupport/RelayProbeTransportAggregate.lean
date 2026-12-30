import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayCodewordState
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayGaussianLinearCombination

/-! Aggregation of the correlations of a finite family of independent Gaussian draws. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private theorem dot_sum_right {n : ℕ} {I : Type*}
    (s : Finset I) (z : V n) (x : I → V n) :
    dot z (∑ i ∈ s, x i) = ∑ i ∈ s, dot z (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dot_add_right, ih]

/-- One admissible Gaussian coupling achieves the square root of the sum of squared
correlations with a finite family of standard Gaussian draws independent of the state. -/
theorem stateGaussianJointCorrelations_sum_sq {F : Type*} [MeasurableSpace F] {n j : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    (ν : Measure ((F × V n) × (Fin j → V n))) [IsProbabilityMeasure ν]
    (hBase : ν.fst = ρ ⊗ₘ κ)
    (hIndep : ν.map (fun p => (p.1.1, p.2)) =
      ρ.prod (Measure.pi (fun _ : Fin j => gam n 1)))
    (hInt : ∀ i : Fin j, Integrable (fun p => dot p.1.2 (p.2 i)) ν)
    (hBdd : BddAbove (stateGaussianJointCorrelations ρ κ)) :
    ∑ i : Fin j, ((1 / (n : ℝ)) * ∫ p, dot p.1.2 (p.2 i) ∂ν) ^ 2 ≤
      (sSup (stateGaussianJointCorrelations ρ κ)) ^ 2 := by
  let r (i : Fin j) := (1 / (n : ℝ)) * ∫ p, dot p.1.2 (p.2 i) ∂ν
  let b := ∑ i, r i ^ 2
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change b ≤ _
  obtain hZero | hPos := eq_or_lt_of_le hb
  · rw [← hZero]
    exact sq_nonneg _
  · let s := Real.sqrt b
    let a (i : Fin j) := r i / s
    have hs : 0 < s := Real.sqrt_pos.mpr hPos
    have hs2 : s ^ 2 = b := Real.sq_sqrt hb
    have ha : ∑ i, a i ^ 2 = 1 := by
      simp_rw [a, div_pow, ← Finset.sum_div, hs2]
      exact div_self hPos.ne'
    have hAR : ∑ i, a i * r i = s := by
      simp_rw [a, div_mul_eq_mul_div, ← Finset.sum_div, ← sq]
      change b / s = s
      rw [div_eq_iff hs.ne', ← hs2, sq]
    let G (z : Fin j → V n) := ∑ i, a i • z i
    let T (p : (F × V n) × (Fin j → V n)) := (p.1, G p.2)
    let Q := ν.map T
    have hG : Measurable G := Finset.measurable_fun_sum _ fun i _ =>
      (measurable_const (a := a i)).smul (measurable_pi_apply i)
    have hT : Measurable T := measurable_fst.prodMk (hG.comp measurable_snd)
    haveI : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
    have hFst : Q.fst = ρ ⊗ₘ κ := by
      change (ν.map T).map Prod.fst = _
      rw [Measure.map_map measurable_fst hT]
      change ν.fst = _
      exact hBase
    let U (p : (F × V n) × (Fin j → V n)) := (p.1.1, p.2)
    let W (p : (F × V n) × V n) := (p.1.1, p.2)
    let A := Prod.map (id : F → F) G
    have hU : Measurable U := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hW : Measurable W := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hA : Measurable A := measurable_fst.prodMk (hG.comp measurable_snd)
    have hState : Q.map W = ρ.prod (gam n 1) := by
      change (ν.map T).map W = _
      rw [Measure.map_map hW hT, show W ∘ T = A ∘ U by funext p; rfl,
        ← Measure.map_map hA hU]
      change (ν.map U).map A = _
      rw [hIndep, ← Measure.map_prod_map _ _ measurable_id hG, Measure.map_id,
        gam_finset_unit_linear_combination n a ha]
    have hDot : Measurable (fun p : (F × V n) × V n => dot p.1.2 p.2) :=
      measurable_dot.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hSum : (fun p : (F × V n) × (Fin j → V n) => dot p.1.2 (G p.2)) =
        fun p => ∑ i, a i * dot p.1.2 (p.2 i) := by
      funext p
      simp only [G, dot_sum_right, dot_smul_right]
    have hCorr : s = (1 / (n : ℝ)) * ∫ p, dot p.1.2 p.2 ∂Q := by
      change s = (1 / (n : ℝ)) * ∫ p, dot p.1.2 p.2 ∂(ν.map T)
      rw [integral_map hT.aemeasurable hDot.aestronglyMeasurable]
      change s = (1 / (n : ℝ)) * ∫ p, dot p.1.2 (G p.2) ∂ν
      rw [hSum, integral_finset_sum' Finset.univ (fun i _ => (hInt i).const_mul (a i)), Finset.mul_sum]
      simp_rw [integral_const_mul]
      rw [← hAR]
      exact Finset.sum_congr rfl fun i _ => by dsimp [r]; ring
    have hMem : s ∈ stateGaussianJointCorrelations ρ κ := ⟨Q, inferInstance, hFst, hState, hCorr⟩
    rw [← hs2]
    exact pow_le_pow_left₀ hs.le (le_csSup hBdd hMem) 2

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
