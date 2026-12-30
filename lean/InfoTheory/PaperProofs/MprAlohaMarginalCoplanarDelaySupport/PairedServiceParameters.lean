import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelBActualProjection
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.PairedServiceHistory
import Lean.Util.CollectAxioms

/-! Exact one-slot determinants and marginal services in Channels A and B. -/

open unitInterval
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private theorem mpr_pair_first_mass (D : PMF (Bool × Bool)) (b : Bool) :
    ((D.map Prod.fst) b).toReal = (D (b,true)).toReal + (D (b,false)).toReal := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  cases b <;> simp [Fintype.sum_bool, ENNReal.toReal_add, PMF.apply_ne_top, add_comm]

private theorem mpr_pair_second_mass (D : PMF (Bool × Bool)) (b : Bool) :
    ((D.map Prod.snd) b).toReal = (D (true,b)).toReal + (D (false,b)).toReal := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  cases b <;> simp [Fintype.sum_bool, ENNReal.toReal_add, PMF.apply_ne_top, add_comm]

private theorem mpr_pair_total_real (P : PMF (Bool × Bool)) : ∑ z, (P z).toReal = 1 := by
  have h : ∑ z, P z = 1 := by simpa only [tsum_fintype] using P.tsum_coe
  rw [← ENNReal.toReal_sum (fun z _ => P.apply_ne_top z), h, ENNReal.toReal_one]

/-- A pair of Boolean service marks is identified by its two marginals
and its simultaneous-success probability. -/
theorem mpr_service_pair_ext (D E : PMF (Bool × Bool))
    (hF : D.map Prod.fst = E.map Prod.fst) (hS : D.map Prod.snd = E.map Prod.snd)
    (hBoth : (D (true,true)).toReal = (E (true,true)).toReal) : D = E := by
  have hF' := congrArg (fun P : PMF Bool => (P true).toReal) hF
  have hS' := congrArg (fun P : PMF Bool => (P true).toReal) hS
  rw [mpr_pair_first_mass, mpr_pair_first_mass] at hF'
  rw [mpr_pair_second_mass, mpr_pair_second_mass] at hS'
  have h₁ : (D (true,false)).toReal = (E (true,false)).toReal := by linarith
  have h₂ : (D (false,true)).toReal = (E (false,true)).toReal := by linarith
  have hMass (P : PMF (Bool × Bool)) : (P (true,true)).toReal + (P (true,false)).toReal +
      (P (false,true)).toReal + (P (false,false)).toReal = 1 := by
    have h := mpr_pair_total_real P
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
    linarith only [h]
  have h₀ : (D (false,false)).toReal = (E (false,false)).toReal := by linarith [hMass D, hMass E]
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (D.apply_ne_top z) (E.apply_ne_top z)).mp
  obtain ⟨b,c⟩ := z
  cases b <;> cases c <;> assumption

theorem mpr_paired_service_det (D : PMF (Bool × Bool)) :
    servicePairDet (fun z => (D z).toReal) =
      (D (true,true)).toReal - ((D.map Prod.fst) true).toReal * ((D.map Prod.snd) true).toReal := by
  have hs := mpr_pair_total_real D
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hs
  rw [mpr_pair_first_mass, mpr_pair_second_mass]
  unfold servicePairDet
  linear_combination (D (true,true)).toReal * hs

private theorem mpr_positive_marks_both (p₂ p₃ q : I) :
    (mprPositiveServiceMarks p₂ p₃ q (true,true)).toReal = (q : ℝ) * p₂ * p₃ := by
  let P := mprBernoulli q
  let A := mprIndependentPair (mprBernoulli p₂) (mprBernoulli p₃)
  let T := fun u => A.map (fun b => (b.1 && u, b.2 && u))
  have ht : T true (true,true) = A (true,true) := by
    simp only [T, Bool.and_true, Prod.mk.eta]
    change (A.map id) (true,true) = A (true,true)
    rw [PMF.map_id]
  have hf : T false (true,true) = 0 := by simp [T, PMF.map_apply]
  have h (u : Bool) : P u * T u (true,true) ≠ ∞ :=
    ENNReal.mul_ne_top (P.apply_ne_top u) ((T u).apply_ne_top (true,true))
  change ((P.bind T) (true,true)).toReal = _
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq h, tsum_fintype, Fintype.sum_bool, ht, hf, mul_zero,
    ENNReal.toReal_zero, add_zero, mpr_independent_pair_apply]
  simp only [P, ENNReal.toReal_mul, mpr_bernoulli_apply, ↓reduceIte, ENNReal.toReal_ofReal q.2.1,
    ENNReal.toReal_ofReal p₂.2.1, ENNReal.toReal_ofReal p₃.2.1]
  ring

theorem mpr_positive_marks_det (p₂ p₃ q : I) :
    servicePairDet (fun z => (mprPositiveServiceMarks p₂ p₃ q z).toReal) =
      (q : ℝ) * (1 - (q : ℝ)) * p₂ * p₃ := by
  rw [mpr_paired_service_det, mpr_positive_marks_fst, mpr_positive_marks_snd, mpr_positive_marks_both,
    mpr_bernoulli_apply, mpr_bernoulli_apply]
  simp only [↓reduceIte, mprServiceProbability, ENNReal.toReal_ofReal (mul_nonneg p₂.2.1 q.2.1),
    ENNReal.toReal_ofReal (mul_nonneg p₃.2.1 q.2.1)]
  ring

/-- A slot uses independent service marks with probability γ and a common
service mark otherwise. -/
def mprMixedServiceMarks (γ q : I) : PMF (Bool × Bool) :=
  (mprBernoulli γ).bind fun useIndependent =>
    if useIndependent then mprIndependentPair (mprBernoulli q) (mprBernoulli q)
    else (mprBernoulli q).map fun b => (b,b)

theorem mpr_mixed_service_marks_fst (γ q : I) :
    (mprMixedServiceMarks γ q).map Prod.fst = mprBernoulli q := by
  rw [mprMixedServiceMarks, PMF.map_bind]
  have h (b : Bool) : ((if b then mprIndependentPair (mprBernoulli q) (mprBernoulli q)
      else (mprBernoulli q).map fun u => (u,u)).map Prod.fst) = mprBernoulli q := by
    cases b
    · simp only [Bool.false_eq_true, ite_false, PMF.map_comp]
      change (mprBernoulli q).map id = mprBernoulli q
      exact PMF.map_id _
    · simp [mpr_independent_pair_fst]
  simp only [h, PMF.bind_const]

theorem mpr_mixed_service_marks_snd (γ q : I) :
    (mprMixedServiceMarks γ q).map Prod.snd = mprBernoulli q := by
  rw [mprMixedServiceMarks, PMF.map_bind]
  have h (b : Bool) : ((if b then mprIndependentPair (mprBernoulli q) (mprBernoulli q)
      else (mprBernoulli q).map fun u => (u,u)).map Prod.snd) = mprBernoulli q := by
    cases b
    · simp only [Bool.false_eq_true, ite_false, PMF.map_comp]
      change (mprBernoulli q).map id = mprBernoulli q
      exact PMF.map_id _
    · simp [mpr_independent_pair_snd]
  simp only [h, PMF.bind_const]

theorem mpr_mixed_service_marks_both (γ q : I) :
    (mprMixedServiceMarks γ q (true,true)).toReal = (γ : ℝ) * ((q : ℝ) * q) + (1 - (γ : ℝ)) * q := by
  let T (b : Bool) : PMF (Bool × Bool) := if b then mprIndependentPair (mprBernoulli q) (mprBernoulli q)
    else (mprBernoulli q).map fun u => (u,u)
  have h (b : Bool) : mprBernoulli γ b * T b (true,true) ≠ ∞ :=
    ENNReal.mul_ne_top ((mprBernoulli γ).apply_ne_top b) ((T b).apply_ne_top (true,true))
  have hFalse : T false (true,true) = mprBernoulli q true := by
    simp [T, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  have hTrue : T true (true,true) = mprBernoulli q true * mprBernoulli q true :=
    mpr_independent_pair_apply _ _ _ _
  change (((mprBernoulli γ).bind T) (true,true)).toReal = _
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq h, tsum_fintype, Fintype.sum_bool, hTrue, hFalse]
  simp [ENNReal.toReal_mul, mpr_bernoulli_apply, ENNReal.toReal_ofReal q.2.1,
    ENNReal.toReal_ofReal γ.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr γ.2.2)] <;> ring

theorem mpr_mixed_service_marks_det (γ q : I) :
    servicePairDet (fun z => (mprMixedServiceMarks γ q z).toReal) = (1 - (γ : ℝ)) * q * (1 - (q : ℝ)) := by
  rw [mpr_paired_service_det, mpr_mixed_service_marks_fst, mpr_mixed_service_marks_snd, mpr_mixed_service_marks_both]
  simp [mpr_bernoulli_apply, ENNReal.toReal_ofReal q.2.1] <;> ring

theorem mpr_negative_marks_fst (p₂ p₃ q : I) (hq : (q : ℝ) ≤ 1/2) :
    (mprNegativeServiceMarks p₂ p₃ q hq).map Prod.fst =
      mprBernoulli (mprServiceProbability p₂ q) := by
  ext b
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [mpr_pair_first_mass, mpr_negative_marks_mass, mpr_negative_marks_mass, mpr_bernoulli_apply]
  have hp : 0 ≤ 1 - (p₂ : ℝ) * q := sub_nonneg.mpr (mprServiceProbability p₂ q).2.2
  have hp' : 0 ≤ 1 - (q : ℝ) * p₂ := by simpa only [mul_comm (q : ℝ)] using hp
  cases b <;> simp [mprServiceProbability, ENNReal.toReal_ofReal (mul_nonneg p₂.2.1 q.2.1),
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hp'] <;> ring

theorem mpr_negative_marks_snd (p₂ p₃ q : I) (hq : (q : ℝ) ≤ 1/2) :
    (mprNegativeServiceMarks p₂ p₃ q hq).map Prod.snd =
      mprBernoulli (mprServiceProbability p₃ q) := by
  ext b
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [mpr_pair_second_mass, mpr_negative_marks_mass, mpr_negative_marks_mass, mpr_bernoulli_apply]
  have hp : 0 ≤ 1 - (p₃ : ℝ) * q := sub_nonneg.mpr (mprServiceProbability p₃ q).2.2
  have hp' : 0 ≤ 1 - (q : ℝ) * p₃ := by simpa only [mul_comm (q : ℝ)] using hp
  cases b <;> simp [mprServiceProbability, ENNReal.toReal_ofReal (mul_nonneg p₃.2.1 q.2.1),
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hp'] <;> ring

theorem mpr_negative_marks_det (p₂ p₃ q : I) (hq : (q : ℝ) ≤ 1/2) :
    servicePairDet (fun z => (mprNegativeServiceMarks p₂ p₃ q hq z).toReal) =
      - ((p₂ : ℝ) * p₃ * (q : ℝ)^2) := by
  rw [mpr_paired_service_det, mpr_negative_marks_fst, mpr_negative_marks_snd,
    mpr_negative_marks_mass, mpr_bernoulli_apply, mpr_bernoulli_apply]
  simp only [↓reduceIte, mprServiceProbability, ENNReal.toReal_ofReal (mul_nonneg p₂.2.1 q.2.1),
    ENNReal.toReal_ofReal (mul_nonneg p₃.2.1 q.2.1)]
  ring

open Lean Elab Command in
run_cmd do
  for n in [``mpr_service_pair_ext, ``mpr_paired_service_det, ``mpr_positive_marks_det, ``mpr_mixed_service_marks_fst,
      ``mpr_mixed_service_marks_snd, ``mpr_mixed_service_marks_both, ``mpr_mixed_service_marks_det,
      ``mpr_negative_marks_fst,
      ``mpr_negative_marks_snd, ``mpr_negative_marks_det] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
