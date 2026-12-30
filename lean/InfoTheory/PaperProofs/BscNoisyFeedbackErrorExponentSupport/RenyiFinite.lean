import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.SimulatedError
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.MessageDeletion

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
open Real

theorem renyi_event {Ω : Type} [Fintype Ω] {α : ℝ} (hα : 1 < α)
    (w z : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    (e : Ω → Prop) [DecidablePred e] {E T : ℝ}
    (hE : (∑ i, if e i then w i else 0) = E) (hp : 0 < E)
    (hT : 0 < T) (ht : T ≤ ∑ i, if e i then w i*z i else 0) :
    (T/E)^α ≤ (∑ i, w i * z i ^ α)/E := by
  let v := fun i => (if e i then w i else 0)/E
  have h₀ (i : Ω) : 0 ≤ v i := by
    unfold v
    split
    · exact div_nonneg (hw _) hp.le
    · simp
  have hv : ∑ i, v i = 1 := by simp only [v, ← Finset.sum_div,hE,div_self hp.ne']
  have h₁ : T/E ≤ ∑ i, v i * z i := by
    simp only [v,div_mul_eq_mul_div,ite_mul,zero_mul,← Finset.sum_div]
    exact div_le_div_of_nonneg_right ht hp.le
  refine (Real.rpow_le_rpow (div_nonneg hT.le hp.le) h₁ (by linarith : 0 ≤ α)).trans ?_
  refine (Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ v z (fun i _ => h₀ i)
    hv (fun i _ => hz i) hα.le).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold v
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hp.le
  split
  · exact le_rfl
  · rw [zero_mul]
    exact mul_nonneg (hw i) (Real.rpow_nonneg (hz i) _)

theorem renyi_logs {E T Φ α : ℝ} {n : ℕ} (hn : 0 < n) (hα : 1 < α)
    (he : 0 < E) (ht : 0 < T) (h : (T/E)^α ≤ Φ^n/E) :
    -log E / n ≤ α/(α-1)*(-log T/n) + log Φ/(α-1) := by
  have ha := rpow_pos_of_pos (div_pos ht he) α
  have hb : 0 < Φ^n := (div_pos_iff_of_pos_right he).mp (ha.trans_le h)
  have hl := log_le_log ha h
  rw [log_rpow (div_pos ht he),log_div ht.ne' he.ne',log_div hb.ne' he.ne',log_pow] at hl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd := sub_pos.mpr hα
  field_simp
  linarith only [hl]

theorem renyi_finite {n m : ℕ} {p q α : ℝ} (hn : 0 < n) (hm : 2 ≤ m)
    (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2) (hα : 1 < α) :
    -log (noisyMinError p q n m) / n ≤
      α/(α-1)*(-log (noisyMinError p (1/2) n m)/n) + log (renyiPhi p q α)/(α-1) := by
  have hm' : 0 < m := by omega
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm'
  have hp' : p ≤ 1 := by linarith [hp.2]
  have hq' : q ≤ 1 := by linarith [hq.2]
  have he : 0 < noisyMinError p q n m :=
    (mul_pos (by norm_num : (0:ℝ) < 1/2) (pow_pos (mul_pos hp.1 hq.1) _)).trans_le
      (noisy_error_lower hp hq hm)
  have ht : 0 < noisyMinError p (1/2) n m := by
    rw [noisyMinError_half hm' hp.1.le hp']
    exact he.trans_le (noisyMinError_le_nonfeedback hm' hp.1.le hp' hq.1.le hq')
  obtain ⟨enc,dec,heq⟩ := noisy_attained (n := n) hm' p q
  let w := fun z : Fin m × (Fin n → Obs) => (1/(m:ℝ)) * path (observed p q enc z.1) z.2
  let L := fun z : Fin m × (Fin n → Obs) => path (pathRatio p q enc z.1) z.2
  let e := fun z : Fin m × (Fin n → Obs) => dec (Prod.fst ∘ z.2) ≠ z.1
  have hw (z) : 0 ≤ w z := mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ =>
    (trueStep_pos (p := p) (q := q) ⟨hp.1,by linarith [hp.2]⟩ ⟨hq.1,by linarith [hq.2]⟩ _ _).le)
  have hL (z) : 0 ≤ L z := by
    refine Finset.prod_nonneg fun _ _ => ?_
    unfold pathRatio ratioStep
    exact div_nonneg (rad_nonneg ⟨(simulated_bias hp hq).1,(simulated_bias hp hq).2.le⟩ _ _)
      (by split <;> linarith [hq.1,hq.2])
  have hE : (∑ z, if e z then w z else 0) = noisyMinError p q n m := by
    rw [heq,Fintype.sum_prod_type]
    change _ = 1/(m:ℝ) * ∑ i, messageError p q enc dec i
    simp only [← observed_error,Finset.mul_sum, mul_ite, mul_zero, e,w]
  have hT : noisyMinError p (1/2) n m ≤ ∑ z, if e z then w z * L z else 0 := by
    refine (sim_error_min hp hq hm' enc dec).trans_eq ?_
    simp only [simError,Fintype.sum_prod_type,Finset.mul_sum,mul_ite,mul_zero,e,w,L,
      mul_assoc,ratio_identity p hq]
  have hR := renyi_event hα w L hw hL e hE he ht hT
  have hsum : (∑ z, w z * L z^α) = (renyiPhi p q α)^n := by
    simp only [w,L,Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum,renyi_factor hp hq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
    field_simp
  rw [hsum] at hR
  exact renyi_logs hn hα he ht hR

open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``renyi_finite
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "renyi_finite depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
