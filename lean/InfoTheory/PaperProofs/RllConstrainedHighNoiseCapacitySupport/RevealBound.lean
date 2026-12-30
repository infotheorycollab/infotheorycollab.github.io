import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DeficitLocal
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderReveal
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderRisk

/-! Finite nearest-revelation estimate via a telescoping potential.
At lag k the deterministic prior is the k-step transition of the chain. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge
noncomputable section

variable (Q : FirstOrder)

def FirstOrder.propagate (k : ℕ) (x : ℝ) :=
  Q.source.bias + (-(1-Q.q))^k*(x-Q.source.bias)

lemma FirstOrder.propagate_step (k : ℕ) :
    Q.propagate k ∘ Q.advance = Q.propagate (k+1) := by
  have hb : (2-Q.q)*Q.source.bias = Q.q := by
    rw [Q.bias,mul_div_cancel₀ _ Q.denom_pos.ne']
  funext x
  simp only [Function.comp_apply,propagate,advance,pow_succ]
  linear_combination -(-(1-Q.q))^k * hb

variable (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)

lemma FirstOrder.prior_envelope (U : ℕ → ℝ) (hU : ∀ k, 0 ≤ U k)
    (he : ∀ k b, deficit (Q.propagate (k+1) (spin b)) ≤
      Q.source.bias^2/2 + Q.source.bias^4 + (U k-U (k+1)))
    (hd : Q.source.bias ≤ 1/2) (n k : ℕ) :
    Q.priorAverage t ht hu n (deficit ∘ Q.propagate k) ≤
      Q.source.bias^2/2 + Q.source.bias^4 + t*U k := by
  let c := Q.source.bias^2/2 + Q.source.bias^4
  induction n generalizing k with
  | zero =>
    unfold priorAverage
    simp only [predict_empty, Function.comp_apply, propagate,sub_self,mul_zero,add_zero,av_const]
    have hp : 0 ≤ Q.source.bias := by rw [Q.bias]; exact div_nonneg Q.nonneg Q.denom_pos.le
    exact (deficit_quartic hp hd).trans (le_add_of_nonneg_right (mul_nonneg ht (hU k)))
  | succ n ih =>
    rw [Q.reveal_step,Function.comp_assoc,Q.propagate_step]
    have h : (∑ b, Q.start b * (deficit ∘ Q.propagate k) (Q.advance (spin b))) ≤
        c+(U k-U (k+1)) := by
      calc
        _ ≤ ∑ b, Q.start b * (c+(U k-U (k+1))) := by
          refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (Q.start_nonneg _)
          change deficit ((Q.propagate k ∘ Q.advance) (spin b)) ≤ _
          rw [Q.propagate_step]
          exact he k b
        _ = _ := by rw [← sum_mul,Q.start_sum,one_mul]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih (k+1)) (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left h ht))
    unfold c
    linarith only [mul_nonneg (sq_nonneg t) (hU (k+1))]

theorem FirstOrder.bec_loss (U : ℕ → ℝ) (hU : ∀ k, 0 ≤ U k)
    (he : ∀ k b, deficit (Q.propagate (k+1) (spin b)) ≤
      Q.source.bias^2/2 + Q.source.bias^4 + (U k-U (k+1)))
    (hd : Q.source.bias ≤ 1/2) :
    ∃ R, RateLimit (erasureDmc t ht hu) Q.source R ∧
      t*Real.log 2 - R ≤ t*(Q.source.bias^2/2 + Q.source.bias^4 + t*U 0) := by
  obtain ⟨R,hR,_,hl⟩ := bec_gap_limit Q.source t ht hu
  refine ⟨R,hR,le_of_tendsto hl (Filter.Eventually.of_forall fun n => ?_)⟩
  rw [predict_deficit]
  refine mul_le_mul_of_nonneg_left ?_ ht
  have h := Q.prior_envelope t ht hu U hU he hd n 0
  have h0 : Q.propagate 0 = id := by
    funext x
    simp [propagate]
  rw [h0,Function.comp_id] at h
  exact h

end
run_cmd do
  for result in #[``FirstOrder.propagate_step, ``FirstOrder.prior_envelope, ``FirstOrder.bec_loss] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
