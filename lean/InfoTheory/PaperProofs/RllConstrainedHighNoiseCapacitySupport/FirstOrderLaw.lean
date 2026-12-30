import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PaddedPhase

/-! The legal first-order chain of Lemma 7. The parameter q is the
probability of zero after zero, and the probability after one is one.
We work with exact consecutive-window laws. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge
noncomputable section

structure FirstOrder where
  q : ℝ
  nonneg : 0 ≤ q
  upper : q ≤ 1

namespace FirstOrder

variable (Q : FirstOrder)

def row (b c : Bool) := if b then (if c then (0:ℝ) else 1) else (if c then 1-Q.q else Q.q)

def start (b : Bool) := (if b then 1-Q.q else 1)/(2-Q.q)

lemma denom_pos : 0 < 2-Q.q := by linarith [Q.upper]

lemma start_nonneg (b : Bool) : 0 ≤ Q.start b := by
  unfold start
  apply div_nonneg _ Q.denom_pos.le
  split
  · exact sub_nonneg.mpr Q.upper
  exact zero_le_one

lemma row_nonneg (b c : Bool) : 0 ≤ Q.row b c := by
  cases b <;> cases c <;> simp [row,Q.nonneg,Q.upper]

lemma start_sum : ∑ b, Q.start b = 1 := by
  rw [Fintype.sum_bool]
  simp only [start,Bool.false_eq_true,↓reduceIte]
  rw [← add_div]
  rw [show 1-Q.q+1 = 2-Q.q by ring,div_self Q.denom_pos.ne']

lemma row_sum (b : Bool) : ∑ c, Q.row b c = 1 := by
  cases b <;> simp [row]

lemma start_invariant (c : Bool) : ∑ b, Q.start b * Q.row b c = Q.start c := by
  cases c <;> simp [start,row] <;> ring

def weight : (n : ℕ) → Words n → ℝ
  | 0, _ => 1
  | n+1, x => Q.start (x 0) * ∏ i : Fin n, Q.row (x i.castSucc) (x i.succ)

lemma weight_nonneg (n : ℕ) (x : Words n) : 0 ≤ Q.weight n x := by
  cases n with
  | zero => exact zero_le_one
  | succ n => exact mul_nonneg (Q.start_nonneg _) (prod_nonneg fun i _ => Q.row_nonneg _ _)

lemma weight_snoc {n : ℕ} (x : Words (n+1)) (b : Bool) :
    Q.weight (n+2) (Fin.snoc x b) = Q.weight (n+1) x * Q.row (x (Fin.last n)) b := by
  rw [weight,weight,Fin.prod_univ_castSucc,mul_assoc]
  have h0 : (Fin.snoc x b : Words (n+2)) 0 = x 0 := by
    rw [show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl,Fin.snoc_castSucc]
  rw [h0,Fin.snoc_castSucc,show (Fin.last n).succ = Fin.last (n+1) from rfl,Fin.snoc_last]
  have hs (i : Fin n) : i.castSucc.succ = i.succ.castSucc := rfl
  simp only [hs,Fin.snoc_castSucc]

lemma weight_cons {n : ℕ} (b : Bool) (x : Words (n+1)) :
    Q.weight (n+2) (Fin.cons b x) = Q.start b * Q.row b (x 0) *
      ∏ i : Fin n, Q.row (x i.castSucc) (x i.succ) := by
  rw [weight,Fin.prod_univ_succ,Fin.cons_zero,mul_assoc]
  have h0 : (Fin.cons b x : Words (n+2)) (Fin.castSucc (0 : Fin (n+1))) = b := by simp
  rw [h0,Fin.cons_succ]
  have hs (i : Fin n) : i.succ.castSucc = i.castSucc.succ := rfl
  simp only [hs,Fin.cons_succ]

lemma weight_total (n : ℕ) : ∑ x, Q.weight n x = 1 := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    cases n with
    | zero =>
      rw [← (Fin.consEquiv fun _ : Fin 1 => Bool).sum_comp,Fintype.sum_prod_type]
      simpa [weight] using Q.start_sum
    | succ n =>
      rw [← (Fin.snocEquiv fun _ : Fin (n+2) => Bool).sum_comp,Fintype.sum_prod_type,sum_comm]
      simp only [Fin.snocEquiv_apply,weight_snoc,← mul_sum,row_sum,mul_one]
      exact ih

def law (n : ℕ) : ProbDist (Words n) :=
  ⟨Q.weight n,Q.weight_nonneg n,Q.weight_total n⟩

end FirstOrder

end
run_cmd do
  for result in #[``FirstOrder.denom_pos, ``FirstOrder.start_nonneg, ``FirstOrder.row_nonneg, ``FirstOrder.start_sum,
      ``FirstOrder.row_sum, ``FirstOrder.start_invariant, ``FirstOrder.weight_nonneg, ``FirstOrder.weight_snoc,
      ``FirstOrder.weight_cons, ``FirstOrder.weight_total] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
