import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TwoRecurrence

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
noncomputable section

def traceCoeff (q : ℝ) (T k : ℕ) : ℝ :=
  T.choose k * (q^2)^(T-k) * (q*(1-q))^k

def traceSum (q : ℝ) (T : ℕ) (f : ℕ → ℝ) :=
  ∑ k ∈ Finset.range (T+1), traceCoeff q T k * f k

theorem traceCoeff_printed (q : ℝ) (T k : ℕ) (hk : k ≤ T) :
    traceCoeff q T k = T.choose k * q^(2*T-k) * (1-q)^k := by
  unfold traceCoeff
  rw [← pow_mul, mul_pow,show 2*T-k=2*(T-k)+k by omega,pow_add]
  ring

theorem traceSum_split (q : ℝ) (T : ℕ) (f : ℕ → ℝ) :
    traceSum q T f = (∑ k ∈ Finset.range T, traceCoeff q T (k+1) * f (k+1)) +
      (q^2)^T * f 0 := by
  rw [traceSum,Finset.sum_range_succ']
  simp [traceCoeff]

theorem traceSum_step (q : ℝ) (T : ℕ) (f : ℕ → ℝ) :
    traceSum q (T+1) f = q^2 * traceSum q T f + q*(1-q) * traceSum q T (fun k => f (k+1)) := by
  have hc (k : ℕ) : traceCoeff q (T+1) (k+1) =
      q^2 * traceCoeff q T (k+1) + q*(1-q) * traceCoeff q T k := by
    unfold traceCoeff
    rw [Nat.choose_succ_succ',Nat.cast_add,Nat.add_sub_add_right,pow_succ]
    by_cases h : k < T
    · rw [show T-k=T-(k+1)+1 by omega,pow_succ]
      ring
    · rw [Nat.choose_eq_zero_of_lt (show T < k+1 by omega), Nat.cast_zero]
      ring
  have hs : ∑ k ∈ Finset.range (T+1), traceCoeff q T (k+1) * f (k+1) =
      ∑ k ∈ Finset.range T, traceCoeff q T (k+1) * f (k+1) := by
    rw [Finset.sum_range_succ]
    simp [traceCoeff]
  rw [traceSum_split, traceSum_split q T f]
  simp_rw [hc, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  rw [traceSum,pow_succ]
  ring

theorem traceSum_one (q : ℝ) (T : ℕ) :
    traceSum q T (fun _ => 1) = q^T := by
  induction T with
  | zero => simp [traceSum,traceCoeff]
  | succ T ih => rw [traceSum_step,ih,pow_succ]; ring

def mergeSum (q : ℝ) (T : ℕ) (a c : ℝ) :=
  traceSum q T fun k => mergeLoss (2^k * a) c

theorem mergeSum_step (q : ℝ) (T : ℕ) (a c : ℝ) :
    mergeSum q (T+1) a c = q^2 * mergeSum q T a c + q*(1-q) * mergeSum q T (2*a) c := by
  unfold mergeSum
  rw [traceSum_step]
  simp only [pow_succ,mul_assoc]

variable (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)

theorem two_opposite_loss (T : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    totalLoss q hq hq' T 0 (c/2) (c/2) 0 = c * (2*q-q^2)^T := by
  induction T with
  | zero =>
    rw [totalLoss_zero,loss_three hc]
    simp [mergeLoss,negPLogP]
  | succ T ih =>
    have hh : 0 ≤ c/2 := by positivity
    rw [totalLoss_step q hq hq' T le_rfl hh hh le_rfl,mul_zero,ih,pow_succ]
    ring

theorem two_three_loss (T : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    totalLoss q hq hq' T a (c/2) (c/2) 0 = c * (2*q-q^2)^T + mergeSum q T a c ∧
    totalLoss q hq hq' T 0 (c/2) (c/2) a = c * (2*q-q^2)^T + mergeSum q T a c := by
  induction T generalizing a with
  | zero =>
    have h : loss 0 (c/2) (c/2) a = loss a (c/2) (c/2) 0 := by
      unfold loss
      rw [show 0 + c/2 + c/2 + a = a + c/2 + c/2 + 0 by ring]
      ring
    rw [totalLoss_zero,totalLoss_zero,h,loss_three hc]
    simp [mergeSum,traceSum,traceCoeff,add_comm]
  | succ T ih =>
    have hh : 0 ≤ c/2 := by positivity
    obtain ⟨h₁,h₂⟩ := ih ha
    obtain ⟨h₃,h₄⟩ := ih (by positivity : 0 ≤ 2*a)
    rw [totalLoss_step q hq hq' T ha hh hh le_rfl,
      totalLoss_step q hq hq' T le_rfl hh hh ha, mul_zero,h₁,h₂,h₃,h₄,
      two_opposite_loss q hq hq' T hc,mergeSum_step,pow_succ]
    constructor <;> ring

end
end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``traceCoeff_printed,``traceSum_step,``traceSum_split,``traceSum_one,
      ``mergeSum_step,``two_opposite_loss,``two_three_loss] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
