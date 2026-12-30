import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnChain

/-! Joint laws of contexts at two times. The recurrence is required only
for finite deterministic lags and follows from ordinary conditional expectation. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section

variable {X : Type} [Fintype X] (M : ReturnChain X)

structure PairProcess where
  π : ProbDist X
  pair : ℕ → ProbDist (X × X)
  initial : ∀ f, av (pair 0) f = av π (fun x => f (x,x))
  left : ∀ k g, av (pair k) (fun p => g p.1) = av π g
  right : ∀ k g, av (pair k) (fun p => g p.2) = av π g
  step : ∀ (k : ℕ) (h g : X → ℝ), av (pair (k+1)) (fun p => h p.1 * g p.2) =
    av (pair k) (fun p => h p.1 * M.next g p.2)

def ReturnChain.good (x : X) := 1 - M.bad x

def ReturnChain.test (x : X) := M.sign x * M.good x

lemma ReturnChain.bound_good (x : X) : 0 ≤ M.good x ∧ M.good x ≤ 1 := by
  unfold good
  have h := M.bound_bad x
  constructor <;> linarith

lemma ReturnChain.bound_test (x : X) : |M.test x| ≤ 1 := by
  unfold test
  rw [abs_mul,abs_of_nonneg (M.bound_good x).1]
  exact (mul_le_of_le_one_left (M.bound_good x).1 (M.bound x)).trans (M.bound_good x).2

lemma ReturnChain.bad_step (x : X) : M.next M.bad x ≤ M.bad x + M.q := by
  classical
  unfold next
  by_cases h : x = M.A
  · rw [h,M.moveA]
    have hb := M.bound_bad M.C
    simp only [bad] at hb ⊢
    simp only [or_true, true_or, ↓reduceIte,mul_zero,zero_add]
    exact mul_le_of_le_one_right M.hq hb.2
  by_cases h' : x = M.B
  · rw [h',M.moveB]
    simp [bad,M.hq]
  have hi : M.bad x = 1 := by simp [bad,h,h']
  rw [hi]
  exact (av_mono_sign (M.P x) (f := M.bad) (g := fun _ => 1)
    (fun z => (M.bound_bad z).2)).trans (by rw [av_const]; linarith [M.hq])

variable {M} (R : PairProcess M)

def PairProcess.beta := av R.π M.bad

def PairProcess.crossing (k : ℕ) := av (R.pair k) (fun p => M.good p.1*M.bad p.2)

lemma PairProcess.beta_nonneg : 0 ≤ R.beta :=
  sum_nonneg fun x _ => mul_nonneg (R.π.nonneg _) (M.bound_bad x).1

lemma PairProcess.crossing_bound (k : ℕ) :
    R.crossing k ≤ min R.beta (k*M.q) := by
  apply le_min
  · unfold beta crossing
    rw [← R.right k M.bad]
    exact av_mono_sign _ fun p => mul_le_of_le_one_left
      (M.bound_bad p.2).1 (M.bound_good p.1).2
  induction k with
  | zero =>
    unfold crossing
    rw [R.initial]
    have h (x : X) : M.good x*M.bad x = 0 := by
      unfold ReturnChain.good ReturnChain.bad
      split <;> norm_num
    simp only [h,av_const,Nat.cast_zero,zero_mul,le_rfl]
  | succ k ih =>
    unfold crossing at ih ⊢
    rw [R.step,Nat.cast_succ,add_mul,one_mul]
    apply le_trans _ (add_le_add ih le_rfl)
    conv_rhs => rhs; rw [← av_const (R.pair k) M.q]
    rw [← av_add]
    apply av_mono_sign
    intro p
    change M.good p.1*M.next M.bad p.2 ≤ M.good p.1*M.bad p.2+M.q
    apply le_trans (mul_le_mul_of_nonneg_left (M.bad_step p.2) (M.bound_good p.1).1)
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left M.hq (M.bound_good p.1).2)

end
run_cmd do
  for result in #[``ReturnChain.bound_good, ``ReturnChain.bound_test, ``ReturnChain.bad_step, ``PairProcess.beta_nonneg,
      ``PairProcess.crossing_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
