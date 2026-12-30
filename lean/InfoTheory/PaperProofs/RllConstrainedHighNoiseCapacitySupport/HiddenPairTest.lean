import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenEvolution
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SignPairTV
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnChain

/-! Total variation controls a bounded signed test on a pair as
soon as the earlier point has mixed. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section

variable {X : Type} [Fintype X]

lemma tv_test_abs {P Q : ProbDist X} {f : X → ℝ} (h : ∀ x, |f x| ≤ 1) :
    |av P f-av Q f| ≤ 2*tvDistance P Q := by
  rw [av,av,← sum_sub_distrib,tvDistance,← mul_assoc,show (2:ℝ)*(1/2)=1 by norm_num,one_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun x _ => ?_
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h x)

variable (H : HiddenBinary X)

lemma HiddenBinary.pair_test (i k : ℕ) (x : X) (f : Bool → Bool → ℝ) :
    av (H.future (i+k+1) x) (fun w => f (bitAt i w) (bitAt (i+k) w)) =
    H.act i (fun y => H.act k (fun z => f (H.emit y) (H.emit z)) y) x := by
  induction i generalizing x with
  | zero =>
    rw [zero_add,H.act_zero,← H.at_lag k x (f (H.emit x)),H.cons,H.cons]
    have he (b : Bool) (w : Words k) : bitAt 0 (Fin.cons b w : Words (k+1)) = b := rfl
    simp only [he]
  | succ i ih =>
    rw [Nat.succ_add,H.cons,H.act_succ]
    have he (b : Bool) (w : Words (i+k+1)) (j : ℕ) (hj : j < i+k+1) :
        bitAt (j+1) (Fin.cons b w : Words (i+k+2)) = bitAt j w := by
      rw [bitAt,bitAt,dite_eq_left (by omega),dite_eq_left hj]
      change (Fin.cons b w : Words (i+k+2)) (⟨j,hj⟩ : Fin (i+k+1)).succ = _; rw [Fin.cons_succ]
    simp only [he _ _ i (by omega),he _ _ (i+k) (by omega),ih]

lemma HiddenBinary.pair_test_close (i k : ℕ) (x : X) (f : Bool → Bool → ℝ)
    (hf : ∀ a b, |f a b| ≤ 1) :
    |av (H.future (i+k+1) x) (fun w => f (bitAt i w) (bitAt (i+k) w)) -
      av (lagPair H.source k) (fun z => f z.1 z.2)| ≤ 2*tvDistance (H.evolve i x) H.stat := by
  have he : av (lagPair H.source k) (fun z => f z.1 z.2) =
      av (H.source.law (k+1)) (fun w => f (bitAt 0 w) (bitAt k w)) := by
    unfold av lagPair
    rw [← InfoTheory.Bridge.sum_pmf_mul_comp]
  rw [H.pair_test,he,H.pair_law]
  apply tv_test_abs
  intro y
  exact (av_abs_bound (p := H.evolve k y) (fun z => hf (H.emit y) (H.emit z))).trans_eq
    (av_const _ _)

lemma HiddenBinary.mean_close (k : ℕ) (x : X) :
    |av (H.future (k+1) x) (fun w => spin (bitAt k w))-H.source.bias| ≤
      2*tvDistance (H.evolve k x) H.stat := by
  rw [H.at_lag,H.bias]
  apply tv_test_abs
  intro y
  cases H.emit y <;> norm_num [spin]

end
run_cmd do
  for result in #[``tv_test_abs, ``HiddenBinary.pair_test, ``HiddenBinary.pair_test_close, ``HiddenBinary.mean_close] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
