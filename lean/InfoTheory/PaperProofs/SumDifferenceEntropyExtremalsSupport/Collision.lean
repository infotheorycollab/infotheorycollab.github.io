import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Lift
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.SecondMoment
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

theorem compress_mod (v : ι → ZMod q) (x : ι → ℤ) :
    (compress v x : ZMod q) = linearHash x v := by
  unfold compress
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

theorem label_mod (s : Bool) (v : ι → ZMod q) (x y : ι → ℤ) :
    (label s (compress v x,compress v y) : ZMod q) = linearHash (label s (x,y)) v := by
  rw [label_apply]
  cases s <;> simp only [label,if_true,Bool.false_eq_true,if_false,Int.cast_sub,Int.cast_add,compress_mod]

theorem collision_prob {x y : ι → ℤ} (h : x ≠ y)
    (hb : ∀ i, |x i-y i| < (q:ℤ)) :
    avg (fun v : ι → ZMod q => if linearHash x v = linearHash y v then (1:ℝ) else 0) =
      1/(q:ℝ) := by
  apply avg_indicator
  have hf : Function.Surjective (linearHash (q := q) (x-y)) :=
    hash_surj (sub_ne_zero.mpr h) hb
  have he (v : ι → ZMod q) : linearHash x v = linearHash y v ↔ linearHash (x-y) v = 0 := by
    rw [← sub_eq_zero]
    simp [linearHash,mul_sub,Finset.sum_sub_distrib]
  have hk := kernel_sum _ hf _ he
  rwa [ZMod.card] at hk

theorem collision_mean {α : Type} (S : Finset α) (f : α → ι → ℤ)
    (hf : ∀ x ∈ S, ∀ y ∈ S, ∀ i, |f x i - f y i| < (q:ℤ)) :
    avg (fun v : ι → ZMod q =>
      ∑ x ∈ S, ∑ y ∈ S,
        if f x ≠ f y ∧ linearHash (f x) v = linearHash (f y) v then (1:ℝ) else 0) ≤
      (S.card:ℝ)^2 / q := by
  simp_rw [avg_sum]
  have h (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      avg (fun v : ι → ZMod q =>
        if f x ≠ f y ∧ linearHash (f x) v = linearHash (f y) v then (1:ℝ) else 0) ≤ 1/q := by
    by_cases he : f x = f y
    · simp [he,avg_const]
    simp only [ne_eq,he,not_false_eq_true,true_and]
    exact (collision_prob he (hf x hx y hy)).le
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum (h x hx)).trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

open Lean in
run_cmd do
  for n in #[``compress_mod, ``label_mod, ``collision_prob, ``collision_mean] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
