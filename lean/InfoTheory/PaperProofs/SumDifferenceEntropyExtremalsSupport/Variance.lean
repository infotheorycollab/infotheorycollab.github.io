import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.SecondMoment
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

def slice (T : Finset (ι → ℤ)) (a : Seed ι q) := T.filter fun x => survives x a

theorem slice_mean (T : Finset (ι → ℤ)) :
    avg (fun a : Seed ι q => ((slice T a).card : ℝ)) = T.card*(1/(q:ℝ)) := by
  unfold slice
  rw [avg_card]
  simp_rw [fun x => avg_indicator (survives (q := q) x) q (single_count x)]
  rw [Finset.sum_const,nsmul_eq_mul]

theorem slice_variance {D : ℤ} (hq : D < (q:ℤ)) (T : Finset (ι → ℤ))
    (ht : ∀ x ∈ T, Box D x) :
    avg (fun a : Seed ι q => (((slice T a).card : ℝ) - T.card*(1/(q:ℝ)))^2) ≤
      T.card*(1/(q:ℝ)) := by
  let f := fun (a : Seed ι q) x => if survives x a then (1:ℝ) else 0
  have hm (x) (_ : x ∈ T) : avg (fun a => f a x) = 1/(q:ℝ) :=
    avg_indicator (survives x) q (single_count x)
  have hd (x) (_ : x ∈ T) (a) : f a x * f a x = f a x := by unfold f; split <;> simp
  have hp (x) (hx : x ∈ T) (y) (hy : y ∈ T) (hne : x ≠ y) :
      avg (fun a => f a x * f a y) = (1/(q:ℝ))^2 := by
    have he := avg_indicator (fun a : Seed ι q => survives x a ∧ survives y a) (q^2)
      (pair_count hq (ht x hx) (ht y hy) hne)
    rw [div_pow,one_pow]
    rw [Nat.cast_pow] at he
    refine Eq.trans ?_ he
    apply congrArg avg
    funext a
    unfold f
    by_cases h₁ : survives x a <;> by_cases h₂ : survives y a <;> simp [h₁,h₂]
  have h := moment_bound T f (1/q) hm hd hp
  have he (a : Seed ι q) : ∑ x ∈ T, f a x = ((slice T a).card:ℝ) := by
    unfold f slice
    rw [← Finset.sum_filter]; simp
  simp_rw [he] at h
  have hs (a : Seed ι q) : (((slice T a).card : ℝ) - T.card*(1/(q:ℝ)))^2 =
      ((slice T a).card : ℝ)^2 - 2*(T.card*(1/(q:ℝ)))*(slice T a).card + (T.card*(1/(q:ℝ)))^2 := by ring
  simp_rw [hs]
  rw [avg_add,avg_sub,avg_mul,slice_mean,avg_const]
  linarith

open Lean in
run_cmd do
  for n in #[``slice, ``slice_mean, ``slice_variance] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
