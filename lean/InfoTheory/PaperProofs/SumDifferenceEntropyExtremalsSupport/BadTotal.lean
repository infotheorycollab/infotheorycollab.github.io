import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.BadEvent
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

def failures (T : Finset (ι → ℤ)) (s : Bool) (good : Finset (WordPair ι)) (a : Seed ι q) :=
  (T ×ˢ T).filter (fun p => badEvent T s good p a)

theorem bad_total {T : Finset (ι → ℤ)} {D : ℤ} (hq : 2*D^2 < (q:ℤ))
    (hD : D < (q:ℤ)) (hb : ∀ x ∈ T, Box D x)
    (he : ∀ x ∈ T, ∀ y ∈ T, energy x = energy y)
    (s : Bool) (good : Finset (WordPair ι)) {L : ℝ} (hl : 0 ≤ L)
    (hc : ∀ p ∈ good, ((rivals T s p).card:ℝ) ≤ L) :
    avg (fun a : Seed ι q => ((failures T s good a).card:ℝ)) ≤
      T.card*(1/(q:ℝ)) + ((T ×ˢ T) \ good).card*(1/(q:ℝ)^2) +
        (T.card:ℝ)^2*(L*(1/(q:ℝ)^3)) := by
  have hu (p : WordPair ι) (hp : p ∈ T ×ˢ T) :
      avg (fun a : Seed ι q => if badEvent T s good p a then (1:ℝ) else 0) ≤
      (if p.1 = p.2 then 1/(q:ℝ) else 0) +
      (if p ∉ good then 1/(q:ℝ)^2 else 0) + L*(1/(q:ℝ)^3) := by
    rcases p with ⟨x,y⟩
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    by_cases hxy : x = y
    · subst y
      refine (bad_diagonal T s good x).trans ?_
      simp only [if_true]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by split <;> positivity)) (by positivity)
    by_cases h : (x,y) ∈ good
    · apply (bad_good hq hb he s hx hy hxy h).trans
      rw [if_neg hxy,if_neg (not_not.mpr h),zero_add,zero_add]
      exact mul_le_mul_of_nonneg_right (hc _ h) (by positivity)
    refine (bad_atypical hD T s good (hb x hx) (hb y hy) hxy).trans ?_
    simp only [if_neg hxy,if_pos h,zero_add]
    exact le_add_of_nonneg_right (by positivity)
  unfold failures
  rw [avg_card]
  apply (Finset.sum_le_sum hu).trans
  have hd : (∑ p ∈ T ×ˢ T, if p.1 = p.2 then 1/(q:ℝ) else 0) = T.card*(1/(q:ℝ)) := by
    rw [Finset.sum_product]
    simp [Finset.sum_boole,nsmul_eq_mul]
  have ht : (T ×ˢ T).filter (fun p => p ∉ good) = (T ×ˢ T) \ good := by ext; simp
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hd,← Finset.sum_filter,ht,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,Finset.card_product,Nat.cast_mul,sq]
  exact le_of_eq (by ring)

open Lean in
run_cmd do
  for n in #[``failures, ``bad_total] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
