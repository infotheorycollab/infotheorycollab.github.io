import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.SecondMoment
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.SliceLabel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

def hits (s : Bool) (F : Finset (ι → ℤ)) (a : Seed ι q) :=
  F.filter fun z => residueTest s z a = 0

theorem hit_mean (s : Bool) (F : Finset (ι → ℤ)) (hf : ∀ z ∈ F, ∀ i, |z i| < (q:ℤ)) :
    avg (fun a : Seed ι q => ((hits s F a).card : ℝ)) ≤ F.card*(1/(q:ℝ)) + 1 := by
  have he (z : ι → ℤ) (hz : z ∈ F) :
      avg (fun a : Seed ι q => if residueTest s z a = 0 then (1:ℝ) else 0) ≤
        1/(q:ℝ) + (if z = 0 then 1 else 0) := by
    by_cases h : z = 0
    · rw [if_pos h]
      apply le_trans (b := avg (fun _ : Seed ι q => (1:ℝ)))
      · exact avg_le (fun a => by split <;> norm_num)
      rw [avg_const]
      exact le_add_of_nonneg_left (by positivity)
    rw [if_neg h,add_zero]
    apply le_of_eq
    apply avg_indicator
    have hk := kernel_sum _ (residue_surj s h (hf z hz))
      (fun a : Seed ι q => residueTest s z a = 0) (fun _ => Iff.rfl)
    rwa [ZMod.card] at hk
  unfold hits
  rw [avg_card]
  apply (Finset.sum_le_sum he).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  by_cases h : 0 ∈ F <;> simp [h]

theorem box_label {D : ℤ} {x y : ι → ℤ} (hx : Box D x) (hy : Box D y)
    (s : Bool) (i : ι) : |label s (x,y) i| ≤ 2*D := by
  have h₁ := hx i
  have h₂ := hy i
  cases s <;> simp only [label,Bool.false_eq_true,if_false,if_true,Pi.add_apply,Pi.sub_apply] <;>
    rw [abs_le] <;> constructor <;> linarith

open Lean in
run_cmd do
  for n in #[``hits, ``hit_mean, ``box_label] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
