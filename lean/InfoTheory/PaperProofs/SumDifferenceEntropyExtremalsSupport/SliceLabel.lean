import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Hash
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.PairLaws
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

theorem label_apply (s : Bool) (x y : ι → ℤ) (a : ι → ZMod q) :
    linearHash (label s (x,y)) a = label s (linearHash x a,linearHash y a) := by
  cases s <;> simp [linearHash,label,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]

def residueTest (s : Bool) (z : ι → ℤ) : Seed ι q →+ ZMod q where
  toFun a := linearHash z a.1 - label s (a.2,a.2)
  map_zero' := by cases s <;> simp [label]
  map_add' a b := by cases s <;> simp [label] <;> abel

theorem label_pass (s : Bool) (x y : ι → ℤ) (a : Seed ι q)
    (hx : test x a = 0) (hy : test y a = 0) :
    residueTest s (label s (x,y)) a = 0 := by
  have h₁ : linearHash x a.1 = a.2 := sub_eq_zero.mp hx
  have h₂ : linearHash y a.1 = a.2 := sub_eq_zero.mp hy
  change linearHash (label s (x,y)) a.1 - _ = 0
  rw [label_apply,h₁,h₂,sub_self]

theorem hash_surj {z : ι → ℤ} (hz : z ≠ 0) (hb : ∀ i, |z i| < (q:ℤ)) :
    Function.Surjective (linearHash (q := q) z) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have h : (z i : ZMod q) ≠ 0 := cast_ne hi (hb i)
  intro b
  exact ⟨spikeAt i (b / (z i : ZMod q)), by rw [apply_spike,div_mul_cancel₀ _ h]⟩

theorem residue_surj (s : Bool) {z : ι → ℤ} (hz : z ≠ 0) (hb : ∀ i, |z i| < (q:ℤ)) :
    Function.Surjective (residueTest (q := q) s z) := by
  intro b
  obtain ⟨a,ha⟩ := hash_surj hz hb b
  exact ⟨(a,0), by cases s <;> simp [residueTest,label,ha]⟩

open Lean in
run_cmd do
  for n in #[``label_apply, ``residueTest, ``label_pass, ``hash_surj, ``residue_surj] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
