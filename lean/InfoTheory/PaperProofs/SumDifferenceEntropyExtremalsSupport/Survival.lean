import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Three
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Kernel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

def survives (x : ι → ℤ) (a : Seed ι q) : Prop := test x a = 0

theorem single_count (x : ι → ℤ) :
    (∑ a : Seed ι q, if survives x a then (1:ℕ) else 0) * q = Fintype.card (Seed ι q) := by
  have h := kernel_sum (test (q := q) x) (test_surj x) (survives (q := q) x) (fun _ => Iff.rfl)
  rwa [ZMod.card] at h

theorem pair_count {D : ℤ} (hq : D < (q:ℤ)) {x y : ι → ℤ}
    (hx : Box D x) (hy : Box D y) (hne : x ≠ y) :
    (∑ a : Seed ι q, if survives x a ∧ survives y a then (1:ℕ) else 0) * q^2 =
      Fintype.card (Seed ι q) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hu := cast_ne (sub_ne_zero.mpr (Ne.symm hi)) ((box_diff hx hy i).trans_lt hq)
  rw [Int.cast_sub] at hu
  have h := kernel_sum _ (pair_surj x y i hu) (fun a => survives x a ∧ survives y a)
    (fun a => by simp [survives,Prod.ext_iff])
  rwa [Fintype.card_prod,ZMod.card,← sq] at h

theorem triple_count {D : ℤ} (hq : 2*D^2 < (q:ℤ)) {x y z : ι → ℤ}
    (hx : Box D x) (hy : Box D y) (hz : Box D z)
    (h₁ : energy x = energy y) (h₂ : energy x = energy z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (∑ a : Seed ι q, if survives x a ∧ survives y a ∧ survives z a then (1:ℕ) else 0) * q^3 =
      Fintype.card (Seed ι q) := by
  have h := kernel_sum _ (sphere_surj hq hx hy hz h₁ h₂ hxy hxz hyz)
    (fun a => survives x a ∧ survives y a ∧ survives z a)
    (fun a => by simp [survives,Prod.ext_iff])
  rwa [Fintype.card_prod,Fintype.card_prod,ZMod.card,show q*(q*q) = q^3 by ring] at h

open Lean in
run_cmd do
  for n in #[``survives, ``single_count, ``pair_count, ``triple_count] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
