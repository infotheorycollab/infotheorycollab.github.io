import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Exceptions
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Variance
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

def Rival {G : Type} [AddCommGroup G] (s : Bool) (p u : G × G) : Prop :=
  label s u = label s p ∧ u ≠ p ∧ (s = false ∨ u ≠ p.swap)

theorem extra_word {x y : ι → ℤ} (hne : x ≠ y) {z w : ι → ℤ}
    {s : Bool} (hr : Rival s (x,y) (z,w)) :
    (x ≠ z ∧ y ≠ z) ∨ (x ≠ w ∧ y ≠ w) := by
  by_contra hn
  have hz : x = z ∨ y = z := by tauto
  have hw : x = w ∨ y = w := by tauto
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have h := congrFun hr.1 i
  rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;> cases s <;>
    simp [Rival,label] at hr h <;> omega

def rivals (T : Finset (ι → ℤ)) (s : Bool) (p : (ι → ℤ) × (ι → ℤ)) :=
  (T ×ˢ T).filter (Rival s p)

theorem rivals_le (T : Finset (ι → ℤ)) (s : Bool) (p : (ι → ℤ) × (ι → ℤ)) :
    (rivals T s p).card ≤ ((T ×ˢ T).filter fun u => label s u = label s p).card := by
  apply Finset.card_le_card
  intro u h
  obtain ⟨hu,hr⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨hu,hr.1⟩

theorem rival_bound {D : ℤ} (hq : 2*D^2 < (q:ℤ))
    {x y z w : ι → ℤ} (hx : Box D x) (hy : Box D y) (hz : Box D z) (hw : Box D w)
    (he : energy x = energy y) (hez : energy x = energy z) (hew : energy x = energy w)
    (hne : x ≠ y) {s : Bool} (hr : Rival s (x,y) (z,w)) :
    avg (fun a : Seed ι q => if survives x a ∧ survives y a ∧ survives z a ∧ survives w a
      then (1:ℝ) else 0) ≤ 1/(q:ℝ)^3 := by
  rcases extra_word hne hr with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have h := avg_indicator (fun a : Seed ι q => survives x a ∧ survives y a ∧ survives z a)
      (q^3) (triple_count hq hx hy hz he hez hne h₁ h₂)
    rw [Nat.cast_pow] at h
    refine le_trans (avg_le ?_) h.le
    intro a
    split_ifs <;> norm_num <;> tauto
  · have h := avg_indicator (fun a : Seed ι q => survives x a ∧ survives y a ∧ survives w a)
      (q^3) (triple_count hq hx hy hw he hew hne h₁ h₂)
    rw [Nat.cast_pow] at h
    refine le_trans (avg_le ?_) h.le
    intro a
    split_ifs <;> norm_num <;> tauto

open Lean in
run_cmd do
  for n in #[``Rival, ``extra_word, ``rivals, ``rivals_le, ``rival_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
