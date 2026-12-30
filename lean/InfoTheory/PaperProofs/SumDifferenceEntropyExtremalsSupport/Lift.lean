import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.SliceLabel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

def compress (v : ι → ZMod q) (x : ι → ℤ) : ℤ := (linearHash x v).val

theorem compress_range (v : ι → ZMod q) (x : ι → ℤ) :
    0 ≤ compress v x ∧ compress v x < (q:ℤ) := by
  unfold compress
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (ZMod.val_lt _)⟩

theorem val_sum (x y : ZMod q) :
    (x.val:ℤ) + y.val = (x+y).val ∨ (x.val:ℤ) + y.val = ((x+y).val:ℤ) + q := by
  rcases lt_or_ge (x.val+y.val) q with h|h
  · left; exact_mod_cast (ZMod.val_add_of_lt h).symm
  right; exact_mod_cast ZMod.val_add_val_of_le h

def lifts (s : Bool) (v : ι → ZMod q) (x : ι → ℤ) : Finset ℤ :=
  {compress v x, compress v x + (if s then (q:ℤ) else -(q:ℤ))}

theorem lift_label (s : Bool) (v : ι → ZMod q) (x y : ι → ℤ) :
    label s (compress v x,compress v y) ∈ lifts s v (label s (x,y)) := by
  unfold lifts compress
  rw [label_apply,Finset.mem_insert,Finset.mem_singleton]
  cases s
  · have h := val_sum (linearHash x v - linearHash y v) (linearHash y v)
    rw [sub_add_cancel] at h
    simp only [label,Bool.false_eq_true,if_false]
    omega
  simpa [label] using val_sum (linearHash x v) (linearHash y v)

theorem lift_card (s : Bool) (v : ι → ZMod q) (F : Finset (ι → ℤ)) :
    (F.biUnion (lifts s v)).card ≤ 2*F.card := by
  apply Finset.card_biUnion_le.trans
  apply le_trans (b := ∑ _x ∈ F, 2)
  · apply Finset.sum_le_sum
    intro x _
    unfold lifts
    exact (Finset.card_insert_le _ _).trans (by simp)
  simp [mul_comm]

open Lean in
run_cmd do
  for n in #[``compress, ``compress_range, ``val_sum, ``lifts, ``lift_label, ``lift_card] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
