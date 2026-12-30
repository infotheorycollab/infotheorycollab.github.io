import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.Defs

/-!
# Explicit evaluation of the `B = 2` quantities
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Finset

theorem univ_word2 : (Finset.univ : Finset (Word 2)) =
    {![false, false], ![false, true], ![true, false], ![true, true]} := by
  decide

theorem sum_word2 (f : Word 2 → ℝ) :
    ∑ x, f x = f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  rw [univ_word2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem bscProd_word2 (p : ℝ) (x y : Word 2) :
    bscProd p x y = (if y 0 = x 0 then 1 - p else p) * (if y 1 = x 1 then 1 - p else p) := by
  simp [bscProd, Fin.prod_univ_two]

theorem prefixEq_zero {B : ℕ} (x x' : Word B) : PrefixEq 0 x x' := by
  intro i hi; omega

theorem prefixEq_one_word2 (x x' : Word 2) : PrefixEq 1 x x' ↔ x 0 = x' 0 := by
  constructor
  · intro h; exact h 0 (by decide)
  · intro h i hi
    have : i = 0 := Fin.ext (by omega)
    subst this; exact h

theorem prefixEq_two_word2 (x x' : Word 2) : PrefixEq 2 x x' ↔ x = x' := by
  constructor
  · intro h; funext i; exact h i i.2
  · intro h i _; rw [h]

end InfoTheory.PaperProofs.InformationVelocityBscTandem
