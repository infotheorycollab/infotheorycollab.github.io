import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeAssemble
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeIntegers

/-! Telescope the exponents in the product of per-pass list bounds. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
open Mesh

variable {p z : ℝ} {x : ℚ} {L : List (Piece p)} {m N : ℕ}

def meshes (L : List (Piece p)) := (L.map fun D => D.scheme.n).prod

def exponent (lin : Bool) (m : ℕ) := if lin then (2:ℕ)^m else 1

lemma one_cost (lin : Bool) (w m : ℕ) (hw : w ≤ m) :
    perPass lin w ≤ (2^w)^exponent lin m := by
  cases lin
  · simp [perPass,exponent]
  · simp only [perPass,exponent,if_true]
    exact Nat.pow_le_pow_right (by positivity)
      (le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) hw))

lemma telescope (d : Design p L x z) (m : ℕ) (lin : Bool) :
    bound L (cost lin m) ≤ meshes L*(2^dim m x)^exponent lin m := by
  induction d with
  | nil => simp [bound,meshes,dim]
  | @cons L b z d D hD ih =>
    subst b
    have he : dim m D.e ≤ m :=
      Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg m) D.valid.right)
    have hh := one_cost lin (span m D) m ((Nat.sub_le _ _).trans he)
    change D.scheme.n * perPass lin (span m D) * bound L (cost lin m) ≤
      D.scheme.n * meshes L * (2^dim m D.e)^exponent lin m
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) ih).trans_eq ?_
    rw [← dim_span m D,pow_add,mul_pow]
    ring

theorem list_bound (d : Design p L x z) (m : ℕ) (lin : Bool) :
    bound L (cost lin m) ≤ meshes L*(2^m)^exponent lin m := by
  refine (telescope d m lin).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  exact Nat.pow_le_pow_right (by decide)
    (Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg m) (end_bounds d).1.le))

theorem polynomial_list (d : Design p L x z) (hN : 2^m ≤ N) :
    bound L (cost false m) ≤ meshes L*N := by
  simpa [exponent] using (list_bound d m false).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN _))

open Lean in
run_cmd do
  for n in #[``meshes, ``exponent, ``one_cost, ``telescope, ``list_bound,
      ``polynomial_list] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
end
