import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BinaryCQ
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B C D X Y E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq X] [DecidableEq Y] [DecidableEq E] [DecidableEq F]

def many (P : Matrix A B ℂ) (n : ℕ) : Matrix (Fin n → A) (Fin n → B) ℂ :=
  Matrix.of fun i j => ∏ t, P (i t) (j t)

def copies (ρ : Op (A × B)) (n : ℕ) : Op ((Fin n → A) × (Fin n → B)) :=
  (many ρ n).submatrix (separate n A B).symm (separate n A B).symm

lemma copies_apply (ρ : Op (A × B)) (n : ℕ) (x y : Fin n → A) (i j : Fin n → B) :
    copies ρ n (x,i) (y,j) = ∏ t, ρ (x t,i t) (y t,j t) := rfl

lemma many_mul (P : Matrix A B ℂ) (Q : Matrix B C ℂ) (n : ℕ) :
    many (P*Q) n = many P n * many Q n := by
  ext x y
  simp only [many,Matrix.mul_apply,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (κ:=fun _ : Fin n => B) (fun t b => P (x t) b * Q b (y t))

lemma many_star (P : Matrix A B ℂ) (n : ℕ) : many Pᴴ n = (many P n)ᴴ := by
  ext x y; simp [many]

lemma many_one (A : Type) [DecidableEq A] (n : ℕ) : many (1 : Op A) n = 1 := by
  ext x y
  simp only [many,Matrix.of_apply,Matrix.one_apply]
  by_cases h : x = y
  · subst y; simp
  rw [if_neg h]
  obtain ⟨t,ht⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

lemma copies_pos {ρ : Op (A × B)} (h : IsState ρ) (n : ℕ) : (copies ρ n).PosSemidef := by
  have he := congrArg (fun T => many T n) (rootState_eq h)
  simp only [many_mul,many_star] at he
  rw [copies,← he]
  exact (posSemidef_self_mul_conjTranspose _).submatrix _

def alice (K : Op A) (ρ : Op (A × B)) :=
  (K ⊗ₖ (1 : Op B)) * ρ * (K ⊗ₖ (1 : Op B))ᴴ

lemma alice_mul (K L : Op A) (ρ : Op (A × B)) : alice K (alice L ρ) = alice (K*L) ρ := by
  have he : (K*L) ⊗ₖ (1 : Op B) = (K ⊗ₖ (1 : Op B)) * (L ⊗ₖ (1 : Op B)) := by
    rw [← mul_kronecker_mul,Matrix.one_mul]
  simp only [alice,he,conjTranspose_mul,Matrix.mul_assoc]

lemma copies_alice (K : Op A) (ρ : Op (A × B)) (n : ℕ) :
    copies (alice K ρ) n = alice (many K n) (copies ρ n) := by
  have he : (many (K ⊗ₖ (1 : Op B)) n).submatrix (separate n A B).symm (separate n A B).symm =
      many K n ⊗ₖ (1 : Op (Fin n → B)) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    change (∏ t, K (x t) (y t) * (1 : Op B) (i t) (j t)) = _
    rw [Finset.prod_mul_distrib,kronecker_apply]
    exact congrArg ((∏ t, K (x t) (y t)) * ·) (congrArg (fun T => T i j) (many_one B n))
  let e := (separate n A B).symm
  have hm (U V : Op (Fin n → A × B)) :
      (U*V).submatrix e e = U.submatrix e e * V.submatrix e e :=
    (Matrix.submatrix_mul_equiv U V e e e).symm
  dsimp only [e] at hm
  simp only [alice,copies,many_mul,many_star,hm,← Matrix.conjTranspose_submatrix,he]


open Lean in
run_cmd do
  for n in #[``many, ``copies, ``copies_apply, ``many_mul, ``many_star, ``many_one, ``copies_pos, ``alice, ``alice_mul, ``copies_alice] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
