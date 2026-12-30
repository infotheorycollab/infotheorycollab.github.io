import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Evolve
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {Y X B E : Type} [Fintype Y] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq X] [DecidableEq Y] [DecidableEq B] [DecidableEq E]

variable (N : Chan X B E) (M : Matrix (X × Y) Bit ℂ)

def attach := (N.V ⊗ₖ (1 : Op Y)) * M

lemma attach_entry (z : B × E) (y : Y) (a : Bit) :
    attach N M (z,y) a = ∑ x, N.V z x * M (x,y) a := by
  simp [attach,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul]

lemma attach_pure (h : Pure M) : Pure (attach N M) := by
  apply h.apply
  rw [conjTranspose_kronecker,← mul_kronecker_mul,N.iso,conjTranspose_one,Matrix.one_mul,
    one_kronecker_one]

def expand (m : ℕ) := (evolve M m).submatrix (Equiv.prodAssoc X Y (Keys m)).symm id

lemma expand_pure (h : Pure M) (m : ℕ) : Pure (expand M m) :=
  pure_index _ (evolve_pure M h m)

lemma expand_balanced (h : Pure M) (m : ℕ) : (expand M (m+1))ᴴ * expand M (m+1) = mixed 2 := by
  rw [expand,gram_index,evolve_balanced M h]

lemma attach_expand (m : ℕ) :
    attach N (expand M m) = expand (attach N M) m := by
  induction m with
  | zero =>
    ext ⟨z,y,k⟩ a
    rw [attach_entry]
    exact (attach_entry N M z y a).symm
  | succ m ih =>
    ext ⟨z,y,k⟩ a
    rw [attach_entry]
    change (∑ x, N.V z x * fresh (evolve M m) (((x,y),Fin.tail k),k 0) a) =
      fresh (evolve (attach N M) m) (((z,y),Fin.tail k),k 0) a
    have he (i : Bit) : evolve (attach N M) m ((z,y),Fin.tail k) i =
        ∑ x, N.V z x * evolve M m ((x,y),Fin.tail k) i :=
      (congrArg (fun T => T (z,y,Fin.tail k) i) ih.symm).trans (attach_entry N (expand M m) z (y,Fin.tail k) i)
    simp only [fresh,Matrix.of_apply,Matrix.mul_apply,he,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun x _ => by ring))

variable {C D : Type} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

lemma post_route (b : Y → C) (e : Y → D) :
    post N (basisMap fun y => (b y,e y)) M =
    route (attach N M) (fun i => (i.1.1,b i.2)) (fun i => (i.1.2,e i.2)) := by
  ext ⟨⟨u,v⟩,w,z⟩ a
  rw [route_entry,post,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [sideV,basisMap,Matrix.of_apply,Prod.mk.injEq,attach_entry,mul_ite,ite_mul,
    mul_zero,mul_one,zero_mul]
  rw [Finset.sum_comm]
  simp [ite_and,← Finset.ite_sum_zero]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : b i = v <;> simp [h]


open Lean in
run_cmd do
  for n in #[``attach, ``attach_entry, ``attach_pure, ``expand, ``expand_pure, ``expand_balanced, ``attach_expand, ``post_route] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
