import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.LastEdge
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {I J B E : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype E]
  [DecidableEq I] [DecidableEq J] [DecidableEq B] [DecidableEq E]
variable {m : ℕ} (M : Matrix I Bit ℂ) (b : I → B) (e : I → E)

abbrev Keys (m : ℕ) := Fin m → Label

def keyZero (I : Type) : I ≃ I × Keys 0 where
  toFun i := (i,0)
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv x := Prod.ext rfl (Subsingleton.elim _ _)

def keyStep (I : Type) (m : ℕ) : ((I × Keys m) × Label) ≃ (I × Keys (m+1)) where
  toFun i := (i.1.1,Fin.cons i.2 i.1.2)
  invFun i := ((i.1,Fin.tail i.2),i.2 0)
  left_inv := by rintro ⟨⟨i,t⟩,k⟩; simp
  right_inv := by rintro ⟨i,t⟩; simp

def evolve : (n : ℕ) → Matrix (I × Keys n) Bit ℂ
  | 0 => M.submatrix Prod.fst id
  | n+1 => (fresh (evolve n)).submatrix (keyStep I n).symm id

lemma gram_index (f : I ≃ J) (P : Matrix J Bit ℂ) :
    (P.submatrix f id)ᴴ * P.submatrix f id = Pᴴ * P := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
  exact f.sum_comp (fun z => star (P z i) * P z j)

lemma pure_index (f : I ≃ J) {P : Matrix J Bit ℂ} (h : Pure P) : Pure (P.submatrix f id) := by
  rw [Pure,Matrix.trace_mul_comm,gram_index,Matrix.trace_mul_comm]
  exact h

lemma evolve_pure (hp : Pure M) (n : ℕ) : Pure (evolve M n) := by
  induction n with
  | zero => exact pure_index (keyZero I).symm hp
  | succ n ih => exact pure_index (keyStep I n).symm (fresh_pure ih)

lemma evolve_balanced (hp : Pure M) :
    (evolve M (m+1))ᴴ * evolve M (m+1) = mixed 2 := by
  rw [evolve,gram_index,fresh_balanced (evolve_pure M hp m)]

lemma route_index (f : I ≃ J) (c : J → B) (d : J → E) :
    route (M.submatrix f.symm id) c d = route M (c ∘ f) (d ∘ f) := by
  ext ⟨x,y⟩ a
  rw [route_entry,route_entry,← Equiv.sum_comp f]
  simp

def seen (p : Fin m → Bool) (i : I × Keys m) : B × Keys m :=
  (b i.1,fun j => if p j then i.2 j else 0)

lemma seen_eq (p : Fin m → Bool) (i j : I × Keys m) :
    seen b p i = seen b p j ↔ b i.1 = b j.1 ∧ ∀ k, p k = true → i.2 k = j.2 k := by
  simp only [seen,Prod.mk.injEq,funext_iff]
  congr! 1
  exact forall_congr' (fun k => by cases h : p k <;> simp)

lemma seen_step (p : Fin (m+1) → Bool) (i j : (I × Keys m) × Label) :
    (seen b p ∘ keyStep I m) i = (seen b p ∘ keyStep I m) j ↔
      seen b (Fin.tail p) i.1 = seen b (Fin.tail p) j.1 ∧ (p 0 = true → i.2 = j.2) := by
  simp only [Function.comp_apply,seen_eq,Fin.forall_fin_succ,keyStep,Equiv.coe_fn_mk,
    Fin.cons_zero,Fin.cons_succ,Fin.tail]
  tauto

lemma seen_inj {p q : Fin m → Bool} (hi : Function.Injective fun i => (b i,e i))
    (h : ∀ k, p k = true ∨ q k = true) :
    Function.Injective fun i => (seen b p i,seen e q i) := by
  intro i j he
  simp only [Prod.mk.injEq,seen_eq] at he
  refine Prod.ext (hi (Prod.ext he.1.1 he.2.1)) (funext fun k => ?_)
  exact (h k).elim (he.1.2 k) (he.2.2 k)


open Lean in
run_cmd do
  for n in #[``Keys, ``keyZero, ``keyStep, ``evolve, ``gram_index, ``pure_index, ``evolve_pure, ``evolve_balanced, ``route_index, ``seen, ``seen_eq, ``seen_step, ``seen_inj] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
