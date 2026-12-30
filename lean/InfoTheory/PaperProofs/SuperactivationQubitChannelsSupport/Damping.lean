import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Tensor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

abbrev Bit := Fin 2
abbrev Word (m : ℕ) := Fin m → Bit

def halfAmp : ℂ := ↑(Real.sqrt (1/2))
@[simp] lemma conj_halfAmp : conj halfAmp = halfAmp := by simp [halfAmp]
lemma halfAmp_sq : halfAmp * halfAmp = 1/2 := by
  rw [halfAmp,← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

def halfEntry (b e x : Bit) : ℂ :=
  if x = 0 then if b = 0 ∧ e = 0 then 1 else 0 else if b = e then 0 else halfAmp

def damping : Chan Bit Bit Bit where
  V := Matrix.of fun i x => halfEntry i.1 i.2 x
  iso := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      norm_num [Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,
        Fin.sum_univ_two,halfEntry,Complex.star_def,halfAmp_sq]

lemma damping_symm (b e x : Bit) : damping.V (b,e) x = damping.V (e,b) x := by
  simp only [damping, Matrix.of_apply, halfEntry,and_comm,eq_comm]

lemma power_symm {m : ℕ} (b e x : Word m) :
    (damping.power m).V (b,e) x = (damping.power m).V (e,b) x := by
  simp only [Chan.power,Matrix.of_apply]
  exact Finset.prod_congr rfl (fun i _ => damping_symm (b i) (e i) (x i))

def eraseEntry {X : Type} [DecidableEq X] (u v : Option X) (x : X) : ℂ :=
  (if u = some x ∧ v = none then halfAmp else 0) +
    (if v = some x ∧ u = none then halfAmp else 0)

def erase (X : Type) [Fintype X] [DecidableEq X] : Chan X (Option X) (Option X) where
  V := Matrix.of fun i x => eraseEntry i.1 i.2 x
  iso := by
    ext x y
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,Matrix.of_apply,
      Fintype.sum_prod_type,Fintype.sum_option,Complex.star_def,eraseEntry]
    by_cases h : x = y <;>
      simp [h,ite_mul,mul_ite,halfAmp_sq,apply_ite (conj : ℂ → ℂ)] <;> norm_num <;> exact Ne.symm h

def rail {m : ℕ} (j : Fin m) : Word m := fun i => if i = j then 1 else 0

def railOpt {m : ℕ} : Option (Fin m) → Word m
  | none => 0
  | some j => rail j

lemma rail_ne {m : ℕ} (j : Fin m) : rail j ≠ 0 := by
  intro h
  have := congrFun h j
  simp [rail] at this

lemma rail_inj (m : ℕ) : Function.Injective (rail (m:=m)) := by
  intro i j he
  by_contra h
  have := congrFun he i
  simp [rail,h] at this

lemma railOpt_inj (m : ℕ) : Function.Injective (railOpt (m:=m)) := by
  rintro (_|i) (_|j) he
  · rfl
  · exact False.elim (rail_ne j he.symm)
  · exact False.elim (rail_ne i he)
  exact congrArg some (rail_inj m he)


open Lean in
run_cmd do
  for n in #[``Bit, ``Word, ``halfAmp, ``halfAmp_sq, ``halfEntry, ``damping, ``damping_symm, ``power_symm, ``eraseEntry, ``erase, ``rail, ``railOpt, ``rail_ne, ``rail_inj, ``railOpt_inj] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
