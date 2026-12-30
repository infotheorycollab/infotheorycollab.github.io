import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TwoColumn
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Side
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker

variable {m : ℕ}
def vacuum (m : ℕ) : Matrix (Word m) Unit ℂ := basisMap fun _ => 0

lemma vacuum_iso (m : ℕ) : (vacuum m)ᴴ * vacuum m = 1 :=
  basisMap_iso (fun _ _ _ => Subsingleton.elim _ _)

def sendV (Y : Type) [DecidableEq Y] : Matrix (Y × Unit) Y ℂ := basisMap fun y => (y,())
def loseV (Y : Type) [DecidableEq Y] : Matrix (Unit × Y) Y ℂ := basisMap fun y => ((),y)

def delivered (m : ℕ) := ((basisMap (two (m:=m))) ⊗ₖ vacuum m) * sendV (Pair m)
def erased (m : ℕ) := (vacuum m ⊗ₖ (basisMap (two (m:=m)))) * loseV (Pair m)
def separated (m : ℕ) := (basisMap rail ⊗ₖ basisMap rail) * (split m).V

lemma delivered_apply (b e : Word m) (p : Pair m) : delivered m (b,e) p =
    if b = two p ∧ e = 0 then 1 else 0 := by
  simp [delivered,vacuum,sendV,basisMap_right,basisMap,mul_ite,Matrix.mul_apply,
    Fintype.sum_prod_type]
  split_ifs <;> grind

lemma erased_apply (b e : Word m) (p : Pair m) : erased m (b,e) p =
    if b = 0 ∧ e = two p then 1 else 0 := by
  simp [erased,vacuum,loseV,basisMap_right,basisMap,mul_ite,Matrix.mul_apply,
    Fintype.sum_prod_type]
  split_ifs <;> grind

lemma separated_apply (b e : Word m) (p : Pair m) : separated m (b,e) p =
    (if b = rail p.val.1 ∧ e = rail p.val.2 then halfAmp else 0) +
    (if b = rail p.val.2 ∧ e = rail p.val.1 then halfAmp else 0) := by
  rw [separated,split,Matrix.mul_smul,Matrix.mul_add,Matrix.smul_apply,Matrix.add_apply,
    basisMap_right,basisMap_right]
  simp [basisMap,mul_add]
  split_ifs <;> grind

theorem two_operator (m : ℕ) :
    (damping.power m).V * basisMap two =
    (1/2:ℂ) • delivered m + ((1/2:ℂ) • erased m + halfAmp • separated m) := by
  ext ⟨b,e⟩ p
  rw [basisMap_right,two_column]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,delivered_apply,erased_apply,
    separated_apply,mul_add,mul_ite,mul_one,mul_zero,halfAmp_sq,add_assoc]

lemma separated_support (b e : Word m) (p : Pair m) (h : separated m (b,e) p ≠ 0) :
    (∃ i, b = rail i) ∧ (∃ j, e = rail j) := by
  rw [separated_apply] at h
  by_cases r : b = rail p.val.1 ∧ e = rail p.val.2
  · exact ⟨⟨_,r.1⟩,⟨_,r.2⟩⟩
  by_cases s : b = rail p.val.2 ∧ e = rail p.val.1
  · exact ⟨⟨_,s.1⟩,⟨_,s.2⟩⟩
  exact False.elim (h (by rw [ite_eq_right r,ite_eq_right s,add_zero]))

lemma apart_de (m : ℕ) : Apart (delivered m) (erased m) := by
  rintro ⟨b,e⟩ ⟨c,f⟩ p q h k
  simp [delivered_apply,erased_apply] at h k
  simp [h,k,two_ne_zero,Ne.symm (two_ne_zero q)]

lemma apart_ds (m : ℕ) : Apart (delivered m) (separated m) := by
  rintro ⟨b,e⟩ ⟨c,f⟩ p q h k
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := separated_support c f q k
  simp [delivered_apply] at h
  simp [h,two_ne_rail,Ne.symm (rail_ne j)]

lemma apart_es (m : ℕ) : Apart (erased m) (separated m) := by
  rintro ⟨b,e⟩ ⟨c,f⟩ p q h k
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := separated_support c f q k
  simp [erased_apply] at h
  simp [h,two_ne_rail,Ne.symm (rail_ne i)]


open Lean in
run_cmd do
  for n in #[``vacuum, ``vacuum_iso, ``sendV, ``loseV, ``delivered, ``erased, ``separated, ``delivered_apply, ``erased_apply, ``separated_apply, ``two_operator, ``separated_support, ``apart_de, ``apart_ds, ``apart_es] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
