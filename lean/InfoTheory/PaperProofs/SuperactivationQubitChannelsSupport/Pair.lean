import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Rail
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {m : ℕ}
abbrev Pair (m : ℕ) := {z : Fin m × Fin m // z.1 < z.2}

def two (p : Pair m) : Word m := fun i => if i = p.val.1 ∨ i = p.val.2 then 1 else 0

lemma two_ne_zero (p : Pair m) : two p ≠ 0 := by
  intro h
  have hh := congrFun h p.val.1
  simp [two] at hh

lemma two_ne_rail (p : Pair m) (j : Fin m) : two p ≠ rail j := by
  intro h
  have hh := congrFun h p.val.1
  have hk := congrFun h p.val.2
  simp [two,rail] at hh hk
  exact p.property.ne (hh.trans hk.symm)

lemma two_inj (m : ℕ) : Function.Injective (two (m:=m)) := by
  rintro ⟨⟨x,y⟩,hx⟩ ⟨⟨z,w⟩,hz⟩ he
  change x < y at hx
  change z < w at hz
  have h₁ := congrFun he x
  have h₂ := congrFun he y
  simp [two] at h₁ h₂
  have ex : x = z := by omega
  have ey : y = w := by omega
  subst z w
  rfl

lemma ordered_inj (m : ℕ) : Function.Injective (fun p : Pair m => p.val) :=
  Subtype.val_injective

lemma reversed_inj (m : ℕ) : Function.Injective (fun p : Pair m => p.val.swap) := by
  intro i j h
  exact Subtype.ext (congrArg Prod.swap h)

lemma never_swapped (i j : Pair m) : i.val ≠ j.val.swap := by
  intro he
  have h := i.property
  rw [he] at h
  exact j.property.not_ge h.le

lemma basisMap_orth {A B C : Type} [Fintype C] [DecidableEq C] {f : A → C} {g : B → C}
    (h : ∀ i j, f i ≠ g j) : (basisMap f)ᴴ * basisMap g = 0 := by
  ext i j
  simp [basisMap, Matrix.mul_apply,mul_ite,h]

def split (m : ℕ) : Chan (Pair m) (Fin m) (Fin m) where
  V := halfAmp • (basisMap (fun p : Pair m => p.val) +
    basisMap (fun p : Pair m => p.val.swap))
  iso := by
    have ha := basisMap_orth (fun i j : Pair m => never_swapped i j)
    have hb := basisMap_orth (f:=fun p : Pair m => p.val.swap) (g:=fun p : Pair m => p.val)
      (fun i j => (never_swapped j i).symm)
    rw [conjTranspose_smul,Complex.star_def,conj_halfAmp,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,halfAmp_sq,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      ha,hb,basisMap_iso (ordered_inj m),basisMap_iso (reversed_inj m),add_zero,zero_add]
    rw [smul_add,← add_smul,show (1:ℂ)/2 + 1/2 = 1 by norm_num,one_smul]

lemma split_entry (i : Fin m × Fin m) (p : Pair m) :
    (split m).V i p = (if p.val = i then halfAmp else 0) +
      (if p.val.swap = i then halfAmp else 0) := by
  simp [split,basisMap,mul_add,mul_ite]


open Lean in
run_cmd do
  for n in #[``Pair, ``two, ``two_ne_zero, ``two_ne_rail, ``two_inj, ``ordered_inj, ``reversed_inj, ``never_swapped, ``basisMap_orth, ``split, ``split_entry] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
