import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.UniversalRate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker

def low (i : Bit) : Fin 16 := ⟨i.val,by omega⟩
def high (i : Fin 8) : Fin 16 := ⟨8+i.val,by omega⟩
def packLeft (i : Bit × Fin 8) := (low i.1,high i.2)
def packRight (i : Bit × Fin 8) := (high i.2,low i.1)

lemma low_inj : Function.Injective low := by intro i j h; exact Fin.ext (congrArg (fun a : Fin 16 => a.val) h)
lemma high_inj : Function.Injective high := by intro i j h; simp [high] at h; omega

lemma disjoint (i : Bit) (j : Fin 8) : low i ≠ high j := by simp [low,high]; omega

lemma packed_apart : Apart (basisMap packLeft) (basisMap packRight) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ x y h g
  simp [basisMap,packLeft] at h
  simp [basisMap,packRight] at g
  rw [← h.1,← h.2,← g.1,← g.2]
  exact ⟨disjoint _ _, (disjoint _ _).symm⟩

def symmetricEmbed := halfAmp • (basisMap packLeft + basisMap packRight)

lemma symmetricEmbed_iso : symmetricEmbedᴴ * symmetricEmbed = 1 := by
  have ha : ∀ i j, packLeft i ≠ packRight j :=
    fun i j h => disjoint i.1 j.2 (congrArg Prod.fst h)
  have hl : Function.Injective packLeft := fun _ _ h =>
    Prod.ext (low_inj (congrArg Prod.fst h)) (high_inj (congrArg Prod.snd h))
  have hr : Function.Injective packRight := fun _ _ h =>
    Prod.ext (low_inj (congrArg Prod.snd h)) (high_inj (congrArg Prod.fst h))
  rw [symmetricEmbed,conjTranspose_smul,Complex.star_def,conj_halfAmp,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,halfAmp_sq,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    basisMap_orth ha,basisMap_orth (fun i j => (ha j i).symm),basisMap_iso hl,basisMap_iso hr,
    add_zero,zero_add,smul_add,← add_smul,show (1:ℂ)/2 + 1/2 = 1 by norm_num,one_smul]

open Lean in
run_cmd do
  for n in #[``low, ``high, ``packLeft, ``packRight, ``low_inj, ``high_inj, ``disjoint, ``packed_apart, ``symmetricEmbed, ``symmetricEmbed_iso] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
