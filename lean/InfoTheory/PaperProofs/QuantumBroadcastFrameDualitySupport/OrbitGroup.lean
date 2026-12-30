import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.Perm
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open scoped Classical
namespace Orbit
variable {I : Type}

abbrev Word (I : Type) := I → Bool
abbrev Assignment (I : Type) := Word I → Word I
abbrev Flips (I : Type) := I → Bool → Bool

lemma cancel (a b : Bool) : (a ^^ b ^^ b) = a := by decide +revert

/-- Signed permutations, with the source position recorded at each output. -/
@[ext] structure Signed (I : Type) where
  src : Equiv.Perm I
  h : Word I

namespace Signed

def compose (a b : Signed I) : Signed I :=
  ⟨b.src*a.src,fun i => b.h (a.src i) ^^ a.h i⟩

def identity : Signed I := ⟨1,fun _ => false⟩
def inverse (a : Signed I) : Signed I := ⟨a.src⁻¹,fun i => a.h (a.src⁻¹ i)⟩

instance : Group (Signed I) where
  mul := compose
  one := identity
  inv := inverse
  one_mul a := by
    change identity.compose a = a
    ext <;> simp [compose,identity]
  mul_one a := by
    change a.compose identity = a
    ext <;> simp [compose,identity]
  mul_assoc a b c := by
    change (a.compose b).compose c = a.compose (b.compose c)
    ext <;> simp [compose,Bool.xor_assoc,mul_assoc]
  inv_mul_cancel a := by
    change a.inverse.compose a = identity
    ext <;> simp [compose,inverse,identity]

def apply (a : Signed I) (u : Word I) : Word I := fun i => u (a.src i) ^^ a.h i

@[simp] lemma unit (u : Word I) : apply (1 : Signed I) u = u := by
  change apply identity u = _
  funext i
  simp [apply,identity]

lemma product (a b : Signed I) (u : Word I) :
    apply (a*b) u = apply a (apply b u) := by
  change apply (a.compose b) u = _
  funext i
  simp [apply,compose,Bool.xor_assoc]

def onWord (a : Signed I) : Equiv.Perm (Word I) where
  toFun := a.apply
  invFun := (a⁻¹).apply
  left_inv u := by rw [← product,inv_mul_cancel,unit]
  right_inv u := by rw [← product,mul_inv_cancel,unit]

def model : Signed I ≃ Equiv.Perm I × Word I :=
  ⟨fun a => (a.src,a.h),fun p => ⟨p.1,p.2⟩,fun _ => rfl,fun _ => rfl⟩
instance [Fintype I] : Fintype (Signed I) := Fintype.ofEquiv _ model.symm

theorem card [Fintype I] : Fintype.card (Signed I) =
    (Fintype.card I).factorial * 2^(Fintype.card I) := by
  rw [Fintype.card_congr model,Fintype.card_prod,Fintype.card_perm]
  simp [Word,Fintype.card_fun]

end Signed

/-- Projective BB84 symmetries in their induced action on input labels.
The output flip at a position depends on the resulting basis bit. -/
@[ext] structure Lift (I : Type) where
  base : Signed I
  p : Flips I

namespace Lift

def compose (a b : Lift I) : Lift I := ⟨a.base*b.base,
  fun i x => b.p (a.base.src i) (x ^^ a.base.h i) ^^ a.p i x⟩
def identity : Lift I := ⟨1,fun _ _ => false⟩
def inverse (a : Lift I) : Lift I := ⟨a.base⁻¹,
  fun i x => a.p (a.base.src⁻¹ i) (x ^^ a.base.h (a.base.src⁻¹ i))⟩

instance : Group (Lift I) where
  mul := compose
  one := identity
  inv := inverse
  one_mul a := by
    change identity.compose a = a
    apply Lift.ext
    · exact one_mul _
    change (fun i x => a.p (Signed.identity.src i) (x ^^ Signed.identity.h i) ^^ false) = _
    funext i x
    simp [Signed.identity]
  mul_one a := by
    change a.compose identity = a
    apply Lift.ext
    · exact mul_one _
    funext i x
    simp [compose,identity]
  mul_assoc a b c := by
    change (a.compose b).compose c = a.compose (b.compose c)
    apply Lift.ext
    · exact mul_assoc _ _ _
    funext i x
    simp only [compose]
    change (c.p ((a.base.compose b.base).src i) (x ^^ (a.base.compose b.base).h i) ^^ _) = _
    simp [Signed.compose,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
  inv_mul_cancel a := by
    change a.inverse.compose a = identity
    apply Lift.ext
    · exact inv_mul_cancel _
    funext i x
    change (a.p (a.base.inverse.src i) (x ^^ a.base.inverse.h i) ^^ _) = false
    simp [Signed.inverse,inverse]

def forget : Lift I →* Signed I where
  toFun := Lift.base
  map_one' := rfl
  map_mul' _ _ := rfl

def pauli (p : Flips I) : Lift I := ⟨1,p⟩

def quotient : Lift I ⧸ (forget (I:=I)).ker ≃* Signed I :=
  QuotientGroup.quotientKerEquivOfSurjective forget
    (fun a => ⟨⟨a,fun _ _ => false⟩,rfl⟩)

def pauliModel : (forget (I:=I)).ker ≃ Flips I where
  toFun a := a.val.p
  invFun p := ⟨pauli p,rfl⟩
  left_inv a := by
    apply Subtype.ext
    exact Lift.ext (show 1 = a.val.base from (show a.val.base = 1 from a.property).symm) rfl
  right_inv _ := rfl

instance [Fintype I] : Fintype (forget (I:=I)).ker :=
  Fintype.ofEquiv _ pauliModel.symm

theorem card [Fintype I] : Fintype.card (forget (I:=I)).ker = 4^(Fintype.card I) := by
  rw [Fintype.card_congr pauliModel]
  simp [Flips,Fintype.card_fun]

end Lift
end Orbit

open Lean in
run_cmd do
  for n in #[``Orbit.Signed.card, ``Orbit.Lift.quotient, ``Orbit.Lift.card] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
