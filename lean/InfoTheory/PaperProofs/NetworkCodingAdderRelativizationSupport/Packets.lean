import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Frame
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

abbrev Packet (t : ℕ) := Bits t × Bits t

def splitSum (x y : Bits t) : Packet t :=
  (fun i => min (x i) (y i),fun i => max (x i) (y i))

theorem split_iff {x y u v : Bits t} :
    splitSum x y = splitSum u v ↔ addWord x y = addWord u v := by
  constructor
  · intro h
    funext i
    have h₁ := congrFun (congrArg Prod.fst h) i
    have h₂ := congrFun (congrArg Prod.snd h) i
    simp only [splitSum,min_def,max_def] at h₁ h₂
    unfold addWord
    split_ifs at * <;> omega
  intro h
  apply Prod.ext <;> funext i <;> have hi := congrFun h i <;>
    simp only [addWord,splitSum,min_def,max_def] at hi ⊢ <;> split_ifs <;> omega

def pack (w : Bits t) := ((bits t) w).val

theorem pack_injective (t : ℕ) : Function.Injective (@pack t) :=
  fun _ _ h => (bits t).injective (Fin.ext h)

theorem pack_lt (w : Bits t) : pack w < 2^t := ((bits t) w).isLt

theorem unpack (w : Bits t) (h : pack w % (2^t) < 2^t) :
    (bits t).symm ⟨pack w % (2^t),h⟩ = w := by
  apply (bits t).injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (Nat.mod_eq_of_lt (pack_lt w))

def Effect (X Y : Msg 3 M → Bits t) (Z : Msg 3 M → Packet t) :=
  ∀ x y, X x = X y → Y x = Y y → Z x = Z y

def Computes (F : Frame D) (e : Encoder D M cap) (X Y : Msg 3 M → Bits t)
    (Z : Msg 3 M → Packet t) : Prop :=
  (∀ x, e.send x F.left F.merge = pack (X x)) ∧
  (∀ x, e.send x F.right F.merge = pack (Y x)) ∧
  (∀ x y, Z x = Z y → ∀ v, e.send x F.merge v = e.send y F.merge v) ∧
  (∀ x, e.send x F.a F.sink = pack (Z x).1) ∧
  (∀ x, e.send x F.b F.sink = pack (Z x).2)

open Lean in
run_cmd do
  for n in #[``Packet, ``splitSum, ``split_iff, ``pack, ``pack_injective, ``pack_lt, ``unpack, ``Effect, ``Computes] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
