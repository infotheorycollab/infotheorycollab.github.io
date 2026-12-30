import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.MatroidTable
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.AllRanks
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability CertGadget Finset CertRec
open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped Classical
namespace NaturalMatroid
variable {α : Type} [Primcodable α]

variable (v : Code)

abbrev Atom := Σ i : Fin v.1.arity, Fin (size v i.val)
def key (x : Atom v) := (x.1.val,x.2.val)
lemma enumerate : Enum (key v) (copiesOf v) :=
  ((Enum.range _).sigma (Z:=fun i => Fin (size v i.val)) (m:=fun _ => Fin.val)
    (t:=fun i => List.range (size v i)) (fun _ => Enum.range _)).dedup

def number : Atom v ≃ Fin (copiesOf v).length :=
  (enumerate v).number (List.nodup_dedup _)

lemma owner_number (x : Atom v) :
    owner v (number v x).val = x.1.val := by
  have h := List.idxOf_get (l:=copiesOf v) (a:=key v x) (List.idxOf_lt_length_of_mem ((enumerate v).at_mem x))
  unfold owner
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (number v x).isLt,Option.getD_some]
  exact congrArg Prod.fst h

lemma value_entry (hv : Algorithm.valid v) (A : Finset (Fin v.1.arity)) :
    (entry v (bits A) : ℝ) = v.1.vector A := by
  have hp := Known.polymatroid_nonneg hv A
  change 0 ≤ ((v.1.atMask (bits A)).value : ℝ) at hp
  change (entry v (bits A) : ℝ) = ((v.1.atMask (bits A)).value : ℝ)
  simp only [SignedCode.value,Int.cast_sub,Int.cast_natCast] at hp ⊢
  unfold entry
  rw [Nat.cast_sub (Nat.cast_le (α:=ℝ) |>.mp (sub_nonneg.mp hp))]

lemma nonempty (hv : Algorithm.valid v) (hn : ¬ AMEM v) : 0 < (copiesOf v).length := by
  by_contra! h
  have hz (i : Fin v.1.arity) : size v i.val = 0 := by
    by_contra hh
    have := (number v ⟨i,⟨0,Nat.pos_of_ne_zero hh⟩⟩).isLt
    omega
  have hs (i : Fin v.1.arity) : v.1.vector {i} = 0 := by
    rw [← value_entry v hv,bits_one,show entry v (2^i.val) = 0 from hz i,Nat.cast_zero]
  have ht := sum_bound hv univ
  simp only [hs,sum_const_zero] at ht
  apply hn
  rw [AMEM_iff_numerator,polymatroid_zero_of_top_zero hv
    (le_antisymm ht (Known.polymatroid_nonneg hv _))]
  exact almostEntropic_zero _

lemma arity_eq (hp : 0 < (copiesOf v).length) :
    (table v).1.arity = (copiesOf v).length :=
  Nat.sub_add_cancel hp

def bijection (hp : 0 < (copiesOf v).length) :
    Fin (table v).1.arity ≃ Atom v :=
  (finCongr (arity_eq v hp)).trans (number v).symm

lemma first (hp : 0 < (copiesOf v).length) (i : Fin (table v).1.arity) :
    (bijection v hp i).1.val = owner v i.val := by
  rw [← owner_number v (bijection v hp i)]
  simp [bijection]

end NaturalMatroid

open Lean in
run_cmd do
  for n in #[``NaturalMatroid.enumerate, ``NaturalMatroid.owner_number, ``NaturalMatroid.value_entry, ``NaturalMatroid.nonempty, ``NaturalMatroid.first] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
