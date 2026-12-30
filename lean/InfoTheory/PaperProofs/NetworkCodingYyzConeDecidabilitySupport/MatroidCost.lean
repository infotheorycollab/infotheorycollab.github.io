import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.MatroidBlocks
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

def outside {m : ℕ} (b : Fin m ≃ Atom v) (X : Finset (Fin m))
    (A : Finset (Fin v.1.arity)) := (X.filter fun i => (b i).1 ∉ A).card

theorem penalty_eq (hp : 0 < (copiesOf v).length) (X : Finset (Fin (table v).1.arity))
    (A : Finset (Fin v.1.arity)) :
    penalty v (bits X) (bits A) = outside v (bijection v hp) X A := by
  rw [penalty,← arity_eq v hp,← Fin.sum_univ_eq_sum_range]
  let b := bijection v hp
  calc
    _ = ∑ i : Fin (table v).1.arity, if i ∈ X ∧ (b i).1 ∉ A then 1 else 0 := by
      refine sum_congr rfl fun i _ => ?_
      have he : (bits A).testBit (owner v i.val) = true ↔ (b i).1 ∈ A := by
        rw [← first v hp i]
        exact mem_bits _ _
      simp only [mem_bits,Bool.eq_false_iff,ne_eq,he]
    _ = _ := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one,outside]
      congr 1
      ext
      simp [b]

theorem entry_table (X : Finset (Fin (table v).1.arity)) :
    (table v).1.vector X = rank v (bits X) := by
  have hl := bits_lt X
  change bits X < 2^((copiesOf v).length - 1 + 1) at hl
  change (((IneqCode.table ((copiesOf v).length - 1) (fun x => (rank v x,0))).atMask (bits X)).value : ℝ) = _
  rw [IneqCode.atMask_table _ hl]
  simp [SignedCode.value]

def Realizes (w : Code) (b : Fin w.1.arity ≃ Atom v) :=
  ∀ X, IsLeast (Set.range (fun A => v.1.vector A + outside v b X A)) (w.1.vector X)

theorem realizes (hv : Algorithm.valid v) (hp : 0 < (copiesOf v).length) :
    Realizes v (table v) (bijection v hp) := by
  intro X
  let f (a : ℕ) := entry v a + penalty v (bits X) a
  have h := least (n:=2^v.1.arity) (by positivity) f
  have he (A : Finset (Fin v.1.arity)) :
      (f (bits A) : ℝ) = v.1.vector A + outside v (bijection v hp) X A := by
    unfold f
    rw [Nat.cast_add,value_entry _ hv,penalty_eq v hp]
  rw [entry_table]
  constructor
  · obtain ⟨a,ha,heq⟩ := h.1
    refine ⟨maskSubset v.1.arity a,?_⟩
    dsimp only
    rw [← he,bits_mask (show a < 2^v.1.arity from ha),heq]
    rfl
  rintro _ ⟨A,rfl⟩
  dsimp only
  rw [← he]
  exact Nat.cast_le.mpr (h.2 ⟨_,bits_lt A,rfl⟩)

end NaturalMatroid

open Lean in
run_cmd do
  for n in #[``NaturalMatroid.penalty_eq, ``NaturalMatroid.entry_table, ``NaturalMatroid.realizes] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
