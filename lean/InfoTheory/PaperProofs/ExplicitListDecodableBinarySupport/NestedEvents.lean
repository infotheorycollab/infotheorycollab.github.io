import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedScore
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedRows

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators

open InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed


variable {a m d : ℕ}

/-- An exact target for a tuple of independent inputs, either a bad tuple
or a nonzero kernel witness. -/
structure Event (a m : ℕ) where
  degree : ℕ
  x : Fin degree → BitVector a
  indep : LinearIndependent (ZMod 2) x
  y : Fin degree → BitVector m

def Event.matches (e : Event a m) (r : Fin m → BitVector a) :=
  ∀ i, encoder r (e.x i) = e.y i

variable {I : Type} [Fintype I]

def system (E : I → Event a m) : Tests m I (BitVector a) where
  hit i j r := accepts (E i).x (fun k => (E i).y k j) r
  count i := validRows (E i).x
  exact_count i j := row_count (E i).indep _

lemma hit_iff (E : I → Event a m) (i : I) (r : Fin m → BitVector a) :
    (∀ j, (system E).hit i j (r j)) ↔ (E i).matches r := by
  simp only [system,accepts_iff,Event.matches,funext_iff,row_apply]
  exact forall_comm

def prob (m d : ℕ) : ℝ := ((2:ℝ)^d)⁻¹ ^ m

lemma system_weight (E : I → Event a m) (i : I) :
    ((system E).count i : ℝ)^m =
      (Fintype.card (BitVector a):ℝ)^m * prob m (E i).degree := by
  have he := row_size (E i).indep
  rw [binary_card,Nat.cast_pow,Nat.cast_ofNat,prob,← mul_pow,← he,mul_assoc,
    mul_inv_cancel₀ (by positivity),mul_one]
  rfl

lemma below_one (E : I → Event a m) (h : ∑ i, prob m (E i).degree < 1) :
    ∑ i, (system E).count i ^ m < Fintype.card (BitVector a)^m := by
  have hh := mul_lt_mul_of_pos_left h
    (by positivity : (0:ℝ) < (Fintype.card (BitVector a):ℝ)^m)
  rw [mul_one,Finset.mul_sum] at hh
  simp_rw [← system_weight E] at hh
  exact_mod_cast hh


open Lean in
run_cmd do
  for n in #[``hit_iff, ``system_weight, ``below_one] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
end
