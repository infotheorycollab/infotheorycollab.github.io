import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.MatroidReduction
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability Finset
open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped Classical
namespace Extremal

/-- The ground-set size and a list of masks for the closed subsets. -/
abbrev Description := ℕ × List ℕ

def members (x : Description) : Finset (Finset (Fin x.1)) :=
  (x.2.map (maskSubset x.1)).toFinset

def valid (x : Description) :=
  univ ∈ members x ∧ ∀ A ∈ members x, ∀ B ∈ members x, A ∩ B ∈ members x

/-- Kupavskii–Terekhov, Definition 2, including identical pairs. -/
def allowed (x : Description) (n : ℕ) (F : Finset (Fin x.1 → Fin n)) :=
  ∀ u ∈ F, ∀ v ∈ F, univ.filter (fun i => u i = v i) ∈ members x

def extremum (x : Description) (n : ℕ) :=
  (univ.filter (allowed x n)).sup Finset.card

/-- The limit exists by the growth theorem. Shifting by two avoids log 1. -/
def exponent (x : Description) :=
  limsup (fun n : ℕ => Real.log (extremum x (n+2)) / Real.log (n+2:ℝ)) atTop

def KT1 := ∃ out : Description × ℕ × ℕ → ℕ × ℕ × ℕ, Computable out ∧
  ∀ x, valid x → ∀ p q : ℕ, let y := out (x,p,q); |((y.1:ℝ)-y.2.1)/(y.2.2+1:ℝ) - exponent x| ≤ (p+1:ℝ)/(q+1:ℝ)

/-- The only extremal-system input, Theorem 10.3 of arXiv:2610.27892v1. -/
def Published := KT1 ↔ NaturalMatroid.KT2

theorem nets (h : Published) (he : NaturalMatroid.ExpansionLaw) : KT1 ↔ Radial.HCG :=
  Iff.trans h (NaturalMatroid.equivalent he).1

end Extremal

open Lean in
run_cmd do
  for n in #[``Extremal.nets] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
