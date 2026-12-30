import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Simulation
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.CrossSubcode
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

variable {F : Type} [Field F] {k d : ℕ}

abbrev GraphWord (V t : ℕ) (F : Type) := Fin V → Fin V → Fin t → F

def Feasible (N : MultiSourceDAG V K) (F : Type) [Field F] (k t : ℕ) :=
  ∃ e : Block F K k →ₗ[F] GraphWord V t F,
    Simulates N (id : Block F K k → Block F K k) id e (fun _ => True)

def HubLinear (N : MultiSourceDAG V K) (F : Type) [Field F] (k t : ℕ) :=
  ∃ (Y : Block F K k →ₗ[F] Block F K t) (e : Block F K k →ₗ[F] GraphWord V t F),
    LocalRecovery Y ∧ Simulates N (id : Block F K k → Block F K k) Y e (fun _ => True)

def componentMap (a : Fin K → (Fin d → F) →ₗ[F] (Fin k → F)) :
    Block F K d →ₗ[F] Block F K k :=
  LinearMap.pi fun j => (a j).comp (LinearMap.proj j)

theorem hub_restrict (h : HubLinear N F k t) (hd : d ≤ k - K*(t-k)) :
    Feasible N F d t := by
  obtain ⟨Y,e,hy,he⟩ := h
  obtain ⟨a,ha,hs⟩ := hy.product hd
  let A := componentMap a
  refine ⟨e.comp A,?_⟩
  have hv (x y : Block F K d) (v : Fin V) (h : OldView N id (e.comp A) v x y) :
      OldView N Y e v (A x) (A y) := by
    refine ⟨h.1,fun i hi => ?_⟩
    have hh : x i = y i := h.2 i hi
    exact (hs x i).trans ((congrArg (fun z => Y (Pi.single i (a i z)) i) hh).trans
      (hs y i).symm)
  exact ⟨fun x y u h => he.causal (A x) (A y) u (hv x y u h),
    fun v i hi x _ y _ h => ha i (he.decodes v i hi (A x) trivial (A y) trivial
      (hv x y v h))⟩

open Lean in
run_cmd do
  for n in #[``GraphWord, ``Feasible, ``HubLinear, ``componentMap, ``hub_restrict] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
