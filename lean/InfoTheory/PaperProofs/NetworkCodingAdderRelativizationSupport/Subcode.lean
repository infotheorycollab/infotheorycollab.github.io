import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Model
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Trim
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Budget
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {cap : Edge V} {e : Encoder N M cap}

def liftMsg {m : ℕ} (f : Fin K → Fin m → Fin M) (x : Msg K m) : Msg K M :=
  fun i => f i (x i)

def restrict {m : ℕ} (e : Encoder N M cap) (f : Fin K → Fin m → Fin M) :
    Encoder N m cap where
  send x := e.send (liftMsg f x)
  off x := e.off _
  fits x := e.fits _
  causal x y u h := e.causal _ _ u ⟨h.1,fun i hi => congrArg (f i) (h.2 i hi)⟩

theorem subcode {m : ℕ} {S : Finset (Msg K M)} (h : Decodes e S)
    (T : Fin K → Finset (Fin M)) (ht : ∀ i, (T i).card = m)
    (hs : ∀ x, (∀ i, x i ∈ T i) → x ∈ S) :
    ∃ f : Fin K → Fin m → Fin M, (∀ i, Function.Injective (f i)) ∧
      Decodes (restrict e f) univ := by
  let a (i : Fin K) := (equivFinOfCardEq (ht i)).symm
  let f (i : Fin K) (j : Fin m) := (a i j).val
  have hf (i : Fin K) : Function.Injective (f i) :=
    fun _ _ he => (a i).injective (Subtype.ext he)
  have hm (x : Msg K m) : liftMsg f x ∈ S := hs _ (fun i => (a i (x i)).property)
  refine ⟨f,hf,?_⟩
  intro v i hd x _ y _ hxy
  exact hf i (h v i hd _ (hm x) _ (hm y)
    ⟨hxy.1,fun j hj => congrArg (f j) (hxy.2 j hj)⟩)

open Lean in
run_cmd do
  for n in #[``liftMsg, ``restrict, ``subcode] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
