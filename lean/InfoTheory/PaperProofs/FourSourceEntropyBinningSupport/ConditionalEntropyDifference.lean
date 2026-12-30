import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.InfoTools
import Lean.Util.CollectAxioms

open InfoTheory

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-- For any triple `(A, B, F)`, `H(A | F) - H(B | F) = H(A | B, F) - H(B | A, F)`. -/
lemma condEntropy_diff_eq_conditioned_diff {A B F : Type} [Fintype A] [Fintype B] [Fintype F]
    (P : ProbDist (A × B × F)) :
    condEntropy (P.map (fun t => (t.1, t.2.2))) - condEntropy (P.map (fun t => (t.2.1, t.2.2))) =
    condEntropy (P.map (fun t => (t.1, (t.2.1, t.2.2)))) -
      condEntropy (P.map (fun t => (t.2.1, (t.1, t.2.2)))) := by
  unfold condEntropy
  have h1 : shannonEntropy (P.map (fun t => (t.1, (t.2.1, t.2.2)))) = shannonEntropy P :=
    InfoTheory.Bridge.shannonEntropy_map_injective P
      (fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  have h2 : shannonEntropy (P.map (fun t => (t.2.1, (t.1, t.2.2)))) = shannonEntropy P :=
    InfoTheory.Bridge.shannonEntropy_map_injective P
      (fun a b h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1
        (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2))
  have hs1 : (P.map (fun t => (t.1, (t.2.1, t.2.2)))).snd = P.map (fun t => (t.2.1, t.2.2)) := by
    rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  have hs2 : (P.map (fun t => (t.2.1, (t.1, t.2.2)))).snd = P.map (fun t => (t.1, t.2.2)) := by
    rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  have hs3 : (P.map (fun t => (t.1, t.2.2))).snd = P.map (fun t => t.2.2) := by
    rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  have hs4 : (P.map (fun t => (t.2.1, t.2.2))).snd = P.map (fun t => t.2.2) := by
    rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  rw [h1, h2, hs1, hs2, hs3, hs4]; ring

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``condEntropy_diff_eq_conditioned_diff).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do
    throwError "condEntropy_diff_eq_conditioned_diff depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
