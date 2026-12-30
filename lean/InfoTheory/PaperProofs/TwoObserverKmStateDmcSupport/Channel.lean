import InfoTheory.Known.Entropy
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Additive

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer

variable {A B C G U V : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype G] [AddCommGroup G] [Fintype U] [Fintype V]

/-- One use of the KM state channel. -/
def km (ν : ProbDist G) : DMC G (G × G × G) :=
  let row (x : G) := (ν.prod (ProbDist.uniform : ProbDist G)).map
    (fun zt => (zt.2 + zt.1, zt.2, x + zt.1))
  ⟨fun x => (row x).pmf, fun x => (row x).nonneg, fun x => (row x).sum_one⟩

private theorem H_first (P : ProbDist A) (Q : ProbDist B) (f : A → C) :
    H (P.prod Q) (f ∘ Prod.fst) = H P f := by
  classical
  unfold H shannonEntropy
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  simp only [ProbDist.map, ProbDist.prod, Function.comp_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a = c <;> simp [h, ← Finset.mul_sum, Q.sum_one]

private theorem H_second (P : ProbDist A) (Q : ProbDist B) :
    H (P.prod Q) Prod.snd = shannonEntropy Q := by
  classical
  unfold H shannonEntropy
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  simp [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type, ← Finset.sum_mul, P.sum_one]

private theorem H_id (P : ProbDist A) : H P id = shannonEntropy P :=
  shannonEntropy_map_equiv (Equiv.refl A) P

private theorem prod_indep (P : ProbDist A) (Q : ProbDist B) :
    info (P.prod Q) Prod.fst Prod.snd = 0 := by
  change H (P.prod Q) (id ∘ Prod.fst) + H (P.prod Q) Prod.snd - H (P.prod Q) id = 0
  rw [H_first, H_second, H_id, H_id, shannonEntropy_prod, sub_self]

abbrev Sample (A G : Type) := (A × G) × G

def input (a : Sample A G) := a.1.1
def noise (a : Sample A G) := a.1.2
def pad (a : Sample A G) := a.2

def sampleLaw (P : ProbDist A) (ν : ProbDist G) := (P.prod ν).prod (ProbDist.uniform : ProbDist G)

theorem noise_entropy (P : ProbDist A) (ν : ProbDist G) :
    H (sampleLaw P ν) noise = shannonEntropy ν :=
  (H_first (P.prod ν) (ProbDist.uniform : ProbDist G) Prod.snd).trans (H_second P ν)

theorem channel_state (P : ProbDist A) (ν : ProbDist G) (enc : A → G) (f : G → U) (g : G × G → V) :
    State (sampleLaw P ν) input noise ((enc ∘ input) + noise)
      (f ∘ (pad + noise)) (g ∘ pair pad ((enc ∘ input) + noise)) (pair pad ((enc ∘ input) + noise)) := by
  apply additive_state
  · let Q := (ProbDist.uniform : ProbDist G)
    change H ((P.prod ν).prod Q) (Prod.fst ∘ Prod.fst) +
      H ((P.prod ν).prod Q) (Prod.snd ∘ Prod.fst) -
        H ((P.prod ν).prod Q) (id ∘ Prod.fst) = 0
    rw [H_first, H_first, H_first]
    exact prod_indep P ν
  · rw [info_flip]
    exact prod_indep (P.prod ν) (ProbDist.uniform : ProbDist G)
  · exact (H_second (P.prod ν) (ProbDist.uniform : ProbDist G)).trans Known.shannonEntropy_uniform
  · exact fun i j e => congrArg f e
  · exact fun i j e => congrArg g e

open Lean in
run_cmd do
  for n in #[``km, ``noise_entropy, ``channel_state] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
