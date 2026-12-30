import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureRegion
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerEntropy
import InfoTheory.Known.Entropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
open Real Set Filter Topology

open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical
variable {Ω X A B C : Type} [Fintype Ω] [Fintype X] [Fintype A] [Fintype B] [Fintype C]

abbrev Table (Ω : Type) [Fintype Ω] := ↥(stdSimplex ℝ Ω)
def law (t : Table Ω) : ProbDist Ω := ⟨t.val,t.property.1,t.property.2⟩

lemma entropy_cont : Continuous negPLogP := by
  have h : negPLogP = fun p => Real.negMulLog (max p 0) / Real.log 2 := by
    funext p
    rcases le_or_gt p 0 with hp | hp
    · simp [negPLogP,hp,max_eq_right hp]
    · rw [max_eq_left hp.le,Known.negPLogP_eq_negMulLog hp.le]
  rw [h]
  exact (Real.continuous_negMulLog.comp (continuous_id.max continuous_const)).div_const _

lemma marginal_cont (x : Ω → X) (a : X) :
    Continuous (fun t : Table Ω => ((law t).map x).pmf a) := by
  simp only [ProbDist.map,law]
  apply continuous_finsetSum
  intro i _
  by_cases h : x i = a
  · simp only [h,↓reduceIte];exact (continuous_apply i).comp continuous_subtype_val
  · simp only [h,↓reduceIte];exact continuous_const

@[fun_prop] lemma H_cont (x : Ω → X) : Continuous (fun t : Table Ω => H (law t) x) := by
  exact continuous_finsetSum _ (fun a _ => entropy_cont.comp (marginal_cont x a))

@[fun_prop] lemma given_cont (x : Ω → X) (a : Ω → A) :
    Continuous (fun t : Table Ω => given (law t) x a) :=
  (H_cont _).sub (H_cont _)

def expCost (P : ProbDist Ω) (g : Ω → ℝ) := ∑ i, P.pmf i * g i

@[fun_prop] lemma cost_cont (g : Ω → ℝ) :
    Continuous (fun t : Table Ω => expCost (law t) g) := by
  unfold expCost law
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

structure Dist (X A B C : Type) where
  left : X → A → ℝ
  right : X → B → ℝ
  center : X → C → ℝ

abbrev Symbols (X A B C : Type) := X × A × B × C
abbrev src (i : Symbols X A B C) := i.1
abbrev fst (i : Symbols X A B C) := i.2.1
abbrev snd (i : Symbols X A B C) := i.2.2.1
abbrev ctr (i : Symbols X A B C) := i.2.2.2

def costs (d : Dist X A B C) (P : ProbDist X) (t : Table (Symbols X A B C)) : Fin 6 → ℝ :=
  let Q := law t
  ![shannonEntropy P - given Q src fst,
    shannonEntropy P - given Q src snd,
    expCost Q (fun i => d.center (src i) (ctr i)),
    expCost Q (fun i => d.left (src i) (fst i)),
    expCost Q (fun i => d.right (src i) (snd i)),
    2*shannonEntropy P - H Q src - given Q src Prod.snd +
      (H Q fst + H Q snd - H Q (pair fst snd))]

theorem costs_cont (d : Dist X A B C) (P : ProbDist X) : Continuous (costs d P) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [costs] <;> fun_prop

open Lean in
run_cmd do
  for n in #[``entropy_cont, ``costs_cont] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
end
