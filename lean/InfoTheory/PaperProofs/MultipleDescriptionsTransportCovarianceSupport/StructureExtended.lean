import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructurePrivate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
open Real Set Filter Topology

open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical
variable {Ω X A B C : Type} [Fintype Ω] [Fintype X] [Fintype A] [Fintype B] [Fintype C]

variable {U V K D E : Type} [Fintype U] [Fintype V] [Fintype K] [Fintype D] [Fintype E]

variable (d : Dist X A B C) (P : ProbDist X)

def profile {t : Slice X A B C} (m : Decoder t) : Fin 6 → ℝ :=
  ![shannonEntropy P - m.left, shannonEntropy P - m.right,
    costs d P t 2,costs d P t 3,costs d P t 4,2*shannonEntropy P-H (law t) src + m.total]

lemma base_cost {t : Slice X A B C} (m : Decoder t) (h : m.markov) :
    costs d P t ≤ profile d P m := by
  obtain ⟨ha,hb,hc⟩ := m.improved h
  intro i
  fin_cases i <;> dsimp [profile,costs]
  · exact sub_le_sub_left ha _
  · exact sub_le_sub_left hb _
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  change 2*shannonEntropy P - H (law t) src - given (law t) src Prod.snd +
    (H (law t) fst + H (law t) snd - H (law t) (pair fst snd)) ≤
      2*shannonEntropy P - H (law t) src + m.total
  unfold mi given at *
  linarith only [hc]

def expanded (eg det : Bool) : Set Point :=
  {r | ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (z : I → Slice X A B C)
    (m : ∀ i, Decoder (z i)),
    w ∈ stdSimplex ℝ I ∧
    (∀ i, if det then (m i).deterministic else (m i).markov) ∧
    (eg = true → ∀ i, z i ∈ fixed P A B C) ∧
    (∀ x, ∑ i, w i * ((law (z i)).map src).pmf x = P.pmf x) ∧
    (∀ k, ∑ i, w i * profile d P (m i) k ≤ cap r k)}

lemma project (eg det : Bool) : expanded d P eg det ⊆ raw d P eg := by
  classical
  rintro r ⟨I,f,w,z,m,hw,hm,hf,hx,hk⟩
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,w ∘ e,z ∘ e,⟨⟨fun i => hw.1 _,(e.sum_comp w).trans hw.2⟩,?_,?_⟩,
    fun h i => hf h (e i)⟩
  · intro x
    exact (e.sum_comp (fun i => w i * ((law (z i)).map src).pmf x)).trans (hx x)
  intro k
  refine (e.sum_comp (fun i => w i * costs d P (z i) k)).le.trans
    (le_trans (Finset.sum_le_sum ?_) (hk k))
  intro i _
  have hi := hm i
  apply mul_le_mul_of_nonneg_left _ (hw.1 i)
  apply base_cost
  split at hi
  · exact (m i).det_markov hi
  · exact hi

lemma private_sum {t : Slice X A B C} (m : Decoder t) :
    profile d P m 0 + profile d P m 1 ≤ profile d P m 5 := by
  let Q := m.s.p
  have h : given Q m.s.x m.joint ≤ given Q m.s.x (pair m.u m.v) :=
    given_le _ _ fun _ _ e => congrArg (fun z => (z.1,z.2.1)) e
  have k : H Q (pair m.s.x (pair m.u m.v)) + H Q m.s.x ≤
      H Q (pair m.s.x m.u) + H Q (pair m.s.x m.v) :=
    H_sub Q (x := pair m.s.x m.u) (y := pair m.s.x m.v) (z := m.s.x) (by intro i j h;exact (Prod.mk.inj h).1) (by intro i j h;exact (Prod.mk.inj h).1)
      (by intro i j;simp [pair];tauto)
  have ht : H Q m.s.x = H (law t) src := m.s.entropy src
  change shannonEntropy P - given Q m.s.x m.u + (shannonEntropy P - given Q m.s.x m.v) ≤
    2*shannonEntropy P - H (law t) src + (mi Q m.u m.v - given Q m.s.x m.joint)
  unfold mi given at *
  linarith only [h,k,ht]

open Lean in
run_cmd do
  for n in #[``base_cost, ``project, ``private_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
end
