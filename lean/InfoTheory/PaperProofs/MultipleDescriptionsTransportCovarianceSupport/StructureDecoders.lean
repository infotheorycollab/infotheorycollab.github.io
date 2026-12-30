import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureCorners
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
open Real Set Filter Topology

open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical
variable {Ω X A B C : Type} [Fintype Ω] [Fintype X] [Fintype A] [Fintype B] [Fintype C]

variable {U V K D E : Type} [Fintype U] [Fintype V] [Fintype K] [Fintype D] [Fintype E]

variable (d : Dist X A B C) (P : ProbDist X)

def Representation {X A B C : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype C] : Prop := ∀ t : Slice X A B C, Nonempty (Noise t)

lemma replicate {I : Type} [Fintype I] (w : I → ℝ) (p : ℝ) (f : I → ℝ) :
    ∑ j : Bool × I, ((if j.1 then p else 1-p)*w j.2) * f j.2 = ∑ i, w i * f i := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp;ring

theorem introduce (eg det : Bool) (frl : Representation (X := X) (A := A) (B := B) (C := C)) :
    raw d P eg ⊆ expanded d P eg det := by
  classical
  rintro r ⟨j,w,z,⟨hw,hx,hc⟩,hf⟩
  let n := fun i => Classical.choice (frl (z i))
  obtain ⟨p,hp,hk⟩ := corner_bound d P w z n hw.1 hc
  let m := fun i : Bool × Fin j => if i.1 then (n i.2).first else (n i.2).second
  refine ⟨Bool × Fin j,inferInstance,(fun i => (if i.1 then p else 1-p)*w i.2),
    (fun i => z i.2),m,⟨?_,?_⟩,?_,fun h i => hf h i.2,?_,?_⟩
  · intro i
    apply mul_nonneg _ (hw.1 _)
    split
    · exact hp.1
    · exact sub_nonneg.mpr hp.2
  · simpa only [mul_one,hw.2] using replicate w p (fun _ => 1)
  · intro i
    have ht : (m i).deterministic := by
      unfold m
      split
      · exact (n i.2).first_det
      · exact (n i.2).second_det
    split
    · exact ht
    · exact (m i).det_markov ht
  · intro x
    exact (replicate w p (fun i => ((law (z i)).map src).pmf x)).trans (hx x)
  intro k
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [m,↓reduceIte,Bool.false_eq_true,mul_assoc,← Finset.mul_sum]
  exact hk k

theorem unchanged (eg det : Bool) (frl : Representation (X := X) (A := A) (B := B) (C := C)) :
    expanded d P eg det = raw d P eg :=
  Subset.antisymm (project d P eg det) (introduce d P eg det frl)

open Lean in
run_cmd do
  for n in #[``replicate, ``introduce, ``unchanged] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
end
