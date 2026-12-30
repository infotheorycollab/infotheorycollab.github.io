import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureExtended
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureNoise
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureShare
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
open Real Set Filter Topology

open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical
variable {Ω X A B C : Type} [Fintype Ω] [Fintype X] [Fintype A] [Fintype B] [Fintype C]

variable {U V K D E : Type} [Fintype U] [Fintype V] [Fintype K] [Fintype D] [Fintype E]

variable (d : Dist X A B C) (P : ProbDist X) {t : Slice X A B C}

lemma upper_sum (m : Decoder t) (h : m.total ≤ mi (law t) fst snd - given (law t) src Prod.snd) :
    profile d P m 5 ≤ costs d P t 5 := by
  dsimp [profile,costs]
  unfold mi given at *
  linarith only [h]

lemma front {u v : Fin 6 → ℝ} (h0 : u 0 = v 0) (h5 : u 5 ≤ v 5)
    (h : u 0 + u 1 ≤ u 5) (h2 : u 2 = v 2) (h3 : u 3 = v 3) (h4 : u 4 = v 4)
    (k : Fin 6) : u k ≤ corner k v true := by
  fin_cases k <;> norm_num [corner] <;> linarith

lemma back {u v : Fin 6 → ℝ} (h1 : u 1 = v 1) (h5 : u 5 ≤ v 5)
    (h : u 0 + u 1 ≤ u 5) (h2 : u 2 = v 2) (h3 : u 3 = v 3) (h4 : u 4 = v 4)
    (k : Fin 6) : u k ≤ corner k v false := by
  fin_cases k <;> norm_num [corner] <;> linarith

lemma profile_first (n : Noise t) (k : Fin 6) :
    profile d P n.first k ≤ corner k (costs d P t) true := by
  refine front (u := profile d P n.first) (v := costs d P t) ?_ (upper_sum d P n.first n.first_total)
    (private_sum d P n.first) ?_ ?_ ?_ k
  · dsimp [profile,costs,Decoder.left,Decoder.right,Noise.first]
    exact congrArg (shannonEntropy P - ·) (n.s.conditional fst)
  all_goals dsimp [profile,costs] <;> rfl

lemma profile_second (n : Noise t) (k : Fin 6) :
    profile d P n.second k ≤ corner k (costs d P t) false := by
  refine back (u := profile d P n.second) (v := costs d P t) ?_ (upper_sum d P n.second n.second_total)
    (private_sum d P n.second) ?_ ?_ ?_ k
  · dsimp [profile,costs,Decoder.left,Decoder.right,Noise.second]
    exact congrArg (shannonEntropy P - ·) (n.s.conditional snd)
  all_goals dsimp [profile,costs] <;> rfl

lemma corner_bound {I : Type} [Fintype I] (w : I → ℝ) (z : I → Slice X A B C)
    (n : ∀ i, Noise (z i)) (hw : ∀ i, 0 ≤ w i)
    {r : Point} (h : ∀ k, ∑ i, w i * costs d P (z i) k ≤ cap r k) :
    ∃ p ∈ Icc (0:ℝ) 1, ∀ k,
      p*(∑ i, w i * profile d P (n i).first k) +
      (1-p)*(∑ i, w i * profile d P (n i).second k) ≤ cap r k := by
  obtain ⟨p,hp,hk⟩ := choose_corner (v := fun k => ∑ i, w i * costs d P (z i) k) h
  refine ⟨p,hp,fun k => ?_⟩
  specialize hk k
  rw [← mean_corner w (fun i => costs d P (z i)),← mean_corner w (fun i => costs d P (z i))] at hk
  exact le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (profile_first d P (n i) k) (hw i)) hp.1)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (profile_second d P (n i) k) (hw i)) (sub_nonneg.mpr hp.2))) hk

open Lean in
run_cmd do
  for n in #[``upper_sum, ``profile_first, ``profile_second, ``corner_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
end
