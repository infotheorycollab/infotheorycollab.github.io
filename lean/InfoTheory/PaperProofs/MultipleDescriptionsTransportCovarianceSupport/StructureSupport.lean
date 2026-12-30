import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureData
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureRaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
open Real Set Filter Topology

open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical
variable {Ω X A B C : Type} [Fintype Ω] [Fintype X] [Fintype A] [Fintype B] [Fintype C]

variable (d : Dist X A B C) (P : ProbDist X)

def Realizes (r : Point) (n : ℕ) (w : Fin n → ℝ) (z : Fin n → Slice X A B C) :=
  w ∈ stdSimplex ℝ (Fin n) ∧
  (∀ x, ∑ i, w i * ((law (z i)).map src).pmf x = P.pmf x) ∧
  ∀ k, ∑ i, w i * costs d P (z i) k ≤ cap r k

theorem recover {n : ℕ} {w : Fin n → ℝ} (hw : w ∈ stdSimplex ℝ (Fin n))
    (z : Fin n → Slice X A B C) (x₀ : X)
    (h : ∀ x, x ≠ x₀ → ∑ i, w i * ((law (z i)).map src).pmf x = P.pmf x) :
    ∀ x, ∑ i, w i * ((law (z i)).map src).pmf x = P.pmf x := by
  let g := fun x => ∑ i, w i * ((law (z i)).map src).pmf x
  have ht : (∑ x, g x) = 1 := by
    unfold g
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,ProbDist.sum_one,mul_one,hw.2]
  have he : ∑ x ∈ Finset.univ.erase x₀, g x = ∑ x ∈ Finset.univ.erase x₀, P.pmf x :=
    Finset.sum_congr rfl fun x hx => h x (Finset.mem_erase.mp hx).1
  intro x
  by_cases ha : x = x₀
  · subst x
    change g x₀ = _
    have ha := Finset.sum_erase_add Finset.univ g (Finset.mem_univ x₀)
    have hb := Finset.sum_erase_add Finset.univ P.pmf (Finset.mem_univ x₀)
    rw [ht,he] at ha
    rw [P.sum_one] at hb
    exact add_left_cancel (ha.trans hb.symm)
  exact h x ha

theorem zb_card (x₀ : X) {r : Point} (h : r ∈ ZB d P x₀) :
    ∃ n ≤ Fintype.card X + 6, ∃ w z, Realizes d P r n w z := by
  obtain ⟨n,hn,w,z,hw,hm,hc⟩ := finite_support h
  have hcard : Fintype.card {x // x ≠ x₀} = Fintype.card X - 1 := by
    simpa using Fintype.card_subtype_compl (fun x => x = x₀)
  rw [hcard] at hn
  have : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
  refine ⟨n,by omega,w,z,hw,recover P hw z x₀ ?_,?_⟩
  · intro x hx
    simpa [Finset.sum_apply,zbStats] using hm ⟨x,hx⟩
  intro k
  simpa [Finset.sum_apply,zbStats] using hc k

theorem eg_card {r : Point} (h : r ∈ EGC d P) :
    ∃ n ≤ 7, ∃ w z, Realizes d P r n w z ∧ ∀ i, z i ∈ fixed P A B C := by
  obtain ⟨n,hn,w,z,hw,_,hc⟩ := finite_support h
  refine ⟨n,by simpa using hn,w,fun i => (z i).val,⟨hw,?_,?_⟩,fun i => (z i).property⟩
  · intro x
    simp_rw [show ∀ i, ((law (z i).val).map src).pmf x = P.pmf x from fun i => (z i).property x]
    rw [← Finset.sum_mul,hw.2,one_mul]
  intro k
  simpa [Finset.sum_apply,egStats] using hc k

open Lean in
run_cmd do
  for n in #[``recover, ``zb_card, ``eg_card] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
end
