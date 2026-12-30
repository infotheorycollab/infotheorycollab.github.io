import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureSupport
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
open Real Set Filter Topology

open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical
variable {Ω X A B C : Type} [Fintype Ω] [Fintype X] [Fintype A] [Fintype B] [Fintype C]

variable (d : Dist X A B C) (P : ProbDist X)

def raw (eg : Bool) : Set Point := {r | ∃ n w z, Realizes d P r n w z ∧
  (eg = true → ∀ i, z i ∈ fixed P A B C)}

theorem raw_zb (x₀ : X) : raw d P false = ZB d P x₀ := by
  ext r
  constructor
  · rintro ⟨n,w,z,⟨hw,hm,hc⟩,_⟩
    refine ⟨∑ i, w i • zbStats d P x₀ (z i),
      (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ _ (mem_range_self (z i))),?_,?_⟩
    · intro j;simpa [Finset.sum_apply,zbStats] using hm j.val
    intro k;simpa [Finset.sum_apply,zbStats] using hc k
  · intro h
    obtain ⟨n,_,w,z,ht⟩ := zb_card d P x₀ h
    exact ⟨n,w,z,ht,by simp⟩

theorem raw_eg : raw d P true = EGC d P := by
  ext r
  constructor
  · rintro ⟨n,w,z,⟨hw,_,hc⟩,hz⟩
    let a := fun i => (⟨z i,hz rfl i⟩ : fixed P A B C)
    refine ⟨∑ i, w i • egStats d P (a i),
      (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ _ (mem_range_self (a i))),?_,?_⟩
    · intro j;exact Empty.elim j
    intro k;simpa [Finset.sum_apply,egStats,a] using hc k
  · intro h
    obtain ⟨n,_,w,z,ht,he⟩ := eg_card d P h
    exact ⟨n,w,z,ht,fun _ => he⟩

theorem structural (eg : Bool) :
    Convex ℝ (raw d P eg) ∧ IsClosed (raw d P eg) ∧
    closure (convexHull ℝ (raw d P eg)) = raw d P eg ∧
    ∀ r ∈ raw d P eg, ∃ n ≤ (if eg then 7 else Fintype.card X + 6),
      ∃ w z, Realizes d P r n w z ∧ (eg = true → ∀ i, z i ∈ fixed P A B C) := by
  have h : Nonempty X := by
    by_contra! he
    have := P.sum_one
    simp at this
  let x₀ := Classical.choice h
  obtain ⟨hz,hcz,he,hce⟩ := closed_convex d P x₀
  cases eg
  · rw [raw_zb d P x₀]
    refine ⟨hz,zb_closed d P x₀,hcz,?_⟩
    intro r hr
    obtain ⟨n,hn,w,z,ht⟩ := zb_card d P x₀ hr
    exact ⟨n,hn,w,z,ht,by simp⟩
  · rw [raw_eg]
    refine ⟨he,eg_closed d P,hce,?_⟩
    intro r hr
    obtain ⟨n,hn,w,z,ht,hf⟩ := eg_card d P hr
    exact ⟨n,hn,w,z,ht,fun _ => hf⟩

open Lean in
run_cmd do
  for n in #[``raw_zb, ``raw_eg, ``structural] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
end
