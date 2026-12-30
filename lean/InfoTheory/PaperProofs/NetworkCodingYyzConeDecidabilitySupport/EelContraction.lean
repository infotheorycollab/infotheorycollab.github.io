import InfoTheory.Bridge.CoverThomas
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupModel
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Mixture

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace IC
variable {n : ℕ} {h : Space (n+1)}

lemma before_ae (hh : InAlmostEntropicCone (n+1) h) :
    InAlmostEntropicCone n (before h) := by
  intro ε hε
  obtain ⟨v,⟨k,P,hP⟩,hv⟩ := hh ε hε
  let Q := P.map (fun x i => x (Fin.castSucc (i : Fin n)))
  refine ⟨realize Q,realize_entropic Q,?_⟩
  intro A
  have e : v (lift A) = realize Q A := by
    rw [hP]
    unfold realize subsetEntropyVec Q
    rw [Bridge.map_comp_eq]
    apply Known.MapEntropy.entropy_map_eq_of_ker
    intro x y
    simp [lift,funext_iff,Function.comp]
  rw [←e]
  exact hv _

lemma after_ae (hh : InAlmostEntropicCone (n+1) h) :
    InAlmostEntropicCone n (after h) := by
  apply before_ae (h:=contract (Fin.last n) h)
  change contract (Fin.last n) h ∈ {x | InAlmostEntropicCone (n+1) x}
  rw [← generated_entropy]
  refine generated_map _ ?_ (by rw [generated_entropy];exact hh)
  rintro x ⟨k,P,hP⟩
  rw [show x = realize P from funext hP,contract_mixture]
  exact sum_in_cone (generated_closed _) _ _ (ProbDist.nonneg _)
    (fun _ _ => subset_generated _ (realize_entropic _))

lemma after_le (hh : InAlmostEntropicCone (n+1) h) (A : Finset (Fin n)) :
    after h A ≤ before h A := contract_mono (Known.almostEntropic_isPolymatroid hh) _ _

lemma before_le_after (hh : InAlmostEntropicCone (n+1) h) (A : Finset (Fin n)) :
    before h A ≤ after h A + h {Fin.last n} := by
  unfold after before
  rw [contract_apply,sub_add_cancel]
  exact (Known.almostEntropic_isPolymatroid hh).2.1 _ _ (subset_insert ..)

lemma after_closed (hh : InAlmostEntropicCone (n+1) h) (A E : Finset (Fin n))
    (hc : ∀ e ∈ E, after h (insert e A) = after h A) : after h (E ∪ A) = after h A := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert i E hi ih =>
    rw [insert_union,enlarge (Known.almostEntropic_isPolymatroid (after_ae hh))
      (subset_union_right (s₁:=E)) (hc i (mem_insert_self ..))]
    exact ih fun j hj => hc j (mem_insert_of_mem hj)

lemma before_sum (hh : InAlmostEntropicCone (n+1) h) (hi : before h univ = ∑ i, before h {i})
    (A : Finset (Fin n)) : before h A = ∑ i ∈ A, before h {i} := by
  have hp := Known.almostEntropic_isPolymatroid (before_ae hh)
  have hs := bounded_union hp A (univ \ A)
  rw [union_sdiff_of_subset (subset_univ _),hi] at hs
  have k := sum_sdiff (subset_univ A) (f:=fun i => before h {i})
  exact le_antisymm (sum_bound hp A) (by linarith only [hs,k])

end IC

open Lean in
run_cmd do
  for n in #[``IC.before_ae, ``IC.after_ae, ``IC.after_closed, ``IC.before_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
