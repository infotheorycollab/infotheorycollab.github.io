import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupMobius
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset StrictLinearIipUndecidability
variable {n : ℕ}

lemma weights_phi (c : Finset (Fin n) → ℝ) (hc : c ∅ = 0) (B : Finset (Fin n)) :
    phi (fun A => ∑ S ∈ (univ : Finset (Fin n)).powerset, c S * bitRay S A) B =
      ∑ S ∈ B.powerset, c S := by
  unfold phi
  rw [← sum_sub_distrib]
  have hf : (univ : Finset (Fin n)).powerset.filter (fun S => S ⊆ B) = B.powerset := by
    ext; simp
  rw [← hf, sum_filter]
  apply sum_congr rfl
  intro S _
  rw [r_eq,r_eq,Finset.sdiff_sdiff_eq_self (subset_univ _),sdiff_self]
  by_cases hs : S = ∅
  · simp [hs,hc]
  by_cases h : S ⊆ B <;> simp [hs,h]

theorem unique_weights (u c : Finset (Fin n) → ℝ) (hc : c ∅ = 0)
    (hr : ∀ A, (∑ S ∈ (univ : Finset (Fin n)).powerset, c S * bitRay S A) = u A) :
    c = lam u := by
  have hz (A : Finset (Fin n)) :
      (∑ S ∈ A.powerset, c S) = ∑ S ∈ A.powerset, lam u S := by
    rw [← weights_phi c hc A,funext hr]
    exact (moebius (phi u) A).symm
  funext A
  induction hN : A.card using Nat.strong_induction_on generalizing A with
  | ind N ih =>
    have h := hz A
    have hm : A ∈ A.powerset := mem_powerset.mpr Subset.rfl
    rw [← sum_erase_add _ _ hm,← sum_erase_add _ _ hm] at h
    have he : (∑ S ∈ A.powerset.erase A, c S) = ∑ S ∈ A.powerset.erase A, lam u S := by
      refine sum_congr rfl fun S hS => ?_
      obtain ⟨hne,hsub⟩ := mem_erase.mp hS
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hsub,hne⟩)
      exact ih S.card (by omega) S rfl
    linarith only [he,h]

open Lean in
run_cmd do
  for n in #[``weights_phi, ``unique_weights] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
