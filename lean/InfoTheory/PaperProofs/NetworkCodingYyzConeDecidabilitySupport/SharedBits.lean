import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.EntropyInterior
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology InfoTheory.Known

open Finset StrictLinearIipUndecidability
variable {n : ℕ}

def bitRay (S A : Finset (Fin n)) : ℝ := if (A ∩ S).Nonempty then 1 else 0

theorem r_mem_entropic (S : Finset (Fin n)) : IsEntropicVector n (bitRay S) := by
  have h : bitRay S = fairBitRay S := by
    funext A
    unfold bitRay fairBitRay
    rw [inter_comm]
    by_cases h : Disjoint S A <;> simp [← Finset.not_disjoint_iff_nonempty_inter,h]
  rw [h]
  exact entropic_fairBitRay S

-- Entropic product proof adapted from the private lemmas of
-- StrictLinearIipUndecidabilitySupport.Cone for use before taking closure.
private theorem independent_projections {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : ProbDist α) (Q : ProbDist β) (f : α → γ) (g : β → δ) :
    (P.prod Q).map (Prod.map f g) = (P.map f).prod (Q.map g) := by
  classical
  unfold ProbDist.map ProbDist.prod
  congr; funext ⟨c, d⟩; dsimp only [Prod.map]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : f a = c <;> by_cases h2 : g b = d <;> simp [h1, h2]

theorem independent_sum {n : ℕ} {h g : (Finset (Fin n) → ℝ)}
    (hh : IsEntropicVector n h) (hg : IsEntropicVector n g) : IsEntropicVector n (h + g) := by
  classical
  obtain ⟨k, P, hP⟩ := hh
  obtain ⟨l, Q, hQ⟩ := hg
  let e := Fintype.equivFin (Fin k × Fin l)
  let f (a : (Fin n → Fin k) × (Fin n → Fin l)) (i : Fin n) := e (a.1 i, a.2 i)
  convert entropic_of_rows (P.prod Q) f using 1
  ext S
  rw [Pi.add_apply, hP, hQ]
  let r (a : Fin n → Fin k) (i : S) := a i.1
  let t (a : Fin n → Fin l) (i : S) := a i.1
  have he := MapEntropy.entropy_map_eq_of_ker (P.prod Q)
    (f := Prod.map r t) (g := fun a (i : S) => f a i.1) (fun a b => by
      simp only [Prod.map, Prod.mk.injEq, funext_iff, f, Equiv.apply_eq_iff_eq, r, t]
      exact forall_and.symm)
  rw [he, independent_projections, InfoTheory.Bridge.shannonEntropy_prod]
  rfl



theorem rays_sum (t : Finset (Finset (Fin n))) :
    IsEntropicVector n (fun A => ∑ S ∈ t, bitRay S A) := by
  induction t using Finset.induction_on with
  | empty =>
    have h : bitRay (∅ : Finset (Fin n)) = fun _ => 0 := by
      funext A
      simp [bitRay]
    simpa only [sum_empty,h] using (r_mem_entropic (∅ : Finset (Fin n)))
  | @insert S t h ih =>
    simp only [sum_insert h]
    exact independent_sum (r_mem_entropic S) ih

theorem rays_cone (t : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ)
    (hc : ∀ S, 0 ≤ c S) : InAlmostEntropicCone n (fun A => ∑ S ∈ t, c S * bitRay S A) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact almostEntropic_zero n
  | @insert S t h ih =>
    simp only [sum_insert h]
    exact almostEntropic_add (almostEntropic_smul (entropic_almostEntropic
      (r_mem_entropic S)) (hc S)) ih

open Lean in
run_cmd do
  for n in #[``r_mem_entropic, ``independent_sum, ``rays_sum, ``rays_cone] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
