import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.FiniteMap
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def flat (A : Finset α) (ha : A.Nonempty) : GroupPMF α where
  pmf x := if x ∈ A then (A.card : ℝ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  summable := summable_of_ne_finset_zero (s := A) (fun x hx => by simp [hx])
  tsum_one := by
    have h : (A.card : ℝ) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
    rw [tsum_eq_sum (s := A) (fun x hx => by simp [hx])]
    simp [h]

variable {A : Finset α} (ha : A.Nonempty)

theorem flat_support : (flat A ha).support = (A : Set α) := by
  have hp : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  ext x
  by_cases hx : x ∈ A <;> simp [support,flat,hx,hp]

theorem flat_finite : (flat A ha).HasFiniteSupport := by
  unfold HasFiniteSupport
  rw [flat_support]
  exact A.finite_toSet

theorem flat_entropy : (flat A ha).entropy = log A.card := by
  have h : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  rw [entropy_eq_finset_sum _ (s := A) (fun x hx => by simp [flat,hx])]
  have he (x) (hx : x ∈ A) : entTerm ((flat A ha).pmf x) =
      (A.card : ℝ)⁻¹ * log A.card := by
    simp only [flat,if_pos hx,entTerm,ite_eq_right (inv_pos.mpr h).not_ge,log_inv]
    ring
  rw [Finset.sum_congr rfl he, Finset.sum_const,nsmul_eq_mul,mul_inv_cancel_left₀ h.ne']

theorem flat_expect (f : α → G) (g : G → ℝ) :
    (∑ z ∈ A.image f, ((flat A ha).map f).pmf z * g z) =
      (A.card : ℝ)⁻¹ * ∑ x ∈ A, g (f x) := by
  rw [map_expect (flat_support ha).subset,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp [flat,hx]

theorem flat_fiber (f : α → G) (z : G) :
    ((flat A ha).map f).pmf z = ((A.filter fun x => f x = z).card : ℝ)/A.card := by
  rw [map_mass (flat_support ha).subset]
  rw [← Finset.sum_filter]
  have he (x) (hx : x ∈ A.filter fun x => f x = z) :
      (flat A ha).pmf x = (A.card : ℝ)⁻¹ := by simp [flat,(Finset.mem_filter.mp hx).1]
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]

open Lean in
run_cmd do
  for n in #[``flat, ``flat_support, ``flat_finite, ``flat_entropy, ``flat_expect, ``flat_fiber] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
