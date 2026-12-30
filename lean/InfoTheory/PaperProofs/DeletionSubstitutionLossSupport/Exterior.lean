import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Middle
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
variable {I : Type} {n m : ℕ}

/-- Uniform assignment of singly surviving pairs to the left or right.
    Within a fixed offset the exterior words are allowed to vary freely. -/
theorem exterior_cost {ρ : ℝ} (h : ρ ∈ Set.Ioo (0:ℝ) 1) {j a : ℕ}
    (S : Finset I) (hj : 2*(j:ℝ) ≤ √((S.card:ℝ)+1))
    (w : Word m) (hw : 1 ≤ (mismatch w j:ℝ)*ρ^2)
    (x : Finset I → Word n) (hx : ∀ U ⊆ S, containsWord (x U) w (a+U.card))
    (s : ProbDist (Word n)) (hs : ∀ y, 0 < s.pmf y) :
    (1-exp (-1/2))/4 ≤ (∑ U ∈ S.powerset, cost (row h (x U)) s) / 2^S.card := by
  classical
  let c (U : Finset I) := cost (row h (x U)) s
  have hmin (i : ℕ) : ∃ U : Finset I, i ≤ S.card →
      U ∈ S.powersetCard i ∧ ∀ V ∈ S.powersetCard i, c U ≤ c V := by
    by_cases hi : i ≤ S.card
    · obtain ⟨U,hu,hm⟩ := Finset.exists_min_image (S.powersetCard i) c
        (Finset.powersetCard_nonempty.mpr hi)
      exact ⟨U,fun _ => ⟨hu,hm⟩⟩
    exact ⟨∅,fun hh => (hi hh).elim⟩
  choose U hu using hmin
  have he (i : ℕ) (hi : i ≤ S.card) : containsWord (x (U i)) w (a+i) := by
    obtain ⟨h1,h2⟩ := Finset.mem_powersetCard.mp (hu i hi).1
    simpa only [h2] using hx (U i) h1
  apply le_trans (middle_cost h hj w hw (fun i => x (U i)) he s hs)
  rw [Finset.sum_powerset,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hm := Finset.sum_le_sum (s := S.powersetCard i) (fun V hv => (hu i hi').2 V hv)
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul] at hm
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity))
  unfold mass c
  exact le_of_eq (by ring)

run_cmd do
  for result in #[``exterior_cost] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
