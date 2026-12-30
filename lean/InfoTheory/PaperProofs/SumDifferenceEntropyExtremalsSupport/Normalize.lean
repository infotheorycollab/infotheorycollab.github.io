import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.TailLaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

/-- Normalize a subprobability law, defaulting to the origin at zero mass. -/
theorem normalize {f : G → ℝ} {w : ℝ} (hf : ∀ x, 0 ≤ f x) (hs : HasSum f w) :
    ∃ P : GroupPMF G, (∀ x, w * P.pmf x = f x) ∧
      ((∀ x, f (-x) = f x) → reflect P = P) := by
  by_cases h : w = 0
  · refine ⟨dirac 0,fun x => ?_,fun _ => ?_⟩
    · rw [h,zero_mul]
      exact le_antisymm (hf x) ((hs.summable.le_tsum x (fun y _ => hf y)).trans_eq
        (hs.tsum_eq.trans h))
    apply GroupPMF.ext
    intro x
    simp [reflect,dirac]
  have hw : 0 < w := lt_of_le_of_ne (hs.tsum_eq ▸ tsum_nonneg hf : 0 ≤ w) (Ne.symm h)
  let P : GroupPMF G := {
    pmf := fun x => w⁻¹*f x
    nonneg := fun x => mul_nonneg (inv_nonneg.mpr hw.le) (hf x)
    summable := (hs.mul_left _).summable
    tsum_one := (hs.mul_left _).tsum_eq.trans (inv_mul_cancel₀ h) }
  refine ⟨P, fun x => mul_inv_cancel_left₀ h _, fun he => ?_⟩
  apply GroupPMF.ext
  intro x
  simp [P,reflect,he]

theorem finite_component {P Q : GroupPMF α} (t : Weight) (ht : 0 < t.val)
    (h : (mix t P Q).HasFiniteEntropy) : Q.HasFiniteEntropy := by
  have hs : Summable (fun x => t.val * entTerm (Q.pmf x)) := by
    apply Summable.of_nonneg_of_le
      (fun x => mul_nonneg ht.le (entTerm_nonneg (Q.nonneg x) (Q.le_one x))) _ h
    intro x
    exact (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr t.property.2)
      (entTerm_nonneg (P.nonneg x) (P.le_one x)))).trans (ent_mix t P Q x)
  exact (hs.mul_left t.val⁻¹).congr fun x => inv_mul_cancel_left₀ ht.ne' _

open Lean in
run_cmd do
  for n in #[``normalize, ``finite_component] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
