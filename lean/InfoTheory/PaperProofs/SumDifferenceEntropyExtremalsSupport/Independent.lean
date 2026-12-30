import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Coupling
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem prod_couples (P : GroupPMF G) : Couples P (P.prod P) := by
  have h (z : G) : ∑' x : G × G, (if x.1 = z then P.pmf x.1 * P.pmf x.2 else 0) =
      P.pmf z := by
    let f := fun x : G × G => if x.1 = z then P.pmf x.1*P.pmf x.2 else 0
    have hs : Summable f := by
      apply Summable.of_nonneg_of_le _ _ (P.prod P).summable
      · intro x; unfold f; split
        · exact mul_nonneg (P.nonneg _) (P.nonneg _)
        · exact le_rfl
      intro x
      unfold f
      split
      · exact le_rfl
      exact (P.prod P).nonneg _
    change ∑' x, f x = P.pmf z
    rw [hs.tsum_prod,tsum_eq_single z]
    · simp [f,tsum_mul_left,P.tsum_one]
    intro x hx
    simp [f,hx]
  constructor
  · apply GroupPMF.ext
    exact h
  apply GroupPMF.ext
  intro z
  simp only [GroupPMF.map,prod]
  rw [← (Equiv.prodComm G G).tsum_eq]
  simpa only [Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,mul_comm] using h z

theorem full_nonempty (P : GroupPMF G) (s : Bool) : (fullRates P s).Nonempty :=
  ⟨_,P.prod P,prod_couples P,rfl⟩

theorem full_bound {A : Finset G} (ha : A.Nonempty) {P : GroupPMF G}
    (hp : P.support ⊆ (A : Set G)) (s : Bool) :
    ∀ r ∈ fullRates P s, r ≤ log ((A ×ˢ A).image (label (!s))).card - P.entropy := by
  rintro _ ⟨W,hw,rfl⟩
  exact sub_le_sub (entropy_card ((ha.product ha).image _)
    (map_supp (couple_support hw hp) _)) le_rfl

open Lean in
run_cmd do
  for n in #[``prod_couples, ``full_nonempty, ``full_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
