import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Flat
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Tangent
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

variable {A : Finset α} (ha : A.Nonempty)

theorem flat_log (f : α → G) :
    ((flat A ha).map f).entropy =
      (A.card : ℝ)⁻¹ * ∑ x ∈ A, -log (((flat A ha).map f).pmf (f x)) := by
  let P := (flat A ha).map f
  have hs := map_supp (flat_support ha).subset f
  rw [entropy_eq_finset_sum _ (s := A.image f)
    (fun z hz => P.pmf_eq_zero_of_not_mem_support (fun h => hz (hs h))),
    ← flat_expect ha f (fun z => -log (P.pmf z))]
  apply Finset.sum_congr rfl
  intro z _
  rw [entTerm_eq_negMulLog (P.nonneg z)]
  unfold negMulLog
  ring

theorem cross_entropy (f : α → G) (g : G → ℝ)
    (hg : ∀ z ∈ A.image f, 0 < g z)
    (hm : ∑ z ∈ A.image f, g z ≤ 1) :
    ((flat A ha).map f).entropy ≤ (A.card : ℝ)⁻¹ * ∑ x ∈ A, -log (g (f x)) := by
  let P := (flat A ha).map f
  have hs := map_supp (flat_support ha).subset f
  have hz (z) (h : z ∉ A.image f) : P.pmf z = 0 :=
    P.pmf_eq_zero_of_not_mem_support (fun hx => h (hs hx))
  have hu := P.tsum_one
  rw [tsum_eq_sum hz] at hu
  rw [entropy_eq_finset_sum _ hz,← flat_expect ha f (fun z => -log (g z))]
  have h := Finset.sum_le_sum (s := A.image f) (fun z h => tangent (P.nonneg z) (hg z h))
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hu] at h
  change _ ≤ ∑ z ∈ A.image f, P.pmf z * -log (g z)
  simp only [mul_neg,Finset.sum_neg_distrib]
  exact h.trans (by linarith only [hm])

open Lean in
run_cmd do
  for n in #[``flat_log, ``cross_entropy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
