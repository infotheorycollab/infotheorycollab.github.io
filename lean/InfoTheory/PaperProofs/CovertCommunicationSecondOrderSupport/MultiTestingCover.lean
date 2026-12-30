import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingBoundary
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenKLBudget

/-! Common deterministic acceptance constraint for total variation and
both fixed-false-alarm conventions. -/
open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

open Finset
open scoped Classical
variable {Ω : Type*} [Fintype Ω]

def multiChance (P : ProbDist Ω) (A : Set Ω) := ∑ x, if x ∈ A then P.pmf x else 0

theorem multiChance_bound (P : ProbDist Ω) (A : Set Ω) :
    0 ≤ multiChance P A ∧ multiChance P A ≤ 1 := by
  unfold multiChance
  constructor
  · refine sum_nonneg fun i _ => ?_
    split <;> first | exact P.nonneg _ | exact le_rfl
  · rw [← P.sum_one]
    refine sum_le_sum fun i _ => ?_
    split <;> first | exact P.nonneg _ | exact le_rfl

theorem multiChance_mono (P : ProbDist Ω) {A B : Set Ω} (h : A ⊆ B) :
    multiChance P A ≤ multiChance P B := by
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx,ite_eq_left (h hx)]
  rw [ite_eq_right hx]
  split <;> first | exact P.nonneg _ | exact le_rfl

def multiTestingCover (N R : ProbDist Ω) (t s : ℝ) : Prop :=
  ∀ A : Set Ω, stdNormalCDF t ≤ multiChance N A → stdNormalCDF (t-s) ≤ multiChance R A

theorem multiTestingCover_tv (N R : ProbDist Ω) (s : ℝ)
    (htv : finiteTV R.pmf N.pmf ≤ 2*stdNormalCDF (s/2)-1) :
    multiTestingCover N R (s/2) s := by
  intro A hA
  have h : multiChance N A - multiChance R A ≤ finiteTV R.pmf N.pmf := by
    rw [multiChance,multiChance,← sum_sub_distrib,finiteTV_eq_null_shortfall]
    refine sum_le_sum fun i _ => ?_
    split <;> simp
  rw [show s/2-s = -(s/2) by ring,
    show stdNormalCDF (-(s/2)) = 1-stdNormalCDF (s/2) from normalCDF_neg _]
  linarith

theorem multiTestingCover_md (N R : ProbDist Ω) {α : ℝ} (hα : 0 < α) (hα' : α < 1)
    (s : ℝ) (hmd : stdNormalCDF (gaussQinv α-s) ≤ betaAlpha α N.pmf R.pmf) :
    multiTestingCover N R (gaussQinv α) s := by
  intro A hA
  apply hmd.trans
  unfold betaAlpha
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨T, _, rfl⟩
    exact sum_nonneg fun y _ => by split_ifs <;> simp [R.nonneg y]
  refine ⟨fun y => decide (y ∈ A), ?_, ?_⟩
  · simp only [decide_eq_true_eq]
    have h : (∑ y, if y ∈ A then 0 else N.pmf y) + multiChance N A = 1 := by
      rw [multiChance,← sum_add_distrib,← N.sum_one]
      exact sum_congr rfl fun _ _ => by split <;> simp
    have hc : stdNormalCDF (gaussQinv α) = 1-α := gaussQinv_cdf hα hα'
    linarith
  · simp only [multiChance,decide_eq_true_eq]

theorem multiChance_mixture {I Z A : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z] [Fintype A] [Nonempty A]
    {n : ℕ} (Q : Option I → ProbDist Z) (X : A → Fin n → Option I)
    (B : Set (Fin n → Z)) :
    multiChance (multiWardenMixture Q X) B =
      finiteMean ProbDist.uniform (fun a => multiChance (trueWordLaw (Q ∘ X a)) B) := by
  simpa only [multiChance, finiteMean, mul_ite, mul_one, mul_zero] using
    multiWardenMixture_mean Q X (fun z => if z ∈ B then 1 else 0)

end
open Lean in
run_cmd do
  for decl in [``multiChance_bound,
      ``multiChance_mono,
      ``multiTestingCover_tv,
      ``multiTestingCover_md,
      ``multiChance_mixture] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

