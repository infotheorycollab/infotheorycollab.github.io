import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingConditional

/-! A deterministic norm cutoff deals with unbounded shifts while keeping
the loss in null acceptance explicitly small. -/
open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

open scoped Classical
open scoped InnerProductSpace
variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
  (Q : Option I → ProbDist Z) (H : Submodule ℝ (EuclideanSpace ℝ Z))
  (hG : ∀ z, multiWardenEval (Q none) z ∈ H)
  (u : I → H) (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
  (hI : ∀ t : H, multiWardenCov (Q none) (multiWardenEval (Q none)) t t = ‖t‖^2)
  (d : I → ℝ) (hgeom : ProjectionGeometry u d)
  (g v : H) (hg : ‖g‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪g,v⟫_ℝ = 0)

private theorem chance_moment {Ω : Type*} [Fintype Ω] (P : ProbDist Ω) (Y : Ω → H)
    (a : H) {B : ℝ} (hB : (∑ z, P.pmf z * ‖Y z-a‖^2) ≤ B)
    {r : ℝ} (hr : 0 < r) (A : Set Ω) (h : ∀ z ∈ A, r ≤ ‖Y z-a‖) :
    multiChance P A ≤ B/r^2 := by
  apply (le_div_iff₀ (by positivity : 0 < r^2)).mpr
  rw [multiChance,Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun z _ => ?_) hB
  split
  · next hz => exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (h z hz) _) (P.nonneg _)
  · rw [zero_mul]; exact mul_nonneg (P.nonneg _) (sq_nonneg _)

include hu in
theorem multiTesting_cap :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ), 0 < n → ∀ (r : ℝ), 0 < r →
      ∀ A : Set (Fin n → Z),
        let N := iidDist (Q none) n
        let C := {z : Fin n → Z | ‖multiTestingScore Q H hG z‖ ≤ r}
        multiChance N A - B/r^2 ≤ multiChance N (A ∩ C) ∧
        ∀ x : Fin n → Option I, 2*r ≤ ‖multiWardenShift u x‖ →
          multiChance (trueWordLaw (Q ∘ x)) (A ∩ C) ≤ B/r^2 := by
  obtain ⟨z,_,hm⟩ := multiWarden_moments Q
  let B := ‖multiWardenEval (Q none) z‖^2
  refine ⟨B,sq_nonneg _,?_⟩
  intro n hn r hr A N C
  let Y : (Fin n → Z) → H := multiTestingScore Q H hG
  have hm' (x : Fin n → Option I) :
      ∑ a, (trueWordLaw (Q ∘ x)).pmf a * ‖Y a-multiWardenShift u x‖^2 ≤ B := by
    obtain ⟨he,hb⟩ := hm n hn x
    rw [← he, multiWardenShift_mean Q H u hu hn x] at hb
    exact hb
  constructor
  · have hh : (∑ a, N.pmf a * ‖Y a-0‖^2) ≤ B := by
      have h := hm' (fun _ => none)
      have he : multiWardenShift u (fun _ : Fin n => none) = 0 := by
        simp [multiWardenShift, mix]
      rw [he] at h
      exact h
    have ht := chance_moment H N Y 0 hh hr Cᶜ (fun i hi => by
      rw [sub_zero]; exact (not_le.mp (show ¬ ‖Y i‖ ≤ r from hi)).le)
    apply sub_le_iff_le_add.mpr
    refine le_trans ?_ (add_le_add le_rfl ht)
    rw [multiChance,multiChance,multiChance, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases ha : i ∈ A <;> by_cases hc : i ∈ C <;> simp [ha,hc,N.nonneg i]
  · intro x hx
    apply chance_moment H _ Y _ (hm' x) hr
    intro a ha
    have h : ‖Y a‖ ≤ r := ha.2
    have ht := norm_sub_le (Y a) (Y a - multiWardenShift u x)
    rw [sub_sub_cancel] at ht
    linarith only [h,ht,hx]

end
open Lean in
run_cmd do
  for decl in [``multiTesting_cap] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

