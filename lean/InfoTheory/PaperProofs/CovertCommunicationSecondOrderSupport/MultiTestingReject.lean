import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingThreshold
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiProjectionSurplus

/-! Quantitative test on the pooled warden law. -/
open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe v
open scoped InnerProductSpace
variable {I : Type*} {Z : Type v} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
  (Q : Option I → ProbDist Z) (H : Submodule ℝ (EuclideanSpace ℝ Z))
  (hG : ∀ z, multiWardenEval (Q none) z ∈ H)
  (u : I → H) (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
  (hI : ∀ t : H, multiWardenCov (Q none) (multiWardenEval (Q none)) t t = ‖t‖^2)
  (d : I → ℝ) (hgeom : ProjectionGeometry u d)
  (g : H) (hg : ‖g‖ = 1)

include hG hu hI hgeom hg in
theorem multiTesting_reject {C : ℝ} (hc : 0 < C) (hBE : PetrovIndependentRows.{v} C)
    (s t : ℝ) {A e : ℝ} (ha : 0 ≤ A) (he : 0 < e) :
    ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → Option I) → ℝ,
      (∀ (M K : ℕ) [NeZero M] [NeZero K] (enc : Fin K → Fin M → Fin n → Option I),
        multiTestingCover (iidDist (Q none) n) (multiWardenMixture Q (Function.uncurry enc)) t s →
        finiteMean ProbDist.uniform (fun p : Fin K × Fin M => f (enc p.1 p.2)) ≤ 1 - stdNormalCDF (t-s)) ∧
      ∀ x : Fin n → Option I,
        let q := (n:ℝ)^(1/4:ℝ)
        let m := ⟪g,multiWardenShift u x⟫_ℝ
        0 ≤ f x ∧ (s-A/q ≤ m → 1-stdNormalCDF (t-s) - (A+e+ε)/q ≤ f x) ∧
        (s+e/q ≤ m → 1-stdNormalCDF (t-s) + ε/q ≤ f x) := by
  obtain ⟨ε,hε,ht⟩ := multiTesting_threshold Q H hG u hu hI d hgeom g hg hc hBE s t ha he
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨T,h₁,h₂⟩ := hn
  refine ⟨fun x => 1 - multiChance (trueWordLaw (Q ∘ x)) T,?_,?_⟩
  · intro M K _ _ enc hcover
    have hh := hcover T h₁
    rw [multiChance_mixture] at hh
    simp only [finiteMean,mul_sub,mul_one,Finset.sum_sub_distrib,ProbDist.sum_one]
    exact sub_le_sub_left hh 1
  intro x q m
  refine ⟨sub_nonneg.mpr (multiChance_bound _ _).2,?_,?_⟩
  · intro hx
    linarith only [(h₂ x).1 hx]
  intro hx
  linarith only [(h₂ x).2 hx]

theorem multiTesting_near {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E) (hg : ‖g‖ = 1) (s A e : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ y : E,
      let q := (n:ℝ)^(1/4:ℝ)
      s-A/q ≤ ⟪g,y⟫_ℝ → ‖y - ⟪g,y⟫_ℝ • g‖ < δ/2 →
      (‖y-s • g‖ < δ → s+e/q ≤ ⟪g,y⟫_ℝ) → s+e/q ≤ ⟪g,y⟫_ℝ := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have h : 0 < δ/2 := by positivity
  filter_upwards [((tendsto_const_nhds (x := A)).div_atTop ht).eventually (gt_mem_nhds h),
    ((tendsto_const_nhds (x := e)).div_atTop ht).eventually (gt_mem_nhds h)]
      with n hA he y q hlo hsmall hnear
  by_contra! hf
  apply hf.not_ge
  apply hnear
  have hm : |⟪g,y⟫_ℝ - s| < δ/2 := by rw [abs_lt]; constructor <;> linarith
  have hsplit := norm_sub_le_norm_sub_add_norm_sub y (⟪g,y⟫_ℝ • g) (s • g)
  rw [← sub_smul,norm_smul,hg,mul_one,Real.norm_eq_abs] at hsplit
  exact hsplit.trans_lt (by linarith only [hsmall,hm])


end
open Lean in
run_cmd do
  for decl in [``multiTesting_reject,
      ``multiTesting_near] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

