import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingGap

/-! A single deterministic test for every word, with a bounded acceptance
region. Its gain applies uniformly to shifts in the exceptional direction. -/
open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

open scoped InnerProductSpace
variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
  (Q : Option I → ProbDist Z) (H : Submodule ℝ (EuclideanSpace ℝ Z))
  (hG : ∀ z, multiWardenEval (Q none) z ∈ H)
  (u : I → H) (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
  (hI : ∀ t : H, multiWardenCov (Q none) (multiWardenEval (Q none)) t t = ‖t‖^2)
  (d : I → ℝ) (hgeom : ProjectionGeometry u d)
  (g v : H) (hg : ‖g‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪g,v⟫_ℝ = 0)

include hG hu hI hgeom hg hv ho in
theorem multiTesting_event (s t A : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε M D : ℝ, 0 < ε ∧ 0 ≤ D ∧ D ≤ M ∧ M-D*η+4*ε ≤ stdNormalCDF (t-s) ∧
      ∀ᶠ n : ℕ in atTop, ∃ T : Set (Fin n → Z),
        stdNormalCDF t ≤ multiChance (iidDist (Q none) n) T ∧
        ∀ x : Fin n → Option I, s-A/(n:ℝ)^(1/4:ℝ) ≤ ⟪g,multiWardenShift u x⟫_ℝ →
          multiChance (trueWordLaw (Q ∘ x)) T +
          (if δ ≤ |⟪v,multiWardenShift u x⟫_ℝ| then D else 0) ≤ M+2*ε := by
  obtain ⟨l,h,ε,M,D,hl,he,hD,hM,h0,h1,hgap⟩ := multiSplit_gap s t A hδ hη
  obtain ⟨B,hB,hcap⟩ := multiTesting_cap Q H hG u hu
  let r := √(B/ε) + 1
  have hr : 0 < r := by unfold r; positivity
  have hB' : B/r^2 ≤ ε := by
    rw [div_le_iff₀ (by positivity : 0 < r^2),mul_comm,← div_le_iff₀ he]
    exact (Real.sq_sqrt (div_nonneg hB he.le)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by unfold r; linarith) _)
  refine ⟨ε,M,D,he,hD,hM,h1,?_⟩
  filter_upwards [hgap,eventually_gt_atTop 0,multiAccept_uniform Q H hG u hu hI d hgeom
    g v hg hv ho hl (show 0 ≤ 2*r by positivity) he] with n hgap' hn happ
  let E : Set (Fin n → Z) := multiTestingScore Q H hG ⁻¹' multiAccept g v l h
  let C := {z : Fin n → Z | ‖multiTestingScore Q H hG z‖ ≤ r}
  obtain ⟨hnul,hfar⟩ := hcap n hn r hr E
  refine ⟨E ∩ C,?_,?_⟩
  · let x : Fin n → Option I := fun _ => none
    have hx : multiWardenShift u x = 0 := by simp [multiWardenShift,x,mix]
    have hh := happ x (by rw [hx,norm_zero]; positivity)
    dsimp only at hh
    rw [hx,inner_zero_right,inner_zero_right] at hh
    change |multiChance (iidDist (Q none) n) E - multiSplit l h 0 (multiStrip 0)| < ε at hh
    exact le_trans (by linarith only [h0,(abs_lt.mp hh).1,hB']) hnul
  intro x hx
  have hbound : (if δ ≤ |⟪v,multiWardenShift u x⟫_ℝ| then D else 0) ≤ M := by
    split; exacts [hM,hD.trans hM]
  by_cases hf : 2*r ≤ ‖multiWardenShift u x‖
  · have h := (hfar x hf).trans hB'
    exact (add_le_add h hbound).trans (by linarith only [he])
  have h := (abs_lt.mp (happ x (le_of_not_ge hf))).2
  have hlow := hgap' _ ⟪v,multiWardenShift u x⟫_ℝ hx
  have hsub := multiChance_mono (trueWordLaw (Q ∘ x)) (Set.inter_subset_left (s := E) (t := C))
  change multiChance (trueWordLaw (Q ∘ x)) E - _ < ε at h
  linarith only [h,hlow,hsub]

end
open Lean in
run_cmd do
  for decl in [``multiTesting_event] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

