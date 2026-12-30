import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MixtureMoments

/-! An integrable envelope for the square-root error of every Gaussian
mixture. No minimum probability or separation of the centers is needed. -/

open MeasureTheory Finset

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I : Type} [Fintype I]

theorem finitePlaneMixture_range {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (b : I → Fin 2 → ℝ) (s : ℝ) (y : Fin 2 → ℝ) :
    0 ≤ finitePlaneMixture p b s y ∧ finitePlaneMixture p b s y ≤ 1 := by
  unfold finitePlaneMixture
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le
  · refine le_trans (sum_le_sum fun i _ => ?_) hp'.le
    exact mul_le_of_le_one_right (hp i) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))))

noncomputable def finitePlaneEnvelope (b : I → Fin 2 → ℝ) (s : ℝ) (y : Fin 2 → ℝ) :=
  ∑ i, fadingPlaneBump (1/2) (Real.sqrt s • b i) y

theorem finitePlaneEnvelope_bound {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (b : I → Fin 2 → ℝ) (s : ℝ) (y : Fin 2 → ℝ) :
    Real.sqrt (finitePlaneMixture p b s y) ≤ finitePlaneEnvelope b s y := by
  let g := fun i => fadingPlaneBump (1/2) (Real.sqrt s • b i) y
  have hg (i) : 0 ≤ g i := (Real.exp_pos _).le
  have he (i) : fadingPlaneBump 1 (Real.sqrt s • b i) y = (g i)^2 := by
    unfold g fadingPlaneBump
    rw [sq (Real.exp _),← Real.exp_add]
    congr 1
    ring
  apply Real.sqrt_le_iff.mpr
  refine ⟨sum_nonneg (fun i _ => hg i),?_⟩
  calc
    _ ≤ ∑ i, p i * (∑ j, g j)^2 := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
      rw [he]
      exact pow_le_pow_left₀ (hg i)
        (single_le_sum (fun j _ => hg j) (mem_univ i)) _
    _ = _ := by rw [← sum_mul,hp',one_mul];rfl

theorem finitePlaneEnvelope_integral (b : I → Fin 2 → ℝ) (s : ℝ) :
    Integrable (finitePlaneEnvelope b s) ∧
      (∫ y, finitePlaneEnvelope b s y) = 2*Fintype.card I*Real.pi := by
  have hi (i) := fadingPlaneBump_integral (show (0:ℝ)<1/2 by norm_num) (Real.sqrt s • b i)
  refine ⟨integrable_finsetSum _ (fun i _ => (hi i).1),?_⟩
  unfold finitePlaneEnvelope
  rw [integral_finsetSum _ (fun i _ => (hi i).1)]
  simp_rw [fun i => (hi i).2]
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

open Lean in
run_cmd do
  for decl in [``finitePlaneMixture_range,``finitePlaneEnvelope,
      ``finitePlaneEnvelope_bound,``finitePlaneEnvelope_integral] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
