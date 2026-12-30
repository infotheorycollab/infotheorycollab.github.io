import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.PlaneBump

/-! Completing the square integrates every product of equal-variance
planar Gaussian bumps, with all gain dependence in a single exponential. -/

open MeasureTheory Finset

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {ι : Type} [Fintype ι]

def planeMean {K : Type} [Field K] (b : ι → Fin 2 → K) (j : Fin 2) :=
  (∑ i, b i j) / Fintype.card ι

def planeScatter {K : Type} [Field K] (b : ι → Fin 2 → K) :=
  ∑ i, ((b i 0 - planeMean b 0)^2 + (b i 1 - planeMean b 1)^2)

theorem planeScatter_nonneg (b : ι → Fin 2 → ℝ) : 0 ≤ planeScatter b :=
  sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem planeScatter_rat (b : ι → Fin 2 → ℚ) :
    ((planeScatter b : ℚ) : ℝ) = planeScatter (fun i j => (b i j : ℝ)) := by
  unfold planeScatter planeMean
  push_cast
  rfl

private theorem plane_scatter_identity [Nonempty ι] (b : ι → Fin 2 → ℝ)
    (y t : ℝ) (j : Fin 2) :
    ∑ i, (y - t * b i j)^2 =
      (Fintype.card ι:ℝ)*(y - t * planeMean b j)^2 +
      t^2 * ∑ i, (b i j - planeMean b j)^2 := by
  let m := planeMean b j
  have hm : ∑ i, (b i j - m) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    unfold m planeMean
    rw [mul_div_cancel₀ _ (by positivity),sub_self]
  have he (i) : (y - t*b i j)^2 =
      (y-t*m)^2 - 2*t*(y-t*m)*(b i j-m) + t^2*(b i j-m)^2 := by ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,hm,mul_zero,sub_zero,← mul_sum]

theorem plane_product_bump [Nonempty ι] (b : ι → Fin 2 → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (y : Fin 2 → ℝ) :
    (∏ i, fadingPlaneBump 1 (Real.sqrt s • b i) y) =
      Real.exp (-s*planeScatter b) *
        fadingPlaneBump (Fintype.card ι) (Real.sqrt s • planeMean b) y := by
  unfold fadingPlaneBump planeScatter
  simp only [Pi.smul_apply,smul_eq_mul,neg_one_mul,← Real.exp_sum,sum_neg_distrib,
    sum_add_distrib,plane_scatter_identity,Real.sq_sqrt hs]
  rw [← Real.exp_add]
  congr 1
  ring

theorem plane_product_integral [Nonempty ι] (b : ι → Fin 2 → ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun y => ∏ i, fadingPlaneBump 1 (Real.sqrt s • b i) y) ∧
    (∫ y, ∏ i, fadingPlaneBump 1 (Real.sqrt s • b i) y) =
      Real.exp (-s*planeScatter b) * (Real.pi/Fintype.card ι) := by
  simp_rw [plane_product_bump b hs]
  obtain ⟨hi,h⟩ := fadingPlaneBump_integral (show 0 < (Fintype.card ι:ℝ) by positivity)
    (Real.sqrt s • planeMean b)
  exact ⟨hi.const_mul _,by rw [integral_const_mul,h]⟩

open Lean in
run_cmd do
  for decl in [``planeMean,``planeScatter,``planeScatter_nonneg,``planeScatter_rat,
      ``plane_product_bump,``plane_product_integral] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
