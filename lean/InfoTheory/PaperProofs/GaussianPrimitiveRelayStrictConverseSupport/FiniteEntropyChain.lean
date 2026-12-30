import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.Model

/-! Chain rule for finite conditional entropies with a general observation space. -/

open MeasureTheory Real
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Conditional entropy can be evaluated using any measurable posterior version. -/
theorem condEnt_eq_log_of_isPost {Ω O ι : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ι} {Y : Ω → O} {R : ι → O → ℝ}
    (hW : Measurable W) (hY : Measurable Y) (hR : IsPost μ W Y R) :
    condEnt μ W Y = -∫ ω, Real.log (R (W ω) (Y ω)) ∂μ := by
  have hP := isPost_post (μ := μ) hW hY
  exact le_antisymm
    (hP.gibbs_on_support hW hY hR.meas hR.nonneg (fun y => (hR.sum_one y).le)
      (hR.pos_ae hW hY) (hR.integrable_log hW hY))
    (hR.gibbs_on_support hW hY hP.meas hP.nonneg (fun y => (hP.sum_one y).le)
      (hP.pos_ae hW hY) (hP.integrable_log hW hY))

/-- The posterior of a finite pair factors through the first label and the posterior
of the second label with the first available as side information. -/
private theorem isPost_finite_pair {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M K : ℕ} [NeZero M] [NeZero K]
    {W : Ω → Fin M} {J : Ω → Fin K} {Y : Ω → O}
    (hW : Measurable W) (hJ : Measurable J) (hY : Measurable Y) :
    IsPost μ (fun ω => (W ω, J ω)) Y
      (fun p y => post μ W Y p.1 y * post μ J (fun ω => (W ω, Y ω)) p.2 (p.1, y)) := by
  let P := post μ W Y
  let Q := post μ J (fun ω => (W ω, Y ω))
  have hP := isPost_post (μ := μ) hW hY
  have hQ := isPost_post (μ := μ) hJ (hW.prodMk hY)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    exact (hP.meas p.1).mul ((hQ.meas p.2).comp ((measurable_const (a := p.1)).prodMk measurable_id))
  · intro p y
    exact mul_nonneg (hP.nonneg p.1 y) (hQ.nonneg p.2 (p.1, y))
  · intro y
    change (∑ p : Fin M × Fin K, P p.1 y * Q p.2 (p.1, y)) = 1
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ w, P w y := by
        refine Finset.sum_congr rfl fun w _ => ?_
        change (∑ j : Fin K, P w y * Q j (w, y)) = P w y
        have hQ1 : ∑ j, Q j (w, y) = 1 := hQ.sum_one (w, y)
        rw [← Finset.mul_sum, hQ1, mul_one]
      _ = 1 := hP.sum_one y
  · intro F hF
    let A (w : Fin M) (y : O) := ∑ j : Fin K, ENNReal.ofReal (Q j (w, y)) * F (w, j) y
    have hA (w : Fin M) : Measurable (A w) :=
      Finset.measurable_sum _ fun j _ =>
        ((hQ.meas j).comp ((measurable_const (a := w)).prodMk measurable_id)).ennreal_ofReal.mul (hF (w, j))
    have hF' (j : Fin K) : Measurable (fun p : Fin M × O => F (p.1, j) p.2) :=
      measurable_from_prod_countable_right (f := fun p : Fin M × O => F (p.1, j) p.2) fun w => hF (w, j)
    calc
      ∫⁻ ω, F (W ω, J ω) (Y ω) ∂μ = ∫⁻ ω, A (W ω) (Y ω) ∂μ :=
        hQ.disint (fun j p => F (p.1, j) p.2) hF'
      _ = ∫⁻ ω, ∑ w : Fin M, ENNReal.ofReal (P w (Y ω)) * A w (Y ω) ∂μ := hP.disint A hA
      _ = _ := by
        refine lintegral_congr fun ω => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w _ => ?_
        unfold A
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [ENNReal.ofReal_mul (hP.nonneg w (Y ω)), mul_assoc]

/-- Chain rule for the conditional entropy of two finite labels. -/
theorem condEnt_finite_pair {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M K : ℕ} [NeZero M] [NeZero K]
    {W : Ω → Fin M} {J : Ω → Fin K} {Y : Ω → O}
    (hW : Measurable W) (hJ : Measurable J) (hY : Measurable Y) :
    condEnt μ (fun ω => (W ω, J ω)) Y =
      condEnt μ W Y + condEnt μ J (fun ω => (W ω, Y ω)) := by
  let P := post μ W Y
  let Q := post μ J (fun ω => (W ω, Y ω))
  have hP := isPost_post (μ := μ) hW hY
  have hQ := isPost_post (μ := μ) hJ (hW.prodMk hY)
  rw [condEnt_eq_log_of_isPost (hW.prodMk hJ) hY (isPost_finite_pair (μ := μ) hW hJ hY)]
  have hLog : (fun ω => Real.log (P (W ω) (Y ω) * Q (J ω) (W ω, Y ω))) =ᵐ[μ]
      fun ω => Real.log (P (W ω) (Y ω)) + Real.log (Q (J ω) (W ω, Y ω)) := by
    filter_upwards [hP.pos_ae hW hY, hQ.pos_ae hJ (hW.prodMk hY)] with ω hp hq
    exact Real.log_mul hp.ne' hq.ne'
  change -∫ ω, Real.log (P (W ω) (Y ω) * Q (J ω) (W ω, Y ω)) ∂μ = _
  rw [integral_congr_ae hLog, integral_add (hP.integrable_log hW hY) (hQ.integrable_log hJ (hW.prodMk hY))]
  unfold condEnt
  ring

/-- Relabeling a finite random variable by a bijection preserves conditional entropy. -/
theorem condEnt_equiv_finite {Ω O ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ι} {Y : Ω → O}
    (hW : Measurable W) (hY : Measurable Y) (e : ι ≃ κ) :
    condEnt μ (e ∘ W) Y = condEnt μ W Y := by
  let P := post μ W Y
  have hP := isPost_post (μ := μ) hW hY
  have hQ : IsPost μ (e ∘ W) Y (fun j y => P (e.symm j) y) := by
    refine ⟨fun j => hP.meas (e.symm j), fun j => hP.nonneg (e.symm j), ?_, ?_⟩
    · intro y
      rw [← e.sum_comp (fun j => P (e.symm j) y)]
      simp only [Equiv.symm_apply_apply]
      exact hP.sum_one y
    · intro F hF
      calc
        ∫⁻ ω, F ((e ∘ W) ω) (Y ω) ∂μ =
            ∫⁻ ω, ∑ w, ENNReal.ofReal (P w (Y ω)) * F (e w) (Y ω) ∂μ :=
          hP.disint (fun w y => F (e w) y) (fun w => hF (e w))
        _ = _ := by
          refine lintegral_congr fun ω => ?_
          rw [← e.sum_comp (fun j => ENNReal.ofReal (P (e.symm j) (Y ω)) * F j (Y ω))]
          simp only [Equiv.symm_apply_apply]
  rw [condEnt_eq_log_of_isPost ((measurable_of_finite e).comp hW) hY hQ]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, P, condEnt]

/-- Conditional mutual information is symmetric in two finite labels. -/
theorem cmi_finite_symmetric {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M K : ℕ} [NeZero M] [NeZero K]
    {W : Ω → Fin M} {J : Ω → Fin K} {Y : Ω → O}
    (hW : Measurable W) (hJ : Measurable J) (hY : Measurable Y) :
    cmi μ W J Y = cmi μ J W Y := by
  have hWJ := condEnt_finite_pair (μ := μ) hW hJ hY
  have hJW := condEnt_finite_pair (μ := μ) hJ hW hY
  have hSwap : condEnt μ (fun ω => (J ω, W ω)) Y = condEnt μ (fun ω => (W ω, J ω)) Y :=
    condEnt_equiv_finite (μ := μ) (hW.prodMk hJ) hY (Equiv.prodComm (Fin M) (Fin K))
  unfold cmi
  linarith

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
