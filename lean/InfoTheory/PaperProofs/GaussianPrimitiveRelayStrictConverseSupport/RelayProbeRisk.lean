import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeJoint

/-! The finite relay state permits independent estimation on each conditional probe law. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private theorem measurable_probeRisk {F : Type*} [MeasurableSpace F] {n : ℕ}
    {est : F × V n → V n} (he : Measurable est) :
    Measurable (fun p : F × V n × V n => nsq (p.2.1 - est (p.1, p.2.2))) := by
  have hp : Measurable (fun p : F × V n × V n => (p.1, p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  exact measurable_nsq.comp ((measurable_fst.comp measurable_snd).sub (he.comp hp))

private theorem awgnJoint_fst {n : ℕ} (μ : Measure (V n)) (t : ℝ) :
    (awgnJoint μ t).map Prod.fst = μ := by
  have h : Measurable (fun p : V n × V n => (p.1, Real.sqrt t • p.1 + p.2)) :=
    measurable_fst.prodMk (((measurable_const (a := Real.sqrt t)).smul measurable_fst).add measurable_snd)
  rw [awgnJoint, Measure.map_map measurable_fst h]
  change (μ.prod (gam n 1)).map Prod.fst = μ
  simp [Measure.map_fst_prod]

/-- The optimum probe risk given a finite state is the weighted average of the fibrewise
AWGN estimation risks. The integrable-risk domain is preserved when the fibre estimators
are pasted together. -/
theorem probeRisk_eq_integral_awgnMMSE {F : Type*} [MeasurableSpace F]
    [Finite F] [MeasurableSingletonClass F] {n : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n × V n)) [IsMarkovKernel κ]
    (μ : F → Measure (V n)) (t : ℝ)
    (hκ : ∀ f, κ f = awgnJoint (μ f) t)
    (hSq : ∀ f, Integrable (nsq : V n → ℝ) (μ f)) :
    sInf {e : ℝ | ∃ est : F × V n → V n, Measurable est ∧
      Integrable (fun p => nsq (p.2.1 - est (p.1, p.2.2))) (ρ ⊗ₘ κ) ∧
      e = ∫ p, nsq (p.2.1 - est (p.1, p.2.2)) ∂(ρ ⊗ₘ κ)} =
      ∫ f, awgnMMSE (μ f) t ∂ρ := by
  let Risk : Set ℝ := {e : ℝ | ∃ est : F × V n → V n, Measurable est ∧
      Integrable (fun p => nsq (p.2.1 - est (p.1, p.2.2))) (ρ ⊗ₘ κ) ∧
      e = ∫ p, nsq (p.2.1 - est (p.1, p.2.2)) ∂(ρ ⊗ₘ κ)}
  let FibreRisk (f : F) : Set ℝ := {e : ℝ | ∃ est : V n → V n, Measurable est ∧
    Integrable (fun p => nsq (p.1 - est p.2)) (κ f) ∧
    e = ∫ p, nsq (p.1 - est p.2) ∂(κ f)}
  have hInf (f : F) : sInf (FibreRisk f) = awgnMMSE (μ f) t := by
    simp only [FibreRisk, awgnMMSE, hκ]
  have hFibre (f : F) : (FibreRisk f).Nonempty := by
    have h : Integrable (fun p : V n × V n => nsq p.1) (κ f) := by
      apply (integrable_map_measure measurable_nsq.aestronglyMeasurable measurable_fst.aemeasurable).1
      simpa only [hκ, awgnJoint_fst] using hSq f
    exact ⟨_, (fun _ => 0), measurable_const, by simpa using h, rfl⟩
  have hFibreBdd (f : F) : BddBelow (FibreRisk f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, _, rfl⟩
    exact integral_nonneg fun _ => nsq_nonneg _
  have hBdd : BddBelow Risk := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, _, rfl⟩
    exact integral_nonneg fun _ => nsq_nonneg _
  have hApprox (ε : ℝ) (hε : 0 < ε) :
      ∃ e ∈ Risk, e ≤ (∫ f, awgnMMSE (μ f) t ∂ρ) + ε := by
    have hChoice (f : F) : ∃ est : V n → V n, Measurable est ∧
        Integrable (fun p => nsq (p.1 - est p.2)) (κ f) ∧
        (∫ p, nsq (p.1 - est p.2) ∂(κ f)) < awgnMMSE (μ f) t + ε := by
      obtain ⟨_, ⟨est, hEst, hInt, rfl⟩, hLt⟩ :=
        exists_lt_of_csInf_lt (hFibre f) (show sInf (FibreRisk f) < awgnMMSE (μ f) t + ε by
          rw [hInf]
          exact lt_add_of_pos_right _ hε)
      exact ⟨est, hEst, hInt, hLt⟩
    choose est hEst hInt hLt using hChoice
    let g (p : F × V n) := est p.1 p.2
    have hg : Measurable g := measurable_from_prod_countable_right (f := g) fun f => hEst f
    let cost (p : F × V n × V n) := nsq (p.2.1 - g (p.1, p.2.2))
    have hCost : Integrable cost (ρ ⊗ₘ κ) :=
      (Measure.integrable_compProd_iff (measurable_probeRisk hg).aestronglyMeasurable).2
        ⟨ae_of_all _ fun f => hInt f, Integrable.of_finite⟩
    refine ⟨∫ p, cost p ∂(ρ ⊗ₘ κ), ⟨g, hg, hCost, rfl⟩, ?_⟩
    have hConst : (∫ _ : F, ε ∂ρ) = ε := by simp
    rw [Measure.integral_compProd hCost, ← hConst,
      ← integral_add (Integrable.of_finite (f := fun f => awgnMMSE (μ f) t)) (integrable_const ε)]
    exact integral_mono Integrable.of_finite Integrable.of_finite fun f => (hLt f).le
  change sInf Risk = _
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨e, he, hle⟩ := hApprox ε hε
    exact (csInf_le hBdd he).trans hle
  · obtain ⟨e, he, _⟩ := hApprox 1 zero_lt_one
    refine le_csInf ⟨e, he⟩ ?_
    rintro _ ⟨est, hEst, hCost, rfl⟩
    rw [Measure.integral_compProd hCost]
    refine integral_mono_ae Integrable.of_finite Integrable.of_finite ?_
    filter_upwards [(Measure.integrable_compProd_iff (measurable_probeRisk hEst).aestronglyMeasurable).1 hCost
      |>.1] with f hf
    rw [← hInf]
    exact csInf_le (hFibreBdd f)
      ⟨fun a => est (f, a), hEst.comp measurable_prodMk_left, hf, rfl⟩

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
