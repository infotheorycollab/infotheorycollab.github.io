import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthPoissonRandomization
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointFull
import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.CountableKL

/-! Endpoint optimality among all two-intensity Poisson inputs. -/

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal unitInterval

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak
open InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

private noncomputable def poissonIntensityLaw (u : ℝ) : Measure ℕ :=
  poissonMeasure u.toNNReal

private instance (u : ℝ) : IsProbabilityMeasure (poissonIntensityLaw u) := by
  unfold poissonIntensityLaw
  infer_instance

private theorem poissonIntensityLaw_real_singleton {u : ℝ} (hu : 0 ≤ u) (y : ℕ) :
    (poissonIntensityLaw u).real {y} = poissonPmf u y := by
  simp only [poissonIntensityLaw, poissonMeasure_real_singleton, Real.coe_toNNReal _ hu, poissonPmf]

private noncomputable def poissonBinaryLaw (lo A p : ℝ) : Measure ℕ :=
  ENNReal.ofReal (1 - p) • poissonIntensityLaw lo + ENNReal.ofReal p • poissonIntensityLaw (lo + A)

private instance (lo A p : ℝ) : IsFiniteMeasure (poissonBinaryLaw lo A p) := by
  unfold poissonBinaryLaw
  have := (poissonIntensityLaw lo).smul_finite
    (c := ENNReal.ofReal (1 - p)) ENNReal.ofReal_ne_top
  have := (poissonIntensityLaw (lo + A)).smul_finite
    (c := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  infer_instance

private theorem poissonBinaryLaw_real_singleton {lo A p : ℝ} (hlo : 0 ≤ lo) (hA : 0 ≤ A)
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (y : ℕ) :
    (poissonBinaryLaw lo A p).real {y} = twoPointQ lo A p y := by
  unfold poissonBinaryLaw twoPointQ
  rw [measureReal_add_apply
    (by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp only [Measure.real_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁)]
  exact congrArg₂ (· + ·)
    (congrArg ((1 - p) * ·) (poissonIntensityLaw_real_singleton hlo y))
    (congrArg (p * ·) (poissonIntensityLaw_real_singleton (add_nonneg hlo hA) y))

private theorem klDiv_poissonIntensityLaw_binary {lo A p u : ℝ}
    (hlo : 0 < lo) (hA : 0 < A) (hp : 0 < p) (hp₁ : p < 1) (hu : lo ≤ u) :
    klDiv (poissonIntensityLaw u) (poissonBinaryLaw lo A p) =
      ENNReal.ofReal (poissonKL u (twoPointQ lo A p)) := by
  have hq (y : ℕ) : 0 < twoPointQ lo A p y := by
    exact add_pos (mul_pos (sub_pos.mpr hp₁) (poissonPmf_pos hlo _))
      (mul_pos hp (poissonPmf_pos (hlo.trans (lt_add_of_pos_right _ hA)) _))
  have hac : poissonIntensityLaw u ≪ poissonBinaryLaw lo A p :=
    ac_of_singleton fun y hy => False.elim <| (hq y).ne' (by
      rw [← poissonBinaryLaw_real_singleton hlo.le hA.le hp.le hp₁.le, Measure.real_def, hy]
      simp)
  let w : ProbDist (Fin 1) := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  have hs := summable_relativeTerm_outputPmf_twoPointQ hlo hA hp hp₁
    (fun _ : Fin 1 => u - lo) (fun _ => sub_nonneg.mpr hu) w
  have hsum : Summable (fun y => relativeTerm (poissonPmf u y) (twoPointQ lo A p y)) := by
    simpa [outputPmf, w] using hs
  rw [klDiv_eq_tsum_klTerm _ _ hac, poissonKL, countableRelativeEntropy,
    ENNReal.ofReal_tsum_of_nonneg (fun y => relativeTerm_nonneg
      (poissonPmf_nonneg (hlo.le.trans hu) y) (hq y)) hsum]
  refine tsum_congr fun y => ?_
  rw [poissonIntensityLaw_real_singleton (hlo.le.trans hu), poissonBinaryLaw_real_singleton hlo.le hA.le hp.le hp₁.le]
  congr 1
  rw [klTerm, relativeTerm, Real.log_div (poissonPmf_pos (hlo.trans_le hu) y).ne' (hq y).ne']
  ring

/-- At a fixed weight, moving the two input locations to the extremes of
the admissible intensity interval can only increase mutual information. -/
theorem poisson_binaryMI_le_endpoints {lo A u V p : ℝ}
    (hlo : 0 < lo) (hA : 0 < A) (hV : 0 < V)
    (hu : lo ≤ u) (hUV : u + V ≤ lo + A) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    binaryMI u V p ≤ binaryMI lo A p := by
  have hu₀ : 0 < u := hlo.trans_le hu
  rcases eq_or_lt_of_le hp with rfl | hp₀
  · rw [binaryMI_zero hu₀ hV, binaryMI_zero hlo hA]
  rcases eq_or_lt_of_le hp₁ with rfl | hp₁
  · rw [binaryMI_one hu₀ hV, binaryMI_one hlo hA]
  have hVA : V ≤ A := by linarith only [hu, hUV]
  let q : I := ⟨V / A, div_nonneg hV.le hA.le, (div_le_iff₀ hA).mpr (by simpa using hVA)⟩
  let c := u - (q : ℝ) * lo
  have hc : 0 ≤ c := by
    have h := mul_le_mul_of_nonneg_right q.2.2 hlo.le
    dsimp only [c]
    linarith only [hu, h]
  let κ := poissonAffineKernel q c.toNNReal
  have hmap (v : ℝ) (hv : 0 ≤ v) :
      κ ∘ₘ poissonIntensityLaw v = poissonIntensityLaw ((q : ℝ) * v + c) := by
    dsimp only [κ, poissonIntensityLaw]
    rw [poissonAffineKernel_comp_poisson]
    congr 1
    ext
    simp only [NNReal.coe_add, NNReal.coe_mul, unitInterval.coe_toNNReal, Real.coe_toNNReal _ hv, Real.coe_toNNReal _ hc,
      Real.coe_toNNReal _ (add_nonneg (mul_nonneg q.2.1 hv) hc)]
    ring
  have hL : κ ∘ₘ poissonIntensityLaw lo = poissonIntensityLaw u := by
    rw [hmap lo hlo.le]
    congr 1
    dsimp only [c]
    ring
  have hR : κ ∘ₘ poissonIntensityLaw (lo + A) = poissonIntensityLaw (u + V) := by
    rw [hmap (lo + A) (by positivity)]
    congr 1
    dsimp only [c, q]
    field_simp [hA.ne'] <;> ring
  have hQ : κ ∘ₘ poissonBinaryLaw lo A p = poissonBinaryLaw u V p := by
    simp only [poissonBinaryLaw, Measure.comp_add, Measure.comp_smul, hL, hR]
  have hkl (v w : ℝ) (hv : lo ≤ v) (hw : u ≤ w)
      (hvw : κ ∘ₘ poissonIntensityLaw v = poissonIntensityLaw w) :
      poissonKL w (twoPointQ u V p) ≤ poissonKL v (twoPointQ lo A p) := by
    have h := klDiv_comp_right_le (poissonIntensityLaw v) (poissonBinaryLaw lo A p) κ
    rw [hvw, hQ, klDiv_poissonIntensityLaw_binary hu₀ hV hp₀ hp₁ hw,
      klDiv_poissonIntensityLaw_binary hlo hA hp₀ hp₁ hv] at h
    have hnonneg : 0 ≤ poissonKL v (twoPointQ lo A p) := tsum_nonneg fun y =>
      relativeTerm_nonneg (poissonPmf_nonneg (hlo.le.trans hv) y)
        (add_pos (mul_pos (sub_pos.mpr hp₁) (poissonPmf_pos hlo _))
          (mul_pos hp₀ (poissonPmf_pos (by positivity) _)))
    have hnonneg' : 0 ≤ poissonKL w (twoPointQ u V p) := tsum_nonneg fun y =>
      relativeTerm_nonneg (poissonPmf_nonneg (hu₀.le.trans hw) y)
        (add_pos (mul_pos (sub_pos.mpr hp₁) (poissonPmf_pos hu₀ _))
          (mul_pos hp₀ (poissonPmf_pos (by positivity) _)))
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal hnonneg', ENNReal.toReal_ofReal hnonneg] at hreal
  have hl := hkl lo u le_rfl le_rfl hL
  have hr := hkl (lo + A) (u + V) (le_add_of_nonneg_right hA.le) (le_add_of_nonneg_right hV.le) hR
  rw [binaryMI_eq_avg_KL hu₀ hV hp₀ hp₁, binaryMI_eq_avg_KL hlo hA hp₀ hp₁]
  exact add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp₁.le))
    (mul_le_mul_of_nonneg_left hr hp₀.le)

run_cmd do
  let result := ``poisson_binaryMI_le_endpoints
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
