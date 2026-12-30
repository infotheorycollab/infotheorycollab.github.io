import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.ConditionalScore
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.GaussianEpi
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.JointPush
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.RelayAlgebra

/-! # The conditional entropy power inequality in relative-entropy form -/

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Real
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

variable {A : Type*} [MeasurableSpace A] {J : Measure (A × ℝ)} [IsProbabilityMeasure J]

theorem snd_pushLast_corrKernel (hX : J.snd = stdNormal) {a : ℝ} (ha : a ^ 2 < 1) :
    (pushLast (corrKernel a) J).snd = stdNormal := by
  rw [snd_pushLast, hX, corrKernel_comp_stdNormal ha.le]

/-- **Conditional entropy power inequality.** Passing the scalar through the correlation-`a`
channel leaves at most `-(1/2) log (1 - a² + a² e^{-2I})` of the information `I`. -/
theorem klDiv_pushLast_corrKernel_le (hX : J.snd = stdNormal)
    (hkl : klDiv J (J.fst.prod stdNormal) ≠ ∞) {a : ℝ} (ha : a ^ 2 < 1) :
    klDiv (pushLast (corrKernel a) J) ((pushLast (corrKernel a) J).fst.prod stdNormal) ≤
      ENNReal.ofReal (-(1 / 2) * log (outVar a (letterInfo J))) := by
  let δ := letterInfo J
  let w := outVar a δ
  let q := a ^ 2 * exp (-2 * δ) / w
  obtain ⟨hs1, hs2, hs3⟩ := integral_condKernel_sq hX
  obtain ⟨hd1, hd2⟩ := integral_klDiv_condKernel hkl
  have hJ : pushLast (corrKernel a) J = J.fst ⊗ₘ (corrKernel a ∘ₖ J.condKernel) := by
    conv_lhs => rw [← J.disintegrate J.condKernel]
    exact pushLast_compProd _ _ _
  rw [fst_pushLast, hJ, ← Measure.compProd_const, klDiv_common_marginal_eq_lintegral]
  let L : A → ℝ := fun h => (1 / 2) * (a ^ 2 * ((∫ x, x ^ 2 ∂J.condKernel h) - 1)) -
    (1 / 2) * (log w + q * ((∫ x, x ^ 2 ∂J.condKernel h) - 1 -
      2 * (klDiv (J.condKernel h) stdNormal).toReal + 2 * δ))
  have hpt : ∀ᵐ h ∂J.fst, klDiv ((corrKernel a ∘ₖ J.condKernel) h) (Kernel.const A stdNormal h) ≤
      ENNReal.ofReal (L h) ∧ 0 ≤ L h := by
    filter_upwards [hs1, ae_klDiv_condKernel_ne_top hkl] with h h1 h2
    rw [Kernel.comp_apply, Kernel.const_apply]
    rcases eq_or_ne a 0 with rfl | ha0
    · have e1 : corrKernel 0 ∘ₘ J.condKernel h = stdNormal := by
        ext s hs
        rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
        have (x : ℝ) : corrKernel 0 x s = stdNormal s := by
          rw [affineKernel_apply]; simp
        simp [this]
      have e2 : L h = 0 := by simp [L, w, q, outVar]
      rw [e1, klDiv_self, e2]; simp
    · obtain ⟨hk, hepi⟩ := gaussian_epi_klDiv (J.condKernel h) h1 h2 ha0 (by linarith)
      obtain ⟨-, hm⟩ := corrKernel_comp_sq (J.condKernel h) h1 (a := a) ha.le
      have htan := log_outVar_tangent ha δ ((∫ x, x ^ 2 ∂J.condKernel h) - 1 -
        2 * (klDiv (J.condKernel h) stdNormal).toReal)
      have hpos : 0 < a ^ 2 * exp ((∫ x, x ^ 2 ∂J.condKernel h) - 1 -
        2 * (klDiv (J.condKernel h) stdNormal).toReal) + (1 - a ^ 2) := by
        have := exp_pos ((∫ x, x ^ 2 ∂J.condKernel h) - 1 -
          2 * (klDiv (J.condKernel h) stdNormal).toReal)
        have h3 : 0 ≤ a ^ 2 * exp ((∫ x, x ^ 2 ∂J.condKernel h) - 1 -
          2 * (klDiv (J.condKernel h) stdNormal).toReal) := by positivity
        linarith
      have hlog := log_le_log hpos hepi
      rw [log_exp, hm] at hlog
      have hD : (klDiv (corrKernel a ∘ₘ J.condKernel h) stdNormal).toReal ≤ L h := by
        simp only [L, q, w]
        have : log (outVar a δ) = log w := rfl
        linarith
      exact ⟨by rw [← ENNReal.ofReal_toReal hk]; exact ENNReal.ofReal_le_ofReal hD,
        ENNReal.toReal_nonneg.trans hD⟩
  have i1 : Integrable (fun h => (1 / 2) * (a ^ 2 * ((∫ x, x ^ 2 ∂J.condKernel h) - 1))) J.fst :=
    ((hs2.sub (integrable_const _)).const_mul _).const_mul _
  have i2 : Integrable (fun h => (∫ x, x ^ 2 ∂J.condKernel h) - 1 -
      2 * (klDiv (J.condKernel h) stdNormal).toReal + 2 * δ) J.fst :=
    ((hs2.sub (integrable_const _)).sub (hd1.const_mul _)).add (integrable_const _)
  have i3 : Integrable (fun h => (1 / 2) * (log w + q * ((∫ x, x ^ 2 ∂J.condKernel h) - 1 -
      2 * (klDiv (J.condKernel h) stdNormal).toReal + 2 * δ))) J.fst :=
    ((integrable_const _).add (i2.const_mul _)).const_mul _
  have hLi : Integrable L J.fst := i1.sub i3
  have hLv : ∫ h, L h ∂J.fst = -(1 / 2) * log w := by
    have e0 : ∫ h, ((∫ x, x ^ 2 ∂J.condKernel h) - 1) ∂J.fst = 0 := by
      rw [integral_sub hs2 (integrable_const _), hs3]; simp
    have e1 : ∫ h, ((∫ x, x ^ 2 ∂J.condKernel h) - 1 -
        2 * (klDiv (J.condKernel h) stdNormal).toReal + 2 * δ) ∂J.fst = 0 := by
      have f1 := integral_add ((hs2.sub (integrable_const (1 : ℝ))).sub (hd1.const_mul 2))
        (integrable_const (μ := J.fst) (2 * δ))
      have f2 := integral_sub (hs2.sub (integrable_const (1 : ℝ))) (hd1.const_mul 2)
      simp only [Pi.sub_apply] at f1 f2
      rw [f1, f2, e0, integral_const_mul, hd2]; simp [δ]
    have e2 : ∫ h, L h ∂J.fst = _ := integral_sub i1 i3
    rw [e2, integral_const_mul, integral_const_mul, e0, integral_const_mul,
      integral_add (integrable_const _) (i2.const_mul _), integral_const_mul, e1]
    simp
  calc ∫⁻ h, klDiv ((corrKernel a ∘ₖ J.condKernel) h) (Kernel.const A stdNormal h) ∂J.fst
      ≤ ∫⁻ h, ENNReal.ofReal (L h) ∂J.fst := lintegral_mono_ae (hpt.mono fun _ h => h.1)
    _ = ENNReal.ofReal (∫ h, L h ∂J.fst) :=
        (ofReal_integral_eq_lintegral_ofReal hLi (hpt.mono fun _ h => h.2)).symm
    _ = _ := by rw [hLv]

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
