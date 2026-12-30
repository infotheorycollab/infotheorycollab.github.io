import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ConditionalTransportComparison
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.GenieKL

/-! Simulating the weaker observation by scaling and adding independent Gaussian noise. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
open MimoIcConstantDof

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

theorem forwarded_via_simulator (γ ε : Measure E) [IsProbabilityMeasure γ] [IsProbabilityMeasure ε]
    (cost : E → E → ℝ≥0∞) (hT : ConditionalTransport γ cost)
    (A B R : E → E → E) (ha : Measurable (Function.uncurry A))
    (hb : Measurable (Function.uncurry B)) (hr : Measurable (Function.uncurry R)) (w : ℝ≥0∞)
    (hsim : ∀ x, (γ.prod ε).map (fun p ↦ R (A x p.1) p.2) = γ.map (B x))
    (hcost : ∀ x n g, w * klDiv (ε.map (R (A x g))) (ε.map (R (A x n))) ≤ cost n g)
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x n z : Ω → E) (v : Ω → V) (hx : Measurable x) (hn : Measurable n)
    (hz : Measurable z) (hv : Measurable v) (hN : μ.map n = γ) (hind : IndepFun n x μ)
    (hZ : μ.map z = γ) (hfresh : IndepFun z (fun p ↦ (x p, n p, v p)) μ) :
    w * conditionalMutualInformation μ x (fun p ↦ B (x p) (z p)) v ≤
      w * conditionalMutualInformation μ x (fun p ↦ A (x p) (n p)) v +
      conditionalMutualInformation μ v n x := by
  let Q := (Kernel.id ×ₖ Kernel.const E ε).map (Function.uncurry R)
  have : IsMarkovKernel Q := Kernel.IsMarkovKernel.map _ hr
  have hQ (t) : Q t = ε.map (R t) := by
    unfold Q
    rw [Kernel.map_apply _ hr, Kernel.prod_apply, Kernel.id_apply,
      Kernel.const_apply, Measure.dirac_prod, Measure.map_map hr
        (show Measurable (Prod.mk t : E → E × E) from measurable_prodMk_left)]
    rfl
  refine conditional_transport_bound γ A B ha hb w ?_ μ x n z v hx hn hz hv hN hind hZ hfresh
  intro P hP
  refine transport_fiber_bound γ cost hT A B ha Q w ?_ ?_ P
  · intro ρ hρ
    refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
    have hm : Measurable (fun p : (E × E) × E ↦ g (p.1.1,p.2)) := by fun_prop
    have hB : Measurable (fun p : E × E ↦ (p.1,B p.1 p.2)) := measurable_fst.prodMk hb
    unfold observationLaw
    rw [lintegral_map hg (by fun_prop), Measure.lintegral_compProd hm,
      lintegral_prod _ hm.lintegral_kernel_prod_right'.aemeasurable, lintegral_map hg hB]
    erw [lintegral_prod _ (hg.comp hB).aemeasurable]
    apply lintegral_congr
    intro u
    have hu : Measurable (fun y ↦ g (u,y)) := hg.comp measurable_prodMk_left
    have hR : Measurable (fun p : E × E ↦ R (A u p.1) p.2) :=
      hr.comp (((ha.comp measurable_prodMk_left).comp measurable_fst).prodMk measurable_snd)
    have hU : Measurable (B u) := hb.comp measurable_prodMk_left
    have h := congrArg (fun L : Measure E ↦ ∫⁻ y, g (u,y) ∂L) (hsim u)
    erw [lintegral_map hu hR, lintegral_map hu hU, lintegral_prod _ (hu.comp hR).aemeasurable] at h
    refine Eq.trans ?_ h
    apply lintegral_congr
    intro t
    change (∫⁻ y, g (u,y) ∂Q (A u t)) = _
    rw [hQ, lintegral_map hu (show Measurable (R (A u t)) from hr.comp measurable_prodMk_left)]
    rfl
  · intro u r s
    rw [hQ,hQ]
    exact hcost u r s

def residualVariance (a : ℝ) : ℝ≥0 := (1 - 1 / a ^ 2).toNNReal

theorem residual_pos {a : ℝ} (ha : 1 < a) : 0 < residualVariance a := by
  have h : 1 < a ^ 2 := by nlinarith
  apply Real.toNNReal_pos.mpr
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < a ^ 2)).mpr h)

theorem scalar_fresh_law {a : ℝ} (ha : 1 < a) (x : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 (residualVariance a))).map
      (fun p ↦ (a * x + p.1) / a + p.2) = (gaussianReal 0 1).map (fun z ↦ x + z) := by
  let v := residualVariance a
  let r : ℝ≥0 := 1 / NNReal.mk (a ^ 2) (sq_nonneg _)
  have hV : r + v = 1 := by
    ext
    simp only [r,v,residualVariance, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_mk, Real.coe_toNNReal _ (Real.toNNReal_pos.mp (residual_pos ha)).le]
    ring
  have hDiv : (gaussianReal 0 1).map (fun z ↦ (a*x + z) / a) = gaussianReal x r := by
    have heq : (fun z ↦ (a*x + z) / a) = (fun z ↦ z / a) ∘ (fun z ↦ a*x + z) := rfl
    rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_add,
      gaussianReal_map_div_const, zero_add, mul_div_cancel_left₀ _ (show a ≠ 0 by linarith)]
  have h := gaussianReal_conv_gaussianReal (m₁ := x) (m₂ := 0) (v₁ := r) (v₂ := v)
  unfold Measure.conv at h
  rw [hV, add_zero, ← hDiv] at h
  rw [gaussianReal_map_const_add, zero_add, ← h]
  have H : Measurable (fun z : ℝ ↦ (a*x + z) / a) := by fun_prop
  rw [← Measure.map_id (μ := gaussianReal 0 v), Measure.map_prod_map _ _ H measurable_id,
    Measure.map_map (by fun_prop) (H.prodMap measurable_id)]
  rw [Measure.map_id]; rfl

theorem scalar_simulator_cost {a b : ℝ} (ha : 1 < a) (hb : a ≤ b) (x n g : ℝ) :
    ENNReal.ofReal (a^2 - 1) *
      klDiv ((gaussianReal 0 (residualVariance b)).map (fun z ↦ (b*x + g) / b + z))
        ((gaussianReal 0 (residualVariance b)).map (fun z ↦ (b*x + n) / b + z)) ≤
      ENNReal.ofReal ((n-g)^2 / 2) := by
  have hv := residual_pos (ha.trans_le hb)
  have hA : 0 < a^2 - 1 := by nlinarith
  have hB : 0 < b^2 - 1 := by nlinarith
  have hV : (residualVariance b : ℝ) = 1 - 1 / b^2 :=
    Real.coe_toNNReal _ (Real.toNNReal_pos.mp hv).le
  rw [gaussianReal_map_const_add, gaussianReal_map_const_add, zero_add, zero_add,
    CascadeRateDistortion.cascade_gaussian_scalar_kl _ _ hv hv, div_self (by exact_mod_cast hv.ne'),
    Real.log_one, zero_add, ← ENNReal.ofReal_mul hA.le]
  apply ENNReal.ofReal_le_ofReal
  have h0 : b ≠ 0 := by linarith
  rw [hV, show 1 - 1 / b^2 = (b^2-1) / b^2 by field_simp]
  field_simp
  nlinarith only [mul_nonneg (show 0 ≤ b^2-a^2 by nlinarith) (sq_nonneg (n-g))]

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
