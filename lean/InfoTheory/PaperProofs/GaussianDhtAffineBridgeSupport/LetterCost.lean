import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.LetterRelay
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.ConditionalEpi

/-! # The single-letter relay for correlations with `a b ≤ 0` -/

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Real
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- `K` can be simulated from a relay independent of the history, at cost `f I`. -/
def HopA (K : Kernel ℝ ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (A : Type) [MeasurableSpace A] (J : Measure (A × ℝ)) [IsProbabilityMeasure J],
    J.snd = stdNormal → klDiv J (J.fst.prod stdNormal) ≠ ∞ →
    ∃ L : Kernel (A × ℝ) ℝ, IsMarkovKernel L ∧
      (J ⊗ₘ L).map (fun q => (q.1.1, q.2)) = J.fst.prod stdNormal ∧
      klDiv (J ⊗ₘ L) (J ⊗ₘ onLast K) ≤ ENNReal.ofReal (f (letterInfo J))

/-- The null output of the correlation-`a` channel can be produced from an independent relay
through `K`, at cost `f I`. -/
def HopB (a : ℝ) (K : Kernel ℝ ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (A : Type) [MeasurableSpace A] (J : Measure (A × ℝ)) [IsProbabilityMeasure J],
    J.snd = stdNormal → klDiv J (J.fst.prod stdNormal) ≠ ∞ →
    ∃ L : Kernel (A × ℝ) ℝ, IsMarkovKernel L ∧
      (pushLast (corrKernel a) J ⊗ₘ L).map (fun q => (q.1.1, q.2)) = J.fst.prod stdNormal ∧
      klDiv ((pushLast (corrKernel a) J ⊗ₘ L).map fun q => ((q.1.1, q.2), q.1.2))
        ((J.fst.prod stdNormal) ⊗ₘ onLast K) ≤ ENNReal.ofReal (f (letterInfo J))

theorem hopA_affine {c β s : ℝ} (hc : c ^ 2 < 1) (hs : 0 < s) (h : 0 ≤ c * β) :
    HopA (affineKernel β s) (hopACost c β s) := by
  intro A _ J _ hX hkl
  exact ⟨scoreKernel J c, inferInstance, map_scoreKernel hkl hc.le,
    (klDiv_scoreKernel_le hX hkl hc hs h).2⟩

theorem hopB_affine {a c δ s : ℝ} (ha : a ^ 2 < 1) (hc : c ^ 2 < 1) (hs : 0 < s)
    (h : 0 ≤ c * δ) : HopB a (affineKernel δ s) (hopBCost a c δ s) := by
  intro A _ J _ hX hkl
  let JY := pushLast (corrKernel a) J
  have hY : JY.snd = stdNormal := snd_pushLast_corrKernel hX ha
  have hf : JY.fst = J.fst := fst_pushLast _ _
  have hle := klDiv_pushLast_corrKernel_le hX hkl ha
  have hklY : klDiv JY (JY.fst.prod stdNormal) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hw := outVar_pos ha (letterInfo J)
  have hI : 0 ≤ letterInfo J := ENNReal.toReal_nonneg
  have hw1 : outVar a (letterInfo J) ≤ 1 := by
    have := outVar_anti a hI
    simpa [outVar] using this
  have hη : letterInfo JY ≤ -(1 / 2) * log (outVar a (letterInfo J)) := by
    have hnn : 0 ≤ -(1 / 2) * log (outVar a (letterInfo J)) := by
      have := log_nonpos hw.le hw1
      linarith
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hnn] at this
  have hexp : √(outVar a (letterInfo J)) ≤ exp (-letterInfo JY) := by
    have e : √(outVar a (letterInfo J)) = exp (log (outVar a (letterInfo J)) / 2) := by
      rw [exp_half, exp_log hw]
    rw [e]; exact exp_le_exp.mpr (by linarith)
  refine ⟨scoreKernel JY c, inferInstance, ?_, ?_⟩
  · rw [← hf]; exact map_scoreKernel hklY hc.le
  · have h1 := klDiv_secondHop_le hY hklY hc hs h
    rw [hf] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 := mul_le_mul_of_nonneg_left hexp (show 0 ≤ c * δ / s by positivity)
    unfold hopBCost
    linarith

/-- For independent null marginals the relay may be the output itself. -/
theorem hopB_id : HopB 0 Kernel.id fun _ => 0 := by
  intro A _ J _ hX hkl
  have h1 : pushLast (corrKernel 0) J = J.fst.prod stdNormal := by
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [pushLast_prod_apply _ _ hs ht, Measure.prod_prod, Measure.fst_apply hs]
    have (p : A × ℝ) : corrKernel 0 p.2 t = stdNormal t := by
      rw [affineKernel_apply]; simp
    simp [this, mul_comm]
  have hm : Measurable (fun p : A × ℝ => p.2) := measurable_snd
  refine ⟨onLast Kernel.id, inferInstance, ?_, ?_⟩
  · refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf (by fun_prop), Measure.lintegral_compProd (by fun_prop), h1]
    refine lintegral_congr fun p => ?_
    rw [Kernel.comap_apply, Kernel.id_apply, lintegral_dirac' _ (by fun_prop)]
  · have h2 : ((pushLast (corrKernel 0) J ⊗ₘ onLast Kernel.id).map
        fun q => ((q.1.1, q.2), q.1.2)) = (J.fst.prod stdNormal) ⊗ₘ onLast Kernel.id := by
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      rw [lintegral_map hf (by fun_prop), Measure.lintegral_compProd (by fun_prop),
        Measure.lintegral_compProd hf, h1]
      refine lintegral_congr fun p => ?_
      rw [Kernel.comap_apply, Kernel.id_apply, lintegral_dirac' _ (by fun_prop),
        lintegral_dirac' _ (by fun_prop)]
    rw [h2, klDiv_self]; simp

/-- Two Gaussian channels in cascade. -/
theorem affineKernel_comp_affineKernel {δ n β s : ℝ} (hs : 0 ≤ s) (hn : 0 ≤ n) :
    affineKernel δ n ∘ₖ affineKernel β s = affineKernel (δ * β) (δ ^ 2 * s + n) := by
  ext1 x
  rw [Kernel.comp_apply, affineKernel_apply β, affineKernel_comp_gaussian _ _ _ hn,
    affineKernel_apply, Real.coe_toNNReal _ hs, mul_assoc]

/-- **The single-letter relay.** For `a b ≤ 0` the alternative channel factors through a relay
whose two simulation costs are bounded by the tangent of the scalar Gaussian functional. -/
theorem exists_letterRelay {a b : ℝ} (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) (hab : a * b ≤ 0) (r : ℝ) :
    ∃ (K₁ K₂ : Kernel ℝ ℝ) (f₁ f₂ : ℝ → ℝ), IsMarkovKernel K₁ ∧ IsMarkovKernel K₂ ∧
      K₂ ∘ₖ K₁ = corrKernel b ∧ HopA K₁ f₁ ∧ HopB a K₂ f₂ ∧ Monotone f₂ ∧
      ∀ I, 0 ≤ I → 0 ≤ f₁ I ∧ 0 ≤ f₂ I ∧
        f₁ I + f₂ I ≤ gaussianHanValue a b (exp (-2 * r)) +
          hanSlope a b (exp (-2 * r)) * (I - r) := by
  have hb1 : 0 < 1 - b ^ 2 := by linarith
  rcases eq_or_lt_of_le hab with h0 | h0
  · rcases mul_eq_zero.mp h0 with rfl | rfl
    · obtain ⟨c, hc, hcb, hv, hsl⟩ := exists_relay_params_left (r := r) hb
      refine ⟨corrKernel b, Kernel.id, hopACost c b (1 - b ^ 2), fun _ => 0, inferInstance,
        inferInstance, Kernel.id_comp _, hopA_affine hc hb1 hcb, hopB_id, monotone_const,
        fun I hI => ⟨hopACost_nonneg hc hb1 hcb hI, le_rfl, ?_⟩⟩
      have h := hopACost_tangent hb1 hcb r I
      rw [hv, hsl] at h; linarith
    · obtain ⟨hv, hsl⟩ := exists_relay_params_right (r := r) ha
      refine ⟨affineKernel 0 1, affineKernel 0 1, hopACost 0 0 1, hopBCost a 0 0 1, inferInstance,
        inferInstance, ?_, hopA_affine (by norm_num) one_pos (by norm_num),
        hopB_affine ha (by norm_num) one_pos (by norm_num),
        hopBCost_mono ha one_pos (by norm_num), fun I hI =>
          ⟨hopACost_nonneg (by norm_num) one_pos (by norm_num) hI,
            hopBCost_nonneg ha (by norm_num) one_pos (by norm_num) hI, ?_⟩⟩
      · rw [affineKernel_comp_affineKernel zero_le_one zero_le_one]
        change _ = affineKernel 0 (1 - 0 ^ 2)
        norm_num
      · have h := hopBCost_tangent (c := 0) (δ := 0) ha one_pos (by norm_num) r I
        rw [hv, hsl] at h
        have h2 : hopACost 0 0 1 I = 0 := by simp [hopACost]
        rw [h2]; linarith
  · obtain ⟨β, s, c₁, δ, n, c₂, hs, hn, hc₁, hc₂, h1, h2, hδβ, hvar, hv, hsl⟩ :=
      exists_relay_params (r := r) ha hb h0
    refine ⟨affineKernel β s, affineKernel δ n, hopACost c₁ β s, hopBCost a c₂ δ n, inferInstance,
      inferInstance, ?_, hopA_affine hc₁ hs h1, hopB_affine ha hc₂ hn h2,
      hopBCost_mono ha hn h2, fun I hI => ⟨hopACost_nonneg hc₁ hs h1 hI,
        hopBCost_nonneg ha hc₂ hn h2 hI, ?_⟩⟩
    · rw [affineKernel_comp_affineKernel hs.le hn.le, hδβ, hvar]
    · have t1 := hopACost_tangent hs h1 r I
      have t2 := hopBCost_tangent ha hn h2 r I
      rw [← hv, ← hsl]; linarith

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
