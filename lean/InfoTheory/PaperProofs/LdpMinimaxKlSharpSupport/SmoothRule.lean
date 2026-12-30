import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussModel
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SemiTwoSided

/-!
# Near-minimax rules that are bounded and continuous
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma gLR_tendsto (S : Matrix ι ι ℝ) {x : ℕ → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι}
    (hx : Tendsto x atTop (𝓝 x₀)) (z : EuclideanSpace ℝ ι) :
    Tendsto (fun n => gLR S (x n).ofLp z) atTop (𝓝 (gLR S x₀.ofLp z)) := by
  have : Continuous fun x : EuclideanSpace ℝ ι => gLR S x.ofLp z := by
    unfold gLR
    refine Real.continuous_exp.comp (Continuous.sub ?_ (Continuous.div_const ?_ _))
    · exact Continuous.dotProduct (by fun_prop) continuous_const
    · exact Continuous.dotProduct (by fun_prop) (by fun_prop)
  exact (this.tendsto x₀).comp hx

lemma lintegral_shift_lsc {S : Matrix ι ι ℝ} (hS : S.PosDef) {u : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hu : Measurable u) {x : ℕ → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι}
    (hx : Tendsto x atTop (𝓝 x₀)) :
    ∫⁻ z, u z ∂(gN x₀.ofLp S) ≤ liminf (fun n => ∫⁻ z, u z ∂(gN (x n).ofLp S)) atTop := by
  have hm : ∀ y : EuclideanSpace ℝ ι, Measurable fun z => ENNReal.ofReal (gLR S y.ofLp z) * u z :=
    fun y => (continuous_gLR S _).measurable.ennreal_ofReal.mul hu
  simp only [lintegral_gLR hS _ hu]
  refine le_trans (lintegral_mono fun z => ?_) (lintegral_liminf_le fun n => hm (x n))
  have h1 : Tendsto (fun n => ENNReal.ofReal (gLR S (x n).ofLp z)) atTop
      (𝓝 (ENNReal.ofReal (gLR S x₀.ofLp z))) := ENNReal.tendsto_ofReal (gLR_tendsto S hx z)
  exact (ENNReal.Tendsto.mul_const h1 (Or.inl
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')).liminf_eq.ge

/-- Gaussian averages of bounded measurable functions are continuous in the shift. -/
lemma continuous_shift_avg {S : Matrix ι ι ℝ} (hS : S.PosDef) {u : EuclideanSpace ℝ ι → ℝ}
    (hu : Measurable u) {B : ℝ} (h0 : ∀ z, 0 ≤ u z) (hB : ∀ z, u z ≤ B) :
    Continuous fun x : EuclideanSpace ℝ ι => ∫ z, u z ∂(gN x.ofLp S) := by
  have hi : ∀ x : EuclideanSpace ℝ ι, Integrable u (gN x.ofLp S) := fun x =>
    Integrable.of_bound hu.aestronglyMeasurable B (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (h0 z)]; exact hB z)
  rw [continuous_iff_seqContinuous]
  intro x x₀ hx
  have e1 : ∀ y : EuclideanSpace ℝ ι, ∫⁻ z, ENNReal.ofReal (u z) ∂(gN y.ofLp S) =
      ENNReal.ofReal (∫ z, u z ∂(gN y.ofLp S)) := fun y =>
    (ofReal_integral_eq_lintegral_ofReal (hi y) (ae_of_all _ h0)).symm
  have e2 : ∀ y : EuclideanSpace ℝ ι, ∫⁻ z, ENNReal.ofReal (B - u z) ∂(gN y.ofLp S) =
      ENNReal.ofReal (B - ∫ z, u z ∂(gN y.ofLp S)) := fun y => by
    have h1 : Integrable (fun z => B - u z) (gN y.ofLp S) := (integrable_const B).sub (hi y)
    have h2 := ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun z => sub_nonneg.mpr (hB z))
    rw [← h2, integral_sub (integrable_const B) (hi y)]
    simp
  have l1 := lintegral_shift_lsc hS hu.ennreal_ofReal hx
  have hm2 : Measurable fun z => ENNReal.ofReal (B - u z) := (hu.const_sub B).ennreal_ofReal
  have l2 := lintegral_shift_lsc hS hm2 hx
  simp only [e1] at l1
  simp only [e2] at l2
  have hnn : ∀ y : EuclideanSpace ℝ ι, 0 ≤ ∫ z, u z ∂(gN y.ofLp S) := fun y => integral_nonneg h0
  have hle : ∀ y : EuclideanSpace ℝ ι, ∫ z, u z ∂(gN y.ofLp S) ≤ B := fun y => by
    calc _ ≤ ∫ _z, B ∂(gN y.ofLp S) := integral_mono (hi y) (integrable_const B) hB
      _ = B := by simp
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases lt_or_ge a 0 with h | h
    · exact Eventually.of_forall fun n => h.trans_le (hnn _)
    · have h1 : ENNReal.ofReal a < ENNReal.ofReal (∫ z, u z ∂(gN x₀.ofLp S)) :=
        (ENNReal.ofReal_lt_ofReal_iff (h.trans_lt ha)).mpr ha
      filter_upwards [eventually_lt_of_lt_liminf (h1.trans_le l1)] with n hn
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h).mp hn
  · rcases lt_or_ge B a with h | h
    · exact Eventually.of_forall fun n => (hle _).trans_lt h
    · have h1 : ENNReal.ofReal (B - a) < ENNReal.ofReal (B - ∫ z, u z ∂(gN x₀.ofLp S)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by simp only at ha; linarith)).mpr (by simp only at ha; linarith)
      filter_upwards [eventually_lt_of_lt_liminf (h1.trans_le l2)] with n hn
      have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.mpr h)).mp hn
      simp only [Function.comp]; linarith

/-- Near-minimax rules may be taken continuous, with values in `[η, B]`, on the target box
`[0,B]^ι`. -/
theorem exists_smooth_rule {S : Matrix ι ι ℝ} (hS : S.PosDef) {ε η B : ℝ} (hε : 0 < ε)
    (hη : 0 < η) (hηB : η ≤ B) :
    ∃ v : EuclideanSpace ℝ ι → ι → ℝ, (∀ i, Continuous fun x => v x i) ∧
      (∀ x i, η ≤ v x i ∧ v x i ≤ B) ∧ ∀ h : ι → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ B) →
        ∫⁻ x, ENNReal.ofReal (loss h (v x)) ∂(gN h S) ≤
          gaussV S + ENNReal.ofReal ε + ENNReal.ofReal (Fintype.card ι * η) := by
  -- a slightly inflated covariance
  obtain ⟨γ, hγ, hV⟩ : ∃ γ : ℝ, 0 < γ ∧ gaussV (S + γ • 1) ≤ gaussV S + ENNReal.ofReal (ε / 2) := by
    have hpd : ∀ γ : ℝ, 0 < γ → (S + γ • (1 : Matrix ι ι ℝ)).PosDef := fun γ hγ =>
      hS.add (PosDef.one.smul hγ)
    have hc : Tendsto (fun γ : ℝ => S + γ • (1 : Matrix ι ι ℝ)) (𝓝[>] 0) (𝓝[{A | A.PosDef}] S) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Continuous fun γ : ℝ => S + γ • (1 : Matrix ι ι ℝ) := by fun_prop
        have h := this.tendsto 0
        rw [zero_smul, add_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with γ hγ using hpd γ hγ
    have h1 := ((VR_continuousOn S hS).tendsto.comp hc).eventually_lt_const
      (by linarith : VR S < VR S + ε / 2)
    obtain ⟨γ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    have hγ : 0 < γ := h3
    refine ⟨γ, hγ, ?_⟩
    rw [← ofReal_VR (hpd γ hγ), ← ofReal_VR hS, ← ENNReal.ofReal_add (VR_nonneg _) (by linarith)]
    exact ENNReal.ofReal_le_ofReal h2.le
  have hγpd : (γ • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul hγ
  have hS' : (S + γ • (1 : Matrix ι ι ℝ)).PosDef := hS.add hγpd
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Rule (EuclideanSpace ℝ ι) ι, ∀ h : Cone ι,
      mRisk (gN h.1 (S + γ • 1)) h.1 u₀.1 ≤ gaussV (S + γ • 1) + ENNReal.ofReal (ε / 2) := by
    have h1 : gaussV (S + γ • 1) < gaussV (S + γ • 1) + ENNReal.ofReal (ε / 2) :=
      ENNReal.lt_add_right (gaussV_ne_top hS') (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    obtain ⟨v, hv⟩ := iInf_lt_iff.mp (show (⨅ v : Rule (EuclideanSpace ℝ ι) ι, ⨆ h : Cone ι,
      mRisk (gN h.1 (S + γ • 1)) h.1 v.1) < _ from h1)
    exact ⟨v, fun h => (le_iSup (fun h : Cone ι => mRisk (gN h.1 (S + γ • 1)) h.1 v.1) h).trans hv.le⟩
  have hB : 0 < B := hη.trans_le hηB
  let u : Rule (EuclideanSpace ℝ ι) ι := u₀.clip η B hη hB
  have hu1 : ∀ z i, η ≤ u.1 z i := fun z i => le_min (le_max_right _ _) hηB
  have hu2 : ∀ z i, u.1 z i ≤ B := fun z i => min_le_right _ _
  have hint : ∀ (x : EuclideanSpace ℝ ι) i, Integrable (fun z => u.1 z i) (gN x.ofLp (γ • 1)) :=
    fun x i => Integrable.of_bound (u.meas_i i).aestronglyMeasurable B (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (u.pos z i).le]; exact hu2 z i)
  let v : EuclideanSpace ℝ ι → ι → ℝ := fun x i => ∫ z, u.1 z i ∂(gN x.ofLp (γ • 1))
  have hvc : ∀ i, Continuous fun x => v x i := fun i =>
    continuous_shift_avg hγpd (u.meas_i i) (fun z => (u.pos z i).le) fun z => hu2 z i
  have hvb : ∀ x i, η ≤ v x i ∧ v x i ≤ B := by
    intro x i
    constructor
    · calc η = ∫ _z, η ∂(gN x.ofLp (γ • 1)) := by simp
        _ ≤ _ := integral_mono (integrable_const _) (hint x i) fun z => hu1 z i
    · calc _ ≤ ∫ _z, B ∂(gN x.ofLp (γ • 1)) := integral_mono (hint x i) (integrable_const _) fun z => hu2 z i
        _ = B := by simp
  refine ⟨v, hvc, hvb, fun h hh => ?_⟩
  have hh0 : ∀ i, 0 ≤ h i := fun i => (hh i).1
  let V : Rule (EuclideanSpace ℝ ι) ι :=
    ⟨v, measurable_pi_iff.mpr fun i => (hvc i).measurable, fun x i => hη.trans_le (hvb x i).1⟩
  have hshift : ∀ x : EuclideanSpace ℝ ι, gN x.ofLp (γ • (1 : Matrix ι ι ℝ)) =
      (gN 0 (γ • (1 : Matrix ι ι ℝ))).map fun z => (toLp 2 (z.ofLp + x.ofLp) : EuclideanSpace ℝ ι) := by
    intro x
    have h := gN_map hγpd.posSemidef (1 : Matrix ι ι ℝ) 0 x.ofLp
    rw [mulVec_zero, zero_add, transpose_one, Matrix.mul_one, Matrix.one_mul] at h
    rw [← h]; congr 1; funext z; rw [one_mulVec]
  have hsum : ((gN h S).prod (gN 0 (γ • (1 : Matrix ι ι ℝ)))).map
      (fun q => (toLp 2 (q.2.ofLp + q.1.ofLp) : EuclideanSpace ℝ ι)) = gN h (S + γ • 1) := by
    have h1 := gN_sim hS.posSemidef hγpd.posSemidef (1 : Matrix ι ι ℝ) h 0
    rw [one_mulVec, add_zero, transpose_one, Matrix.mul_one, Matrix.one_mul] at h1
    rw [← h1]; congr 1; funext q; rw [one_mulVec, add_zero, add_comm]
  have hTm : Measurable fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      (toLp 2 (q.2.ofLp + q.1.ofLp) : EuclideanSpace ℝ ι) := Continuous.measurable (by fun_prop)
  have hrisk : mRisk (gN h S) h V.1 ≤ mRisk (gN h (S + γ • 1)) h u.1 := by
    rw [mRisk_eq_sum hh0 V, mRisk_eq_sum hh0 u]
    refine Finset.sum_le_sum fun i _ => ?_
    have hm := u.meas_phi (h i) i
    have hm2 : Measurable fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        ENNReal.ofReal (phi (h i) (u.1 (toLp 2 (q.2.ofLp + q.1.ofLp)) i)) := hm.comp hTm
    rw [← hsum, lintegral_map hm hTm, lintegral_prod _ hm2.aemeasurable]
    refine lintegral_mono fun x => ?_
    have hj := phi_avgPos_le (μ := gN x.ofLp (γ • 1)) (u.meas_i i) (fun z => u.pos z i) (hh0 i)
    have ha : avgPos (gN x.ofLp (γ • 1)) (fun z => u.1 z i) = v x i := by
      simp only [avgPos, if_pos (hint x i)]; rfl
    rw [ha] at hj
    refine hj.trans (le_of_eq ?_)
    rw [hshift x, lintegral_map hm (Continuous.measurable (by fun_prop))]
  calc _ = mRisk (gN h S) h V.1 := rfl
    _ ≤ mRisk (gN h (S + γ • 1)) h u.1 := hrisk
    _ ≤ mRisk (gN h (S + γ • 1)) h u₀.1 + ENNReal.ofReal (Fintype.card ι * η) :=
        mRisk_clip_le hh0 (fun i => (hh i).2) hη hηB u₀
    _ ≤ gaussV S + ENNReal.ofReal ε + ENNReal.ofReal (Fintype.card ι * η) := by
        gcongr
        calc _ ≤ gaussV (S + γ • 1) + ENNReal.ofReal (ε / 2) := hu₀ ⟨h, hh0⟩
          _ ≤ gaussV S + ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by gcongr
          _ = _ := by rw [add_assoc, ← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
