import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.GmDensity
import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.EntropyTools

/-!
# The non-asymptotic converse for the Gauss–Markov source with unit innovation variance
-/

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov
namespace GM
open TG

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Stationary variance for unit innovations. -/
noncomputable def V (a : ℝ) : ℝ := 1 / (1 - a ^ 2)

lemma V_ge_one {a : ℝ} (ha : a ^ 2 < 1) : 1 ≤ V a := by
  unfold V; rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg a]

lemma V_eq {a : ℝ} (ha : a ^ 2 < 1) : a ^ 2 * V a + 1 = V a := by
  unfold V; have : (1 - a ^ 2) ≠ 0 := by linarith
  field_simp; ring

/-- Data of the converse: a Gauss–Markov source and reproductions that are causal in the sense that
`(X_t, Y_1..Y_t)` is independent of the innovation `W_t`. -/
structure Setup (μ : Measure Ω) (a : ℝ) (X Y : ℕ → Ω → ℝ) : Prop where
  ha : a ^ 2 < 1
  src : IsGaussMarkov μ a 1 X
  measY : ∀ t, Measurable (Y t)
  rangeY : ∀ t, (Set.range (Y t)).Countable
  indep : ∀ t, IndepFun (fun ω => (X t ω, hist Y (t + 1) ω)) (fun ω => X (t + 1) ω - a * X t ω) μ

variable {a : ℝ} {X Y : ℕ → Ω → ℝ}

lemma law (h : Setup μ a X Y) (t : ℕ) : μ.map (X t) = gaussianReal 0 (V a).toNNReal := by
  have hm := h.src.measurable
  induction t with
  | zero => exact h.src.init
  | succ t ih =>
    have hW : μ.map (fun ω => X (t + 1) ω - a * X t ω) = gaussianReal 0 1 := by
      have := h.src.innov t; rwa [Real.toNNReal_one] at this
    have hWm : Measurable fun ω => X (t + 1) ω - a * X t ω := (hm _).sub ((hm t).const_mul a)
    have hi : IndepFun (fun ω => a * X t ω) (fun ω => X (t + 1) ω - a * X t ω) μ :=
      (h.indep t).comp (φ := fun z : ℝ × (Fin (t + 1) → ℝ) => a * z.1) (ψ := id)
        (measurable_fst.const_mul a) measurable_id
    have h1 : μ.map (fun ω => a * X t ω) = gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a) * (V a).toNNReal) := by
      have := gaussianReal_const_mul (X := X t) (P := μ) ⟨(hm t).aemeasurable, ih⟩ a
      simpa using this.map_eq
    have h2 := gaussianReal_add_gaussianReal_of_indepFun hi
      (X := fun ω => a * X t ω) (Y := fun ω => X (t + 1) ω - a * X t ω)
      ⟨((hm t).const_mul a).aemeasurable, h1⟩ ⟨hWm.aemeasurable, hW⟩
    have e : (fun ω => a * X t ω) + (fun ω => X (t + 1) ω - a * X t ω) = X (t + 1) := by
      funext ω; simp
    rw [e] at h2
    rw [h2]
    congr 1
    · simp
    · have hV0 : 0 ≤ V a := zero_le_one.trans (V_ge_one h.ha)
      ext
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one]
      rw [Real.coe_toNNReal _ hV0]
      exact V_eq h.ha

/-- Density of `N(0, V)`. -/
noncomputable def ρ₀ (a : ℝ) (x : ℝ) : ℝ := gaussianPDFReal 0 (V a).toNNReal x

lemma V_nn {a : ℝ} (ha : a ^ 2 < 1) : (V a).toNNReal ≠ 0 := by
  have := V_ge_one ha
  simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; linarith

lemma ρ₀_eq {a : ℝ} (ha : a ^ 2 < 1) (x : ℝ) :
    ρ₀ a x = (√(2 * π * V a))⁻¹ * exp (-(x ^ 2) / (2 * V a)) := by
  unfold ρ₀ gaussianPDFReal
  rw [Real.coe_toNNReal _ (zero_le_one.trans (V_ge_one ha)), sub_zero]

lemma ρ₀_reg {a : ℝ} (ha : a ^ 2 < 1) : Reg (ρ₀ a) := by
  refine ⟨measurable_gaussianPDFReal _ _, fun x => gaussianPDFReal_nonneg _ _ x, fun x => ?_⟩
  have hV := V_ge_one ha
  rw [ρ₀_eq ha]
  have h1 : (√(2 * π * V a))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (one_le_sqrt.2 ?_)
    have := pi_gt_three; nlinarith
  have h2 : exp (-(x ^ 2) / (2 * V a)) ≤ 1 := exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x]) (by linarith))
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

lemma ρ₀_slc {a : ℝ} (ha : a ^ 2 < 1) :
    ∃ g : ℝ → ℝ, ConvexOn ℝ Set.univ g ∧ ∀ y, ρ₀ a y = exp (g y - y ^ 2 / 2) := by
  have hV := V_ge_one ha
  have hV0 : 0 < V a := by linarith
  set k := (1 - 1 / V a) / 2 with hk
  have hk0 : 0 ≤ k := by
    have : 1 / V a ≤ 1 := by rw [div_le_one hV0]; exact hV
    rw [hk]; linarith
  refine ⟨fun y => k * y ^ 2 + log (√(2 * π * V a))⁻¹, ⟨convex_univ, ?_⟩, fun y => ?_⟩
  · intro x _ y _ s t hs ht hst
    simp only [smul_eq_mul]
    have h1 : (s * x + t * y) ^ 2 ≤ s * x ^ 2 + t * y ^ 2 := by
      have : t = 1 - s := by linarith
      subst this; nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x - y))]
    have h2 := mul_le_mul_of_nonneg_left h1 hk0
    set L := log (√(2 * π * V a))⁻¹
    have : s * L + t * L = L := by rw [← add_mul, hst, one_mul]
    nlinarith
  · have h1 : 0 < (√(2 * π * V a))⁻¹ := by positivity
    rw [ρ₀_eq ha, show k * y ^ 2 + log (√(2 * π * V a))⁻¹ - y ^ 2 / 2
      = log (√(2 * π * V a))⁻¹ + -(y ^ 2) / (2 * V a) by rw [hk]; field_simp; ring, exp_add, exp_log h1]

lemma gauss_dens (h : Setup μ a X Y) (t : ℕ) : IsDensOn μ Set.univ (X t) (ρ₀ a) := by
  intro f hf
  rw [Measure.restrict_univ, ← lintegral_map hf (h.src.measurable t), law h,
    gaussianReal_of_var_ne_zero 0 (V_nn h.ha),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf]
  rfl

lemma law_le (h : Setup μ a X Y) (t : ℕ) : μ.map (X t) ≤ volume := by
  refine Measure.le_iff.2 fun B hB => ?_
  have h1 := gauss_dens h t (B.indicator 1) (measurable_one.indicator hB)
  rw [Measure.restrict_univ] at h1
  have h2 : ∫⁻ ω, B.indicator (1 : ℝ → ℝ≥0∞) (X t ω) ∂μ = μ (X t ⁻¹' B) := by
    rw [← lintegral_indicator_one (h.src.measurable t hB)]; rfl
  rw [Measure.map_apply (h.src.measurable t) hB, ← h2, h1, ← lintegral_indicator_one hB]
  refine lintegral_mono fun x => ?_
  calc ENNReal.ofReal (ρ₀ a x) * B.indicator 1 x ≤ 1 * B.indicator 1 x := by
        gcongr; exact ENNReal.ofReal_le_one.2 ((ρ₀_reg h.ha).le_one x)
    _ = _ := one_mul _

lemma sq_moment (h : Setup μ a X Y) (t : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (X t ω ^ 2) ∂μ = ENNReal.ofReal (V a) := by
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 2) := by fun_prop
  have hV0 : 0 ≤ V a := zero_le_one.trans (V_ge_one h.ha)
  rw [← lintegral_map hm (h.src.measurable t), law h]
  have h1 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 (V a).toNNReal) := memLp_id_gaussianReal 2
  have h2 := h1.integrable_sq
  have h3 : ∫ x, x ^ 2 ∂(gaussianReal 0 (V a).toNNReal) = V a := by
    have h4 := variance_id_gaussianReal (μ := 0) (v := (V a).toNNReal)
    rw [variance_eq_sub h1] at h4
    simp only [id, Pi.pow_apply, integral_id_gaussianReal] at h4
    rw [Real.coe_toNNReal _ hV0] at h4; linarith
  have h5 := ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun x => sq_nonneg _)
  simp only [id] at h5
  rw [h3] at h5; exact h5.symm

lemma sq_integrable (h : Setup μ a X Y) (t : ℕ) : Integrable (fun ω => X t ω ^ 2) μ := by
  refine ⟨((h.src.measurable t).pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _), sq_moment h]
  exact ENNReal.ofReal_lt_top

/-- Predictive sub-density of `X_t` on the event `{Y_1..Y_{t-1} = s}`. -/
noncomputable def pre (μ : Measure Ω) (a : ℝ) (X Y : ℕ → Ω → ℝ) : (t : ℕ) → (Fin t → ℝ) → ℝ → ℝ
  | 0, _ => ρ₀ a
  | t + 1, s => next μ a (hist Y (t + 1) ⁻¹' {s}) (X t)

lemma pre_reg (h : Setup μ a X Y) (t : ℕ) (s : Fin t → ℝ) : Reg (pre μ a X Y t s) := by
  cases t with
  | zero => exact ρ₀_reg h.ha
  | succ t => exact next_reg (h.src.measurable t) _

lemma hist_zero_preimage (Y : ℕ → Ω → ℝ) (s : Fin 0 → ℝ) : hist Y 0 ⁻¹' {s} = Set.univ := by
  ext ω; simp [Subsingleton.elim (hist Y 0 ω) s]

lemma pre_dens (h : Setup μ a X Y) (t : ℕ) (s : Fin t → ℝ) :
    IsDensOn μ (hist Y t ⁻¹' {s}) (X t) (pre μ a X Y t s) := by
  cases t with
  | zero => rw [hist_zero_preimage]; exact gauss_dens h 0
  | succ t =>
    have hW := h.src.innov t
    rw [Real.toNNReal_one] at hW
    exact next_dens (h.src.measurable t) (h.src.measurable (t + 1)) (measurable_hist h.measY _) hW
      (h.indep t) s

lemma pre_slc (h : Setup μ a X Y) (t : ℕ) (s : Fin t → ℝ) (hs : μ (hist Y t ⁻¹' {s}) ≠ 0) :
    ∃ g : ℝ → ℝ, ConvexOn ℝ Set.univ g ∧ ∀ y, pre μ a X Y t s y = exp (g y - y ^ 2 / 2) := by
  cases t with
  | zero => exact ρ₀_slc h.ha
  | succ t => exact next_slc (h.src.measurable t) hs

/-- `Φ_t = H(Y_1..Y_{t-1}) + h(X_t | Y_1..Y_{t-1})`. -/
noncomputable def Phi (μ : Measure Ω) (a : ℝ) (X Y : ℕ → Ω → ℝ) (t : ℕ) : ℝ≥0∞ :=
  ∑' s, ∫⁻ x, ENNReal.ofReal (negMulLog (pre μ a X Y t s x))

/-- Per-symbol distortion. -/
noncomputable def dst (μ : Measure Ω) (X Y : ℕ → Ω → ℝ) (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ((X t ω - Y t ω) ^ 2) ∂μ

lemma tsum_hist_mass (h : Setup μ a X Y) (t : ℕ) :
    ∑' s, ENNReal.ofReal (μ.real (hist Y t ⁻¹' {s})) = 1 := by
  have := tsum_measure_inter_preimage (μ := μ) (measurable_hist h.measY t)
    (countable_range_hist h.rangeY t) Set.univ MeasurableSet.univ
  simp only [Set.univ_inter, measure_univ] at this
  simpa [ofReal_measureReal] using this

lemma measurable_tsum_enn {κ : Type*} [Countable κ] {f : κ → ℝ → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) :
    Measurable fun x => ∑' k, f k x := by
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  refine Measurable.iSup fun s => ?_
  fun_prop

attribute [local irreducible] next push φ in
set_option maxHeartbeats 1000000 in
/-- **Entropy-power step**, summed over histories. -/
theorem phi_succ (h : Setup μ a X Y) (u₀ : ℝ) (t : ℕ) :
    ENNReal.ofReal (beta a u₀) * discEntropy μ (hist Y (t + 1))
        + ENNReal.ofReal (1 - beta a u₀) * Phi μ a X Y t
        + ENNReal.ofReal (max (psi a u₀ + beta a u₀ * u₀) 0)
      ≤ Phi μ a X Y (t + 1) + ENNReal.ofReal (max (-(psi a u₀ + beta a u₀ * u₀)) 0) := by
  have hXm := h.src.measurable t
  have hX2 := sq_integrable h t
  have hE : ∀ s, MeasurableSet (hist Y (t + 1) ⁻¹' {s}) := fun s =>
    (measurable_hist h.measY (t + 1)) (measurableSet_singleton s)
  choose r hr hd using fun s => exists_dens (μ := μ) hXm (law_le h t) (hE s)
  set b := beta a u₀ with hb
  set c := psi a u₀ + b * u₀ with hc
  have hb0 : 0 ≤ b := (beta_pos a u₀).le
  have hb1 : 0 ≤ 1 - b := sub_nonneg.2 (beta_le_one a u₀)
  -- per-history inequality
  have step : ∀ s, ENNReal.ofReal b * ENNReal.ofReal (negMulLog (μ.real (hist Y (t + 1) ⁻¹' {s})))
        + ENNReal.ofReal (1 - b) * (∫⁻ x, ENNReal.ofReal (negMulLog (r s x)))
        + ENNReal.ofReal (max c 0) * ENNReal.ofReal (μ.real (hist Y (t + 1) ⁻¹' {s}))
      ≤ (∫⁻ x, ENNReal.ofReal (negMulLog (pre μ a X Y (t + 1) s x)))
        + ENNReal.ofReal (max (-c) 0) * ENNReal.ofReal (μ.real (hist Y (t + 1) ⁻¹' {s})) := by
    intro s
    obtain ⟨i0, i2, iP⟩ := dens_facts hXm hX2 (hr s) (hd s)
    have ie := eta_integrable (hr s).nonneg (hr s).le_one i0 i2
    obtain ⟨iN, key⟩ := epi_unnormalized a u₀ (hr s).nonneg i0 i2 ie
    have hpush : ∀ y, pre μ a X Y (t + 1) s y = push a (r s) y := fun y =>
      next_eq_push hXm (hr s) (hd s) y
    simp_rw [hpush]
    have hR := pre_reg h (t + 1) s
    have nN : ∀ y, 0 ≤ negMulLog (push a (r s) y) := fun y => by
      rw [← hpush]; exact negMulLog_nonneg (hR.nonneg y) (hR.le_one y)
    have nr : ∀ y, 0 ≤ negMulLog (r s y) := fun y =>
      negMulLog_nonneg ((hr s).nonneg y) ((hr s).le_one y)
    have nP := negMulLog_nonneg_of_prob (μ := μ) (hist Y (t + 1) ⁻¹' {s})
    have nQ : 0 ≤ μ.real (hist Y (t + 1) ⁻¹' {s}) := measureReal_nonneg
    have m1 : 0 ≤ max c 0 := le_max_right _ _
    have m2 : 0 ≤ max (-c) 0 := le_max_right _ _
    have I1 : 0 ≤ ∫ y, negMulLog (r s y) := integral_nonneg nr
    have I2 : 0 ≤ ∫ y, negMulLog (push a (r s) y) := integral_nonneg nN
    rw [← ofReal_integral_eq_lintegral_ofReal ie (Eventually.of_forall nr),
      ← ofReal_integral_eq_lintegral_ofReal iN (Eventually.of_forall nN),
      ← ENNReal.ofReal_mul hb0, ← ENNReal.ofReal_mul hb1, ← ENNReal.ofReal_mul m1,
      ← ENNReal.ofReal_mul m2, ← ENNReal.ofReal_add (mul_nonneg hb0 nP) (mul_nonneg hb1 I1),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hb0 nP) (mul_nonneg hb1 I1)) (mul_nonneg m1 nQ),
      ← ENNReal.ofReal_add I2 (mul_nonneg m2 nQ)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [iP] at key
    have hsplit : max c 0 - max (-c) 0 = c := by
      rcases le_total 0 c with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have : max c 0 * μ.real (hist Y (t + 1) ⁻¹' {s}) - max (-c) 0 * μ.real (hist Y (t + 1) ⁻¹' {s})
        = c * μ.real (hist Y (t + 1) ⁻¹' {s}) := by rw [← sub_mul, hsplit]
    linarith
  have hsum := ENNReal.tsum_le_tsum step
  simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_hist_mass h, mul_one] at hsum
  -- entropy can only increase when the next output is revealed
  have hsub : Phi μ a X Y t ≤ ∑' s, ∫⁻ x, ENNReal.ofReal (negMulLog (r s x)) := by
    unfold Phi
    rw [tsum_hist_succ]
    refine ENNReal.tsum_le_tsum fun s => ?_
    -- restrict to the countable range of `Y_t`
    set K := Set.range (Y t)
    have hKc : Countable K := (h.rangeY t).to_subtype
    have hmeas : ∀ k : K, Measurable fun x => ENNReal.ofReal (r (Fin.snoc s (k : ℝ)) x) := fun k =>
      (hr _).meas.ennreal_ofReal
    have hAm : MeasurableSet (hist Y t ⁻¹' {s}) :=
      (measurable_hist h.measY t) (measurableSet_singleton s)
    have hae : (fun x => ENNReal.ofReal (pre μ a X Y t s x))
        =ᵐ[volume] fun x => ∑' k : K, ENNReal.ofReal (r (Fin.snoc s (k : ℝ)) x) := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (pre_reg h t s).meas.ennreal_ofReal
        (measurable_tsum_enn hmeas) fun B hB _ => ?_
      have hBm : Measurable (B.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hB
      have conv : ∀ {A : Set Ω} {ρ : ℝ → ℝ}, IsDensOn μ A (X t) ρ → MeasurableSet A →
          ∫⁻ x in B, ENNReal.ofReal (ρ x) = μ (X t ⁻¹' B ∩ A) := by
        intro A ρ hρ hA
        have h1 := hρ _ hBm
        have h2 : ∫⁻ ω in A, B.indicator (1 : ℝ → ℝ≥0∞) (X t ω) ∂μ = μ (X t ⁻¹' B ∩ A) := by
          rw [← Measure.restrict_apply (hXm hB), ← lintegral_indicator_one (hXm hB)]; rfl
        rw [← h2, h1, ← lintegral_indicator hB]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ B <;> simp [hx]
      rw [conv (pre_dens h t s) hAm, lintegral_tsum fun k => (hmeas k).aemeasurable]
      have h3 : ∀ k : K, ∫⁻ x in B, ENNReal.ofReal (r (Fin.snoc s (k : ℝ)) x)
          = μ ((X t ⁻¹' B ∩ hist Y t ⁻¹' {s}) ∩ Y t ⁻¹' {(k : ℝ)}) := by
        intro k
        rw [conv (hd _) (hE _), hist_succ_preimage, Set.inter_assoc]
      simp_rw [h3]
      have h4 := tsum_measure_inter_preimage (μ := μ) (h.measY t) (h.rangeY t)
        (X t ⁻¹' B ∩ hist Y t ⁻¹' {s}) ((hXm hB).inter hAm)
      rw [← h4]
      refine (tsum_subtype_eq_of_support_subset (f := fun k => μ ((X t ⁻¹' B ∩ hist Y t ⁻¹' {s})
        ∩ Y t ⁻¹' {k})) (s := K) fun k hk => ?_).symm
      by_contra hns
      refine hk ?_
      have : Y t ⁻¹' {k} = ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun he => hns ⟨ω, he⟩
      simp [this]
    have hηm : ∀ k : K, Measurable fun x => ENNReal.ofReal (negMulLog (r (Fin.snoc s (k : ℝ)) x)) :=
      fun k => (continuous_negMulLog.measurable.comp (hr _).meas).ennreal_ofReal
    calc ∫⁻ x, ENNReal.ofReal (negMulLog (pre μ a X Y t s x))
        ≤ ∫⁻ x, ∑' k : K, ENNReal.ofReal (negMulLog (r (Fin.snoc s (k : ℝ)) x)) := by
          refine lintegral_mono_ae (hae.mono fun x hx => ?_)
          exact eta_subadd (fun k => (hr _).nonneg x) ((pre_reg h t s).nonneg x)
            ((pre_reg h t s).le_one x) hx
      _ = ∑' k : K, ∫⁻ x, ENNReal.ofReal (negMulLog (r (Fin.snoc s (k : ℝ)) x)) :=
          lintegral_tsum fun k => (hηm k).aemeasurable
      _ ≤ ∑' k : ℝ, ∫⁻ x, ENNReal.ofReal (negMulLog (r (Fin.snoc s k) x)) :=
          ENNReal.tsum_comp_le_tsum_of_injective (f := fun k : K => (k : ℝ)) Subtype.val_injective
            (fun k : ℝ => ∫⁻ x, ENNReal.ofReal (negMulLog (r (Fin.snoc s k) x)))
  refine le_trans ?_ hsum
  unfold discEntropy
  gcongr

/-- **Quantization step**, summed over histories. -/
theorem phi_le (h : Setup μ a X Y) {D : ℝ} (hD : 0 < D) (t : ℕ) :
    Phi μ a X Y t + ENNReal.ofReal (Hslope D * D + max (-Hmax D) 0)
      ≤ discEntropy μ (hist Y (t + 1)) + ENNReal.ofReal (Hslope D) * dst μ X Y t
        + ENNReal.ofReal (max (Hmax D) 0) := by
  have hXm := h.src.measurable t
  have hX2 := sq_integrable h t
  have hm0 := (Hslope_pos hD).le
  have hAm : ∀ s, MeasurableSet (hist Y t ⁻¹' {s}) := fun s =>
    (measurable_hist h.measY t) (measurableSet_singleton s)
  have hYm : ∀ k : ℝ, MeasurableSet (Y t ⁻¹' {k}) := fun k => h.measY t (measurableSet_singleton k)
  set dd : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((X t ω - Y t ω) ^ 2) with hdd
  -- partition of integrals over the output symbol
  have part : ∀ (f : Ω → ℝ≥0∞) (A : Set Ω), MeasurableSet A →
      ∑' k : ℝ, ∫⁻ ω in A ∩ Y t ⁻¹' {k}, f ω ∂μ = ∫⁻ ω in A, f ω ∂μ := by
    intro f A hA
    have h1 := tsum_measure_inter_preimage (μ := μ.withDensity f) (h.measY t) (h.rangeY t) A hA
    rw [withDensity_apply _ hA] at h1
    rw [← h1]
    exact tsum_congr fun k => (withDensity_apply _ (hA.inter (hYm k))).symm
  have step : ∀ s, (∫⁻ x, ENNReal.ofReal (negMulLog (pre μ a X Y t s x)))
        + ENNReal.ofReal (Hslope D * D + max (-Hmax D) 0)
          * ENNReal.ofReal (μ.real (hist Y t ⁻¹' {s}))
      ≤ (∑' k : ℝ, ENNReal.ofReal (negMulLog (μ.real (hist Y t ⁻¹' {s} ∩ Y t ⁻¹' {k}))))
        + ENNReal.ofReal (Hslope D) * (∫⁻ ω in hist Y t ⁻¹' {s}, dd ω ∂μ)
        + ENNReal.ofReal (max (Hmax D) 0) * ENNReal.ofReal (μ.real (hist Y t ⁻¹' {s})) := by
    intro s
    set A := hist Y t ⁻¹' {s} with hA
    have hr := pre_reg h t s
    have hd := pre_dens h t s
    obtain ⟨i0, i2, iP⟩ := dens_facts hXm hX2 hr hd
    by_cases hs : μ A = 0
    · have h0 : μ.real A = 0 := by rw [measureReal_def, hs]; rfl
      have hz : pre μ a X Y t s =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg hr.nonneg i0).1 (iP.trans h0)
      have h1 : ∫⁻ x, ENNReal.ofReal (negMulLog (pre μ a X Y t s x)) = 0 := by
        rw [lintegral_congr_ae (hz.mono fun x hx => by
          show ENNReal.ofReal (negMulLog (pre μ a X Y t s x)) = 0
          rw [hx]; simp)]
        simp
      rw [h1, h0]; simp
    obtain ⟨g, hg, hge⟩ := pre_slc h t s hs
    set ι := {k : ℝ // μ (A ∩ Y t ⁻¹' {k}) ≠ 0} with hι
    have hιc : Countable ι := by
      suffices hc : {k : ℝ | μ (A ∩ Y t ⁻¹' {k}) ≠ 0}.Countable from hc.to_subtype
      refine (h.rangeY t).mono fun k hk => ?_
      by_contra hns
      refine hk ?_
      have : Y t ⁻¹' {k} = ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun he => hns ⟨ω, he⟩
      simp [this]
    set q : ι → ℝ := fun k => μ.real (A ∩ Y t ⁻¹' {(k : ℝ)}) with hq
    have hq0 : ∀ k, 0 < q k := fun k => by
      rw [hq]; exact ENNReal.toReal_pos k.2 (measure_ne_top _ _)
    have hq1 : ∀ k, q k ≤ 1 := fun k => measureReal_le_one
    have hqs : HasSum q (∫ x, pre μ a X Y t s x) := by
      rw [iP]
      have h1 := hasSum_measureReal_inter (μ := μ) (h.measY t) (h.rangeY t) A (hAm s)
      refine (hasSum_subtype_iff_of_support_subset (s := {k : ℝ | μ (A ∩ Y t ⁻¹' {k}) ≠ 0})
        (f := fun k => μ.real (A ∩ Y t ⁻¹' {k})) fun k hk => ?_).2 h1
      intro h0; refine hk ?_
      show μ.real _ = 0
      rw [measureReal_def, h0]; rfl
    have key := laguerre_bound hg hge hr.le_one i0 i2 hD (ι := ι) (y := fun k => (k : ℝ)) hq0 hq1 hqs
    rw [iP] at key
    refine key.trans ?_
    gcongr
    -- bound the Laguerre minimum by the actual cost of the coder
    have hMm : Measurable fun x => ⨅ i : ι, ENNReal.ofReal
        (cost (fun k : ι => (k : ℝ)) q (Hslope D) i x) :=
      Measurable.iInf fun i => (measurable_cost _ _ _ i).ennreal_ofReal
    rw [← hd _ hMm, ← part _ A (hAm s), ← part dd A (hAm s), ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun k => ?_
    by_cases hk : μ (A ∩ Y t ⁻¹' {k}) = 0
    · rw [Measure.restrict_eq_zero.2 hk]; simp
    · have hBm : MeasurableSet (A ∩ Y t ⁻¹' {k}) := (hAm s).inter (hYm k)
      have hqk := hq0 ⟨k, hk⟩
      have hl : 0 ≤ -log (μ.real (A ∩ Y t ⁻¹' {k})) :=
        neg_nonneg.2 (log_nonpos measureReal_nonneg measureReal_le_one)
      calc ∫⁻ ω in A ∩ Y t ⁻¹' {k}, (⨅ i : ι, ENNReal.ofReal
              (cost (fun k : ι => (k : ℝ)) q (Hslope D) i (X t ω))) ∂μ
          ≤ ∫⁻ ω in A ∩ Y t ⁻¹' {k}, (ENNReal.ofReal (-log (μ.real (A ∩ Y t ⁻¹' {k})))
              + ENNReal.ofReal (Hslope D) * dd ω) ∂μ := by
            refine setLIntegral_mono' hBm fun ω hω => (iInf_le _ ⟨k, hk⟩).trans ?_
            have hy : Y t ω = k := hω.2
            unfold cost
            rw [ENNReal.ofReal_add hl (mul_nonneg hm0 (sq_nonneg _)), ENNReal.ofReal_mul hm0, hdd]
            simp only [hy]; exact le_rfl
        _ = ENNReal.ofReal (negMulLog (μ.real (A ∩ Y t ⁻¹' {k})))
              + ENNReal.ofReal (Hslope D) * ∫⁻ ω in A ∩ Y t ⁻¹' {k}, dd ω ∂μ := by
            rw [lintegral_add_left measurable_const, setLIntegral_const,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            rw [← ofReal_measureReal (μ := μ) (s := A ∩ Y t ⁻¹' {k}), ← ENNReal.ofReal_mul hl]
            congr 1
            simp only [negMulLog, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
            ring
  have hsum := ENNReal.tsum_le_tsum step
  simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_hist_mass h, mul_one] at hsum
  have hdsum : ∑' s, ∫⁻ ω in hist Y t ⁻¹' {s}, dd ω ∂μ = dst μ X Y t := by
    have h1 := tsum_measure_inter_preimage (μ := μ.withDensity dd) (measurable_hist h.measY t)
      (countable_range_hist h.rangeY t) Set.univ MeasurableSet.univ
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    unfold dst
    rw [← h1]
    refine tsum_congr fun s => ?_
    rw [Set.univ_inter, withDensity_apply _ (hAm s)]
  rw [hdsum, ← discEntropy_hist_succ] at hsum
  exact hsum

/-- `Φ_t ≤ H(Y_1..Y_{t-1}) + const`. -/
theorem phi_le_ent (h : Setup μ a X Y) (t : ℕ) :
    Phi μ a X Y t ≤ discEntropy μ (hist Y t) + ENNReal.ofReal (V a + √π) := by
  have hXm := h.src.measurable t
  have hX2 := sq_integrable h t
  have hg : Integrable fun x : ℝ => exp (-1 * x ^ 2) := integrable_exp_neg_mul_sq one_pos
  have hgi : ∫ x : ℝ, exp (-1 * x ^ 2) = √π := by rw [integral_gaussian]; simp
  have hAm : ∀ s, MeasurableSet (hist Y t ⁻¹' {s}) := fun s =>
    (measurable_hist h.measY t) (measurableSet_singleton s)
  have step : ∀ s, (∫⁻ x, ENNReal.ofReal (negMulLog (pre μ a X Y t s x)))
      ≤ ENNReal.ofReal (negMulLog (μ.real (hist Y t ⁻¹' {s})))
        + (∫⁻ ω in hist Y t ⁻¹' {s}, ENNReal.ofReal (X t ω ^ 2) ∂μ)
        + ENNReal.ofReal (√π) * ENNReal.ofReal (μ.real (hist Y t ⁻¹' {s})) := by
    intro s
    set P := μ.real (hist Y t ⁻¹' {s}) with hP
    have hr := pre_reg h t s
    obtain ⟨i0, i2, iP⟩ := dens_facts hXm hX2 hr (pre_dens h t s)
    have ie := eta_integrable hr.nonneg hr.le_one i0 i2
    have hP0 : 0 ≤ P := measureReal_nonneg
    have hm2 : ∫⁻ ω in hist Y t ⁻¹' {s}, ENNReal.ofReal (X t ω ^ 2) ∂μ
        = ENNReal.ofReal (∫ x, x ^ 2 * pre μ a X Y t s x) := by
      rw [pre_dens h t s (fun x => ENNReal.ofReal (x ^ 2)) (by fun_prop),
        ofReal_integral_eq_lintegral_ofReal i2
          (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hr.nonneg x))]
      refine lintegral_congr fun x => ?_
      rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg x)]
    have nη : ∀ x, 0 ≤ negMulLog (pre μ a X Y t s x) := fun x =>
      negMulLog_nonneg (hr.nonneg x) (hr.le_one x)
    rcases eq_or_lt_of_le hP0 with h0 | h0
    · have hz : pre μ a X Y t s =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg hr.nonneg i0).1 (iP.trans h0.symm)
      have h1 : ∫⁻ x, ENNReal.ofReal (negMulLog (pre μ a X Y t s x)) = 0 := by
        rw [lintegral_congr_ae (hz.mono fun x hx => by
          show ENNReal.ofReal (negMulLog (pre μ a X Y t s x)) = 0
          rw [hx]; simp)]
        simp
      rw [h1]; exact bot_le
    have hpt : ∀ x, negMulLog (pre μ a X Y t s x)
        ≤ 1 * (x ^ 2 * pre μ a X Y t s x) + P * exp (-1 * x ^ 2)
          + (P⁻¹ * negMulLog P) * pre μ a X Y t s x := by
      intro x
      have h1 := eta_le (x ^ 2) (t := P⁻¹ * pre μ a X Y t s x)
        (mul_nonneg (inv_nonneg.2 hP0) (hr.nonneg x))
      have h2 := negMulLog_scale P (P⁻¹ * pre μ a X Y t s x)
      rw [mul_inv_cancel_left₀ h0.ne'] at h2
      have h3 : exp (-x ^ 2 - 1) ≤ exp (-1 * x ^ 2) := exp_le_exp.2 (by linarith)
      have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add (le_refl _) h3)) hP0
      rw [h2]
      have h5 : P * (x ^ 2 * (P⁻¹ * pre μ a X Y t s x) + exp (-1 * x ^ 2))
          = x ^ 2 * pre μ a X Y t s x + P * exp (-1 * x ^ 2) := by field_simp
      rw [h5] at h4; linarith
    obtain ⟨iB, eB⟩ := lin3 (F := fun x => 1 * (x ^ 2 * pre μ a X Y t s x) + P * exp (-1 * x ^ 2)
      + (P⁻¹ * negMulLog P) * pre μ a X Y t s x) i2 hg i0 fun x => rfl
    have h6 := integral_mono ie iB hpt
    rw [eB, hgi, iP] at h6
    have nP : 0 ≤ negMulLog P := negMulLog_nonneg_of_prob _
    have n2 : 0 ≤ ∫ x, x ^ 2 * pre μ a X Y t s x :=
      integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hr.nonneg x)
    rw [hm2, ← ofReal_integral_eq_lintegral_ofReal ie (Eventually.of_forall nη),
      ← ENNReal.ofReal_mul (sqrt_nonneg π), ← ENNReal.ofReal_add nP n2,
      ← ENNReal.ofReal_add (add_nonneg nP n2) (mul_nonneg (sqrt_nonneg π) hP0)]
    refine ENNReal.ofReal_le_ofReal (h6.trans (le_of_eq ?_))
    change 1 * _ + P * √π + P⁻¹ * negMulLog P * P = _
    field_simp; ring
  have hsum := ENNReal.tsum_le_tsum step
  simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_hist_mass h, mul_one] at hsum
  have hdsum : ∑' s, ∫⁻ ω in hist Y t ⁻¹' {s}, ENNReal.ofReal (X t ω ^ 2) ∂μ = ENNReal.ofReal (V a) := by
    have h1 := tsum_measure_inter_preimage (μ := μ.withDensity fun ω => ENNReal.ofReal (X t ω ^ 2))
      (measurable_hist h.measY t) (countable_range_hist h.rangeY t) Set.univ MeasurableSet.univ
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, sq_moment h] at h1
    rw [← h1]
    refine tsum_congr fun s => ?_
    rw [Set.univ_inter, withDensity_apply _ (hAm s)]
  rw [hdsum, add_assoc, ← ENNReal.ofReal_add (zero_le_one.trans (V_ge_one h.ha)) (sqrt_nonneg _)]
    at hsum
  exact hsum

lemma discEntropy_hist_mono (h : Setup μ a X Y) {m n : ℕ} (hmn : m ≤ n) :
    discEntropy μ (hist Y m) ≤ discEntropy μ (hist Y n) :=
  discEntropy_comp_le (measurable_hist h.measY n) (countable_range_hist h.rangeY n)
    (measurable_hist h.measY m) (countable_range_hist h.rangeY m)
    (fun v i => v ⟨i, i.2.trans_le hmn⟩) fun _ => rfl

/-- **Telescoped converse**, `n` steps. -/
theorem gm_telescope (h : Setup μ a X Y) {D : ℝ} (hD : 0 < D) (n : ℕ) :
    (n : ℝ≥0∞) * ENNReal.ofReal (psi a (Hmax D) + beta a (Hmax D) * Hslope D * D)
      ≤ discEntropy μ (hist Y n)
        + ENNReal.ofReal (beta a (Hmax D) * Hslope D) * ∑ t ∈ Finset.range n, dst μ X Y t
        + ENNReal.ofReal (V a + √π) := by
  set u₀ := Hmax D
  set b := beta a u₀ with hb
  set m := Hslope D with hm
  have hb0 : 0 < b := beta_pos a u₀
  have hb1 : b ≤ 1 := beta_le_one a u₀
  have hm0 : 0 < m := Hslope_pos hD
  by_cases hH : discEntropy μ (hist Y n) = ∞
  · rw [hH]; simp
  by_cases hS : ∑ t ∈ Finset.range n, dst μ X Y t = ∞
  · rw [hS, ENNReal.mul_top (by simpa using mul_pos hb0 hm0)]; simp
  have hHt : ∀ t ≤ n, discEntropy μ (hist Y t) ≠ ∞ := fun t ht =>
    ne_top_of_le_ne_top hH (discEntropy_hist_mono h ht)
  have hdt : ∀ t < n, dst μ X Y t ≠ ∞ := fun t ht =>
    (ENNReal.sum_ne_top.1 hS) t (Finset.mem_range.2 ht)
  have hF : ∀ t ≤ n, Phi μ a X Y t ≠ ∞ := fun t ht =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hHt t ht, ENNReal.ofReal_ne_top⟩) (phi_le_ent h t)
  set F : ℕ → ℝ := fun t => (Phi μ a X Y t).toReal with hFdef
  set H : ℕ → ℝ := fun t => (discEntropy μ (hist Y t)).toReal with hHdef
  set d : ℕ → ℝ := fun t => (dst μ X Y t).toReal with hddef
  have msplit : ∀ c : ℝ, max c 0 - max (-c) 0 = c := by
    intro c
    rcases le_total 0 c with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have one : ∀ t < n, F t + (psi a u₀ + b * m * D) - b * m * d t ≤ F (t + 1) := by
    intro t ht
    have hp : ∀ c : ℝ, 0 ≤ max c 0 := fun c => le_max_right _ _
    have eF : ∀ j ≤ n, Phi μ a X Y j = ENNReal.ofReal (F j) := fun j hj =>
      (ENNReal.ofReal_toReal (hF j hj)).symm
    have eH : discEntropy μ (hist Y (t + 1)) = ENNReal.ofReal (H (t + 1)) :=
      (ENNReal.ofReal_toReal (hHt (t + 1) ht)).symm
    have ed : dst μ X Y t = ENNReal.ofReal (d t) := (ENNReal.ofReal_toReal (hdt t ht)).symm
    have nF : ∀ j, 0 ≤ F j := fun j => ENNReal.toReal_nonneg
    have nH : 0 ≤ H (t + 1) := ENNReal.toReal_nonneg
    have nd : 0 ≤ d t := ENNReal.toReal_nonneg
    have h1 := phi_succ h u₀ t
    have h2 := phi_le h hD t
    have b1 : 0 ≤ 1 - b := sub_nonneg.2 hb1
    rw [eF t ht.le, eF (t + 1) ht, eH, ← ENNReal.ofReal_mul hb0.le, ← ENNReal.ofReal_mul b1,
      ← ENNReal.ofReal_add (mul_nonneg hb0.le nH) (mul_nonneg b1 (nF t)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hb0.le nH) (mul_nonneg b1 (nF t))) (hp _),
      ← ENNReal.ofReal_add (nF _) (hp _),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (nF _) (hp _))] at h1
    rw [eF t ht.le, eH, ed, ← ENNReal.ofReal_mul hm0.le,
      ← ENNReal.ofReal_add (nF t) (add_nonneg (mul_nonneg hm0.le hD.le) (hp _)),
      ← ENNReal.ofReal_add nH (mul_nonneg hm0.le nd),
      ← ENNReal.ofReal_add (add_nonneg nH (mul_nonneg hm0.le nd)) (hp _),
      ENNReal.ofReal_le_ofReal_iff
        (add_nonneg (add_nonneg nH (mul_nonneg hm0.le nd)) (hp _))] at h2
    have s1 := msplit (psi a u₀ + b * u₀)
    have s2 := msplit (Hmax D)
    have h3 := mul_le_mul_of_nonneg_left h2 hb0.le
    have s3 : b * max (Hmax D) 0 - b * max (-Hmax D) 0 = b * u₀ := by rw [← mul_sub, s2]
    nlinarith
  have tel : ∀ k ≤ n, (k : ℝ) * (psi a u₀ + b * m * D) - b * m * ∑ t ∈ Finset.range k, d t ≤ F k := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : 0 ≤ F 0 := ENNReal.toReal_nonneg
      simp only [Nat.cast_zero, zero_mul, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero]
      exact h0
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := one k (by omega)
      rw [Finset.sum_range_succ]; push_cast; nlinarith
  have hlast : F n ≤ H n + (V a + √π) := by
    have hC : 0 ≤ V a + √π := add_nonneg (zero_le_one.trans (V_ge_one h.ha)) (sqrt_nonneg _)
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hHt n le_rfl, ENNReal.ofReal_ne_top⟩)
      (phi_le_ent h n)
    rwa [ENNReal.toReal_add (hHt n le_rfl) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hC] at h1
  have hfin := (tel n le_rfl).trans hlast
  have hSr : (∑ t ∈ Finset.range n, dst μ X Y t) = ENNReal.ofReal (∑ t ∈ Finset.range n, d t) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun t _ => ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun t ht =>
      (ENNReal.ofReal_toReal (hdt t (Finset.mem_range.1 ht))).symm
  have nS : 0 ≤ ∑ t ∈ Finset.range n, d t := Finset.sum_nonneg fun t _ => ENNReal.toReal_nonneg
  have nbm : 0 ≤ b * m := (mul_pos hb0 hm0).le
  have hC : 0 ≤ V a + √π := add_nonneg (zero_le_one.trans (V_ge_one h.ha)) (sqrt_nonneg _)
  rw [hSr, ← ENNReal.ofReal_toReal hH, ← ENNReal.ofReal_mul nbm,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg nbm nS),
    ← ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg (mul_nonneg nbm nS)) hC,
    ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Lagrangian form of the non-asymptotic converse** (nats). -/
theorem gm_lagrangian (h : Setup μ a X Y) {D : ℝ} (hD : 0 < D) :
    ENNReal.ofReal (psi a (Hmax D) + beta a (Hmax D) * Hslope D * D)
      ≤ rateNats μ Y + ENNReal.ofReal (beta a (Hmax D) * Hslope D)
        * avgDist μ (fun x y => (x - y) ^ 2) X Y := by
  set K := ENNReal.ofReal (psi a (Hmax D) + beta a (Hmax D) * Hslope D * D)
  set L := beta a (Hmax D) * Hslope D
  set C := V a + √π
  have hzero : Tendsto (fun n : ℕ => ENNReal.ofReal C / (n : ℝ≥0∞)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top
      (Or.inr (ENNReal.ofReal_ne_top (r := C)))
    simpa using this
  have hn : ∀ᶠ n : ℕ in atTop, K ≤ discEntropy μ (hist Y n) / n
      + ENNReal.ofReal L * ((∑ t ∈ Finset.range n,
        ∫⁻ ω, ENNReal.ofReal ((X t ω - Y t ω) ^ 2) ∂μ) / n) + ENNReal.ofReal C / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h2 := ENNReal.div_le_div_right (gm_telescope h hD n) (n : ℝ≥0∞)
    rw [mul_comm, ENNReal.mul_div_cancel_right hn0 (ENNReal.natCast_ne_top n)] at h2
    refine h2.trans (le_of_eq ?_)
    simp only [div_eq_mul_inv, dst]; ring
  have h3 : K ≤ limsup (fun n : ℕ => discEntropy μ (hist Y n) / n
      + ENNReal.ofReal L * ((∑ t ∈ Finset.range n,
        ∫⁻ ω, ENNReal.ofReal ((X t ω - Y t ω) ^ 2) ∂μ) / n) + ENNReal.ofReal C / n) atTop := by
    refine le_trans (le_of_eq ?_) (limsup_le_limsup hn)
    simp
  refine h3.trans ((limsup_add_le_nat _ _).trans ?_)
  rw [hzero.limsup_eq, add_zero]
  refine (limsup_add_le_nat _ _).trans ?_
  rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  exact le_rfl

/-- **Theorem 3, unit innovations, nats.** -/
theorem gm_converse (h : Setup μ a X Y) {D : ℝ} (hD : 0 < D)
    (hd : avgDist μ (fun x y => (x - y) ^ 2) X Y ≤ ENNReal.ofReal D) :
    ENNReal.ofReal (psi a (Hmax D)) ≤ rateNats μ Y := by
  have h1 := gm_lagrangian h hD
  have hL : 0 ≤ beta a (Hmax D) * Hslope D := (mul_pos (beta_pos _ _) (Hslope_pos hD)).le
  have h2 : ENNReal.ofReal (psi a (Hmax D) + beta a (Hmax D) * Hslope D * D)
      ≤ rateNats μ Y + ENNReal.ofReal (beta a (Hmax D) * Hslope D * D) := by
    rw [ENNReal.ofReal_mul hL]; exact h1.trans (by gcongr)
  have h3 := tsub_le_iff_right.2 h2
  rwa [← ENNReal.ofReal_sub _ (mul_nonneg hL hD.le), add_sub_cancel_right] at h3

/-- `ψ(H_max(D)) = ½ ln(a² + 1/v_max(D))`. -/
lemma psi_Hmax (a D : ℝ) : psi a (Hmax D) = log (a ^ 2 + 1 / vmax D) / 2 := by
  unfold psi vmax
  congr 3
  rw [one_div, inv_div, neg_mul, exp_neg]; field_simp

end GM
end InfoTheory.PaperProofs.CausalRdGaussMarkov
