import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.EquivariantBarrier

/-!
# Equivariant Log-Concave Release Barriers — Steps 3–4 and Theorem 1 Assembly

This module completes the proof of **Theorem 1** (`thm:equivariant`, Parts 1 and 2) in
`main.tex`, building directly on `EquivariantBarrier.lean` (Step 2) and the earlier support
modules (`GoodSeed`, `TailCancel`, `TraceControl`, `RadialTail`, `MatrixCalculusAndBayes`):

1. `equivariant_step3_det_score` — Step 3 (deterministic-release translation score for `q_0`, eq. 16).
2. `equivariant_step4_trans_score` — Step 4 (full translation score for `d (L / T_L) / (α ε)`, eq. 17).
3. `thm_equivariant_unmixed` — **Theorem 1, Part 1** (`S ≡ 1`, eq. 11).
4. `thm_equivariant_mixed` — **Theorem 1, Part 2** (random `S ∈ [0, 1]` with `κ`-doubling, eq. 12).
-/

open MeasureTheory Set Filter
open scoped Matrix MatrixOrder NNReal ENNReal BigOperators Topology

namespace InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier

lemma measurable_comp_fst_upd {n d : ℕ} {R : Type*} [MeasurableSpace R]
    (i : Fin n) {f : (Fin n → Vec d) × R → ℝ} (hf : Measurable f) :
    Measurable (fun q : ((Fin n → Vec d) × Vec d) × R =>
      f (q.1.1, q.2) - f (Function.update q.1.1 i q.1.2, q.2)) := by
  have hm_upd : Measurable (fun p : (Fin n → Vec d) × Vec d => Function.update p.1 i p.2) := by
    refine measurable_pi_iff.mpr fun k => ?_
    by_cases hki : k = i
    · subst hki; simp [Function.update_self]; exact measurable_snd
    · simp [Function.update_of_ne hki]; exact (measurable_pi_apply k).comp measurable_fst
  exact (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
    (hf.comp ((hm_upd.comp measurable_fst).prodMk measurable_snd))

lemma measurable_fix_fst_sub {n d : ℕ} {R : Type*} [MeasurableSpace R]
    (D D' : Fin n → Vec d) {f : (Fin n → Vec d) × R → ℝ} (hf : Measurable f) :
    Measurable (fun r : R => f (D, r) - f (D', r)) :=
  (hf.comp (Measurable.prodMk (measurable_const (a := D)) measurable_id)).sub
    (hf.comp (Measurable.prodMk (measurable_const (a := D')) measurable_id))

lemma measurable_dot_snd_comp {n d : ℕ} {R : Type*} [MeasurableSpace R]
    {f : (Fin n → Vec d) → R → Vec d}
    (hf : ∀ a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => f q.1 q.2 a)) :
    Measurable (fun q : ((Fin n → Vec d) × Vec d) × R => |dot q.1.2 (f q.1.1 q.2)|) := by
  simp only [dot]
  exact continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun a _ =>
    ((measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)).mul
      ((hf a).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))

lemma measurable_dot_fst_comp {n d : ℕ} {R : Type*} [MeasurableSpace R]
    (D : Fin n → Vec d) {f : (Fin n → Vec d) → R → Vec d}
    (hf : ∀ a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => f q.1 q.2 a)) :
    Measurable (fun xr : Vec d × R => |dot xr.1 (f D xr.2)|) := by
  simp only [dot]
  exact continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun a _ =>
    ((measurable_pi_apply a).comp measurable_fst).mul
      ((hf a).comp (Measurable.prodMk (measurable_const (a := D)) measurable_snd)))

lemma measurable_dot_const_comp {n d : ℕ} {R : Type*} [MeasurableSpace R]
    (D : Fin n → Vec d) (v : Vec d) {f : (Fin n → Vec d) → R → Vec d}
    (hf : ∀ a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => f q.1 q.2 a)) :
    Measurable (fun r : R => |dot v (f D r)|) := by
  simp only [dot]
  exact continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun a _ =>
    measurable_const.mul ((hf a).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id)))

lemma measurableSet_inl_ball {d : ℕ} (μ : Vec d) (α : ℝ) :
    MeasurableSet {y : ReleaseOut d | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α} := by
  have h1 : MeasurableSet ((Sum.inl : Vec d → ReleaseOut d) ⁻¹'
      {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α}) := by
    have hpre : (Sum.inl : Vec d → ReleaseOut d) ⁻¹'
        {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α} =
        {v : Vec d | euclidNorm (v - μ) ≤ α} := by ext v; simp
    rw [hpre]
    exact measurableSet_le (Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum Finset.univ fun k _ => ((measurable_pi_apply k).sub measurable_const).pow_const 2))
      measurable_const
  have h2 : MeasurableSet ((Sum.inr : Unit → ReleaseOut d) ⁻¹'
      {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α}) := by
    have hpre : (Sum.inr : Unit → ReleaseOut d) ⁻¹'
        {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α} = ∅ := by ext u; simp
    rw [hpre]; exact MeasurableSet.empty
  exact ⟨h1, h2⟩

lemma measurableSet_inl_ball_zero {d : ℕ} (α : ℝ) :
    MeasurableSet {y : ReleaseOut d | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm v ≤ α} := by
  have hrew : {y : ReleaseOut d | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm v ≤ α} =
      {y : ReleaseOut d | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - 0) ≤ α} := by
    ext y; simp
  rw [hrew]; exact measurableSet_inl_ball 0 α

/-! ### 1. Step 3: Deterministic-Release Translation Score (`q_0`) -/

set_option maxHeartbeats 800000 in
/-- **Theorem 1, Step 3 (Deterministic-release score for `q_0`, eq. 16)**:
`((d - 1) / (√2 α)) q_0 ≤ n (16 ε / L + 2 √d * bad_prob)`. -/
lemma equivariant_step3_det_score {n d : ℕ} {R : Type*} [MeasurableSpace R]
    {L ε α bad_prob : ℝ}
    (_hd : 2 ≤ d) (hL : 64 ≤ L) (hα : 0 < α) (hε_nn : 0 ≤ ε) (hbad_nn : 0 ≤ bad_prob)
    (ρ_R : Measure R) [IsProbabilityMeasure ρ_R]
    (p_fn : (Fin n → Vec d) → R → ℝ)
    (b_fn : (Fin n → Vec d) → R → Vec d)
    (V_fn : (Fin n → Vec d) → R → Mat d)
    (hp_meas : Measurable (fun q : (Fin n → Vec d) × R => p_fn q.1 q.2))
    (hb_meas : ∀ a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => b_fn q.1 q.2 a))
    (hV_meas : ∀ j a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j a))
    (hp_range : ∀ D r, 0 ≤ p_fn D r ∧ p_fn D r ≤ 1)
    (hV_psd : ∀ D r, (V_fn D r).PosSemidef)
    (hp_trans : ∀ (t_v : Vec d) (D : Fin n → Vec d) (r : R),
      p_fn (affineDataset 1 t_v D) r = p_fn D r)
    (hb_trans : ∀ (t_v : Vec d) (D : Fin n → Vec d) (r : R),
      b_fn (affineDataset 1 t_v D) r = b_fn D r + t_v)
    (hV_trans : ∀ (t_v : Vec d) (D : Fin n → Vec d) (r : R),
      V_fn (affineDataset 1 t_v D) r = V_fn D r)
    (G : (Fin n → Vec d) → (Fin n → Vec d) → Set R)
    (hG_meas : ∀ D D', MeasurableSet (G D D'))
    (hG_bad : ∀ D D', Neighboring D D' → ρ_R.real (G D D')ᶜ ≤ bad_prob)
    (hG_sens : ∀ D D' r, Neighboring D D' → r ∈ G D D' →
      0 < max (passWeight L (p_fn D r)) (passWeight L (p_fn D' r)) →
      |passWeight L (p_fn D r) - passWeight L (p_fn D' r)| ≤ 16 * ε / L ∧
      (V_fn D r = 0 ↔ V_fn D' r = 0) ∧
      (V_fn D' r = 0 → b_fn D r = b_fn D' r)) :
    let μ0 := gaussianSampleMeasure n d 0 1
    let q_0 : ℝ := ∫ D, ∫ r, passWeight L (p_fn D r) *
      (if V_fn D r = 0 ∧ euclidNorm (b_fn D r) ≤ α then (1 : ℝ) else 0) ∂ρ_R ∂μ0
    ((d : ℝ) - 1) / (Real.sqrt 2 * α) * q_0 ≤ (n : ℝ) * (16 * ε / L + 2 * Real.sqrt (d : ℝ) * bad_prob) := by
  intro μ0 q_0
  classical
  have : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  have hL_pos : 0 < L := by linarith
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  let w : (Fin n → Vec d) → R → ℝ := fun D r => passWeight L (p_fn D r)
  let ind0 : (Fin n → Vec d) → R → ℝ := fun D r => if (V_fn D r).trace = 0 then 1 else 0
  let den0 : (Fin n → Vec d) → R → ℝ := fun D r => α ^ 2 + euclidNormSq (b_fn D r)
  let f0 : (Fin n → Vec d) → R → Vec d := fun D r a => b_fn D r a / Real.sqrt (den0 D r)
  let F0 : (Fin n → Vec d) → R → Vec d := fun D r a => w D r * ind0 D r * f0 D r a
  have hw_nn : ∀ D r, 0 ≤ w D r := fun D r => passWeight_nonneg L (p_fn D r)
  have hw_le1 : ∀ D r, w D r ≤ 1 := fun D r => passWeight_le_one hL_pos (hp_range D r).2
  have hV_tr_zero_iff : ∀ D r, (V_fn D r).trace = 0 ↔ V_fn D r = 0 := fun D r =>
    psd_trace_eq_zero_iff (hV_psd D r)
  have hind0_nn : ∀ D r, 0 ≤ ind0 D r := fun D r => by dsimp only [ind0]; split_ifs <;> norm_num
  have hind0_le1 : ∀ D r, ind0 D r ≤ 1 := fun D r => by dsimp only [ind0]; split_ifs <;> norm_num
  have hf0_norm : ∀ D r, euclidNorm (f0 D r) ≤ 1 := fun D r => by
    have hden_pos : 0 < den0 D r := add_pos_of_pos_of_nonneg hα2 (euclidNormSq_nonneg _)
    have hsq : euclidNormSq (f0 D r) ≤ 1 := by
      unfold euclidNormSq
      have hrew : ∑ a : Fin d, (f0 D r a) ^ 2 = euclidNormSq (b_fn D r) / den0 D r := by
        simp only [f0, div_pow, Real.sq_sqrt hden_pos.le, ← Finset.sum_div]; rfl
      rw [hrew, div_le_one hden_pos]
      dsimp only [den0]; linarith
    have h1 : (euclidNorm (f0 D r)) ^ 2 ≤ 1 ^ 2 := by rw [euclidNorm_sq, one_pow]; exact hsq
    nlinarith [euclidNorm_nonneg (f0 D r)]
  have hF0_norm : ∀ D r, euclidNorm (F0 D r) ≤ 1 := fun D r => by
    have hsq : euclidNormSq (F0 D r) ≤ 1 := by
      unfold euclidNormSq
      have hrew : ∑ a : Fin d, (F0 D r a) ^ 2 = (w D r * ind0 D r) ^ 2 * euclidNormSq (f0 D r) := by
        simp only [F0, mul_pow, ← Finset.mul_sum]; rfl
      rw [hrew]
      have hc : (w D r * ind0 D r) ^ 2 ≤ 1 := by
        have h1 : 0 ≤ w D r * ind0 D r := mul_nonneg (hw_nn D r) (hind0_nn D r)
        have h2 : w D r * ind0 D r ≤ 1 := by
          calc w D r * ind0 D r ≤ 1 * 1 := mul_le_mul (hw_le1 D r) (hind0_le1 D r) (hind0_nn D r) zero_le_one
            _ = 1 := one_mul 1
        nlinarith
      have hfn : euclidNormSq (f0 D r) ≤ 1 := by
        rw [← euclidNorm_sq]; nlinarith [hf0_norm D r, euclidNorm_nonneg (f0 D r)]
      nlinarith [euclidNormSq_nonneg (f0 D r), sq_nonneg (w D r * ind0 D r)]
    have h1 : (euclidNorm (F0 D r)) ^ 2 ≤ 1 ^ 2 := by rw [euclidNorm_sq, one_pow]; exact hsq
    nlinarith [euclidNorm_nonneg (F0 D r)]
  have hF0_coord_bdd : ∀ D r a, |F0 D r a| ≤ 1 := fun D r a => by
    have h1 : (F0 D r a) ^ 2 ≤ euclidNormSq (F0 D r) :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have h2 : euclidNormSq (F0 D r) ≤ 1 := by
      rw [← euclidNorm_sq]; nlinarith [hF0_norm D r, euclidNorm_nonneg (F0 D r)]
    have h3 : |F0 D r a| ^ 2 ≤ 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (F0 D r a)]
  have hw_meas : Measurable (fun q : (Fin n → Vec d) × R => w q.1 q.2) :=
    (measurable_passWeight L).comp hp_meas
  have htr_meas : Measurable (fun q : (Fin n → Vec d) × R => (V_fn q.1 q.2).trace) :=
    Finset.measurable_sum Finset.univ fun i _ => hV_meas i i
  have hind0_meas : Measurable (fun q : (Fin n → Vec d) × R => ind0 q.1 q.2) :=
    Measurable.ite (measurableSet_eq_fun htr_meas measurable_const) measurable_const measurable_const
  have hden0_meas : Measurable (fun q : (Fin n → Vec d) × R => den0 q.1 q.2) :=
    measurable_const.add (Finset.measurable_sum Finset.univ fun i _ => (hb_meas i).pow_const 2)
  have hf0_meas : ∀ a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => f0 q.1 q.2 a) := fun a =>
    (hb_meas a).div (Real.continuous_sqrt.measurable.comp hden0_meas)
  have hF0_meas : ∀ a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => F0 q.1 q.2 a) := fun a =>
    (hw_meas.mul hind0_meas).mul (hf0_meas a)
  -- Coordinate Stein identity for each a : Fin d
  have hcoord_id : ∀ a : Fin d,
      (∫ D, ∫ r, w D r * ind0 D r * (1 / Real.sqrt (den0 D r) * (1 - (b_fn D r a) ^ 2 / den0 D r)) ∂ρ_R ∂μ0) =
      ∑ i : Fin n, ∫ p : (Fin n → Vec d) × Vec d,
        p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)
        ∂(μ0.prod (stdGaussian d)) := by
    intro a
    let Φ : ℝ → (Fin n → Vec d) → R → ℝ := fun t D r =>
      w D r * ind0 D r * ((b_fn D r a - t) / Real.sqrt (α ^ 2 + euclidNormSq (b_fn D r - t • stdBasis a)))
    let Φ' : ℝ → (Fin n → Vec d) → R → ℝ := fun t D r =>
      w D r * ind0 D r * (-(1 / Real.sqrt (α ^ 2 + euclidNormSq (b_fn D r - t • stdBasis a)) *
        (1 - (b_fn D r a - t) ^ 2 / (α ^ 2 + euclidNormSq (b_fn D r - t • stdBasis a)))))
    let g : ℝ → (Fin n → Vec d) → ℝ := fun t D => ∫ r, Φ t D r ∂ρ_R
    let g' : ℝ → (Fin n → Vec d) → ℝ := fun t D => ∫ r, Φ' t D r ∂ρ_R
    have hden_t_meas : ∀ t : ℝ, Measurable (fun q : (Fin n → Vec d) × R =>
        α ^ 2 + euclidNormSq (b_fn q.1 q.2 - t • stdBasis a)) := fun t => by
      have hrew : (fun q : (Fin n → Vec d) × R => α ^ 2 + euclidNormSq (b_fn q.1 q.2 - t • stdBasis a)) =
          fun q => α ^ 2 + ∑ k : Fin d, (b_fn q.1 q.2 k - t * stdBasis a k) ^ 2 := by
        ext q; simp [euclidNormSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrew]
      exact measurable_const.add (Finset.measurable_sum Finset.univ fun k _ => ((hb_meas k).sub measurable_const).pow_const 2)
    have hΦ_meas : ∀ t : ℝ, Measurable (fun q : (Fin n → Vec d) × R => Φ t q.1 q.2) := fun t =>
      (hw_meas.mul hind0_meas).mul (((hb_meas a).sub measurable_const).div (Real.continuous_sqrt.measurable.comp (hden_t_meas t)))
    have hΦ'_meas : ∀ t : ℝ, Measurable (fun q : (Fin n → Vec d) × R => Φ' t q.1 q.2) := fun t =>
      (hw_meas.mul hind0_meas).mul (((measurable_const.div (Real.continuous_sqrt.measurable.comp (hden_t_meas t))).mul
        (measurable_const.sub (((hb_meas a).sub measurable_const).pow_const 2 |>.div (hden_t_meas t)))).neg)
    have hΦ_bdd : ∀ t D r, |Φ t D r| ≤ 1 := fun t D r => by
      dsimp only [Φ]
      have h1 := (hasDerivAt_normVec_coord hα2 (b_fn D r) a t).2.1
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hw_nn D r) (hind0_nn D r))]
      calc w D r * ind0 D r * |_| ≤ 1 * 1 := mul_le_mul (by
              calc w D r * ind0 D r ≤ 1 * 1 := mul_le_mul (hw_le1 D r) (hind0_le1 D r) (hind0_nn D r) zero_le_one
                _ = 1 := one_mul 1) h1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hΦ'_bdd : ∀ t D r, |Φ' t D r| ≤ 1 / α := fun t D r => by
      dsimp only [Φ']
      have h1 := (hasDerivAt_normVec_coord hα2 (b_fn D r) a t).2.2
      rw [Real.sqrt_sq hα.le] at h1
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hw_nn D r) (hind0_nn D r))]
      calc w D r * ind0 D r * |_| ≤ 1 * (1 / α) := mul_le_mul (by
              calc w D r * ind0 D r ≤ 1 * 1 := mul_le_mul (hw_le1 D r) (hind0_le1 D r) (hind0_nn D r) zero_le_one
                _ = 1 := one_mul 1) h1 (abs_nonneg _) zero_le_one
        _ = 1 / α := one_mul _
    have hΦ_diff : ∀ D r t, HasDerivAt (fun s => Φ s D r) (Φ' t D r) t := fun D r t =>
      ((hasDerivAt_normVec_coord hα2 (b_fn D r) a t).1).const_mul (w D r * ind0 D r)
    have hg_meas : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), Measurable (g t) := fun t _ =>
      measurable_integral_prod_right (f := fun q : (Fin n → Vec d) × R => Φ t q.1 q.2) (hΦ_meas t)
    have hg0_bdd : ∀ D, |g 0 D| ≤ 1 := fun D => by
      calc |g 0 D| ≤ ∫ r, |Φ 0 D r| ∂ρ_R := abs_integral_le_integral_abs
        _ ≤ ∫ _r, (1 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound
            ((hΦ_meas 0).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id)).aestronglyMeasurable 1
            (ae_of_all _ fun r => by simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]; exact hΦ_bdd 0 D r)).abs
            (integrable_const 1) (fun r => hΦ_bdd 0 D r)
        _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hg_diff : ∀ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), HasDerivAt (fun s => g s D) (g' t D) t := fun D t ht =>
      (hasDerivAt_seed_integral ρ_R (by norm_num : (0 : ℝ) < 1 / 16)
        (fun s _ => (hΦ_meas s).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id))
        (fun s _ r => hΦ_bdd s D r)
        (fun s _ => (hΦ'_meas s).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id))
        (fun r s _ => hΦ_diff D r s)
        (fun r s _ => hΦ'_bdd s D r) ht).1
    have hg'_bdd : ∀ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), |g' t D| ≤ 1 / α := fun D t ht =>
      (hasDerivAt_seed_integral ρ_R (by norm_num : (0 : ℝ) < 1 / 16)
        (fun s _ => (hΦ_meas s).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id))
        (fun s _ r => hΦ_bdd s D r)
        (fun s _ => (hΦ'_meas s).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id))
        (fun r s _ => hΦ_diff D r s)
        (fun r s _ => hΦ'_bdd s D r) ht).2
    have hconst : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ),
        ∫ D, g t D ∂(gaussianSampleMeasure n d (t • stdBasis a) 1) = ∫ D, g 0 D ∂μ0 := by
      intro t ht
      rw [← gaussianSample_affine_map 1 (t • stdBasis a)]
      have hm_aff : Measurable (affineDataset (n := n) 1 (t • stdBasis a)) :=
        measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
      rw [integral_map hm_aff.aemeasurable (hg_meas t ht).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun D => ?_)
      dsimp only [g]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      dsimp only [Φ, w, ind0]
      rw [hp_trans, hV_trans, hb_trans]
      simp [stdBasis]
    have hstein := equivariant_stein_translation (g := g) (g' := g') a hg_meas hg0_bdd hg_diff hg'_bdd hconst
    have hg0_eq : ∀ D, g 0 D = ∫ r, F0 D r a ∂ρ_R := fun D => by
      dsimp only [g]; refine integral_congr_ae (ae_of_all _ fun r => ?_)
      simp [Φ, F0, f0, den0]
    have hlhs : (∫ D, ∫ r, w D r * ind0 D r * (1 / Real.sqrt (den0 D r) * (1 - (b_fn D r a) ^ 2 / den0 D r)) ∂ρ_R ∂μ0) =
        ∫ D, -(g' 0 D) ∂μ0 := by
      refine integral_congr_ae (ae_of_all _ fun D => ?_)
      dsimp only [g']; rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      simp [Φ', den0]
    have hrhs_sum : (∫ D, g 0 D * (∑ i : Fin n, D i a) ∂μ0) =
        ∑ i : Fin n, ∫ D, D i a * g 0 D ∂μ0 := by
      have hrew : (fun D : Fin n → Vec d => g 0 D * (∑ i : Fin n, D i a)) = fun D => ∑ i : Fin n, D i a * g 0 D := by
        ext D; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hrew]
      refine integral_finset_sum' Finset.univ fun i _ => ?_
      have hmp_i : MeasurePreserving (fun D : Fin n → Vec d => D i) μ0 (stdGaussian d) := by
        dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
        exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
      have hφi : Integrable (fun D : Fin n → Vec d => D i a) μ0 :=
        hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_coord a)
      refine hφi.norm.mono' (hφi.aestronglyMeasurable.mul (hg_meas 0 (Metric.mem_ball_self (by norm_num))).aestronglyMeasurable)
        (ae_of_all _ fun D => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |D i a| * |g 0 D| ≤ |D i a| * 1 := mul_le_mul_of_nonneg_left (hg0_bdd D) (abs_nonneg _)
        _ = ‖D i a‖ := by rw [mul_one, Real.norm_eq_abs]
    rw [hlhs, hstein, hrhs_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_eq_integral_replace_sub i (stdGaussian_integrable_coord a) (stdGaussian_mean_zero a)
        (hg_meas 0 (Metric.mem_ball_self (by norm_num))) hg0_bdd]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only; congr 1
    rw [hg0_eq p.1, hg0_eq (Function.update p.1 i p.2)]
    have hint_F : ∀ D : Fin n → Vec d, Integrable (fun r => F0 D r a) ρ_R := fun D =>
      Integrable.of_bound ((hF0_meas a).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id)).aestronglyMeasurable 1
        (ae_of_all _ fun r => by simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]; exact hF0_coord_bdd D r a)
    exact (integral_sub (hint_F p.1) (hint_F (Function.update p.1 i p.2))).symm
  -- LHS lower bound: ((d - 1) / (√2 α)) * q_0 ≤ ∑ a, LHS_a
  have hlhs_ge : ((d : ℝ) - 1) / (Real.sqrt 2 * α) * q_0 ≤
      ∑ a : Fin d, ∫ D, ∫ r, w D r * ind0 D r * (1 / Real.sqrt (den0 D r) * (1 - (b_fn D r a) ^ 2 / den0 D r)) ∂ρ_R ∂μ0 := by
    have hpt : ∀ D r,
        ((d : ℝ) - 1) / (Real.sqrt 2 * α) * (passWeight L (p_fn D r) *
          (if V_fn D r = 0 ∧ euclidNorm (b_fn D r) ≤ α then (1 : ℝ) else 0)) ≤
        ∑ a : Fin d, w D r * ind0 D r * (1 / Real.sqrt (den0 D r) * (1 - (b_fn D r a) ^ 2 / den0 D r)) := by
      intro D r
      have hden_pos : 0 < den0 D r := add_pos_of_pos_of_nonneg hα2 (euclidNormSq_nonneg _)
      have halg : (∑ a : Fin d, w D r * ind0 D r * (1 / Real.sqrt (den0 D r) * (1 - (b_fn D r a) ^ 2 / den0 D r))) =
          w D r * ind0 D r / Real.sqrt (den0 D r) * ((d : ℝ) - euclidNormSq (b_fn D r) / den0 D r) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        have hsum : ∑ a : Fin d, (1 - (b_fn D r a) ^ 2 / den0 D r) = (d : ℝ) - euclidNormSq (b_fn D r) / den0 D r := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
              ← Finset.sum_div]; rfl
        rw [hsum]; ring
      rw [halg]
      have hfrac_le : euclidNormSq (b_fn D r) / den0 D r ≤ 1 := by
        rw [div_le_one hden_pos]; dsimp only [den0]; linarith
      have hd1_nn : 0 ≤ (d : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast _hd
        linarith
      split_ifs with hcond
      · have htr0 : (V_fn D r).trace = 0 := (hV_tr_zero_iff D r).mpr hcond.1
        have hind1 : ind0 D r = 1 := if_pos htr0
        have hden_le : den0 D r ≤ 2 * α ^ 2 := by
          dsimp only [den0]
          have h1 : euclidNormSq (b_fn D r) ≤ α ^ 2 := by
            rw [← euclidNorm_sq]; nlinarith [hcond.2, euclidNorm_nonneg (b_fn D r)]
          linarith
        have hsqrt_le : Real.sqrt (den0 D r) ≤ Real.sqrt 2 * α := by
          calc Real.sqrt (den0 D r) ≤ Real.sqrt (2 * α ^ 2) := Real.sqrt_le_sqrt hden_le
            _ = Real.sqrt 2 * Real.sqrt (α ^ 2) := Real.sqrt_mul (by norm_num) _
            _ = Real.sqrt 2 * α := by rw [Real.sqrt_sq hα.le]
        have hinv_ge : 1 / (Real.sqrt 2 * α) ≤ 1 / Real.sqrt (den0 D r) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr hden_pos) hsqrt_le
        rw [hind1, mul_one]
        have h1 : ((d : ℝ) - 1) / (Real.sqrt 2 * α) * w D r ≤ w D r / Real.sqrt (den0 D r) * ((d : ℝ) - 1) := by
          have := mul_le_mul_of_nonneg_left hinv_ge (mul_nonneg (hw_nn D r) hd1_nn)
          linarith [show w D r * ((d : ℝ) - 1) * (1 / (Real.sqrt 2 * α)) = ((d : ℝ) - 1) / (Real.sqrt 2 * α) * w D r by ring,
                    show w D r * ((d : ℝ) - 1) * (1 / Real.sqrt (den0 D r)) = w D r / Real.sqrt (den0 D r) * ((d : ℝ) - 1) by ring]
        have h2 : w D r / Real.sqrt (den0 D r) * ((d : ℝ) - 1) ≤
            w D r / Real.sqrt (den0 D r) * ((d : ℝ) - euclidNormSq (b_fn D r) / den0 D r) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (hw_nn D r) (Real.sqrt_nonneg _))
        exact le_trans h1 h2
      · rw [mul_zero, mul_zero]
        exact mul_nonneg (div_nonneg (mul_nonneg (hw_nn D r) (hind0_nn D r)) (Real.sqrt_nonneg _)) (by linarith)
    have hint_in : ∀ a D, Integrable (fun r => w D r * ind0 D r * (1 / Real.sqrt (den0 D r) * (1 - (b_fn D r a) ^ 2 / den0 D r))) ρ_R := by
      intro a D
      have hm : Measurable (fun r => w D r * ind0 D r * (1 / Real.sqrt (den0 D r) * (1 - (b_fn D r a) ^ 2 / den0 D r))) := by
        have h1 : Measurable (fun q : (Fin n → Vec d) × R =>
            w q.1 q.2 * ind0 q.1 q.2 * (1 / Real.sqrt (den0 q.1 q.2) * (1 - (b_fn q.1 q.2 a) ^ 2 / den0 q.1 q.2))) :=
          (hw_meas.mul hind0_meas).mul (((measurable_const (a := (1 : ℝ))).div (Real.continuous_sqrt.measurable.comp hden0_meas)).mul
            ((measurable_const (a := (1 : ℝ))).sub (((hb_meas a).pow_const 2).div hden0_meas)))
        change Measurable ((fun q : (Fin n → Vec d) × R =>
          w q.1 q.2 * ind0 q.1 q.2 * (1 / Real.sqrt (den0 q.1 q.2) * (1 - (b_fn q.1 q.2 a) ^ 2 / den0 q.1 q.2))) ∘ fun r => (D, r))
        exact h1.comp (Measurable.prodMk (measurable_const (a := D)) measurable_id)
      refine Integrable.of_bound hm.aestronglyMeasurable (1 / α) (ae_of_all _ fun r => ?_)
      have h1 := (hasDerivAt_normVec_coord hα2 (b_fn D r) a 0).2.2
      simp only [sub_zero, zero_smul, Real.sqrt_sq hα.le, abs_neg] at h1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hw_nn D r) (hind0_nn D r))]
      calc w D r * ind0 D r * |_| ≤ 1 * (1 / α) := mul_le_mul (by
              calc w D r * ind0 D r ≤ 1 * 1 := mul_le_mul (hw_le1 D r) (hind0_le1 D r) (hind0_nn D r) zero_le_one
                _ = 1 := one_mul 1) h1 (abs_nonneg _) zero_le_one
        _ = 1 / α := one_mul _
    have hint_out : ∀ a, Integrable (fun D => ∫ r, w D r * ind0 D r * (1 / Real.sqrt (den0 D r) * (1 - (b_fn D r a) ^ 2 / den0 D r)) ∂ρ_R) μ0 := by
      intro a
      have hmj : Measurable (fun q : (Fin n → Vec d) × R =>
          w q.1 q.2 * ind0 q.1 q.2 * (1 / Real.sqrt (den0 q.1 q.2) * (1 - (b_fn q.1 q.2 a) ^ 2 / den0 q.1 q.2))) :=
        (hw_meas.mul hind0_meas).mul (((measurable_const (a := (1 : ℝ))).div (Real.continuous_sqrt.measurable.comp hden0_meas)).mul
          ((measurable_const (a := (1 : ℝ))).sub (((hb_meas a).pow_const 2).div hden0_meas)))
      refine Integrable.of_bound (measurable_integral_prod_right hmj).aestronglyMeasurable (1 / α) (ae_of_all _ fun D => ?_)
      rw [Real.norm_eq_abs]
      calc |∫ r, _ ∂ρ_R| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
        _ ≤ ∫ _r, (1 / α) ∂ρ_R := integral_mono (hint_in a D).abs (integrable_const _) fun r => by
            have h1 := (hasDerivAt_normVec_coord hα2 (b_fn D r) a 0).2.2
            simp only [sub_zero, zero_smul, Real.sqrt_sq hα.le, abs_neg] at h1
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hw_nn D r) (hind0_nn D r))]
            calc w D r * ind0 D r * |_| ≤ 1 * (1 / α) := mul_le_mul (by
                    calc w D r * ind0 D r ≤ 1 * 1 := mul_le_mul (hw_le1 D r) (hind0_le1 D r) (hind0_nn D r) zero_le_one
                      _ = 1 := one_mul 1) h1 (abs_nonneg _) zero_le_one
              _ = 1 / α := one_mul _
        _ = 1 / α := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hq0_meas_j : Measurable (fun q : (Fin n → Vec d) × R =>
        passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 = 0 ∧ euclidNorm (b_fn q.1 q.2) ≤ α then (1 : ℝ) else 0)) := by
      have hrew : (fun q : (Fin n → Vec d) × R =>
          passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 = 0 ∧ euclidNorm (b_fn q.1 q.2) ≤ α then (1 : ℝ) else 0)) =
          fun q => w q.1 q.2 * (if (V_fn q.1 q.2).trace = 0 ∧ euclidNormSq (b_fn q.1 q.2) ≤ α ^ 2 then (1 : ℝ) else 0) := by
        ext q
        have hiff : (V_fn q.1 q.2 = 0 ∧ euclidNorm (b_fn q.1 q.2) ≤ α) ↔
            ((V_fn q.1 q.2).trace = 0 ∧ euclidNormSq (b_fn q.1 q.2) ≤ α ^ 2) := by
          constructor
          · rintro ⟨hv, hb⟩
            exact ⟨(hV_tr_zero_iff q.1 q.2).mpr hv, by rw [← euclidNorm_sq]; nlinarith [euclidNorm_nonneg (b_fn q.1 q.2)]⟩
          · rintro ⟨htr, hb⟩
            exact ⟨(hV_tr_zero_iff q.1 q.2).mp htr, by
              have h1 : (euclidNorm (b_fn q.1 q.2)) ^ 2 ≤ α ^ 2 := by rw [euclidNorm_sq]; exact hb
              nlinarith [euclidNorm_nonneg (b_fn q.1 q.2)]⟩
        simp only [w, hiff]
      rw [hrew]
      have hnsq_meas : Measurable (fun q : (Fin n → Vec d) × R => euclidNormSq (b_fn q.1 q.2)) :=
        Finset.measurable_sum Finset.univ fun i _ => (hb_meas i).pow_const 2
      have hset : MeasurableSet {q : (Fin n → Vec d) × R | (V_fn q.1 q.2).trace = 0 ∧ euclidNormSq (b_fn q.1 q.2) ≤ α ^ 2} :=
        (measurableSet_eq_fun htr_meas measurable_const).inter (measurableSet_le hnsq_meas measurable_const)
      exact hw_meas.mul (Measurable.ite hset measurable_const measurable_const)
    have hq0_int_r : ∀ D, Integrable (fun r => passWeight L (p_fn D r) *
        (if V_fn D r = 0 ∧ euclidNorm (b_fn D r) ≤ α then (1 : ℝ) else 0)) ρ_R := fun D =>
      Integrable.of_bound (hq0_meas_j.comp (Measurable.prodMk (measurable_const (a := D)) measurable_id)).aestronglyMeasurable 1
        (ae_of_all _ fun r => by
          simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (passWeight_nonneg L _)]
          split_ifs <;> simp [passWeight_le_one hL_pos (hp_range D r).2])
    have hq0_int : Integrable (fun D => ∫ r, passWeight L (p_fn D r) *
        (if V_fn D r = 0 ∧ euclidNorm (b_fn D r) ≤ α then (1 : ℝ) else 0) ∂ρ_R) μ0 :=
      Integrable.of_bound (measurable_integral_prod_right hq0_meas_j).aestronglyMeasurable 1 (ae_of_all _ fun D => by
        rw [Real.norm_eq_abs]
        calc |∫ r, _ ∂ρ_R| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
          _ ≤ ∫ _r, (1 : ℝ) ∂ρ_R := integral_mono (hq0_int_r D).abs (integrable_const 1) fun r => by
              rw [abs_mul, abs_of_nonneg (hw_nn D r)]; split_ifs <;> simp [hw_le1 D r]
          _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul])
    calc ((d : ℝ) - 1) / (Real.sqrt 2 * α) * q_0
        = ∫ D, ((d : ℝ) - 1) / (Real.sqrt 2 * α) * ∫ r, passWeight L (p_fn D r) *
            (if V_fn D r = 0 ∧ euclidNorm (b_fn D r) ≤ α then (1 : ℝ) else 0) ∂ρ_R ∂μ0 := by
            rw [← integral_const_mul]
      _ ≤ ∫ D, ∑ a : Fin d, ∫ r, w D r * ind0 D r * (1 / Real.sqrt (den0 D r) * (1 - (b_fn D r a) ^ 2 / den0 D r)) ∂ρ_R ∂μ0 := by
            refine integral_mono (hq0_int.const_mul _) (integrable_finset_sum' Finset.univ fun a _ => hint_out a) fun D => ?_
            rw [← integral_const_mul, ← integral_finset_sum' Finset.univ fun a _ => hint_in a D]
            exact integral_mono ((hq0_int_r D).const_mul _)
              (integrable_finset_sum' Finset.univ fun a _ => hint_in a D) (hpt D)
      _ = ∑ a : Fin d, ∫ D, ∫ r, w D r * ind0 D r * (1 / Real.sqrt (den0 D r) * (1 - (b_fn D r a) ^ 2 / den0 D r)) ∂ρ_R ∂μ0 :=
            integral_finset_sum' Finset.univ fun a _ => hint_out a
  -- RHS upper bound: ∑ a, ∑ i, ... ≤ n * (16 ε / L + 2 √d * bad_prob)
  have hrhs_le : (∑ a : Fin d, ∑ i : Fin n, ∫ p : (Fin n → Vec d) × Vec d,
      p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)
      ∂(μ0.prod (stdGaussian d))) ≤ (n : ℝ) * (16 * ε / L + 2 * Real.sqrt (d : ℝ) * bad_prob) := by
    rw [Finset.sum_comm]
    have hper_i : ∀ i : Fin n,
        (∑ a : Fin d, ∫ p : (Fin n → Vec d) × Vec d,
          p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)
          ∂(μ0.prod (stdGaussian d))) ≤ 16 * ε / L + 2 * Real.sqrt (d : ℝ) * bad_prob := by
      intro i
      have hmp_i : MeasurePreserving (fun p : (Fin n → Vec d) × Vec d => p.1 i)
          (μ0.prod (stdGaussian d)) (stdGaussian d) := by
        have h1 : MeasurePreserving (fun D : Fin n → Vec d => D i) μ0 (stdGaussian d) := by
          dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
          exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
        exact h1.comp MeasureTheory.measurePreserving_fst
      have hm_upd : Measurable (fun p : (Fin n → Vec d) × Vec d => Function.update p.1 i p.2) := by
        refine measurable_pi_iff.mpr fun k => ?_
        by_cases hki : k = i
        · subst hki; simp [Function.update_self]; exact measurable_snd
        · simp [Function.update_of_ne hki]; exact (measurable_pi_apply k).comp measurable_fst
      have hint_term : ∀ a : Fin d, Integrable (fun p : (Fin n → Vec d) × Vec d =>
          p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)) (μ0.prod (stdGaussian d)) := by
        intro a
        have hφ_int : Integrable (fun p : (Fin n → Vec d) × Vec d => p.1 i a) (μ0.prod (stdGaussian d)) :=
          hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_coord a)
        have hm_diff : Measurable (fun q : ((Fin n → Vec d) × Vec d) × R =>
            F0 q.1.1 q.2 a - F0 (Function.update q.1.1 i q.1.2) q.2 a) :=
          measurable_comp_fst_upd i (hF0_meas a)
        refine (hφ_int.norm.const_mul 2).mono'
          (hφ_int.aestronglyMeasurable.mul (measurable_integral_prod_right hm_diff).aestronglyMeasurable)
          (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm 2]
        have hbdd : |∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R| ≤ 2 := by
          calc |∫ r, _ ∂ρ_R| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
            _ ≤ ∫ _r, (2 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound
                (hm_diff.comp (Measurable.prodMk (measurable_const (a := p)) measurable_id)).aestronglyMeasurable 2
                (ae_of_all _ fun r => by
                  change ‖F0 p.1 r a - F0 (Function.update p.1 i p.2) r a‖ ≤ 2
                  rw [Real.norm_eq_abs]
                  have htri := abs_sub_le (F0 p.1 r a) 0 (F0 (Function.update p.1 i p.2) r a)
                  simp only [sub_zero, zero_sub, abs_neg] at htri
                  linarith [hF0_coord_bdd p.1 r a, hF0_coord_bdd (Function.update p.1 i p.2) r a])).abs
                (integrable_const 2) (fun r => by
                  change |F0 p.1 r a - F0 (Function.update p.1 i p.2) r a| ≤ 2
                  have htri := abs_sub_le (F0 p.1 r a) 0 (F0 (Function.update p.1 i p.2) r a)
                  simp only [sub_zero, zero_sub, abs_neg] at htri
                  linarith [hF0_coord_bdd p.1 r a, hF0_coord_bdd (Function.update p.1 i p.2) r a])
            _ = 2 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        exact mul_le_mul_of_nonneg_left hbdd (abs_nonneg _)
      rw [← integral_finset_sum' Finset.univ fun a _ => hint_term a]
      have hdot_eq : ∀ p : (Fin n → Vec d) × Vec d,
          (∑ a : Fin d, p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)) =
          ∫ r, dot (p.1 i) (F0 p.1 r - F0 (Function.update p.1 i p.2) r) ∂ρ_R := by
        intro p
        have hint_r : ∀ a : Fin d, Integrable (fun r => p.1 i a * (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a)) ρ_R := fun a =>
          (Integrable.of_bound (((hF0_meas a).comp (Measurable.prodMk (measurable_const (a := p.1)) measurable_id)).sub
            ((hF0_meas a).comp (Measurable.prodMk (measurable_const (a := Function.update p.1 i p.2)) measurable_id))).aestronglyMeasurable 2
            (ae_of_all _ fun r => by
              simp only [Pi.sub_apply, Function.comp_apply, id_eq, Real.norm_eq_abs]
              have htri := abs_sub_le (F0 p.1 r a) 0 (F0 (Function.update p.1 i p.2) r a)
              simp only [sub_zero, zero_sub, abs_neg] at htri
              linarith [hF0_coord_bdd p.1 r a, hF0_coord_bdd (Function.update p.1 i p.2) r a])).const_mul _
        have h1 : (∑ a : Fin d, p.1 i a * ∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R) =
            ∫ r, ∑ a : Fin d, p.1 i a * (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R := by
          rw [integral_finset_sum' Finset.univ fun a _ => hint_r a]
          exact Finset.sum_congr rfl fun a _ => (integral_const_mul _ _).symm
        rw [h1]; rfl
      -- Pointwise bound on good vs bad seeds
      have hpt_r : ∀ (p : (Fin n → Vec d) × Vec d) (r : R),
          dot (p.1 i) (F0 p.1 r - F0 (Function.update p.1 i p.2) r) ≤
          (16 * ε / L) * |dot (p.1 i) (f0 (Function.update p.1 i p.2) r)| +
          (G p.1 (Function.update p.1 i p.2))ᶜ.indicator (fun _ => 2 * euclidNorm (p.1 i)) r := by
        intro p r
        set D' := Function.update p.1 i p.2
        have hnb : Neighboring p.1 D' := ⟨i, fun j hj => (Function.update_of_ne hj p.2 p.1).symm⟩
        by_cases hr : r ∈ G p.1 D'
        · rw [Set.indicator_of_notMem (by simp [hr]), add_zero]
          by_cases hmax : 0 < max (w p.1 r) (w D' r)
          · obtain ⟨hw_lip, hV0_iff, hb_eq⟩ := hG_sens p.1 D' r hnb hr hmax
            have hind_eq : ind0 p.1 r = ind0 D' r := by
              dsimp only [ind0]
              have hiff : (V_fn p.1 r).trace = 0 ↔ (V_fn D' r).trace = 0 := by
                rw [hV_tr_zero_iff, hV_tr_zero_iff]; exact hV0_iff
              by_cases h0 : (V_fn D' r).trace = 0
              · rw [if_pos (hiff.mpr h0), if_pos h0]
              · rw [if_neg (mt hiff.mp h0), if_neg h0]
            by_cases h0 : (V_fn D' r).trace = 0
            · have hV'0 : V_fn D' r = 0 := (hV_tr_zero_iff D' r).mp h0
              have hb' : b_fn p.1 r = b_fn D' r := hb_eq hV'0
              have hf_eq : f0 p.1 r = f0 D' r := by ext a; simp [f0, den0, hb']
              have hdiff : F0 p.1 r - F0 D' r = (w p.1 r - w D' r) • f0 D' r := by
                ext a; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, F0, hind_eq, ind0, if_pos h0, mul_one, hf_eq]
                ring
              rw [hdiff, dot_smul_right]
              calc (w p.1 r - w D' r) * dot (p.1 i) (f0 D' r)
                  ≤ |(w p.1 r - w D' r) * dot (p.1 i) (f0 D' r)| := le_abs_self _
                _ = |w p.1 r - w D' r| * |dot (p.1 i) (f0 D' r)| := abs_mul _ _
                _ ≤ (16 * ε / L) * |dot (p.1 i) (f0 D' r)| := mul_le_mul_of_nonneg_right hw_lip (abs_nonneg _)
            · have hind'0 : ind0 D' r = 0 := if_neg h0
              have hdiff0 : F0 p.1 r - F0 D' r = 0 := by
                ext a; simp [F0, hind_eq, hind'0]
              rw [hdiff0]; simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
              exact mul_nonneg (by positivity) (abs_nonneg _)
          · push Not at hmax
            have hw0 : w p.1 r = 0 := le_antisymm (le_trans (le_max_left _ _) hmax) (hw_nn p.1 r)
            have hw'0 : w D' r = 0 := le_antisymm (le_trans (le_max_right _ _) hmax) (hw_nn D' r)
            have hdiff0 : F0 p.1 r - F0 D' r = 0 := by ext a; simp [F0, hw0, hw'0]
            rw [hdiff0]; simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
            exact mul_nonneg (by positivity) (abs_nonneg _)
        · rw [Set.indicator_of_mem (by simp [hr])]
          have hcs := cauchy_schwarz_dot (p.1 i) (F0 p.1 r - F0 D' r)
          have hnorm_diff : euclidNorm (F0 p.1 r - F0 D' r) ≤ 2 := by
            have h1 := euclidNorm_add_le (F0 p.1 r) (-F0 D' r)
            have hneg : euclidNorm (-F0 D' r) = euclidNorm (F0 D' r) := by
              unfold euclidNorm euclidNormSq; simp
            rw [sub_eq_add_neg]; linarith [hF0_norm p.1 r, hF0_norm D' r]
          have h1 : dot (p.1 i) (F0 p.1 r - F0 D' r) ≤ 2 * euclidNorm (p.1 i) := by
            calc dot (p.1 i) (F0 p.1 r - F0 D' r) ≤ |dot (p.1 i) (F0 p.1 r - F0 D' r)| := le_abs_self _
              _ ≤ euclidNorm (p.1 i) * euclidNorm (F0 p.1 r - F0 D' r) := hcs
              _ ≤ euclidNorm (p.1 i) * 2 := mul_le_mul_of_nonneg_left hnorm_diff (euclidNorm_nonneg _)
              _ = 2 * euclidNorm (p.1 i) := mul_comm _ _
          linarith [mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hε_nn) hL_pos.le)
            (abs_nonneg (dot (p.1 i) (f0 D' r)))]
      -- Integrate over r and p!
      have hnorm_int_p : Integrable (fun p : (Fin n → Vec d) × Vec d => euclidNorm (p.1 i)) (μ0.prod (stdGaussian d)) :=
        hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_euclidNorm d)
      have hnorm_le_p : (∫ p : (Fin n → Vec d) × Vec d, euclidNorm (p.1 i) ∂(μ0.prod (stdGaussian d))) ≤ Real.sqrt (d : ℝ) := by
        have h1 : (∫ x : Vec d, euclidNorm x ∂(stdGaussian d)) =
            ∫ p : (Fin n → Vec d) × Vec d, euclidNorm (p.1 i) ∂(μ0.prod (stdGaussian d)) := by
          conv_lhs => rw [← hmp_i.map_eq]
          exact integral_map hmp_i.measurable.aemeasurable
            (by rw [hmp_i.map_eq]; exact (stdGaussian_integrable_euclidNorm d).aestronglyMeasurable)
        rw [← h1]; exact stdGaussian_euclidNorm_integral_le d
      have hmp_sw := measurePreserving_swap_coord (n := n) (d := d) i
      -- Swap bound: ∫ p, ∫ r, |dot (p.1 i) (f0 D' r)| ∂ρ_R ∂(μ0 × γ) ≤ 1
      have hf0_swap_le : (∫ p : (Fin n → Vec d) × Vec d,
          ∫ r, |dot (p.1 i) (f0 (Function.update p.1 i p.2) r)| ∂ρ_R ∂(μ0.prod (stdGaussian d))) ≤ 1 := by
        let ψ : (Fin n → Vec d) × Vec d → ℝ := fun p => ∫ r, |dot p.2 (f0 p.1 r)| ∂ρ_R
        have hψ_meas : Measurable ψ :=
          measurable_integral_prod_right (f := fun q : ((Fin n → Vec d) × Vec d) × R =>
            |dot q.1.2 (f0 q.1.1 q.2)|) (measurable_dot_snd_comp hf0_meas)
        have hψ_int : Integrable ψ (μ0.prod (stdGaussian d)) := by
          have hdom : Integrable (fun p : (Fin n → Vec d) × Vec d => euclidNorm p.2) (μ0.prod (stdGaussian d)) :=
            (stdGaussian_integrable_euclidNorm d).comp_snd μ0
          refine hdom.mono' hψ_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun r => abs_nonneg _)]
          calc ψ p ≤ ∫ _r, euclidNorm p.2 ∂ρ_R := by
                refine integral_mono (Integrable.of_bound
                  (continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun a _ => measurable_const.mul
                    ((hf0_meas a).comp (Measurable.prodMk (measurable_const (a := p.1)) measurable_id)))).aestronglyMeasurable
                  (euclidNorm p.2) (ae_of_all _ fun r => by
                    rw [Real.norm_of_nonneg (abs_nonneg _)]
                    calc |dot p.2 (f0 p.1 r)| ≤ euclidNorm p.2 * euclidNorm (f0 p.1 r) := cauchy_schwarz_dot _ _
                      _ ≤ euclidNorm p.2 * 1 := mul_le_mul_of_nonneg_left (hf0_norm p.1 r) (euclidNorm_nonneg _)
                      _ = euclidNorm p.2 := mul_one _))
                  (integrable_const _) (fun r => by
                    calc |dot p.2 (f0 p.1 r)| ≤ euclidNorm p.2 * euclidNorm (f0 p.1 r) := cauchy_schwarz_dot _ _
                      _ ≤ euclidNorm p.2 * 1 := mul_le_mul_of_nonneg_left (hf0_norm p.1 r) (euclidNorm_nonneg _)
                      _ = euclidNorm p.2 := mul_one _)
            _ = euclidNorm p.2 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        have hsw_eq : (∫ p : (Fin n → Vec d) × Vec d,
            ∫ r, |dot (p.1 i) (f0 (Function.update p.1 i p.2) r)| ∂ρ_R ∂(μ0.prod (stdGaussian d))) =
            ∫ p : (Fin n → Vec d) × Vec d, ψ p ∂(μ0.prod (stdGaussian d)) := by
          conv_rhs => rw [← hmp_sw.map_eq]
          exact (integral_map hmp_sw.measurable.aemeasurable (by rw [hmp_sw.map_eq]; exact hψ_meas.aestronglyMeasurable)).symm
        rw [hsw_eq, integral_prod _ hψ_int]
        have hinner_D : ∀ D, (∫ x : Vec d, ψ (D, x) ∂(stdGaussian d)) ≤ 1 := by
          intro D
          have hint_xr : Integrable (fun xr : Vec d × R => |dot xr.1 (f0 D xr.2)|) ((stdGaussian d).prod ρ_R) := by
            have hdom : Integrable (fun xr : Vec d × R => euclidNorm xr.1) ((stdGaussian d).prod ρ_R) :=
              (stdGaussian_integrable_euclidNorm d).comp_fst ρ_R
            have hm : Measurable (fun xr : Vec d × R => |dot xr.1 (f0 D xr.2)|) :=
              measurable_dot_fst_comp D hf0_meas
            refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun ⟨x, r⟩ => ?_)
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            calc |dot x (f0 D r)| ≤ euclidNorm x * euclidNorm (f0 D r) := cauchy_schwarz_dot _ _
              _ ≤ euclidNorm x * 1 := mul_le_mul_of_nonneg_left (hf0_norm D r) (euclidNorm_nonneg _)
              _ = euclidNorm x := mul_one _
          have hfub := integral_integral_swap (f := fun x r => |dot x (f0 D r)|) hint_xr
          change (∫ x : Vec d, ∫ r : R, |dot x (f0 D r)| ∂ρ_R ∂(stdGaussian d)) ≤ 1
          rw [hfub]
          calc (∫ r : R, ∫ x : Vec d, |dot x (f0 D r)| ∂(stdGaussian d) ∂ρ_R)
              ≤ ∫ _r : R, (1 : ℝ) ∂ρ_R := integral_mono hint_xr.integral_prod_right (integrable_const 1) fun r => by
                have hcomm : (∫ x : Vec d, |dot x (f0 D r)| ∂(stdGaussian d)) =
                    ∫ x : Vec d, |dot (f0 D r) x| ∂(stdGaussian d) :=
                  integral_congr_ae (ae_of_all _ fun x => by
                    dsimp only; congr 1; unfold dot; exact Finset.sum_congr rfl fun k _ => mul_comm (x k) (f0 D r k))
                rw [hcomm]; exact le_trans (stdGaussian_abs_dot_le (f0 D r)) (hf0_norm D r)
            _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        calc (∫ D, ∫ x : Vec d, ψ (D, x) ∂(stdGaussian d) ∂μ0)
            ≤ ∫ _D, (1 : ℝ) ∂μ0 := integral_mono hψ_int.integral_prod_left (integrable_const 1) hinner_D
          _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hper_p : ∀ p : (Fin n → Vec d) × Vec d,
          (∑ a : Fin d, p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)) ≤
          (16 * ε / L) * (∫ r, |dot (p.1 i) (f0 (Function.update p.1 i p.2) r)| ∂ρ_R) +
          bad_prob * (2 * euclidNorm (p.1 i)) := by
        intro p
        rw [hdot_eq p]
        set D' := Function.update p.1 i p.2
        have hnb : Neighboring p.1 D' := ⟨i, fun j hj => (Function.update_of_ne hj p.2 p.1).symm⟩
        have hint_L : Integrable (fun r => dot (p.1 i) (F0 p.1 r - F0 D' r)) ρ_R := by
          have hm : Measurable (fun r => dot (p.1 i) (F0 p.1 r - F0 D' r)) :=
            Finset.measurable_sum Finset.univ fun a _ => measurable_const.mul
              (measurable_fix_fst_sub p.1 D' (hF0_meas a))
          refine Integrable.of_bound hm.aestronglyMeasurable (2 * euclidNorm (p.1 i)) (ae_of_all _ fun r => ?_)
          rw [Real.norm_eq_abs]
          have h1 := euclidNorm_add_le (F0 p.1 r) (-F0 D' r)
          have hneg : euclidNorm (-F0 D' r) = euclidNorm (F0 D' r) := by unfold euclidNorm euclidNormSq; simp
          have hnorm_diff : euclidNorm (F0 p.1 r - F0 D' r) ≤ 2 := by
            rw [sub_eq_add_neg]; linarith [hF0_norm p.1 r, hF0_norm D' r]
          calc |dot (p.1 i) (F0 p.1 r - F0 D' r)| ≤ euclidNorm (p.1 i) * euclidNorm (F0 p.1 r - F0 D' r) := cauchy_schwarz_dot _ _
            _ ≤ euclidNorm (p.1 i) * 2 := mul_le_mul_of_nonneg_left hnorm_diff (euclidNorm_nonneg _)
            _ = 2 * euclidNorm (p.1 i) := mul_comm _ _
        have hint_f : Integrable (fun r => |dot (p.1 i) (f0 D' r)|) ρ_R := by
          have hm : Measurable (fun r => |dot (p.1 i) (f0 D' r)|) :=
            measurable_dot_const_comp D' (p.1 i) hf0_meas
          refine Integrable.of_bound hm.aestronglyMeasurable (euclidNorm (p.1 i)) (ae_of_all _ fun r => ?_)
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          calc |dot (p.1 i) (f0 D' r)| ≤ euclidNorm (p.1 i) * euclidNorm (f0 D' r) := cauchy_schwarz_dot _ _
            _ ≤ euclidNorm (p.1 i) * 1 := mul_le_mul_of_nonneg_left (hf0_norm D' r) (euclidNorm_nonneg _)
            _ = euclidNorm (p.1 i) := mul_one _
        have hint_ind : Integrable ((G p.1 D')ᶜ.indicator (fun _ => 2 * euclidNorm (p.1 i))) ρ_R :=
          (integrable_const _).indicator (hG_meas p.1 D').compl
        calc (∫ r, dot (p.1 i) (F0 p.1 r - F0 D' r) ∂ρ_R)
            ≤ ∫ r, ((16 * ε / L) * |dot (p.1 i) (f0 D' r)| +
                (G p.1 D')ᶜ.indicator (fun _ => 2 * euclidNorm (p.1 i)) r) ∂ρ_R :=
              integral_mono hint_L ((hint_f.const_mul _).add hint_ind) (hpt_r p)
          _ = (16 * ε / L) * (∫ r, |dot (p.1 i) (f0 D' r)| ∂ρ_R) +
              ρ_R.real (G p.1 D')ᶜ * (2 * euclidNorm (p.1 i)) := by
              rw [integral_add (hint_f.const_mul _) hint_ind, integral_const_mul,
                  integral_indicator_const _ (hG_meas p.1 D').compl, smul_eq_mul]
          _ ≤ (16 * ε / L) * (∫ r, |dot (p.1 i) (f0 D' r)| ∂ρ_R) + bad_prob * (2 * euclidNorm (p.1 i)) := by
              linarith [mul_le_mul_of_nonneg_right (hG_bad p.1 D' hnb) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (euclidNorm_nonneg (p.1 i)))]
      have hint_f_p : Integrable (fun p : (Fin n → Vec d) × Vec d =>
          ∫ r, |dot (p.1 i) (f0 (Function.update p.1 i p.2) r)| ∂ρ_R) (μ0.prod (stdGaussian d)) := by
        let ψ : (Fin n → Vec d) × Vec d → ℝ := fun p => ∫ r, |dot p.2 (f0 p.1 r)| ∂ρ_R
        have hψ_meas : Measurable ψ :=
          measurable_integral_prod_right (f := fun q : ((Fin n → Vec d) × Vec d) × R =>
            |dot q.1.2 (f0 q.1.1 q.2)|) (measurable_dot_snd_comp hf0_meas)
        refine hnorm_int_p.mono' (hψ_meas.comp hmp_sw.measurable).aestronglyMeasurable (ae_of_all _ fun p => ?_)
        set D' := Function.update p.1 i p.2
        rw [Real.norm_of_nonneg (integral_nonneg fun r => abs_nonneg _)]
        calc (∫ r, |dot (p.1 i) (f0 D' r)| ∂ρ_R) ≤ ∫ _r, euclidNorm (p.1 i) ∂ρ_R := by
              refine integral_mono (Integrable.of_bound
                (measurable_dot_const_comp D' (p.1 i) hf0_meas).aestronglyMeasurable
                (euclidNorm (p.1 i)) (ae_of_all _ fun r => by
                  rw [Real.norm_of_nonneg (abs_nonneg _)]
                  calc |dot (p.1 i) (f0 D' r)| ≤ euclidNorm (p.1 i) * euclidNorm (f0 D' r) := cauchy_schwarz_dot _ _
                    _ ≤ euclidNorm (p.1 i) * 1 := mul_le_mul_of_nonneg_left (hf0_norm D' r) (euclidNorm_nonneg _)
                    _ = euclidNorm (p.1 i) := mul_one _))
                (integrable_const _) (fun r => by
                  calc |dot (p.1 i) (f0 D' r)| ≤ euclidNorm (p.1 i) * euclidNorm (f0 D' r) := cauchy_schwarz_dot _ _
                    _ ≤ euclidNorm (p.1 i) * 1 := mul_le_mul_of_nonneg_left (hf0_norm D' r) (euclidNorm_nonneg _)
                    _ = euclidNorm (p.1 i) := mul_one _)
          _ = euclidNorm (p.1 i) := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      calc (∫ p : (Fin n → Vec d) × Vec d,
            ∑ a : Fin d, p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)
            ∂(μ0.prod (stdGaussian d)))
          ≤ ∫ p : (Fin n → Vec d) × Vec d,
              ((16 * ε / L) * (∫ r, |dot (p.1 i) (f0 (Function.update p.1 i p.2) r)| ∂ρ_R) +
                bad_prob * (2 * euclidNorm (p.1 i))) ∂(μ0.prod (stdGaussian d)) :=
            integral_mono (integrable_finset_sum' Finset.univ fun a _ => hint_term a)
              ((hint_f_p.const_mul _).add ((hnorm_int_p.const_mul 2).const_mul _)) hper_p
        _ = (16 * ε / L) * (∫ p : (Fin n → Vec d) × Vec d,
              ∫ r, |dot (p.1 i) (f0 (Function.update p.1 i p.2) r)| ∂ρ_R ∂(μ0.prod (stdGaussian d))) +
            bad_prob * (2 * ∫ p : (Fin n → Vec d) × Vec d, euclidNorm (p.1 i) ∂(μ0.prod (stdGaussian d))) := by
            rw [integral_add (hint_f_p.const_mul _) ((hnorm_int_p.const_mul 2).const_mul _),
                integral_const_mul, integral_const_mul, integral_const_mul]
        _ ≤ (16 * ε / L) * 1 + bad_prob * (2 * Real.sqrt (d : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hf0_swap_le (by positivity))
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_le_p (by norm_num : (0 : ℝ) ≤ 2)) hbad_nn)
        _ = 16 * ε / L + 2 * Real.sqrt (d : ℝ) * bad_prob := by ring
    calc (∑ i : Fin n, ∑ a : Fin d, ∫ p : (Fin n → Vec d) × Vec d,
          p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)
          ∂(μ0.prod (stdGaussian d)))
        ≤ ∑ _i : Fin n, (16 * ε / L + 2 * Real.sqrt (d : ℝ) * bad_prob) :=
          Finset.sum_le_sum fun i _ => hper_i i
      _ = (n : ℝ) * (16 * ε / L + 2 * Real.sqrt (d : ℝ) * bad_prob) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_eq : (∑ a : Fin d, ∫ D, ∫ r, w D r * ind0 D r * (1 / Real.sqrt (den0 D r) * (1 - (b_fn D r a) ^ 2 / den0 D r)) ∂ρ_R ∂μ0) =
      ∑ a : Fin d, ∑ i : Fin n, ∫ p : (Fin n → Vec d) × Vec d,
        p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)
        ∂(μ0.prod (stdGaussian d)) := Finset.sum_congr rfl fun a _ => hcoord_id a
  linarith

/-! ### 2. Step 4: Translation Score (`d (L / T_L) / (α ε)`) -/

set_option maxHeartbeats 800000 in
/-- **Theorem 1, Step 4 (Translation score, eq. 17)**:
`∫ D, ∫ r, (w / B_0) * (d - ‖b‖₂² / B_0²) ∂ρ_R ∂μ0 ≤ n * (64 * η_b + 2 * √d * bad_prob)`. -/
lemma equivariant_step4_trans_score {n d : ℕ} {R : Type*} [MeasurableSpace R]
    {L ε α η_V η_b bad_prob : ℝ}
    (hL : 64 ≤ L) (hα : 0 < α) (hη_V_nn : 0 ≤ η_V) (hη_V_le : η_V ≤ 1 / 4)
    (hη_b_nn : 0 ≤ η_b) (hη_b_le : η_b ≤ 1 / 4)
    (hηV_le_10ηb : η_V ≤ 10 * η_b) (h16_le : 16 * ε / L ≤ η_V) (hbad_nn : 0 ≤ bad_prob)
    (ρ_R : Measure R) [IsProbabilityMeasure ρ_R]
    (p_fn : (Fin n → Vec d) → R → ℝ)
    (b_fn : (Fin n → Vec d) → R → Vec d)
    (V_fn : (Fin n → Vec d) → R → Mat d)
    (hp_meas : Measurable (fun q : (Fin n → Vec d) × R => p_fn q.1 q.2))
    (hb_meas : ∀ a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => b_fn q.1 q.2 a))
    (hV_meas : ∀ j a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j a))
    (hp_range : ∀ D r, 0 ≤ p_fn D r ∧ p_fn D r ≤ 1)
    (hV_psd : ∀ D r, (V_fn D r).PosSemidef)
    (hp_trans : ∀ (t_v : Vec d) (D : Fin n → Vec d) (r : R),
      p_fn (affineDataset 1 t_v D) r = p_fn D r)
    (hb_trans : ∀ (t_v : Vec d) (D : Fin n → Vec d) (r : R),
      b_fn (affineDataset 1 t_v D) r = b_fn D r + t_v)
    (hV_trans : ∀ (t_v : Vec d) (D : Fin n → Vec d) (r : R),
      V_fn (affineDataset 1 t_v D) r = V_fn D r)
    (G : (Fin n → Vec d) → (Fin n → Vec d) → Set R)
    (hG_meas : ∀ D D', MeasurableSet (G D D'))
    (hG_bad : ∀ D D', Neighboring D D' → ρ_R.real (G D D')ᶜ ≤ bad_prob)
    (hG_sens : ∀ D D' r, Neighboring D D' → r ∈ G D D' →
      0 < max (passWeight L (p_fn D r)) (passWeight L (p_fn D' r)) →
      |passWeight L (p_fn D r) - passWeight L (p_fn D' r)| ≤ 16 * ε / L ∧
      (∀ v : Vec d, |dot v ((V_fn D r - V_fn D' r).mulVec v)| ≤ η_V * dot v ((V_fn D' r).mulVec v)) ∧
      (∀ v : Vec d, |dot v (b_fn D r - b_fn D' r)| ≤ η_b * Real.sqrt (dot v ((V_fn D' r).mulVec v)))) :
    let μ0 := gaussianSampleMeasure n d 0 1
    let B0 : (Fin n → Vec d) → R → ℝ := fun D r =>
      Real.sqrt (α ^ 2 + (V_fn D r).trace + euclidNormSq (b_fn D r))
    (∫ D, ∫ r, passWeight L (p_fn D r) / B0 D r * ((d : ℝ) - euclidNormSq (b_fn D r) / (B0 D r) ^ 2) ∂ρ_R ∂μ0) ≤
    (n : ℝ) * (64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob) := by
  intro μ0 B0
  classical
  have : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  have hL_pos : 0 < L := by linarith
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  let w : (Fin n → Vec d) → R → ℝ := fun D r => passWeight L (p_fn D r)
  let c0 : (Fin n → Vec d) → R → ℝ := fun D r => α ^ 2 + (V_fn D r).trace
  let den0 : (Fin n → Vec d) → R → ℝ := fun D r => c0 D r + euclidNormSq (b_fn D r)
  let F0 : (Fin n → Vec d) → R → Vec d := fun D r a => w D r * (b_fn D r a / B0 D r)
  have hw_nn : ∀ D r, 0 ≤ w D r := fun D r => passWeight_nonneg L (p_fn D r)
  have hw_le1 : ∀ D r, w D r ≤ 1 := fun D r => passWeight_le_one hL_pos (hp_range D r).2
  have hc0_pos : ∀ D r, 0 < c0 D r := fun D r => add_pos_of_pos_of_nonneg hα2 (psd_trace_nonneg (hV_psd D r))
  have hc0_ge : ∀ D r, α ^ 2 ≤ c0 D r := fun D r => by dsimp only [c0]; linarith [psd_trace_nonneg (hV_psd D r)]
  have hden0_pos : ∀ D r, 0 < den0 D r := fun D r => add_pos_of_pos_of_nonneg (hc0_pos D r) (euclidNormSq_nonneg _)
  have hB0_pos : ∀ D r, 0 < B0 D r := fun D r => Real.sqrt_pos.mpr (hden0_pos D r)
  have hB0_sq : ∀ D r, (B0 D r) ^ 2 = den0 D r := fun D r => Real.sq_sqrt (hden0_pos D r).le
  have hF0_norm : ∀ D r, euclidNorm (F0 D r) ≤ 1 := fun D r => by
    have hsq : euclidNormSq (F0 D r) ≤ 1 := by
      unfold euclidNormSq
      have hrew : ∑ a : Fin d, (F0 D r a) ^ 2 = (w D r) ^ 2 * (euclidNormSq (b_fn D r) / den0 D r) := by
        simp only [F0, mul_pow, div_pow, hB0_sq D r, ← Finset.mul_sum, ← Finset.sum_div]; rfl
      rw [hrew]
      have h1 : (w D r) ^ 2 ≤ 1 := by nlinarith [hw_nn D r, hw_le1 D r]
      have h2 : euclidNormSq (b_fn D r) / den0 D r ≤ 1 := by
        rw [div_le_one (hden0_pos D r)]; dsimp only [den0]; linarith [hc0_pos D r]
      nlinarith [sq_nonneg (w D r), div_nonneg (euclidNormSq_nonneg (b_fn D r)) (hden0_pos D r).le]
    have h1 : (euclidNorm (F0 D r)) ^ 2 ≤ 1 ^ 2 := by rw [euclidNorm_sq, one_pow]; exact hsq
    nlinarith [euclidNorm_nonneg (F0 D r)]
  have hF0_coord_bdd : ∀ D r a, |F0 D r a| ≤ 1 := fun D r a => by
    have h1 : (F0 D r a) ^ 2 ≤ euclidNormSq (F0 D r) :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have h2 : euclidNormSq (F0 D r) ≤ 1 := by
      rw [← euclidNorm_sq]; nlinarith [hF0_norm D r, euclidNorm_nonneg (F0 D r)]
    have h3 : |F0 D r a| ^ 2 ≤ 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (F0 D r a)]
  have hw_meas : Measurable (fun q : (Fin n → Vec d) × R => w q.1 q.2) :=
    (measurable_passWeight L).comp hp_meas
  have htr_meas : Measurable (fun q : (Fin n → Vec d) × R => (V_fn q.1 q.2).trace) :=
    Finset.measurable_sum Finset.univ fun i _ => hV_meas i i
  have hc0_meas : Measurable (fun q : (Fin n → Vec d) × R => c0 q.1 q.2) := measurable_const.add htr_meas
  have hden0_meas : Measurable (fun q : (Fin n → Vec d) × R => den0 q.1 q.2) :=
    hc0_meas.add (Finset.measurable_sum Finset.univ fun i _ => (hb_meas i).pow_const 2)
  have hB0_meas : Measurable (fun q : (Fin n → Vec d) × R => B0 q.1 q.2) :=
    Real.continuous_sqrt.measurable.comp hden0_meas
  have hF0_meas : ∀ a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => F0 q.1 q.2 a) := fun a =>
    hw_meas.mul ((hb_meas a).div hB0_meas)
  -- Coordinate Stein identity for each a : Fin d
  have hcoord_id : ∀ a : Fin d,
      (∫ D, ∫ r, w D r * (1 / B0 D r * (1 - (b_fn D r a) ^ 2 / (B0 D r) ^ 2)) ∂ρ_R ∂μ0) =
      ∑ i : Fin n, ∫ p : (Fin n → Vec d) × Vec d,
        p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)
        ∂(μ0.prod (stdGaussian d)) := by
    intro a
    let Φ : ℝ → (Fin n → Vec d) → R → ℝ := fun t D r =>
      w D r * ((b_fn D r a - t) / Real.sqrt (c0 D r + euclidNormSq (b_fn D r - t • stdBasis a)))
    let Φ' : ℝ → (Fin n → Vec d) → R → ℝ := fun t D r =>
      w D r * (-(1 / Real.sqrt (c0 D r + euclidNormSq (b_fn D r - t • stdBasis a)) *
        (1 - (b_fn D r a - t) ^ 2 / (c0 D r + euclidNormSq (b_fn D r - t • stdBasis a)))))
    let g : ℝ → (Fin n → Vec d) → ℝ := fun t D => ∫ r, Φ t D r ∂ρ_R
    let g' : ℝ → (Fin n → Vec d) → ℝ := fun t D => ∫ r, Φ' t D r ∂ρ_R
    have hden_t_meas : ∀ t : ℝ, Measurable (fun q : (Fin n → Vec d) × R =>
        c0 q.1 q.2 + euclidNormSq (b_fn q.1 q.2 - t • stdBasis a)) := fun t => by
      have hrew : (fun q : (Fin n → Vec d) × R => c0 q.1 q.2 + euclidNormSq (b_fn q.1 q.2 - t • stdBasis a)) =
          fun q => c0 q.1 q.2 + ∑ k : Fin d, (b_fn q.1 q.2 k - t * stdBasis a k) ^ 2 := by
        ext q; simp [euclidNormSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrew]
      exact hc0_meas.add (Finset.measurable_sum Finset.univ fun k _ => ((hb_meas k).sub measurable_const).pow_const 2)
    have hΦ_meas : ∀ t : ℝ, Measurable (fun q : (Fin n → Vec d) × R => Φ t q.1 q.2) := fun t =>
      hw_meas.mul (((hb_meas a).sub measurable_const).div (Real.continuous_sqrt.measurable.comp (hden_t_meas t)))
    have hΦ'_meas : ∀ t : ℝ, Measurable (fun q : (Fin n → Vec d) × R => Φ' t q.1 q.2) := fun t =>
      hw_meas.mul (((measurable_const.div (Real.continuous_sqrt.measurable.comp (hden_t_meas t))).mul
        (measurable_const.sub (((hb_meas a).sub measurable_const).pow_const 2 |>.div (hden_t_meas t)))).neg)
    have hΦ_bdd : ∀ t D r, |Φ t D r| ≤ 1 := fun t D r => by
      dsimp only [Φ]
      have h1 := (hasDerivAt_normVec_coord (hc0_pos D r) (b_fn D r) a t).2.1
      rw [abs_mul, abs_of_nonneg (hw_nn D r)]
      calc w D r * |_| ≤ 1 * 1 := mul_le_mul (hw_le1 D r) h1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hΦ'_bdd : ∀ t D r, |Φ' t D r| ≤ 1 / α := fun t D r => by
      dsimp only [Φ']
      have h1 := (hasDerivAt_normVec_coord (hc0_pos D r) (b_fn D r) a t).2.2
      have h2 : 1 / Real.sqrt (c0 D r) ≤ 1 / α := by
        rw [← Real.sqrt_sq hα.le]
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hα2) (Real.sqrt_le_sqrt (hc0_ge D r))
      rw [abs_mul, abs_of_nonneg (hw_nn D r)]
      calc w D r * |_| ≤ 1 * (1 / α) := mul_le_mul (hw_le1 D r) (le_trans h1 h2) (abs_nonneg _) zero_le_one
        _ = 1 / α := one_mul _
    have hΦ_diff : ∀ D r t, HasDerivAt (fun s => Φ s D r) (Φ' t D r) t := fun D r t =>
      ((hasDerivAt_normVec_coord (hc0_pos D r) (b_fn D r) a t).1).const_mul (w D r)
    have hg_meas : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), Measurable (g t) := fun t _ =>
      measurable_integral_prod_right (f := fun q : (Fin n → Vec d) × R => Φ t q.1 q.2) (hΦ_meas t)
    have hg0_bdd : ∀ D, |g 0 D| ≤ 1 := fun D => by
      calc |g 0 D| ≤ ∫ r, |Φ 0 D r| ∂ρ_R := abs_integral_le_integral_abs
        _ ≤ ∫ _r, (1 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound
            ((hΦ_meas 0).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id)).aestronglyMeasurable 1
            (ae_of_all _ fun r => by simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]; exact hΦ_bdd 0 D r)).abs
            (integrable_const 1) (fun r => hΦ_bdd 0 D r)
        _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hg_diff : ∀ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), HasDerivAt (fun s => g s D) (g' t D) t := fun D t ht =>
      (hasDerivAt_seed_integral ρ_R (by norm_num : (0 : ℝ) < 1 / 16)
        (fun s _ => (hΦ_meas s).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id))
        (fun s _ r => hΦ_bdd s D r)
        (fun s _ => (hΦ'_meas s).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id))
        (fun r s _ => hΦ_diff D r s)
        (fun r s _ => hΦ'_bdd s D r) ht).1
    have hg'_bdd : ∀ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), |g' t D| ≤ 1 / α := fun D t ht =>
      (hasDerivAt_seed_integral ρ_R (by norm_num : (0 : ℝ) < 1 / 16)
        (fun s _ => (hΦ_meas s).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id))
        (fun s _ r => hΦ_bdd s D r)
        (fun s _ => (hΦ'_meas s).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id))
        (fun r s _ => hΦ_diff D r s)
        (fun r s _ => hΦ'_bdd s D r) ht).2
    have hconst : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ),
        ∫ D, g t D ∂(gaussianSampleMeasure n d (t • stdBasis a) 1) = ∫ D, g 0 D ∂μ0 := by
      intro t ht
      rw [← gaussianSample_affine_map 1 (t • stdBasis a)]
      have hm_aff : Measurable (affineDataset (n := n) 1 (t • stdBasis a)) :=
        measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
      rw [integral_map hm_aff.aemeasurable (hg_meas t ht).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun D => ?_)
      dsimp only [g]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      dsimp only [Φ, w, c0]
      rw [hp_trans, hV_trans, hb_trans]
      simp [stdBasis]
    have hstein := equivariant_stein_translation (g := g) (g' := g') a hg_meas hg0_bdd hg_diff hg'_bdd hconst
    have hg0_eq : ∀ D, g 0 D = ∫ r, F0 D r a ∂ρ_R := fun D => by
      dsimp only [g]; refine integral_congr_ae (ae_of_all _ fun r => ?_)
      simp [Φ, F0, B0, c0]
    have hlhs : (∫ D, ∫ r, w D r * (1 / B0 D r * (1 - (b_fn D r a) ^ 2 / (B0 D r) ^ 2)) ∂ρ_R ∂μ0) =
        ∫ D, -(g' 0 D) ∂μ0 := by
      refine integral_congr_ae (ae_of_all _ fun D => ?_)
      dsimp only [g']; rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      dsimp only [Φ']
      rw [hB0_sq D r]
      simp [B0, den0, c0]
    have hrhs_sum : (∫ D, g 0 D * (∑ i : Fin n, D i a) ∂μ0) =
        ∑ i : Fin n, ∫ D, D i a * g 0 D ∂μ0 := by
      have hrew : (fun D : Fin n → Vec d => g 0 D * (∑ i : Fin n, D i a)) = fun D => ∑ i : Fin n, D i a * g 0 D := by
        ext D; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hrew]
      refine integral_finset_sum' Finset.univ fun i _ => ?_
      have hmp_i : MeasurePreserving (fun D : Fin n → Vec d => D i) μ0 (stdGaussian d) := by
        dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
        exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
      have hφi : Integrable (fun D : Fin n → Vec d => D i a) μ0 :=
        hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_coord a)
      refine hφi.norm.mono' (hφi.aestronglyMeasurable.mul (hg_meas 0 (Metric.mem_ball_self (by norm_num))).aestronglyMeasurable)
        (ae_of_all _ fun D => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |D i a| * |g 0 D| ≤ |D i a| * 1 := mul_le_mul_of_nonneg_left (hg0_bdd D) (abs_nonneg _)
        _ = ‖D i a‖ := by rw [mul_one, Real.norm_eq_abs]
    rw [hlhs, hstein, hrhs_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_eq_integral_replace_sub i (stdGaussian_integrable_coord a) (stdGaussian_mean_zero a)
        (hg_meas 0 (Metric.mem_ball_self (by norm_num))) hg0_bdd]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only; congr 1
    rw [hg0_eq p.1, hg0_eq (Function.update p.1 i p.2)]
    have hint_F : ∀ D : Fin n → Vec d, Integrable (fun r => F0 D r a) ρ_R := fun D =>
      Integrable.of_bound ((hF0_meas a).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id)).aestronglyMeasurable 1
        (ae_of_all _ fun r => by simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]; exact hF0_coord_bdd D r a)
    exact (integral_sub (hint_F p.1) (hint_F (Function.update p.1 i p.2))).symm
  -- Sum LHS over a : Fin d
  have hlhs_eq : (∫ D, ∫ r, passWeight L (p_fn D r) / B0 D r * ((d : ℝ) - euclidNormSq (b_fn D r) / (B0 D r) ^ 2) ∂ρ_R ∂μ0) =
      ∑ a : Fin d, ∫ D, ∫ r, w D r * (1 / B0 D r * (1 - (b_fn D r a) ^ 2 / (B0 D r) ^ 2)) ∂ρ_R ∂μ0 := by
    have hint_in : ∀ a D, Integrable (fun r => w D r * (1 / B0 D r * (1 - (b_fn D r a) ^ 2 / (B0 D r) ^ 2))) ρ_R := by
      intro a D
      have hmj : Measurable (fun q : (Fin n → Vec d) × R =>
          w q.1 q.2 * (1 / B0 q.1 q.2 * (1 - (b_fn q.1 q.2 a) ^ 2 / (B0 q.1 q.2) ^ 2))) :=
        hw_meas.mul ((Measurable.div measurable_const hB0_meas).mul
          (Measurable.sub measurable_const (Measurable.div ((hb_meas a).pow_const 2) (hB0_meas.pow_const 2))))
      have hm : Measurable (fun r => w D r * (1 / B0 D r * (1 - (b_fn D r a) ^ 2 / (B0 D r) ^ 2))) := by
        change Measurable ((fun q : (Fin n → Vec d) × R =>
          w q.1 q.2 * (1 / B0 q.1 q.2 * (1 - (b_fn q.1 q.2 a) ^ 2 / (B0 q.1 q.2) ^ 2))) ∘ fun r => (D, r))
        exact hmj.comp (Measurable.prodMk (measurable_const (a := D)) measurable_id)
      refine Integrable.of_bound hm.aestronglyMeasurable (1 / α) (ae_of_all _ fun r => ?_)
      have h1 := (hasDerivAt_normVec_coord (hc0_pos D r) (b_fn D r) a 0).2.2
      simp only [sub_zero, zero_smul, abs_neg] at h1
      have h2 : 1 / Real.sqrt (c0 D r) ≤ 1 / α := by
        rw [← Real.sqrt_sq hα.le]
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hα2) (Real.sqrt_le_sqrt (hc0_ge D r))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn D r), hB0_sq D r]
      calc w D r * |_| ≤ 1 * (1 / α) := mul_le_mul (hw_le1 D r) (le_trans h1 h2) (abs_nonneg _) zero_le_one
        _ = 1 / α := one_mul _
    have hint_out : ∀ a, Integrable (fun D => ∫ r, w D r * (1 / B0 D r * (1 - (b_fn D r a) ^ 2 / (B0 D r) ^ 2)) ∂ρ_R) μ0 := by
      intro a
      have hmj : Measurable (fun q : (Fin n → Vec d) × R =>
          w q.1 q.2 * (1 / B0 q.1 q.2 * (1 - (b_fn q.1 q.2 a) ^ 2 / (B0 q.1 q.2) ^ 2))) :=
        hw_meas.mul ((Measurable.div measurable_const hB0_meas).mul
          (Measurable.sub measurable_const (Measurable.div ((hb_meas a).pow_const 2) (hB0_meas.pow_const 2))))
      refine Integrable.of_bound (measurable_integral_prod_right hmj).aestronglyMeasurable (1 / α) (ae_of_all _ fun D => ?_)
      rw [Real.norm_eq_abs]
      calc |∫ r, _ ∂ρ_R| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
        _ ≤ ∫ _r, (1 / α) ∂ρ_R := integral_mono (hint_in a D).abs (integrable_const _) fun r => by
            have h1 := (hasDerivAt_normVec_coord (hc0_pos D r) (b_fn D r) a 0).2.2
            simp only [sub_zero, zero_smul, abs_neg] at h1
            have h2 : 1 / Real.sqrt (c0 D r) ≤ 1 / α := by
              rw [← Real.sqrt_sq hα.le]
              exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hα2) (Real.sqrt_le_sqrt (hc0_ge D r))
            rw [abs_mul, abs_of_nonneg (hw_nn D r), hB0_sq D r]
            calc w D r * |_| ≤ 1 * (1 / α) := mul_le_mul (hw_le1 D r) (le_trans h1 h2) (abs_nonneg _) zero_le_one
              _ = 1 / α := one_mul _
        _ = 1 / α := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    rw [← integral_finset_sum' Finset.univ fun a _ => hint_out a]
    refine integral_congr_ae (ae_of_all _ fun D => ?_)
    dsimp only
    rw [← integral_finset_sum' Finset.univ fun a _ => hint_in a D]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    dsimp only
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hsum : ∑ a : Fin d, (1 - (b_fn D r a) ^ 2 / (B0 D r) ^ 2) = (d : ℝ) - euclidNormSq (b_fn D r) / (B0 D r) ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          ← Finset.sum_div]; rfl
    rw [hsum]; dsimp only [w]; ring
  -- Bound RHS ≤ n * (64 * η_b + 2 * √d * bad_prob)
  have hrhs_le : (∑ a : Fin d, ∑ i : Fin n, ∫ p : (Fin n → Vec d) × Vec d,
      p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)
      ∂(μ0.prod (stdGaussian d))) ≤ (n : ℝ) * (64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob) := by
    rw [Finset.sum_comm]
    have hper_i : ∀ i : Fin n,
        (∑ a : Fin d, ∫ p : (Fin n → Vec d) × Vec d,
          p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)
          ∂(μ0.prod (stdGaussian d))) ≤ 64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob := by
      intro i
      have hmp_i : MeasurePreserving (fun p : (Fin n → Vec d) × Vec d => p.1 i)
          (μ0.prod (stdGaussian d)) (stdGaussian d) := by
        have h1 : MeasurePreserving (fun D : Fin n → Vec d => D i) μ0 (stdGaussian d) := by
          dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
          exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
        exact h1.comp MeasureTheory.measurePreserving_fst
      have hm_upd : Measurable (fun p : (Fin n → Vec d) × Vec d => Function.update p.1 i p.2) := by
        refine measurable_pi_iff.mpr fun k => ?_
        by_cases hki : k = i
        · subst hki; simp [Function.update_self]; exact measurable_snd
        · simp [Function.update_of_ne hki]; exact (measurable_pi_apply k).comp measurable_fst
      have hint_term : ∀ a : Fin d, Integrable (fun p : (Fin n → Vec d) × Vec d =>
          p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)) (μ0.prod (stdGaussian d)) := by
        intro a
        have hφ_int : Integrable (fun p : (Fin n → Vec d) × Vec d => p.1 i a) (μ0.prod (stdGaussian d)) :=
          hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_coord a)
        have hm_diff : Measurable (fun q : ((Fin n → Vec d) × Vec d) × R =>
            F0 q.1.1 q.2 a - F0 (Function.update q.1.1 i q.1.2) q.2 a) :=
          measurable_comp_fst_upd i (hF0_meas a)
        refine (hφ_int.norm.const_mul 2).mono'
          (hφ_int.aestronglyMeasurable.mul (measurable_integral_prod_right hm_diff).aestronglyMeasurable)
          (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm 2]
        have hbdd : |∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R| ≤ 2 := by
          calc |∫ r, _ ∂ρ_R| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
            _ ≤ ∫ _r, (2 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound
                (hm_diff.comp (Measurable.prodMk (measurable_const (a := p)) measurable_id)).aestronglyMeasurable 2
                (ae_of_all _ fun r => by
                  change ‖F0 p.1 r a - F0 (Function.update p.1 i p.2) r a‖ ≤ 2
                  rw [Real.norm_eq_abs]
                  have htri := abs_sub_le (F0 p.1 r a) 0 (F0 (Function.update p.1 i p.2) r a)
                  simp only [sub_zero, zero_sub, abs_neg] at htri
                  linarith [hF0_coord_bdd p.1 r a, hF0_coord_bdd (Function.update p.1 i p.2) r a])).abs
                (integrable_const 2) (fun r => by
                  change |F0 p.1 r a - F0 (Function.update p.1 i p.2) r a| ≤ 2
                  have htri := abs_sub_le (F0 p.1 r a) 0 (F0 (Function.update p.1 i p.2) r a)
                  simp only [sub_zero, zero_sub, abs_neg] at htri
                  linarith [hF0_coord_bdd p.1 r a, hF0_coord_bdd (Function.update p.1 i p.2) r a])
            _ = 2 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        exact mul_le_mul_of_nonneg_left hbdd (abs_nonneg _)
      rw [← integral_finset_sum' Finset.univ fun a _ => hint_term a]
      have hdot_eq : ∀ p : (Fin n → Vec d) × Vec d,
          (∑ a : Fin d, p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)) =
          ∫ r, dot (p.1 i) (F0 p.1 r - F0 (Function.update p.1 i p.2) r) ∂ρ_R := by
        intro p
        have hint_r : ∀ a : Fin d, Integrable (fun r => p.1 i a * (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a)) ρ_R := fun a =>
          (Integrable.of_bound (((hF0_meas a).comp (Measurable.prodMk (measurable_const (a := p.1)) measurable_id)).sub
            ((hF0_meas a).comp (Measurable.prodMk (measurable_const (a := Function.update p.1 i p.2)) measurable_id))).aestronglyMeasurable 2
            (ae_of_all _ fun r => by
              simp only [Pi.sub_apply, Function.comp_apply, id_eq, Real.norm_eq_abs]
              have htri := abs_sub_le (F0 p.1 r a) 0 (F0 (Function.update p.1 i p.2) r a)
              simp only [sub_zero, zero_sub, abs_neg] at htri
              linarith [hF0_coord_bdd p.1 r a, hF0_coord_bdd (Function.update p.1 i p.2) r a])).const_mul _
        have h1 : (∑ a : Fin d, p.1 i a * ∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R) =
            ∫ r, ∑ a : Fin d, p.1 i a * (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R := by
          rw [integral_finset_sum' Finset.univ fun a _ => hint_r a]
          exact Finset.sum_congr rfl fun a _ => (integral_const_mul _ _).symm
        rw [h1]; rfl
      -- Good/bad pointwise bound: dot (p.1 i) (F0 - F0') ≤ 32 η_b (√(Xᵀ V' X)/B0' + |Xᵀ b'|/B0') + 1_{bad} 2 ‖X‖
      have hpt_r : ∀ (p : (Fin n → Vec d) × Vec d) (r : R),
          dot (p.1 i) (F0 p.1 r - F0 (Function.update p.1 i p.2) r) ≤
          32 * η_b * (Real.sqrt (dot (p.1 i) ((V_fn (Function.update p.1 i p.2) r).mulVec (p.1 i))) / B0 (Function.update p.1 i p.2) r +
            |dot (p.1 i) (b_fn (Function.update p.1 i p.2) r)| / B0 (Function.update p.1 i p.2) r) +
          (G p.1 (Function.update p.1 i p.2))ᶜ.indicator (fun _ => 2 * euclidNorm (p.1 i)) r := by
        intro p r
        set D' := Function.update p.1 i p.2
        have hnb : Neighboring p.1 D' := ⟨i, fun j hj => (Function.update_of_ne hj p.2 p.1).symm⟩
        by_cases hr : r ∈ G p.1 D'
        · rw [Set.indicator_of_notMem (by simp [hr]), add_zero]
          by_cases hmax : 0 < max (w p.1 r) (w D' r)
          · obtain ⟨hw_lip, hV_sens, hb_sens⟩ := hG_sens p.1 D' r hnb hr hmax
            -- 1. |tr V - tr V'| ≤ η_V tr V'
            have htr_diff : |(V_fn p.1 r).trace - (V_fn D' r).trace| ≤ η_V * (V_fn D' r).trace := by
              have h1 : (V_fn p.1 r).trace - (V_fn D' r).trace =
                  ∑ k : Fin d, dot (stdBasis k) ((V_fn p.1 r - V_fn D' r).mulVec (stdBasis k)) := by
                simp [Matrix.trace, dot, stdBasis, Matrix.mulVec, dotProduct]
              have h2 : (V_fn D' r).trace = ∑ k : Fin d, dot (stdBasis k) ((V_fn D' r).mulVec (stdBasis k)) := by
                simp [Matrix.trace, dot, stdBasis, Matrix.mulVec, dotProduct]
              rw [h1, h2, Finset.mul_sum]
              exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => hV_sens (stdBasis k))
            -- 2. |√(tr V) - √(tr V')| ≤ η_V √(tr V')
            have hsqrt_tr : |Real.sqrt (V_fn p.1 r).trace - Real.sqrt (V_fn D' r).trace| ≤ η_V * Real.sqrt (V_fn D' r).trace := by
              have hnn := psd_trace_nonneg (hV_psd p.1 r)
              have hnn' := psd_trace_nonneg (hV_psd D' r)
              by_cases h0 : (V_fn D' r).trace = 0
              · have h1 : (V_fn p.1 r).trace = 0 := by
                  rw [h0, mul_zero, sub_zero, abs_le] at htr_diff; linarith
                simp [h0, h1]
              · have hpos' : 0 < (V_fn D' r).trace := lt_of_le_of_ne hnn' (Ne.symm h0)
                have hsum_pos : 0 < Real.sqrt (V_fn p.1 r).trace + Real.sqrt (V_fn D' r).trace :=
                  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hpos')
                have hprod : |Real.sqrt (V_fn p.1 r).trace - Real.sqrt (V_fn D' r).trace| *
                    (Real.sqrt (V_fn p.1 r).trace + Real.sqrt (V_fn D' r).trace) =
                    |(V_fn p.1 r).trace - (V_fn D' r).trace| := by
                  rw [← abs_of_pos hsum_pos, ← abs_mul]
                  congr 1; nlinarith [Real.sq_sqrt hnn, Real.sq_sqrt hnn']
                have h1 : |Real.sqrt (V_fn p.1 r).trace - Real.sqrt (V_fn D' r).trace| * Real.sqrt (V_fn D' r).trace ≤
                    η_V * Real.sqrt (V_fn D' r).trace * Real.sqrt (V_fn D' r).trace := by
                  calc |Real.sqrt (V_fn p.1 r).trace - Real.sqrt (V_fn D' r).trace| * Real.sqrt (V_fn D' r).trace
                      ≤ |Real.sqrt (V_fn p.1 r).trace - Real.sqrt (V_fn D' r).trace| *
                        (Real.sqrt (V_fn p.1 r).trace + Real.sqrt (V_fn D' r).trace) :=
                        mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (V_fn p.1 r).trace]) (abs_nonneg _)
                    _ = |(V_fn p.1 r).trace - (V_fn D' r).trace| := hprod
                    _ ≤ η_V * (V_fn D' r).trace := htr_diff
                    _ = η_V * Real.sqrt (V_fn D' r).trace * Real.sqrt (V_fn D' r).trace := by
                        rw [mul_assoc, Real.mul_self_sqrt hnn']
                exact le_of_mul_le_mul_right h1 (Real.sqrt_pos.mpr hpos')
            -- 3. ‖b - b'‖₂ ≤ η_b √(tr V')
            have hb_norm : euclidNorm (b_fn p.1 r - b_fn D' r) ≤ η_b * Real.sqrt (V_fn D' r).trace := by
              have hsq : euclidNormSq (b_fn p.1 r - b_fn D' r) ≤ η_b ^ 2 * (V_fn D' r).trace := by
                unfold euclidNormSq
                have htr_sum : (V_fn D' r).trace = ∑ k : Fin d, dot (stdBasis k) ((V_fn D' r).mulVec (stdBasis k)) := by
                  simp [Matrix.trace, dot, stdBasis, Matrix.mulVec, dotProduct]
                rw [htr_sum, Finset.mul_sum]
                refine Finset.sum_le_sum fun k _ => ?_
                have hk := hb_sens (stdBasis k)
                have hdk : dot (stdBasis k) (b_fn p.1 r - b_fn D' r) = b_fn p.1 r k - b_fn D' r k := by
                  simp [dot, stdBasis]
                rw [hdk] at hk
                have hnn_k := psd_quadForm_nonneg (hV_psd D' r) (stdBasis k)
                have hsq_k : (b_fn p.1 r k - b_fn D' r k) ^ 2 ≤ (η_b * Real.sqrt (dot (stdBasis k) ((V_fn D' r).mulVec (stdBasis k)))) ^ 2 := by
                  rw [← sq_abs]
                  nlinarith [abs_nonneg (b_fn p.1 r k - b_fn D' r k),
                    mul_nonneg hη_b_nn (Real.sqrt_nonneg (dot (stdBasis k) ((V_fn D' r).mulVec (stdBasis k))))]
                rwa [mul_pow, Real.sq_sqrt hnn_k] at hsq_k
              have h1 : (euclidNorm (b_fn p.1 r - b_fn D' r)) ^ 2 ≤ (η_b * Real.sqrt (V_fn D' r).trace) ^ 2 := by
                rw [euclidNorm_sq, mul_pow, Real.sq_sqrt (psd_trace_nonneg (hV_psd D' r))]; exact hsq
              nlinarith [euclidNorm_nonneg (b_fn p.1 r - b_fn D' r), mul_nonneg hη_b_nn (Real.sqrt_nonneg (V_fn D' r).trace)]
            -- 4. |B0 - B0'| ≤ (η_V + η_b) * B0' and B0 ≥ (1/2) B0'
            have hB_diff : |B0 p.1 r - B0 D' r| ≤ (η_V + η_b) * B0 D' r := by
              have hBsq_diff : |(B0 p.1 r) ^ 2 - (B0 D' r) ^ 2| ≤
                  (|Real.sqrt (V_fn p.1 r).trace - Real.sqrt (V_fn D' r).trace| + euclidNorm (b_fn p.1 r - b_fn D' r)) *
                  (B0 p.1 r + B0 D' r) := by
                have htr_le : Real.sqrt (V_fn p.1 r).trace + Real.sqrt (V_fn D' r).trace ≤ B0 p.1 r + B0 D' r := by
                  have h1 : Real.sqrt (V_fn p.1 r).trace ≤ B0 p.1 r :=
                    Real.sqrt_le_sqrt (by linarith [hα2, euclidNormSq_nonneg (b_fn p.1 r)])
                  have h2 : Real.sqrt (V_fn D' r).trace ≤ B0 D' r :=
                    Real.sqrt_le_sqrt (by linarith [hα2, euclidNormSq_nonneg (b_fn D' r)])
                  linarith
                have hb_le : euclidNorm (b_fn p.1 r) + euclidNorm (b_fn D' r) ≤ B0 p.1 r + B0 D' r := by
                  have h1 : euclidNorm (b_fn p.1 r) ≤ B0 p.1 r :=
                    Real.sqrt_le_sqrt (by linarith [hα2, psd_trace_nonneg (hV_psd p.1 r)])
                  have h2 : euclidNorm (b_fn D' r) ≤ B0 D' r :=
                    Real.sqrt_le_sqrt (by linarith [hα2, psd_trace_nonneg (hV_psd D' r)])
                  linarith
                have hbn_diff : |euclidNorm (b_fn p.1 r) - euclidNorm (b_fn D' r)| ≤ euclidNorm (b_fn p.1 r - b_fn D' r) := by
                  rw [abs_le]; constructor
                  · have h1 := euclidNorm_add_le (b_fn p.1 r) (b_fn D' r - b_fn p.1 r)
                    have heq : b_fn p.1 r + (b_fn D' r - b_fn p.1 r) = b_fn D' r := by ext k; simp
                    have hneg : euclidNorm (b_fn D' r - b_fn p.1 r) = euclidNorm (b_fn p.1 r - b_fn D' r) := by
                      unfold euclidNorm euclidNormSq; congr 1; exact Finset.sum_congr rfl fun k _ => by simp; ring
                    rw [heq, hneg] at h1; linarith
                  · have h1 := euclidNorm_add_le (b_fn D' r) (b_fn p.1 r - b_fn D' r)
                    have heq : b_fn D' r + (b_fn p.1 r - b_fn D' r) = b_fn p.1 r := by ext k; simp
                    rw [heq] at h1; linarith
                rw [hB0_sq p.1 r, hB0_sq D' r]
                have hexp : den0 p.1 r - den0 D' r =
                    ((V_fn p.1 r).trace - (V_fn D' r).trace) + (euclidNormSq (b_fn p.1 r) - euclidNormSq (b_fn D' r)) := by
                  dsimp only [den0, c0]; ring
                rw [hexp]
                have h1 : |(V_fn p.1 r).trace - (V_fn D' r).trace| =
                    |Real.sqrt (V_fn p.1 r).trace - Real.sqrt (V_fn D' r).trace| *
                    (Real.sqrt (V_fn p.1 r).trace + Real.sqrt (V_fn D' r).trace) := by
                  rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul]
                  congr 1; nlinarith [Real.sq_sqrt (psd_trace_nonneg (hV_psd p.1 r)), Real.sq_sqrt (psd_trace_nonneg (hV_psd D' r))]
                have h2 : |euclidNormSq (b_fn p.1 r) - euclidNormSq (b_fn D' r)| =
                    |euclidNorm (b_fn p.1 r) - euclidNorm (b_fn D' r)| * (euclidNorm (b_fn p.1 r) + euclidNorm (b_fn D' r)) := by
                  rw [← abs_of_nonneg (add_nonneg (euclidNorm_nonneg _) (euclidNorm_nonneg _)), ← abs_mul]
                  congr 1; nlinarith [euclidNorm_sq (b_fn p.1 r), euclidNorm_sq (b_fn D' r)]
                have htri := abs_add_le ((V_fn p.1 r).trace - (V_fn D' r).trace) (euclidNormSq (b_fn p.1 r) - euclidNormSq (b_fn D' r))
                calc |((V_fn p.1 r).trace - (V_fn D' r).trace) + (euclidNormSq (b_fn p.1 r) - euclidNormSq (b_fn D' r))|
                    ≤ |Real.sqrt (V_fn p.1 r).trace - Real.sqrt (V_fn D' r).trace| * (B0 p.1 r + B0 D' r) +
                      euclidNorm (b_fn p.1 r - b_fn D' r) * (B0 p.1 r + B0 D' r) := by
                      have ha : |Real.sqrt (V_fn p.1 r).trace - Real.sqrt (V_fn D' r).trace| *
                          (Real.sqrt (V_fn p.1 r).trace + Real.sqrt (V_fn D' r).trace) ≤
                          |Real.sqrt (V_fn p.1 r).trace - Real.sqrt (V_fn D' r).trace| * (B0 p.1 r + B0 D' r) :=
                        mul_le_mul_of_nonneg_left htr_le (abs_nonneg _)
                      have hb : |euclidNorm (b_fn p.1 r) - euclidNorm (b_fn D' r)| *
                          (euclidNorm (b_fn p.1 r) + euclidNorm (b_fn D' r)) ≤
                          euclidNorm (b_fn p.1 r - b_fn D' r) * (B0 p.1 r + B0 D' r) :=
                        mul_le_mul hbn_diff hb_le (add_nonneg (euclidNorm_nonneg _) (euclidNorm_nonneg _)) (euclidNorm_nonneg _)
                      linarith
                  _ = _ := by ring
              have hprod : |(B0 p.1 r) ^ 2 - (B0 D' r) ^ 2| = |B0 p.1 r - B0 D' r| * (B0 p.1 r + B0 D' r) := by
                rw [← abs_of_pos (add_pos (hB0_pos p.1 r) (hB0_pos D' r)), ← abs_mul]; congr 1; ring
              rw [hprod] at hBsq_diff
              have hle := le_of_mul_le_mul_right hBsq_diff (add_pos (hB0_pos p.1 r) (hB0_pos D' r))
              have htr'_le_B' : Real.sqrt (V_fn D' r).trace ≤ B0 D' r :=
                Real.sqrt_le_sqrt (by linarith [hα2, euclidNormSq_nonneg (b_fn D' r)])
              nlinarith [hsqrt_tr, hb_norm, htr'_le_B']
            have hB_ge_half : (1 / 2 : ℝ) * B0 D' r ≤ B0 p.1 r := by
              have h1 := (abs_le.mp hB_diff).1
              nlinarith [hB0_pos D' r]
            -- 5. Expand F0 - F0' = w (b - b')/B0 + w b' (B0' - B0)/(B0 B0') + (w - w') b'/B0'
            have hexp : dot (p.1 i) (F0 p.1 r - F0 D' r) =
                (w p.1 r / B0 p.1 r) * dot (p.1 i) (b_fn p.1 r - b_fn D' r) +
                (w p.1 r * (B0 D' r - B0 p.1 r) / (B0 p.1 r * B0 D' r) + (w p.1 r - w D' r) / B0 D' r) *
                dot (p.1 i) (b_fn D' r) := by
              simp only [dot, Pi.sub_apply, F0, Finset.mul_sum]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hBne : B0 p.1 r ≠ 0 := (hB0_pos p.1 r).ne'
              have hB'ne : B0 D' r ≠ 0 := (hB0_pos D' r).ne'
              field_simp; ring
            rw [hexp]
            have ht1 : |(w p.1 r / B0 p.1 r) * dot (p.1 i) (b_fn p.1 r - b_fn D' r)| ≤
                2 * η_b * (Real.sqrt (dot (p.1 i) ((V_fn D' r).mulVec (p.1 i))) / B0 D' r) := by
              rw [abs_mul, abs_of_nonneg (div_nonneg (hw_nn p.1 r) (hB0_pos p.1 r).le)]
              have hinv : w p.1 r / B0 p.1 r ≤ 2 / B0 D' r := by
                rw [div_le_div_iff₀ (hB0_pos p.1 r) (hB0_pos D' r)]
                nlinarith [hw_le1 p.1 r, hB_ge_half, hB0_pos D' r]
              calc w p.1 r / B0 p.1 r * |dot (p.1 i) (b_fn p.1 r - b_fn D' r)|
                  ≤ (2 / B0 D' r) * (η_b * Real.sqrt (dot (p.1 i) ((V_fn D' r).mulVec (p.1 i)))) :=
                    mul_le_mul hinv (hb_sens (p.1 i)) (abs_nonneg _) (by positivity)
                _ = 2 * η_b * (Real.sqrt (dot (p.1 i) ((V_fn D' r).mulVec (p.1 i))) / B0 D' r) := by ring
            have ht2 : |(w p.1 r * (B0 D' r - B0 p.1 r) / (B0 p.1 r * B0 D' r) + (w p.1 r - w D' r) / B0 D' r) *
                dot (p.1 i) (b_fn D' r)| ≤ 32 * η_b * (|dot (p.1 i) (b_fn D' r)| / B0 D' r) := by
              rw [abs_mul]
              have hcoef : |w p.1 r * (B0 D' r - B0 p.1 r) / (B0 p.1 r * B0 D' r) + (w p.1 r - w D' r) / B0 D' r| ≤
                  32 * η_b / B0 D' r := by
                have hc1 : |w p.1 r * (B0 D' r - B0 p.1 r) / (B0 p.1 r * B0 D' r)| ≤ (2 * (η_V + η_b)) / B0 D' r := by
                  rw [abs_div, abs_mul, abs_of_nonneg (hw_nn p.1 r), abs_sub_comm,
                      abs_of_pos (mul_pos (hB0_pos p.1 r) (hB0_pos D' r)),
                      div_le_div_iff₀ (mul_pos (hB0_pos p.1 r) (hB0_pos D' r)) (hB0_pos D' r)]
                  have h1 : w p.1 r * |B0 p.1 r - B0 D' r| ≤ (η_V + η_b) * B0 D' r := by
                    calc w p.1 r * |B0 p.1 r - B0 D' r| ≤ 1 * ((η_V + η_b) * B0 D' r) :=
                          mul_le_mul (hw_le1 p.1 r) hB_diff (abs_nonneg _) zero_le_one
                      _ = (η_V + η_b) * B0 D' r := one_mul _
                  calc w p.1 r * |B0 p.1 r - B0 D' r| * B0 D' r
                      ≤ ((η_V + η_b) * B0 D' r) * B0 D' r := mul_le_mul_of_nonneg_right h1 (hB0_pos D' r).le
                    _ = 2 * (η_V + η_b) * ((1 / 2 : ℝ) * B0 D' r * B0 D' r) := by ring
                    _ ≤ 2 * (η_V + η_b) * (B0 p.1 r * B0 D' r) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB_ge_half (hB0_pos D' r).le)
                          (mul_nonneg (by norm_num) (add_nonneg hη_V_nn hη_b_nn))
                have hc2 : |(w p.1 r - w D' r) / B0 D' r| ≤ (10 * η_b) / B0 D' r := by
                  rw [abs_div, abs_of_pos (hB0_pos D' r)]
                  exact div_le_div_of_nonneg_right (by linarith) (hB0_pos D' r).le
                have htri := abs_add_le (w p.1 r * (B0 D' r - B0 p.1 r) / (B0 p.1 r * B0 D' r)) ((w p.1 r - w D' r) / B0 D' r)
                have h3 : (2 * (η_V + η_b)) / B0 D' r + (10 * η_b) / B0 D' r ≤ (32 * η_b) / B0 D' r := by
                  rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (hB0_pos D' r).le
                linarith
              calc |_| * |dot (p.1 i) (b_fn D' r)| ≤ (32 * η_b / B0 D' r) * |dot (p.1 i) (b_fn D' r)| :=
                    mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
                _ = 32 * η_b * (|dot (p.1 i) (b_fn D' r)| / B0 D' r) := by ring
            have h1 := le_trans (le_abs_self _) ht1
            have h2 := le_trans (le_abs_self _) ht2
            have hsq_nn : 0 ≤ Real.sqrt (dot (p.1 i) ((V_fn D' r).mulVec (p.1 i))) / B0 D' r :=
              div_nonneg (Real.sqrt_nonneg _) (hB0_pos D' r).le
            nlinarith
          · push Not at hmax
            have hw0 : w p.1 r = 0 := le_antisymm (le_trans (le_max_left _ _) hmax) (hw_nn p.1 r)
            have hw'0 : w D' r = 0 := le_antisymm (le_trans (le_max_right _ _) hmax) (hw_nn D' r)
            have hdiff0 : F0 p.1 r - F0 D' r = 0 := by ext a; simp [F0, hw0, hw'0]
            rw [hdiff0]; simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
            exact mul_nonneg (by positivity) (add_nonneg (div_nonneg (Real.sqrt_nonneg _) (hB0_pos D' r).le)
              (div_nonneg (abs_nonneg _) (hB0_pos D' r).le))
        · rw [Set.indicator_of_mem (by simp [hr])]
          have hcs := cauchy_schwarz_dot (p.1 i) (F0 p.1 r - F0 D' r)
          have hnorm_diff : euclidNorm (F0 p.1 r - F0 D' r) ≤ 2 := by
            have h1 := euclidNorm_add_le (F0 p.1 r) (-F0 D' r)
            have hneg : euclidNorm (-F0 D' r) = euclidNorm (F0 D' r) := by unfold euclidNorm euclidNormSq; simp
            rw [sub_eq_add_neg]; linarith [hF0_norm p.1 r, hF0_norm D' r]
          have h1 : dot (p.1 i) (F0 p.1 r - F0 D' r) ≤ 2 * euclidNorm (p.1 i) := by
            calc dot (p.1 i) (F0 p.1 r - F0 D' r) ≤ |dot (p.1 i) (F0 p.1 r - F0 D' r)| := le_abs_self _
              _ ≤ euclidNorm (p.1 i) * euclidNorm (F0 p.1 r - F0 D' r) := hcs
              _ ≤ euclidNorm (p.1 i) * 2 := mul_le_mul_of_nonneg_left hnorm_diff (euclidNorm_nonneg _)
              _ = 2 * euclidNorm (p.1 i) := mul_comm _ _
          have hnn : 0 ≤ 32 * η_b * (Real.sqrt (dot (p.1 i) ((V_fn D' r).mulVec (p.1 i))) / B0 D' r +
              |dot (p.1 i) (b_fn D' r)| / B0 D' r) :=
            mul_nonneg (by positivity) (add_nonneg (div_nonneg (Real.sqrt_nonneg _) (hB0_pos D' r).le)
              (div_nonneg (abs_nonneg _) (hB0_pos D' r).le))
          linarith
      -- Integrate over r and p, using swap for the primed term (≤ 2)!
      have hnorm_int_p : Integrable (fun p : (Fin n → Vec d) × Vec d => euclidNorm (p.1 i)) (μ0.prod (stdGaussian d)) :=
        hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_euclidNorm d)
      have hnorm_le_p : (∫ p : (Fin n → Vec d) × Vec d, euclidNorm (p.1 i) ∂(μ0.prod (stdGaussian d))) ≤ Real.sqrt (d : ℝ) := by
        have h1 : (∫ x : Vec d, euclidNorm x ∂(stdGaussian d)) =
            ∫ p : (Fin n → Vec d) × Vec d, euclidNorm (p.1 i) ∂(μ0.prod (stdGaussian d)) := by
          conv_lhs => rw [← hmp_i.map_eq]
          exact integral_map hmp_i.measurable.aemeasurable
            (by rw [hmp_i.map_eq]; exact (stdGaussian_integrable_euclidNorm d).aestronglyMeasurable)
        rw [← h1]; exact stdGaussian_euclidNorm_integral_le d
      have hmp_sw := measurePreserving_swap_coord (n := n) (d := d) i
      have hpt_dom : ∀ (D : Fin n → Vec d) (r : R) (x : Vec d),
          Real.sqrt (dot x ((V_fn D r).mulVec x)) / B0 D r + |dot x (b_fn D r)| / B0 D r ≤ 2 * euclidNorm x := by
        intro D r x
        have h1 : Real.sqrt (dot x ((V_fn D r).mulVec x)) ≤ B0 D r * euclidNorm x := by
          have hq := psd_quad_le_trace_mul_normSq (hV_psd D r) x
          have htr_le : (V_fn D r).trace ≤ (B0 D r) ^ 2 := by
            rw [hB0_sq D r]; dsimp only [den0, c0]; linarith [hα2, euclidNormSq_nonneg (b_fn D r)]
          have hsq : dot x ((V_fn D r).mulVec x) ≤ (B0 D r * euclidNorm x) ^ 2 := by
            rw [mul_pow, euclidNorm_sq]; nlinarith [euclidNormSq_nonneg x]
          calc Real.sqrt (dot x ((V_fn D r).mulVec x)) ≤ Real.sqrt ((B0 D r * euclidNorm x) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = B0 D r * euclidNorm x := Real.sqrt_sq (mul_nonneg (hB0_pos D r).le (euclidNorm_nonneg x))
        have h2 : |dot x (b_fn D r)| ≤ B0 D r * euclidNorm x := by
          have hb_le : euclidNorm (b_fn D r) ≤ B0 D r :=
            Real.sqrt_le_sqrt (by linarith [hα2, psd_trace_nonneg (hV_psd D r)])
          calc |dot x (b_fn D r)| ≤ euclidNorm x * euclidNorm (b_fn D r) := cauchy_schwarz_dot _ _
            _ ≤ euclidNorm x * B0 D r := mul_le_mul_of_nonneg_left hb_le (euclidNorm_nonneg _)
            _ = B0 D r * euclidNorm x := mul_comm _ _
        have h1' : Real.sqrt (dot x ((V_fn D r).mulVec x)) / B0 D r ≤ euclidNorm x :=
          (div_le_iff₀ (hB0_pos D r)).mpr (by linarith)
        have h2' : |dot x (b_fn D r)| / B0 D r ≤ euclidNorm x :=
          (div_le_iff₀ (hB0_pos D r)).mpr (by linarith)
        linarith
      let ψ : (Fin n → Vec d) × Vec d → ℝ := fun p =>
        ∫ r, (Real.sqrt (dot p.2 ((V_fn p.1 r).mulVec p.2)) / B0 p.1 r + |dot p.2 (b_fn p.1 r)| / B0 p.1 r) ∂ρ_R
      have hψ_meas : Measurable ψ := by
        refine measurable_integral_prod_right (f := fun q : ((Fin n → Vec d) × Vec d) × R =>
          Real.sqrt (dot q.1.2 ((V_fn q.1.1 q.2).mulVec q.1.2)) / B0 q.1.1 q.2 +
            |dot q.1.2 (b_fn q.1.1 q.2)| / B0 q.1.1 q.2) ?_
        have hq1 : Measurable (fun q : ((Fin n → Vec d) × Vec d) × R =>
            dot q.1.2 ((V_fn q.1.1 q.2).mulVec q.1.2)) := by
          simp only [dot, Matrix.mulVec, dotProduct]
          exact Finset.measurable_sum Finset.univ fun j _ =>
            ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).mul
              (Finset.measurable_sum Finset.univ fun a _ =>
                ((hV_meas j a).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
                  ((measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)))
        have hq2 : Measurable (fun q : ((Fin n → Vec d) × Vec d) × R => dot q.1.2 (b_fn q.1.1 q.2)) := by
          simp only [dot]
          exact Finset.measurable_sum Finset.univ fun a _ =>
            ((measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)).mul
              ((hb_meas a).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        have hBm : Measurable (fun q : ((Fin n → Vec d) × Vec d) × R => B0 q.1.1 q.2) :=
          hB0_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
        exact ((Real.continuous_sqrt.measurable.comp hq1).div hBm).add ((continuous_abs.measurable.comp hq2).div hBm)
      have hψ_inner_int : ∀ (D : Fin n → Vec d) (x : Vec d),
          Integrable (fun r => Real.sqrt (dot x ((V_fn D r).mulVec x)) / B0 D r + |dot x (b_fn D r)| / B0 D r) ρ_R := by
        intro D x
        have hm : Measurable (fun r => Real.sqrt (dot x ((V_fn D r).mulVec x)) / B0 D r + |dot x (b_fn D r)| / B0 D r) := by
          have hq1 : Measurable (fun r => dot x ((V_fn D r).mulVec x)) := by
            simp only [dot, Matrix.mulVec, dotProduct]
            exact Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul
              (Finset.measurable_sum Finset.univ fun a _ =>
                ((hV_meas j a).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id)).mul measurable_const)
          have hq2 : Measurable (fun r => dot x (b_fn D r)) :=
            Finset.measurable_sum Finset.univ fun a _ => measurable_const.mul
              ((hb_meas a).comp (Measurable.prodMk (measurable_const (a := D)) measurable_id))
          have hBm : Measurable (fun r => B0 D r) :=
            hB0_meas.comp (Measurable.prodMk (measurable_const (a := D)) measurable_id)
          exact ((Real.continuous_sqrt.measurable.comp hq1).div hBm).add ((continuous_abs.measurable.comp hq2).div hBm)
        refine Integrable.of_bound hm.aestronglyMeasurable (2 * euclidNorm x) (ae_of_all _ fun r => ?_)
        rw [Real.norm_of_nonneg (add_nonneg (div_nonneg (Real.sqrt_nonneg _) (hB0_pos D r).le)
          (div_nonneg (abs_nonneg _) (hB0_pos D r).le))]
        exact hpt_dom D r x
      have hψ_int : Integrable ψ (μ0.prod (stdGaussian d)) := by
        have hdom : Integrable (fun p : (Fin n → Vec d) × Vec d => 2 * euclidNorm p.2) (μ0.prod (stdGaussian d)) :=
          ((stdGaussian_integrable_euclidNorm d).const_mul 2).comp_snd μ0
        refine hdom.mono' hψ_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun r =>
          add_nonneg (div_nonneg (Real.sqrt_nonneg _) (hB0_pos p.1 r).le) (div_nonneg (abs_nonneg _) (hB0_pos p.1 r).le))]
        calc ψ p ≤ ∫ _r, (2 * euclidNorm p.2) ∂ρ_R :=
              integral_mono (hψ_inner_int p.1 p.2) (integrable_const _) (fun r => hpt_dom p.1 r p.2)
          _ = 2 * euclidNorm p.2 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hψ_swap_le : (∫ p : (Fin n → Vec d) × Vec d,
          ∫ r, (Real.sqrt (dot (p.1 i) ((V_fn (Function.update p.1 i p.2) r).mulVec (p.1 i))) / B0 (Function.update p.1 i p.2) r +
            |dot (p.1 i) (b_fn (Function.update p.1 i p.2) r)| / B0 (Function.update p.1 i p.2) r) ∂ρ_R
          ∂(μ0.prod (stdGaussian d))) ≤ 2 := by
        have hsw_eq : (∫ p : (Fin n → Vec d) × Vec d,
            ∫ r, (Real.sqrt (dot (p.1 i) ((V_fn (Function.update p.1 i p.2) r).mulVec (p.1 i))) / B0 (Function.update p.1 i p.2) r +
              |dot (p.1 i) (b_fn (Function.update p.1 i p.2) r)| / B0 (Function.update p.1 i p.2) r) ∂ρ_R
            ∂(μ0.prod (stdGaussian d))) = ∫ p, ψ p ∂(μ0.prod (stdGaussian d)) := by
          conv_rhs => rw [← hmp_sw.map_eq]
          exact (integral_map hmp_sw.measurable.aemeasurable (by rw [hmp_sw.map_eq]; exact hψ_meas.aestronglyMeasurable)).symm
        rw [hsw_eq, integral_prod _ hψ_int]
        have hinner_D : ∀ D, (∫ x : Vec d, ψ (D, x) ∂(stdGaussian d)) ≤ 2 := by
          intro D
          have hint_xr : Integrable (fun xr : Vec d × R =>
              Real.sqrt (dot xr.1 ((V_fn D xr.2).mulVec xr.1)) / B0 D xr.2 + |dot xr.1 (b_fn D xr.2)| / B0 D xr.2)
              ((stdGaussian d).prod ρ_R) := by
            have hdom : Integrable (fun xr : Vec d × R => 2 * euclidNorm xr.1) ((stdGaussian d).prod ρ_R) :=
              ((stdGaussian_integrable_euclidNorm d).const_mul 2).comp_fst ρ_R
            have hm : Measurable (fun xr : Vec d × R =>
                Real.sqrt (dot xr.1 ((V_fn D xr.2).mulVec xr.1)) / B0 D xr.2 + |dot xr.1 (b_fn D xr.2)| / B0 D xr.2) := by
              have hq1 : Measurable (fun xr : Vec d × R => dot xr.1 ((V_fn D xr.2).mulVec xr.1)) := by
                simp only [dot, Matrix.mulVec, dotProduct]
                exact Finset.measurable_sum Finset.univ fun j _ => ((measurable_pi_apply j).comp measurable_fst).mul
                  (Finset.measurable_sum Finset.univ fun a _ =>
                    ((hV_meas j a).comp (Measurable.prodMk (measurable_const (a := D)) measurable_snd)).mul
                      ((measurable_pi_apply a).comp measurable_fst))
              have hq2 : Measurable (fun xr : Vec d × R => dot xr.1 (b_fn D xr.2)) :=
                Finset.measurable_sum Finset.univ fun a _ => ((measurable_pi_apply a).comp measurable_fst).mul
                  ((hb_meas a).comp (Measurable.prodMk (measurable_const (a := D)) measurable_snd))
              have hBm : Measurable (fun xr : Vec d × R => B0 D xr.2) :=
                hB0_meas.comp (Measurable.prodMk (measurable_const (a := D)) measurable_snd)
              exact ((Real.continuous_sqrt.measurable.comp hq1).div hBm).add ((continuous_abs.measurable.comp hq2).div hBm)
            refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun ⟨x, r⟩ => ?_)
            rw [Real.norm_of_nonneg (add_nonneg (div_nonneg (Real.sqrt_nonneg _) (hB0_pos D r).le)
              (div_nonneg (abs_nonneg _) (hB0_pos D r).le))]
            exact hpt_dom D r x
          have hfub := integral_integral_swap (f := fun x r =>
            Real.sqrt (dot x ((V_fn D r).mulVec x)) / B0 D r + |dot x (b_fn D r)| / B0 D r) hint_xr
          change (∫ x : Vec d, ∫ r : R, _ ∂ρ_R ∂(stdGaussian d)) ≤ 2
          rw [hfub]
          have hper_r : ∀ r, (∫ x : Vec d, (Real.sqrt (dot x ((V_fn D r).mulVec x)) / B0 D r +
              |dot x (b_fn D r)| / B0 D r) ∂(stdGaussian d)) ≤ 2 := by
            intro r
            have hi1 : Integrable (fun x : Vec d => Real.sqrt (dot x ((V_fn D r).mulVec x)) / B0 D r) (stdGaussian d) := by
              refine (stdGaussian_integrable_euclidNorm d).mono' ?_ (ae_of_all _ fun x => ?_)
              · have hq1 : Measurable (fun x : Vec d => dot x ((V_fn D r).mulVec x)) := by
                  simp only [dot, Matrix.mulVec, dotProduct]
                  exact Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).mul
                    (Finset.measurable_sum Finset.univ fun a _ => measurable_const.mul (measurable_pi_apply a))
                exact ((Real.continuous_sqrt.measurable.comp hq1).div_const _).aestronglyMeasurable
              · rw [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (hB0_pos D r).le)]
                have hq := psd_quad_le_trace_mul_normSq (hV_psd D r) x
                have htr_le : (V_fn D r).trace ≤ (B0 D r) ^ 2 := by
                  rw [hB0_sq D r]; dsimp only [den0, c0]; linarith [hα2, euclidNormSq_nonneg (b_fn D r)]
                have hsq : dot x ((V_fn D r).mulVec x) ≤ (B0 D r * euclidNorm x) ^ 2 := by
                  rw [mul_pow, euclidNorm_sq]; nlinarith [euclidNormSq_nonneg x]
                have h1 : Real.sqrt (dot x ((V_fn D r).mulVec x)) ≤ B0 D r * euclidNorm x := by
                  calc Real.sqrt (dot x ((V_fn D r).mulVec x)) ≤ Real.sqrt ((B0 D r * euclidNorm x) ^ 2) := Real.sqrt_le_sqrt hsq
                    _ = B0 D r * euclidNorm x := Real.sqrt_sq (mul_nonneg (hB0_pos D r).le (euclidNorm_nonneg x))
                exact (div_le_iff₀ (hB0_pos D r)).mpr (by linarith)
            have hi2 : Integrable (fun x : Vec d => |dot x (b_fn D r)| / B0 D r) (stdGaussian d) := by
              refine (stdGaussian_integrable_euclidNorm d).mono' ?_ (ae_of_all _ fun x => ?_)
              · exact ((continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun a _ => (measurable_pi_apply a).mul measurable_const)).div_const _).aestronglyMeasurable
              · rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (hB0_pos D r).le)]
                have hb_le : euclidNorm (b_fn D r) ≤ B0 D r :=
                  Real.sqrt_le_sqrt (by linarith [hα2, psd_trace_nonneg (hV_psd D r)])
                have h1 : |dot x (b_fn D r)| ≤ B0 D r * euclidNorm x := by
                  calc |dot x (b_fn D r)| ≤ euclidNorm x * euclidNorm (b_fn D r) := cauchy_schwarz_dot _ _
                    _ ≤ euclidNorm x * B0 D r := mul_le_mul_of_nonneg_left hb_le (euclidNorm_nonneg _)
                    _ = B0 D r * euclidNorm x := mul_comm _ _
                exact (div_le_iff₀ (hB0_pos D r)).mpr (by linarith)
            rw [integral_add hi1 hi2, integral_div, integral_div]
            have hb1 : (∫ x : Vec d, Real.sqrt (dot x ((V_fn D r).mulVec x)) ∂(stdGaussian d)) / B0 D r ≤ 1 := by
              rw [div_le_one (hB0_pos D r)]
              exact le_trans (stdGaussian_sqrt_quadForm_le (hV_psd D r))
                (Real.sqrt_le_sqrt (by linarith [hα2, euclidNormSq_nonneg (b_fn D r)]))
            have hb2 : (∫ x : Vec d, |dot x (b_fn D r)| ∂(stdGaussian d)) / B0 D r ≤ 1 := by
              rw [div_le_one (hB0_pos D r)]
              have hb_le : euclidNorm (b_fn D r) ≤ B0 D r :=
                Real.sqrt_le_sqrt (by linarith [hα2, psd_trace_nonneg (hV_psd D r)])
              have hcomm : (∫ x : Vec d, |dot x (b_fn D r)| ∂(stdGaussian d)) =
                  ∫ x : Vec d, |dot (b_fn D r) x| ∂(stdGaussian d) :=
                integral_congr_ae (ae_of_all _ fun x => by
                  dsimp only; congr 1; unfold dot; exact Finset.sum_congr rfl fun k _ => mul_comm (x k) (b_fn D r k))
              rw [hcomm]; exact le_trans (stdGaussian_abs_dot_le (b_fn D r)) hb_le
            linarith
          calc (∫ r : R, ∫ x : Vec d, _ ∂(stdGaussian d) ∂ρ_R)
              ≤ ∫ _r : R, (2 : ℝ) ∂ρ_R := integral_mono hint_xr.integral_prod_right (integrable_const 2) hper_r
            _ = 2 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        calc (∫ D, ∫ x : Vec d, ψ (D, x) ∂(stdGaussian d) ∂μ0)
            ≤ ∫ _D, (2 : ℝ) ∂μ0 := integral_mono hψ_int.integral_prod_left (integrable_const 2) hinner_D
          _ = 2 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hper_p : ∀ p : (Fin n → Vec d) × Vec d,
          (∑ a : Fin d, p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)) ≤
          32 * η_b * (∫ r, (Real.sqrt (dot (p.1 i) ((V_fn (Function.update p.1 i p.2) r).mulVec (p.1 i))) / B0 (Function.update p.1 i p.2) r +
            |dot (p.1 i) (b_fn (Function.update p.1 i p.2) r)| / B0 (Function.update p.1 i p.2) r) ∂ρ_R) +
          bad_prob * (2 * euclidNorm (p.1 i)) := by
        intro p
        rw [hdot_eq p]
        set D' := Function.update p.1 i p.2
        have hnb : Neighboring p.1 D' := ⟨i, fun j hj => (Function.update_of_ne hj p.2 p.1).symm⟩
        have hint_L : Integrable (fun r => dot (p.1 i) (F0 p.1 r - F0 D' r)) ρ_R := by
          have hm : Measurable (fun r => dot (p.1 i) (F0 p.1 r - F0 D' r)) :=
            Finset.measurable_sum Finset.univ fun a _ => measurable_const.mul
              (measurable_fix_fst_sub p.1 D' (hF0_meas a))
          refine Integrable.of_bound hm.aestronglyMeasurable (2 * euclidNorm (p.1 i)) (ae_of_all _ fun r => ?_)
          rw [Real.norm_eq_abs]
          have h1 := euclidNorm_add_le (F0 p.1 r) (-F0 D' r)
          have hneg : euclidNorm (-F0 D' r) = euclidNorm (F0 D' r) := by unfold euclidNorm euclidNormSq; simp
          have hnorm_diff : euclidNorm (F0 p.1 r - F0 D' r) ≤ 2 := by
            rw [sub_eq_add_neg]; linarith [hF0_norm p.1 r, hF0_norm D' r]
          calc |dot (p.1 i) (F0 p.1 r - F0 D' r)| ≤ euclidNorm (p.1 i) * euclidNorm (F0 p.1 r - F0 D' r) := cauchy_schwarz_dot _ _
            _ ≤ euclidNorm (p.1 i) * 2 := mul_le_mul_of_nonneg_left hnorm_diff (euclidNorm_nonneg _)
            _ = 2 * euclidNorm (p.1 i) := mul_comm _ _
        have hint_ind : Integrable ((G p.1 D')ᶜ.indicator (fun _ => 2 * euclidNorm (p.1 i))) ρ_R :=
          (integrable_const _).indicator (hG_meas p.1 D').compl
        calc (∫ r, dot (p.1 i) (F0 p.1 r - F0 D' r) ∂ρ_R)
            ≤ ∫ r, (32 * η_b * (Real.sqrt (dot (p.1 i) ((V_fn D' r).mulVec (p.1 i))) / B0 D' r +
                |dot (p.1 i) (b_fn D' r)| / B0 D' r) +
                (G p.1 D')ᶜ.indicator (fun _ => 2 * euclidNorm (p.1 i)) r) ∂ρ_R :=
              integral_mono hint_L (((hψ_inner_int D' (p.1 i)).const_mul _).add hint_ind) (hpt_r p)
          _ = 32 * η_b * (∫ r, (Real.sqrt (dot (p.1 i) ((V_fn D' r).mulVec (p.1 i))) / B0 D' r +
                |dot (p.1 i) (b_fn D' r)| / B0 D' r) ∂ρ_R) +
              ρ_R.real (G p.1 D')ᶜ * (2 * euclidNorm (p.1 i)) := by
              rw [integral_add ((hψ_inner_int D' (p.1 i)).const_mul _) hint_ind, integral_const_mul,
                  integral_indicator_const _ (hG_meas p.1 D').compl, smul_eq_mul]
          _ ≤ 32 * η_b * (∫ r, (Real.sqrt (dot (p.1 i) ((V_fn D' r).mulVec (p.1 i))) / B0 D' r +
                |dot (p.1 i) (b_fn D' r)| / B0 D' r) ∂ρ_R) + bad_prob * (2 * euclidNorm (p.1 i)) := by
              linarith [mul_le_mul_of_nonneg_right (hG_bad p.1 D' hnb) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (euclidNorm_nonneg (p.1 i)))]
      have hint_ψ_p : Integrable (fun p : (Fin n → Vec d) × Vec d =>
          ∫ r, (Real.sqrt (dot (p.1 i) ((V_fn (Function.update p.1 i p.2) r).mulVec (p.1 i))) / B0 (Function.update p.1 i p.2) r +
            |dot (p.1 i) (b_fn (Function.update p.1 i p.2) r)| / B0 (Function.update p.1 i p.2) r) ∂ρ_R)
          (μ0.prod (stdGaussian d)) :=
        hmp_sw.integrable_comp_of_integrable hψ_int
      calc (∫ p : (Fin n → Vec d) × Vec d,
            ∑ a : Fin d, p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)
            ∂(μ0.prod (stdGaussian d)))
          ≤ ∫ p : (Fin n → Vec d) × Vec d,
              (32 * η_b * (∫ r, (Real.sqrt (dot (p.1 i) ((V_fn (Function.update p.1 i p.2) r).mulVec (p.1 i))) / B0 (Function.update p.1 i p.2) r +
                |dot (p.1 i) (b_fn (Function.update p.1 i p.2) r)| / B0 (Function.update p.1 i p.2) r) ∂ρ_R) +
                bad_prob * (2 * euclidNorm (p.1 i))) ∂(μ0.prod (stdGaussian d)) :=
            integral_mono (integrable_finset_sum' Finset.univ fun a _ => hint_term a)
              ((hint_ψ_p.const_mul _).add ((hnorm_int_p.const_mul 2).const_mul _)) hper_p
        _ = 32 * η_b * (∫ p : (Fin n → Vec d) × Vec d,
              ∫ r, (Real.sqrt (dot (p.1 i) ((V_fn (Function.update p.1 i p.2) r).mulVec (p.1 i))) / B0 (Function.update p.1 i p.2) r +
                |dot (p.1 i) (b_fn (Function.update p.1 i p.2) r)| / B0 (Function.update p.1 i p.2) r) ∂ρ_R
              ∂(μ0.prod (stdGaussian d))) +
            bad_prob * (2 * ∫ p : (Fin n → Vec d) × Vec d, euclidNorm (p.1 i) ∂(μ0.prod (stdGaussian d))) := by
            rw [integral_add (hint_ψ_p.const_mul _) ((hnorm_int_p.const_mul 2).const_mul _),
                integral_const_mul, integral_const_mul, integral_const_mul]
        _ ≤ 32 * η_b * 2 + bad_prob * (2 * Real.sqrt (d : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hψ_swap_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hη_b_nn))
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_le_p (by norm_num : (0 : ℝ) ≤ 2)) hbad_nn)
        _ = 64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob := by ring
    calc (∑ i : Fin n, ∑ a : Fin d, ∫ p : (Fin n → Vec d) × Vec d,
          p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)
          ∂(μ0.prod (stdGaussian d)))
        ≤ ∑ _i : Fin n, (64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob) :=
          Finset.sum_le_sum fun i _ => hper_i i
      _ = (n : ℝ) * (64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_eq : (∑ a : Fin d, ∫ D, ∫ r, w D r * (1 / B0 D r * (1 - (b_fn D r a) ^ 2 / (B0 D r) ^ 2)) ∂ρ_R ∂μ0) =
      ∑ a : Fin d, ∑ i : Fin n, ∫ p : (Fin n → Vec d) × Vec d,
        p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)
        ∂(μ0.prod (stdGaussian d)) := Finset.sum_congr rfl fun a _ => hcoord_id a
  linarith

/-! ### 3. Auxiliary: Nonzero Sample Size & Bad-Seed Exponential Bounds -/

/-- Any mechanism achieving `(2/3)`-accuracy for all `μ ∈ ℝ^d` at `Σ = I_d` must have `n ≥ 1`. -/
lemma sample_size_ge_one_of_acc {n d : ℕ} [NeZero d] {α : ℝ} (hα : 0 < α)
    {M : (Fin n → Vec d) → Measure (ReleaseOut d)}
    (hM_prob : ∀ D, IsProbabilityMeasure (M D))
    (hacc : ∀ μ : Vec d, (2 / 3 : ℝ) ≤ ∫ D, (M D).real {y | ∃ v : Vec d, y = Sum.inl v ∧
      euclidNorm (v - μ) ≤ α} ∂(gaussianSampleMeasure n d μ 1)) :
    1 ≤ n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  -- For n = 0, Fin 0 → Vec d has a unique element ![]
  let D0 : Fin 0 → Vec d := Fin.elim0
  have huniq : ∀ D : Fin 0 → Vec d, D = D0 := fun D => funext fun i => i.elim0
  have hprob_ball : ∀ μ : Vec d, (2 / 3 : ℝ) ≤ (M D0).real {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α} := by
    intro μ
    have hμ_prob : IsProbabilityMeasure (gaussianSampleMeasure 0 d μ 1) := by
      unfold gaussianSampleMeasure
      have : IsProbabilityMeasure (gaussianMeasure μ 1) := by
        unfold gaussianMeasure
        exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      infer_instance
    have h1 := hacc μ
    have hcongr : (∫ D, (M D).real {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α}
        ∂(gaussianSampleMeasure 0 d μ 1)) =
        (M D0).real {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α} := by
      have heq : (fun D : Fin 0 → Vec d => (M D).real {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α}) =
          fun _ => (M D0).real {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α} := by
        ext D; rw [huniq D]
      rw [heq, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    linarith
  let e0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let S1 : Set (ReleaseOut d) := {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - 0) ≤ α}
  let S2 : Set (ReleaseOut d) := {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - (3 * α) • stdBasis e0) ≤ α}
  have hdisj : Disjoint S1 S2 := by
    rw [Set.disjoint_left]
    rintro y ⟨v1, rfl, h1⟩ ⟨v2, h2, h3⟩
    have hv : v1 = v2 := Sum.inl.inj h2
    subst hv
    have htri := euclidNorm_add_le (v1 - 0) ((3 * α) • stdBasis e0 - v1)
    have hsum : (v1 - 0) + ((3 * α) • stdBasis e0 - v1) = (3 * α) • stdBasis e0 := by ext k; simp
    have hneg : euclidNorm ((3 * α) • stdBasis e0 - v1) = euclidNorm (v1 - (3 * α) • stdBasis e0) := by
      unfold euclidNorm euclidNormSq; congr 1; exact Finset.sum_congr rfl fun k _ => by simp; ring
    have hnorm3 : euclidNorm ((3 * α) • stdBasis e0) = 3 * α := by
      have hsq : euclidNormSq ((3 * α) • stdBasis e0) = (3 * α) ^ 2 := by
        unfold euclidNormSq; simp [stdBasis, Pi.smul_apply, smul_eq_mul]
      unfold euclidNorm; rw [hsq, Real.sqrt_sq (by linarith)]
    rw [hsum, hneg, hnorm3] at htri
    linarith
  have hS1_meas : MeasurableSet S1 := measurableSet_inl_ball 0 α
  have hS2_meas : MeasurableSet S2 := measurableSet_inl_ball ((3 * α) • stdBasis e0) α
  have hunion : (M D0).real S1 + (M D0).real S2 = (M D0).real (S1 ∪ S2) :=
    (measureReal_union hdisj hS2_meas).symm
  have hle1 : (M D0).real (S1 ∪ S2) ≤ 1 := by
    calc (M D0).real (S1 ∪ S2) ≤ (M D0).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  linarith [hprob_ball 0, hprob_ball ((3 * α) • stdBasis e0)]

/-- Exponential domination for bad-seed terms: for `L ≥ 64`, `d ≤ e^{L/8}`, `ε ≥ e^{-L/16}`,
`2 e^{-L/2} (d + 1) + 4 √d e^{-L/2} ≤ 16 ε / L`. -/
lemma bad_seed_exp_le {d : ℕ} {L ε : ℝ} (hL : 64 ≤ L) (hd_le : (d : ℝ) ≤ Real.exp (L / 8))
    (hε_lo : Real.exp (-L / 16) ≤ ε) :
    2 * Real.exp (-L / 2) * ((d : ℝ) + 1) + 4 * Real.sqrt (d : ℝ) * Real.exp (-L / 2) ≤ 16 * ε / L := by
  have hL_pos : 0 < L := by linarith
  have hexp8_ge1 : 1 ≤ Real.exp (L / 8) := Real.one_le_exp (by linarith)
  have hsqrt_le : Real.sqrt (d : ℝ) ≤ Real.exp (L / 8) := by
    calc Real.sqrt (d : ℝ) ≤ Real.sqrt (Real.exp (L / 8)) := Real.sqrt_le_sqrt hd_le
      _ ≤ Real.exp (L / 8) := by
          have h1 : 1 ≤ Real.sqrt (Real.exp (L / 8)) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hexp8_ge1
          nlinarith [Real.sq_sqrt (Real.exp_pos (L / 8)).le]
  have h1 : 2 * Real.exp (-L / 2) * ((d : ℝ) + 1) + 4 * Real.sqrt (d : ℝ) * Real.exp (-L / 2) ≤
      8 * Real.exp (-3 * L / 8) := by
    have hexp_mul : Real.exp (-L / 2) * Real.exp (L / 8) = Real.exp (-3 * L / 8) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : (d : ℝ) + 1 ≤ 2 * Real.exp (L / 8) := by linarith
    nlinarith [Real.exp_pos (-L / 2)]
  -- Show 8 * L * exp(-5 L / 16) ≤ 16, i.e., L / 2 ≤ exp(5 L / 16)
  have h3 : 8 * Real.exp (-3 * L / 8) ≤ 16 * Real.exp (-L / 16) / L := by
    rw [le_div_iff₀ hL_pos]
    have h4 : Real.exp (-L / 16) = Real.exp (-3 * L / 8) * Real.exp (5 * L / 16) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h4]
    -- exp(5 L / 16) ≥ (5 L / 16)^2 / 2 ≥ 2 L for L ≥ 64
    have hexp_ge : L / 2 ≤ Real.exp (5 * L / 16) := by
      have hx : 0 ≤ 5 * L / 16 := by linarith
      have hquad : (5 * L / 16) ^ 2 / 2 ≤ Real.exp (5 * L / 16) := by
        have h := Real.sum_le_exp_of_nonneg hx 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      nlinarith
    nlinarith [Real.exp_pos (-3 * L / 8)]
  have h5 : 16 * Real.exp (-L / 16) / L ≤ 16 * ε / L :=
    div_le_div_of_nonneg_right (by linarith) hL_pos.le
  linarith

/-! ### 4. Theorem 1: Equivariant Log-Concave Release Barriers (Parts 1 & 2) -/

set_option maxHeartbeats 800000 in
/-- **Theorem 1, Part 1 (`thm:equivariant`, unmixed `S ≡ 1`, eq. 11)**:
For any parameter affine-equivariant public-seed `(ε, e^{-L})`-DP log-concave perturbation
mechanism with `S ≡ 1`, `d ≥ 2`, `0 < α ≤ 1`, `L ≥ 128`, `e^{-L/16} ≤ ε ≤ 1`, and either
`d ≤ e^{L/8}` or constant seed `R`, achieving `(2/3)`-Mahalanobis accuracy for all `(μ, Σ)`
forces:
`n ≥ c (d / α² + d L / ε + d (L / t_L) / (α ε)) ≥ (c / 18) (d / α² + d L / ε + d min(√L, √d) / (α ε))`
with explicit universal constant `c = 1 / 3000000`. -/
theorem thm_equivariant_unmixed {n d : ℕ} [NeZero d] {R : Type*} [MeasurableSpace R]
    {α ε L tL : ℝ}
    (hd : 2 ≤ d) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hL : 640 ≤ L) (hε_lo : Real.exp (-L / 16) ≤ ε) (hε_hi : ε ≤ 1)
    (ρ_R : Measure R) [IsProbabilityMeasure ρ_R]
    (hseed_or_dim : (d : ℝ) ≤ Real.exp (L / 8) ∨ ∃ r₀ : R, ρ_R = Measure.dirac r₀)
    (L_law : Measure (Vec d)) [IsProbabilityMeasure L_law]
    (hL_nd : IsNonDegenerate L_law) (hL_iso : IsIsotropic L_law)
    (hL_sym : IsSphericallySymmetric L_law) (hL_lc : IsLogConcaveMeasure L_law)
    (htL_pos : 0 < tL) (htL_eq : tailQ L_law tL = Real.exp (-L / 8))
    (hrad : ∀ u : ℝ, 12 * Real.sqrt (d : ℝ) ≤ u →
      L_law.real {x : Vec d | u < euclidNorm x} ≤
        4 * Real.exp (-(Real.sqrt (d : ℝ) / 24) * (u - 12 * Real.sqrt (d : ℝ))))
    (hcap : ∀ s : ℝ, 0 ≤ s → s ^ 2 ≤ 1 / 2 →
      L_law.real {x : Vec d | s * euclidNorm x < coord0 x} ≤ Real.exp (-(d : ℝ) * s ^ 2 / 2))
    (p_fn : (Fin n → Vec d) → R → ℝ)
    (b_fn : (Fin n → Vec d) → R → Vec d)
    (V_fn : (Fin n → Vec d) → R → Mat d)
    (hp_meas : Measurable (fun q : (Fin n → Vec d) × R => p_fn q.1 q.2))
    (hb_meas : ∀ a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => b_fn q.1 q.2 a))
    (hV_meas : ∀ j a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j a))
    (hp_range : ∀ D r, 0 ≤ p_fn D r ∧ p_fn D r ≤ 1)
    (hV_psd : ∀ D r, (V_fn D r).PosSemidef)
    (hp_eqv : ∀ (A : Mat d) (a : Vec d) (D : Fin n → Vec d) (r : R), IsUnit A.det →
      p_fn (affineDataset A a D) r = p_fn D r)
    (hb_eqv : ∀ (A : Mat d) (a : Vec d) (D : Fin n → Vec d) (r : R), IsUnit A.det →
      b_fn (affineDataset A a D) r = A.mulVec (b_fn D r) + a)
    (hV_eqv : ∀ (A : Mat d) (a : Vec d) (D : Fin n → Vec d) (r : R), IsUnit A.det →
      V_fn (affineDataset A a D) r = A * V_fn D r * Aᵀ)
    (κ_mech : (Fin n → Vec d) → ProbabilityTheory.Kernel R (ReleaseOut d))
    [∀ D, ProbabilityTheory.IsMarkovKernel (κ_mech D)]
    (hκ_eq : ∀ D r, κ_mech D r = releaseMeasure (p_fn D r) (b_fn D r) (V_fn D r) (Measure.dirac 1) L_law)
    (hκ_joint : ∀ E : Set (ReleaseOut d), MeasurableSet E →
      Measurable (fun q : (Fin n → Vec d) × R => κ_mech q.1 q.2 E))
    (hDP : IsDP ε (Real.exp (-L)) (jointReleaseMeasure ρ_R κ_mech))
    (hacc : ∀ μ : Vec d, (2 / 3 : ℝ) ≤
      ∫ D, ∫ r, p_fn D r * L_law.real {x : Vec d | euclidNorm ((b_fn D r - μ) + (CFC.sqrt (V_fn D r)).mulVec x) ≤ α}
        ∂ρ_R ∂(gaussianSampleMeasure n d μ 1))
    (hacc_marg : ∀ μ : Vec d, (2 / 3 : ℝ) ≤
      ∫ D, (Measure.map Prod.snd (jointReleaseMeasure ρ_R κ_mech D)).real
        {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α}
        ∂(gaussianSampleMeasure n d μ 1))
    (hM_meas : ∀ (g : Vec d × (Fin n → Vec d) → ReleaseOut d → ℝ≥0∞),
      Measurable (fun p : (Vec d × (Fin n → Vec d)) × ReleaseOut d => g p.1 p.2) →
      Measurable (fun p : Vec d × (Fin n → Vec d) =>
        ∫⁻ y, g p y ∂(Measure.map Prod.snd (jointReleaseMeasure ρ_R κ_mech p.2)))) :
    let c : ℝ := 1 / 3000000
    c * ((d : ℝ) / α ^ 2 + (d : ℝ) * L / ε + (d : ℝ) * (L / tL) / (α * ε)) ≤ (n : ℝ) ∧
    (c / 18) * ((d : ℝ) / α ^ 2 + (d : ℝ) * L / ε + (d : ℝ) * min (Real.sqrt L) (Real.sqrt (d : ℝ)) / (α * ε)) ≤ (n : ℝ) := by
  intro c
  classical
  have hL_pos : 0 < L := by linarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.exp_pos _) hε_lo
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  -- Step 1: Bayes sampling bound n ≥ 0.32 d / α²
  let M : (Fin n → Vec d) → Measure (ReleaseOut d) := fun D =>
    Measure.map Prod.snd (jointReleaseMeasure ρ_R κ_mech D)
  have hM_prob : ∀ D, IsProbabilityMeasure (M D) := fun D => by
    dsimp only [M, jointReleaseMeasure]
    exact ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hn_ge1 : 1 ≤ n := sample_size_ge_one_of_acc hα_pos hM_prob hacc_marg
  have hstep1 : 0.32 * (d : ℝ) / α ^ 2 ≤ (n : ℝ) :=
    (bayes_sampling_lower_bound (by omega) hα_pos hn_ge1 hM_prob hM_meas hacc_marg).2 hd
  -- Quantile bounds: tL ≥ 1/2 and (1/18) min(√L, √d) ≤ L / tL
  have htL_ge_half : 1 / 2 ≤ tL :=
    ((tail_cancel_quantile (by linarith) hL_nd hL_iso hL_sym hL_lc).2 tL htL_pos htL_eq).1
  have hquant := universal_quantile_bound (by linarith) hL_nd hL_iso hL_sym hL_lc htL_pos htL_eq
    (fun _ => hrad) (fun _ => hcap)
  -- Good-seed reduction
  have hgs := good_seed_reduction (by linarith : (0 : ℝ) ≤ L) ρ_R κ_mech hκ_joint hDP
  let G : (Fin n → Vec d) → (Fin n → Vec d) → Set R := fun D D' =>
    goodSeeds ε L (fun D r => κ_mech D r) D D'
  have hG_meas : ∀ D D', MeasurableSet (G D D') := fun D D' => by
    have hcomp : Measurable (fun r : R => (D, (D', r))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    exact hcomp hgs.1
  let bad_prob : ℝ := if (d : ℝ) ≤ Real.exp (L / 8) then 2 * Real.exp (-L / 2) else 0
  have hbad_nn : 0 ≤ bad_prob := by dsimp only [bad_prob]; split_ifs <;> positivity
  have hG_bad : ∀ D D', Neighboring D D' → ρ_R.real (G D D')ᶜ ≤ bad_prob := by
    intro D D' hnb
    dsimp only [bad_prob]
    split_ifs with hdim
    · exact hgs.2.1 D D' hnb
    · rcases hseed_or_dim with hdim' | ⟨r₀, hr₀⟩
      · exact absurd hdim' hdim
      · have hmem := hgs.2.2 r₀ hr₀ D D' hnb
        rw [hr₀, Measure.real_def, Measure.dirac_apply' _ (hG_meas D D').compl,
            Set.indicator_of_notMem (show r₀ ∉ (G D D')ᶜ from not_not.mpr hmem), ENNReal.toReal_zero]
  have hbad_le : bad_prob * ((d : ℝ) + 1) + 2 * Real.sqrt (d : ℝ) * bad_prob ≤ 16 * ε / L := by
    dsimp only [bad_prob]
    split_ifs with hdim
    · have := bad_seed_exp_le (by linarith) hdim hε_lo
      linarith
    · simp only [zero_mul, mul_zero, add_zero]; positivity
  -- Good-seed sensitivity from good_seed_conditional_passing_indist + tail_cancel_unmixed
  let η_V : ℝ := 160 * ε / L
  let η_b : ℝ := 64 * ε * tL / L
  have hη_V_pos : 0 < η_V := by positivity
  have hη_V_le : η_V ≤ 1 / 4 := by
    dsimp only [η_V]; rw [div_le_iff₀ hL_pos]; linarith
  have hη_b_pos : 0 < η_b := by positivity
  have h16_le : 16 * ε / L ≤ η_V := by
    dsimp only [η_V]; exact div_le_div_of_nonneg_right (by linarith) hL_pos.le
  have hηV_le_10ηb : η_V ≤ 10 * η_b := by
    dsimp only [η_V, η_b]
    rw [show 10 * (64 * ε * tL / L) = (640 * ε * tL) / L by ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hL_pos.le
  have hG_sens_all : ∀ D D' r, Neighboring D D' → r ∈ G D D' →
      0 < max (passWeight L (p_fn D r)) (passWeight L (p_fn D' r)) →
      |passWeight L (p_fn D r) - passWeight L (p_fn D' r)| ≤ 16 * ε / L ∧
      (∀ v : Vec d, |dot v ((V_fn D r - V_fn D' r).mulVec v)| ≤ η_V * dot v ((V_fn D' r).mulVec v) ∧
        |dot v (b_fn D r - b_fn D' r)| ≤ η_b * Real.sqrt (dot v ((V_fn D' r).mulVec v)) ∧
        (dot v ((V_fn D r).mulVec v) = 0 ↔ dot v ((V_fn D' r).mulVec v) = 0) ∧
        (dot v ((V_fn D' r).mulVec v) = 0 → dot v (b_fn D r) = dot v (b_fn D' r))) := by
    intro D D' r _ hr hmax
    have hmax_p : Real.exp (-L / 8) < max (p_fn D r) (p_fn D' r) := by
      rcases lt_max_iff.mp hmax with h1 | h1
      · exact lt_of_lt_of_le ((passWeight_pos_iff hL_pos).mp h1) (le_max_left _ _)
      · exact lt_of_lt_of_le ((passWeight_pos_iff hL_pos).mp h1) (le_max_right _ _)
    have hgood : TwoSidedIndist ε (Real.exp (-L / 2))
        (releaseMeasure (p_fn D r) (b_fn D r) (V_fn D r) (Measure.dirac 1) L_law)
        (releaseMeasure (p_fn D' r) (b_fn D' r) (V_fn D' r) (Measure.dirac 1) L_law) := by
      rw [← hκ_eq D r, ← hκ_eq D' r]; exact hr
    obtain ⟨hp_pos, hp'_pos, hlog, hind_prod⟩ := good_seed_conditional_passing_indist
      (by linarith) hε_lo hε_hi (hp_range D r) (hp_range D' r) hmax_p (Measure.dirac 1) L_law hgood
    -- Reduce Measure.map ... ((Measure.dirac 1).prod L_law) to Measure.map (fun x => b + √V x) L_law
    have hmap_dirac : ∀ (b : Vec d) (V : Mat d),
        Measure.map (fun sx : ℝ × Vec d => b + sx.1 • ((CFC.sqrt V).mulVec sx.2)) ((Measure.dirac (1 : ℝ)).prod L_law) =
        Measure.map (fun x : Vec d => b + (CFC.sqrt V).mulVec x) L_law := by
      intro b V
      have hm1 : Measurable (fun sx : ℝ × Vec d => b + sx.1 • ((CFC.sqrt V).mulVec sx.2)) :=
        measurable_const.add (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd))
      have hm2 : Measurable (fun x : Vec d => b + (CFC.sqrt V).mulVec x) :=
        measurable_const.add (measurable_mulVec _)
      ext E hE
      rw [Measure.map_apply hm1 hE, Measure.map_apply hm2 hE,
          Measure.prod_apply (hm1 hE), lintegral_dirac]
      simp [Set.preimage]
    rw [hmap_dirac, hmap_dirac] at hind_prod
    refine ⟨passWeight_lip hL_pos hp_pos hp'_pos hlog, ?_⟩
    exact tail_cancel_unmixed (by linarith) hε_lo hε_hi hL_nd hL_iso hL_sym hL_lc htL_pos htL_eq
      (hV_psd D r) (hV_psd D' r) hind_prod
  -- Translation equivariance specializations
  have hp_trans : ∀ (t_v : Vec d) (D : Fin n → Vec d) (r : R), p_fn (affineDataset 1 t_v D) r = p_fn D r :=
    fun t_v D r => hp_eqv 1 t_v D r (by simp)
  have hb_trans : ∀ (t_v : Vec d) (D : Fin n → Vec d) (r : R), b_fn (affineDataset 1 t_v D) r = b_fn D r + t_v :=
    fun t_v D r => by simpa using hb_eqv 1 t_v D r (by simp)
  have hV_trans : ∀ (t_v : Vec d) (D : Fin n → Vec d) (r : R), V_fn (affineDataset 1 t_v D) r = V_fn D r :=
    fun t_v D r => by simpa using hV_eqv 1 t_v D r (by simp)
  -- Step 2 + Step 3: d L / ε bound!
  let μ0 := gaussianSampleMeasure n d 0 1
  have : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  let q_plus : ℝ := ∫ D, ∫ r, passWeight L (p_fn D r) * (if V_fn D r ≠ 0 then (1 : ℝ) else 0) ∂ρ_R ∂μ0
  let q_0 : ℝ := ∫ D, ∫ r, passWeight L (p_fn D r) *
    (if V_fn D r = 0 ∧ euclidNorm (b_fn D r) ≤ α then (1 : ℝ) else 0) ∂ρ_R ∂μ0
  have hstep2 : ((d : ℝ) - 1) * q_plus ≤ (n : ℝ) * (8 * η_V + bad_prob * ((d : ℝ) + 1)) :=
    equivariant_step2_cov_score hd (by linarith) hη_V_pos hη_V_le h16_le hbad_nn ρ_R p_fn V_fn
      hp_meas hV_meas hp_range hV_psd hp_eqv hV_eqv G hG_meas hG_bad
      (fun D D' r hnb hr hmax =>
        let h := hG_sens_all D D' r hnb hr hmax
        ⟨h.1, fun v => (h.2 v).1, fun v => (h.2 v).2.2.1⟩)
  have hstep3 : ((d : ℝ) - 1) / (Real.sqrt 2 * α) * q_0 ≤ (n : ℝ) * (16 * ε / L + 2 * Real.sqrt (d : ℝ) * bad_prob) :=
    equivariant_step3_det_score hd (by linarith) hα_pos hε_pos.le hbad_nn ρ_R p_fn b_fn V_fn
      hp_meas hb_meas hV_meas hp_range hV_psd hp_trans hb_trans hV_trans G hG_meas hG_bad
      (fun D D' r hnb hr hmax => by
        obtain ⟨hlip, hv⟩ := hG_sens_all D D' r hnb hr hmax
        refine ⟨hlip, ?_, ?_⟩
        · rw [← psd_trace_eq_zero_iff (hV_psd D r), ← psd_trace_eq_zero_iff (hV_psd D' r)]
          constructor
          · intro htr0
            have h0 : ∀ k : Fin d, dot (stdBasis k) ((V_fn D' r).mulVec (stdBasis k)) = 0 := fun k =>
              (hv (stdBasis k)).2.2.1.mp (by rw [(psd_trace_eq_zero_iff (hV_psd D r)).mp htr0]; simp [dot])
            simp [Matrix.trace, Matrix.diag_apply]
            exact Finset.sum_eq_zero fun k _ => by simpa [dot, stdBasis, Matrix.mulVec, dotProduct] using h0 k
          · intro htr'0
            have h0 : ∀ k : Fin d, dot (stdBasis k) ((V_fn D r).mulVec (stdBasis k)) = 0 := fun k =>
              (hv (stdBasis k)).2.2.1.mpr (by rw [(psd_trace_eq_zero_iff (hV_psd D' r)).mp htr'0]; simp [dot])
            simp [Matrix.trace, Matrix.diag_apply]
            exact Finset.sum_eq_zero fun k _ => by simpa [dot, stdBasis, Matrix.mulVec, dotProduct] using h0 k
        · intro hV'0
          ext k
          have hk := (hv (stdBasis k)).2.2.2 (by rw [hV'0]; simp [dot])
          simpa [dot, stdBasis] using hk)
  -- Lower bound q_plus + q_0 ≥ 1/4 via reverse Markov on P(D, r)
  let P_fn : (Fin n → Vec d) × R → ℝ := fun q =>
    p_fn q.1 q.2 * L_law.real {x : Vec d | euclidNorm (b_fn q.1 q.2 + (CFC.sqrt (V_fn q.1 q.2)).mulVec x) ≤ α}
  have hP_meas : Measurable P_fn := by
    have hP_eq : ∀ q : (Fin n → Vec d) × R, P_fn q =
        (κ_mech q.1 q.2).real {y : ReleaseOut d | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm v ≤ α} := by
      intro q
      dsimp only [P_fn]
      rw [hκ_eq q.1 q.2, Measure.real_def, Measure.real_def]
      dsimp only [releaseMeasure]
      have hS_meas : MeasurableSet {y : ReleaseOut d | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm v ≤ α} :=
        measurableSet_inl_ball_zero α
      have hm_map : Measurable (fun sx : ℝ × Vec d => Sum.inl (b_fn q.1 q.2 + sx.1 • ((CFC.sqrt (V_fn q.1 q.2)).mulVec sx.2)) : ℝ × Vec d → ReleaseOut d) :=
        measurable_inl.comp (measurable_const.add (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd)))
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS_meas,
                 Set.mem_setOf_eq, reduceCtorEq, false_and, exists_false, Set.indicator_of_notMem,
                 not_false_eq_true, mul_zero, zero_add, Measure.map_apply hm_map hS_meas]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp_range q.1 q.2).1]
      congr 2
      rw [Measure.prod_apply (hm_map hS_meas), lintegral_dirac]
      congr 1; ext x; simp [Set.preimage]
    have hS_meas : MeasurableSet {y : ReleaseOut d | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm v ≤ α} :=
      measurableSet_inl_ball_zero α
    have hrew : P_fn = fun q => (κ_mech q.1 q.2 {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm v ≤ α}).toReal := by
      ext q; exact hP_eq q
    rw [hrew]
    exact (hκ_joint _ hS_meas).ennreal_toReal
  have hP_nn : ∀ q, 0 ≤ P_fn q := fun q => mul_nonneg (hp_range q.1 q.2).1 ENNReal.toReal_nonneg
  have hP_le1 : ∀ q, P_fn q ≤ 1 := fun q => by
    have h1 : L_law.real {x : Vec d | euclidNorm (b_fn q.1 q.2 + (CFC.sqrt (V_fn q.1 q.2)).mulVec x) ≤ α} ≤ 1 := by
      calc L_law.real _ ≤ L_law.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
    calc P_fn q ≤ 1 * 1 := mul_le_mul (hp_range q.1 q.2).2 h1 ENNReal.toReal_nonneg zero_le_one
      _ = 1 := one_mul 1
  have hP_int : Integrable P_fn (μ0.prod ρ_R) :=
    Integrable.of_bound hP_meas.aestronglyMeasurable 1 (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (hP_nn q)]; exact hP_le1 q)
  have hP_E : (2 / 3 : ℝ) ≤ ∫ q, P_fn q ∂(μ0.prod ρ_R) := by
    rw [integral_prod _ hP_int]
    simpa [P_fn, μ0] using hacc 0
  have hrm_half : (1 / 2 : ℝ) ≤ (μ0.prod ρ_R).real {q | (1 / 3 : ℝ) ≤ P_fn q} := by
    have := reverse_markov_prob (μ0.prod ρ_R) hP_meas hP_nn hP_le1 hP_E (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
    linarith
  -- Actually we need P > 1/3 or P ≥ 7/12 (even simpler: use θ = 7/12 for both q_+ + q_0 and Step 4!
  -- Wait: on P ≥ 7/12, p ≥ 7/12 > 1/3 so w ≥ 1/2, AND either V ≠ 0 or ‖b‖₂ ≤ α!
  -- And reverse_markov at θ = 7/12 gives prob ≥ 1/5, so q_+ + q_0 ≥ 1/10! That's STILL O(1) and needs zero extra work!)
  have hrm_fifth : (1 / 5 : ℝ) ≤ (μ0.prod ρ_R).real {q | (7 / 12 : ℝ) ≤ P_fn q} := by
    have := reverse_markov_prob (μ0.prod ρ_R) hP_meas hP_nn hP_le1 hP_E (by norm_num : (0 : ℝ) ≤ 7 / 12) (by norm_num)
    linarith
  have hq_sum_ge : (1 / 10 : ℝ) ≤ q_plus + q_0 := by
    let E7 : Set ((Fin n → Vec d) × R) := {q | (7 / 12 : ℝ) ≤ P_fn q}
    have hE7_meas : MeasurableSet E7 := measurableSet_le measurable_const hP_meas
    have hw_meas : Measurable (fun q : (Fin n → Vec d) × R => passWeight L (p_fn q.1 q.2)) :=
      (measurable_passWeight L).comp hp_meas
    have htr_meas : Measurable (fun q : (Fin n → Vec d) × R => (V_fn q.1 q.2).trace) :=
      Finset.measurable_sum Finset.univ fun i _ => hV_meas i i
    have hf1_meas : Measurable (fun q : (Fin n → Vec d) × R =>
        passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 ≠ 0 then (1 : ℝ) else 0)) := by
      have hrew : (fun q : (Fin n → Vec d) × R => passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 ≠ 0 then (1 : ℝ) else 0)) =
          fun q => passWeight L (p_fn q.1 q.2) * (if (V_fn q.1 q.2).trace = 0 then (0 : ℝ) else 1) := by
        ext q; by_cases h0 : (V_fn q.1 q.2).trace = 0
        · rw [if_pos h0, if_neg (not_not.mpr ((psd_trace_eq_zero_iff (hV_psd q.1 q.2)).mp h0))]
        · rw [if_neg h0, if_pos (mt (psd_trace_eq_zero_iff (hV_psd q.1 q.2)).mpr h0)]
      rw [hrew]
      exact hw_meas.mul (Measurable.ite (measurableSet_eq_fun htr_meas measurable_const) measurable_const measurable_const)
    have hf2_meas : Measurable (fun q : (Fin n → Vec d) × R =>
        passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 = 0 ∧ euclidNorm (b_fn q.1 q.2) ≤ α then (1 : ℝ) else 0)) := by
      have hrew : (fun q : (Fin n → Vec d) × R =>
          passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 = 0 ∧ euclidNorm (b_fn q.1 q.2) ≤ α then (1 : ℝ) else 0)) =
          fun q => passWeight L (p_fn q.1 q.2) * (if (V_fn q.1 q.2).trace = 0 ∧ euclidNormSq (b_fn q.1 q.2) ≤ α ^ 2 then (1 : ℝ) else 0) := by
        ext q
        have hiff : (V_fn q.1 q.2 = 0 ∧ euclidNorm (b_fn q.1 q.2) ≤ α) ↔
            ((V_fn q.1 q.2).trace = 0 ∧ euclidNormSq (b_fn q.1 q.2) ≤ α ^ 2) := by
          constructor
          · rintro ⟨hv, hb⟩; exact ⟨(psd_trace_eq_zero_iff (hV_psd q.1 q.2)).mpr hv, by rw [← euclidNorm_sq]; nlinarith [euclidNorm_nonneg (b_fn q.1 q.2)]⟩
          · rintro ⟨htr, hb⟩; exact ⟨(psd_trace_eq_zero_iff (hV_psd q.1 q.2)).mp htr, by
              have h1 : (euclidNorm (b_fn q.1 q.2)) ^ 2 ≤ α ^ 2 := by rw [euclidNorm_sq]; exact hb
              nlinarith [euclidNorm_nonneg (b_fn q.1 q.2)]⟩
        simp only [hiff]
      rw [hrew]
      have hnsq_meas : Measurable (fun q : (Fin n → Vec d) × R => euclidNormSq (b_fn q.1 q.2)) :=
        Finset.measurable_sum Finset.univ fun i _ => (hb_meas i).pow_const 2
      exact hw_meas.mul (Measurable.ite
        ((measurableSet_eq_fun htr_meas measurable_const).inter (measurableSet_le hnsq_meas measurable_const))
        measurable_const measurable_const)
    have hf1_int : Integrable (fun q : (Fin n → Vec d) × R =>
        passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 ≠ 0 then (1 : ℝ) else 0)) (μ0.prod ρ_R) :=
      Integrable.of_bound hf1_meas.aestronglyMeasurable 1 (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (passWeight_nonneg L _)]
        split_ifs <;> simp [passWeight_le_one hL_pos (hp_range q.1 q.2).2])
    have hf2_int : Integrable (fun q : (Fin n → Vec d) × R =>
        passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 = 0 ∧ euclidNorm (b_fn q.1 q.2) ≤ α then (1 : ℝ) else 0)) (μ0.prod ρ_R) :=
      Integrable.of_bound hf2_meas.aestronglyMeasurable 1 (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (passWeight_nonneg L _)]
        split_ifs <;> simp [passWeight_le_one hL_pos (hp_range q.1 q.2).2])
    have hq_prod : q_plus + q_0 = ∫ q, (passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 ≠ 0 then (1 : ℝ) else 0) +
        passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 = 0 ∧ euclidNorm (b_fn q.1 q.2) ≤ α then (1 : ℝ) else 0)) ∂(μ0.prod ρ_R) := by
      rw [integral_add hf1_int hf2_int, integral_prod _ hf1_int, integral_prod _ hf2_int]
    rw [hq_prod]
    have hpt_E7 : ∀ q : (Fin n → Vec d) × R, E7.indicator (fun _ => (1 / 2 : ℝ)) q ≤
        passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 ≠ 0 then (1 : ℝ) else 0) +
        passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 = 0 ∧ euclidNorm (b_fn q.1 q.2) ≤ α then (1 : ℝ) else 0) := by
      intro q
      by_cases hq : q ∈ E7
      · rw [Set.indicator_of_mem hq]
        have htc := trace_control_unmixed hL_nd hL_iso hL_sym hL_lc (hp_range q.1 q.2) hα_pos (b_fn q.1 q.2) (hV_psd q.1 q.2) hq
        have hw_ge : 1 / 2 ≤ passWeight L (p_fn q.1 q.2) :=
          passWeight_ge_half_of_gt_third (by linarith) (by linarith [htc.1])
        by_cases hV0 : V_fn q.1 q.2 = 0
        · rw [if_neg (not_not.mpr hV0), if_pos ⟨hV0, htc.2.1⟩]; linarith
        · rw [if_pos hV0, if_neg (fun h => hV0 h.1)]; linarith
      · rw [Set.indicator_of_notMem hq]
        have hnn := passWeight_nonneg L (p_fn q.1 q.2)
        split_ifs <;> linarith
    calc (1 / 10 : ℝ) = (1 / 5 : ℝ) * (1 / 2 : ℝ) := by norm_num
      _ ≤ (μ0.prod ρ_R).real E7 * (1 / 2 : ℝ) := by linarith
      _ = ∫ q, E7.indicator (fun _ => (1 / 2 : ℝ)) q ∂(μ0.prod ρ_R) := by
          rw [integral_indicator_const _ hE7_meas, smul_eq_mul]
      _ ≤ ∫ q, _ ∂(μ0.prod ρ_R) := integral_mono ((integrable_const _).indicator hE7_meas) (hf1_int.add hf2_int) hpt_E7
  -- Combine Step 2 + Step 3 → d L / ε ≤ 64000 n!
  have hcov_bound : (d : ℝ) * L / ε ≤ 64000 * (n : ℝ) := by
    have hq0_nn : 0 ≤ q_0 := integral_nonneg fun D => integral_nonneg fun r =>
      mul_nonneg (passWeight_nonneg L _) (by split_ifs <;> norm_num)
    have hsqrt2_le : Real.sqrt 2 * α ≤ 2 := by
      have h1 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      nlinarith [Real.sqrt_nonneg 2]
    have hq0_le : q_0 / 2 ≤ q_0 / (Real.sqrt 2 * α) :=
      div_le_div_of_nonneg_left hq0_nn (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hα_pos) hsqrt2_le
    have hlhs_comb : (d : ℝ) / 40 ≤ ((d : ℝ) - 1) * q_plus + ((d : ℝ) - 1) / (Real.sqrt 2 * α) * q_0 := by
      have h1 : ((d : ℝ) - 1) * (1 / 2 * (q_plus + q_0)) ≤ ((d : ℝ) - 1) * q_plus + ((d : ℝ) - 1) / (Real.sqrt 2 * α) * q_0 := by
        have hqp_nn : 0 ≤ q_plus := integral_nonneg fun D => integral_nonneg fun r =>
          mul_nonneg (passWeight_nonneg L _) (by split_ifs <;> norm_num)
        nlinarith [hq0_le, show ((d : ℝ) - 1) / (Real.sqrt 2 * α) * q_0 = ((d : ℝ) - 1) * (q_0 / (Real.sqrt 2 * α)) by ring]
      nlinarith
    have hrhs_comb : ((d : ℝ) - 1) * q_plus + ((d : ℝ) - 1) / (Real.sqrt 2 * α) * q_0 ≤ (n : ℝ) * (10 * η_V) := by
      have h1 : 8 * η_V + bad_prob * ((d : ℝ) + 1) + (16 * ε / L + 2 * Real.sqrt (d : ℝ) * bad_prob) ≤ 10 * η_V := by
        linarith [hbad_le, h16_le]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hcomb : (d : ℝ) / 40 ≤ (n : ℝ) * (10 * (160 * ε / L)) := le_trans hlhs_comb hrhs_comb
    rw [div_le_iff₀ hε_pos]
    have h1 : (d : ℝ) * L / 40 ≤ (n : ℝ) * (1600 * ε) := by
      have := mul_le_mul_of_nonneg_right hcomb hL_pos.le
      have hr : (n : ℝ) * (10 * (160 * ε / L)) * L = (n : ℝ) * (1600 * ε) := by field_simp; ring
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) n, hε_pos]
  -- Step 4: d (L / tL) / (α ε) bound!
  have htrans_bound : (d : ℝ) * (L / tL) / (α * ε) ≤ 2000000 * (n : ℝ) := by
    by_cases hηb_big : 1 / 4 < η_b
    · -- η_b = 64 ε tL / L > 1/4 ⇒ (L / tL) / ε < 256 ⇒ d (L / tL) / (α ε) ≤ 256 d / α² ≤ 800 n
      have h1 : (L / tL) / ε < 256 := by
        dsimp only [η_b] at hηb_big
        rw [div_lt_iff₀ hε_pos, div_lt_iff₀ htL_pos]
        have := (lt_div_iff₀ hL_pos).mp hηb_big
        linarith
      have h2 : (d : ℝ) * (L / tL) / (α * ε) ≤ 256 * ((d : ℝ) / α ^ 2) := by
        rw [show (d : ℝ) * (L / tL) / (α * ε) = ((d : ℝ) / α) * ((L / tL) / ε) by ring]
        have hda : (d : ℝ) / α ≤ (d : ℝ) / α ^ 2 := by
          rw [div_le_div_iff₀ hα_pos (sq_pos_of_pos hα_pos)]
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hα_pos.le, hα_le]
        calc (d : ℝ) / α * ((L / tL) / ε) ≤ (d : ℝ) / α * 256 :=
              mul_le_mul_of_nonneg_left h1.le (div_nonneg (Nat.cast_nonneg d) hα_pos.le)
          _ ≤ (d : ℝ) / α ^ 2 * 256 := mul_le_mul_of_nonneg_right hda (by norm_num)
          _ = 256 * ((d : ℝ) / α ^ 2) := mul_comm _ _
      have hstep1' : (d : ℝ) / α ^ 2 ≤ 4 * (n : ℝ) := by
        linarith [hstep1, show 0.32 * (d : ℝ) / α ^ 2 = 0.32 * ((d : ℝ) / α ^ 2) by ring]
      linarith
    · push Not at hηb_big
      let B0 : (Fin n → Vec d) → R → ℝ := fun D r =>
        Real.sqrt (α ^ 2 + (V_fn D r).trace + euclidNormSq (b_fn D r))
      have hstep4 := equivariant_step4_trans_score (by linarith) hα_pos hη_V_pos.le hη_V_le hη_b_pos.le hηb_big
        hηV_le_10ηb h16_le hbad_nn ρ_R p_fn b_fn V_fn hp_meas hb_meas hV_meas hp_range hV_psd
        hp_trans hb_trans hV_trans G hG_meas hG_bad
        (fun D D' r hnb hr hmax =>
          let h := hG_sens_all D D' r hnb hr hmax
          ⟨h.1, fun v => (h.2 v).1, fun v => (h.2 v).2.1⟩)
      -- Lower bound LHS of Step 4 on {P_fn ≥ 7/12} (prob ≥ 1/5):
      -- w ≥ 1/2, ‖b‖₂ ≤ α, tr V ≤ 60 α² ⇒ B0 ≤ √62 α ≤ 8 α, d - ‖b‖²/B0² ≥ d - 1 ≥ d/2
      -- So integrand ≥ (1/2) / (8 α) * (d / 2) = d / (32 α), and LHS ≥ (1/5) * d / (32 α) = d / (160 α)!
      let E7 : Set ((Fin n → Vec d) × R) := {q | (7 / 12 : ℝ) ≤ P_fn q}
      have hE7_meas : MeasurableSet E7 := measurableSet_le measurable_const hP_meas
      have hw_meas : Measurable (fun q : (Fin n → Vec d) × R => passWeight L (p_fn q.1 q.2)) :=
        (measurable_passWeight L).comp hp_meas
      have htr_meas : Measurable (fun q : (Fin n → Vec d) × R => (V_fn q.1 q.2).trace) :=
        Finset.measurable_sum Finset.univ fun i _ => hV_meas i i
      have hnsq_meas : Measurable (fun q : (Fin n → Vec d) × R => euclidNormSq (b_fn q.1 q.2)) :=
        Finset.measurable_sum Finset.univ fun i _ => (hb_meas i).pow_const 2
      have hB0_meas : Measurable (fun q : (Fin n → Vec d) × R => B0 q.1 q.2) :=
        Real.continuous_sqrt.measurable.comp ((measurable_const.add htr_meas).add hnsq_meas)
      have hlhs_int : Integrable (fun q : (Fin n → Vec d) × R =>
          passWeight L (p_fn q.1 q.2) / B0 q.1 q.2 * ((d : ℝ) - euclidNormSq (b_fn q.1 q.2) / (B0 q.1 q.2) ^ 2))
          (μ0.prod ρ_R) := by
        have hm : Measurable (fun q : (Fin n → Vec d) × R =>
            passWeight L (p_fn q.1 q.2) / B0 q.1 q.2 * ((d : ℝ) - euclidNormSq (b_fn q.1 q.2) / (B0 q.1 q.2) ^ 2)) :=
          (hw_meas.div hB0_meas).mul (measurable_const.sub (hnsq_meas.div (hB0_meas.pow_const 2)))
        refine Integrable.of_bound hm.aestronglyMeasurable ((d : ℝ) / α) (ae_of_all _ fun q => ?_)
        have hden_pos : 0 < α ^ 2 + (V_fn q.1 q.2).trace + euclidNormSq (b_fn q.1 q.2) := by
          linarith [sq_pos_of_pos hα_pos, psd_trace_nonneg (hV_psd q.1 q.2), euclidNormSq_nonneg (b_fn q.1 q.2)]
        have hB_ge : α ≤ B0 q.1 q.2 := by
          rw [← Real.sqrt_sq hα_pos.le]
          exact Real.sqrt_le_sqrt (by linarith [psd_trace_nonneg (hV_psd q.1 q.2), euclidNormSq_nonneg (b_fn q.1 q.2)])
        have hBsq : (B0 q.1 q.2) ^ 2 = α ^ 2 + (V_fn q.1 q.2).trace + euclidNormSq (b_fn q.1 q.2) :=
          Real.sq_sqrt hden_pos.le
        have hfrac_le : euclidNormSq (b_fn q.1 q.2) / (B0 q.1 q.2) ^ 2 ≤ 1 := by
          rw [hBsq, div_le_one hden_pos]; linarith [sq_pos_of_pos hα_pos, psd_trace_nonneg (hV_psd q.1 q.2)]
        have hfrac_nn : 0 ≤ euclidNormSq (b_fn q.1 q.2) / (B0 q.1 q.2) ^ 2 :=
          div_nonneg (euclidNormSq_nonneg _) (sq_nonneg _)
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (passWeight_nonneg L _) (Real.sqrt_nonneg _)) (by linarith))]
        calc passWeight L (p_fn q.1 q.2) / B0 q.1 q.2 * ((d : ℝ) - euclidNormSq (b_fn q.1 q.2) / (B0 q.1 q.2) ^ 2)
            ≤ (1 / α) * (d : ℝ) := mul_le_mul
              (div_le_div₀ zero_le_one (passWeight_le_one hL_pos (hp_range q.1 q.2).2) hα_pos hB_ge)
              (by linarith) (by linarith) (by positivity)
          _ = (d : ℝ) / α := by ring
      have hlhs_ge : (d : ℝ) / (160 * α) ≤ ∫ D, ∫ r,
          passWeight L (p_fn D r) / B0 D r * ((d : ℝ) - euclidNormSq (b_fn D r) / (B0 D r) ^ 2) ∂ρ_R ∂μ0 := by
        rw [← integral_prod _ hlhs_int]
        have hpt : ∀ q : (Fin n → Vec d) × R, E7.indicator (fun _ => (d : ℝ) / (32 * α)) q ≤
            passWeight L (p_fn q.1 q.2) / B0 q.1 q.2 * ((d : ℝ) - euclidNormSq (b_fn q.1 q.2) / (B0 q.1 q.2) ^ 2) := by
          intro q
          have hden_pos : 0 < α ^ 2 + (V_fn q.1 q.2).trace + euclidNormSq (b_fn q.1 q.2) := by
            linarith [sq_pos_of_pos hα_pos, psd_trace_nonneg (hV_psd q.1 q.2), euclidNormSq_nonneg (b_fn q.1 q.2)]
          have hBsq : (B0 q.1 q.2) ^ 2 = α ^ 2 + (V_fn q.1 q.2).trace + euclidNormSq (b_fn q.1 q.2) :=
            Real.sq_sqrt hden_pos.le
          have hfrac_le : euclidNormSq (b_fn q.1 q.2) / (B0 q.1 q.2) ^ 2 ≤ 1 := by
            rw [hBsq, div_le_one hden_pos]; linarith [sq_pos_of_pos hα_pos, psd_trace_nonneg (hV_psd q.1 q.2)]
          by_cases hq : q ∈ E7
          · rw [Set.indicator_of_mem hq]
            have htc := trace_control_unmixed hL_nd hL_iso hL_sym hL_lc (hp_range q.1 q.2) hα_pos (b_fn q.1 q.2) (hV_psd q.1 q.2) hq
            have hw_ge : 1 / 2 ≤ passWeight L (p_fn q.1 q.2) :=
              passWeight_ge_half_of_gt_third (by linarith) (by linarith [htc.1])
            have hB_le : B0 q.1 q.2 ≤ 8 * α := by
              have hbn : euclidNormSq (b_fn q.1 q.2) ≤ α ^ 2 := by
                rw [← euclidNorm_sq]; nlinarith [htc.2.1, euclidNorm_nonneg (b_fn q.1 q.2)]
              calc B0 q.1 q.2 ≤ Real.sqrt ((8 * α) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [htc.2.2])
                _ = 8 * α := Real.sqrt_sq (by linarith)
            have hdiv_ge : (1 / 2 : ℝ) / (8 * α) ≤ passWeight L (p_fn q.1 q.2) / B0 q.1 q.2 :=
              div_le_div₀ (passWeight_nonneg L _) hw_ge (Real.sqrt_pos.mpr hden_pos) hB_le
            calc (d : ℝ) / (32 * α) = (1 / 2 : ℝ) / (8 * α) * ((d : ℝ) / 2) := by ring
              _ ≤ passWeight L (p_fn q.1 q.2) / B0 q.1 q.2 * ((d : ℝ) - euclidNormSq (b_fn q.1 q.2) / (B0 q.1 q.2) ^ 2) :=
                mul_le_mul hdiv_ge (by linarith) (by linarith) (div_nonneg (passWeight_nonneg L _) (Real.sqrt_nonneg _))
          · rw [Set.indicator_of_notMem hq]
            exact mul_nonneg (div_nonneg (passWeight_nonneg L _) (Real.sqrt_nonneg _)) (by linarith)
        calc (d : ℝ) / (160 * α) = (1 / 5 : ℝ) * ((d : ℝ) / (32 * α)) := by ring
          _ ≤ (μ0.prod ρ_R).real E7 * ((d : ℝ) / (32 * α)) :=
              mul_le_mul_of_nonneg_right hrm_fifth (by positivity)
          _ = ∫ q, E7.indicator (fun _ => (d : ℝ) / (32 * α)) q ∂(μ0.prod ρ_R) := by
              rw [integral_indicator_const _ hE7_meas, smul_eq_mul]
          _ ≤ ∫ q, _ ∂(μ0.prod ρ_R) := integral_mono ((integrable_const _).indicator hE7_meas) hlhs_int hpt
      have hbad_le_10ηb : 2 * Real.sqrt (d : ℝ) * bad_prob ≤ 10 * η_b := by
        have h1 : 0 ≤ bad_prob * ((d : ℝ) + 1) := mul_nonneg hbad_nn (by positivity)
        linarith [hbad_le, h16_le, hηV_le_10ηb]
      have hcomb : (d : ℝ) / (160 * α) ≤ (n : ℝ) * (74 * η_b) := by
        have h1 : (d : ℝ) / (160 * α) ≤ (n : ℝ) * (64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob) :=
          le_trans hlhs_ge hstep4
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      -- 160 * 74 * 64 = 757760 ≤ 2000000!
      rw [div_le_iff₀ (mul_pos hα_pos hε_pos)]
      have h1 : (d : ℝ) * L / (160 * α) ≤ (n : ℝ) * (74 * 64 * ε * tL) := by
        have := mul_le_mul_of_nonneg_right hcomb hL_pos.le
        have hl : (d : ℝ) / (160 * α) * L = (d : ℝ) * L / (160 * α) := by ring
        have hr : (n : ℝ) * (74 * η_b) * L = (n : ℝ) * (74 * 64 * ε * tL) := by dsimp only [η_b]; field_simp
        linarith
      have h2 : (d : ℝ) * (L / tL) ≤ (n : ℝ) * (160 * 74 * 64 * (α * ε)) := by
        have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 160 * α / tL)
        have hl : (d : ℝ) * L / (160 * α) * (160 * α / tL) = (d : ℝ) * (L / tL) := by field_simp
        have hr : (n : ℝ) * (74 * 64 * ε * tL) * (160 * α / tL) = (n : ℝ) * (160 * 74 * 64 * (α * ε)) := by field_simp
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) n, mul_pos hα_pos hε_pos]
  have hstep1' : (d : ℝ) / α ^ 2 ≤ 4 * (n : ℝ) := by
    linarith [hstep1, show 0.32 * (d : ℝ) / α ^ 2 = 0.32 * ((d : ℝ) / α ^ 2) by ring]
  have hmain : c * ((d : ℝ) / α ^ 2 + (d : ℝ) * L / ε + (d : ℝ) * (L / tL) / (α * ε)) ≤ (n : ℝ) := by
    dsimp only [c]
    linarith [hstep1', hcov_bound, htrans_bound]
  refine ⟨hmain, ?_⟩
  have hmin_le : (1 / 18 : ℝ) * ((d : ℝ) * min (Real.sqrt L) (Real.sqrt (d : ℝ)) / (α * ε)) ≤
      (d : ℝ) * (L / tL) / (α * ε) := by
    have := mul_le_mul_of_nonneg_left hquant.2 (div_nonneg (Nat.cast_nonneg d) (mul_pos hα_pos hε_pos).le)
    linarith [show (d : ℝ) / (α * ε) * ((1 / 18 : ℝ) * min (Real.sqrt L) (Real.sqrt (d : ℝ))) =
                (1 / 18 : ℝ) * ((d : ℝ) * min (Real.sqrt L) (Real.sqrt (d : ℝ)) / (α * ε)) by ring,
              show (d : ℝ) / (α * ε) * (L / tL) = (d : ℝ) * (L / tL) / (α * ε) by ring]
  have hnn1 : 0 ≤ (d : ℝ) / α ^ 2 := by positivity
  have hnn2 : 0 ≤ (d : ℝ) * L / ε := by positivity
  dsimp only [c] at hmain ⊢
  linarith

set_option maxHeartbeats 1200000 in
/-- **Theorem 1, Part 2 (`thm:equivariant`, random scale `S ∈ [0, 1]` with `κ`-doubling, eq. 12)**:
Under the same hypotheses with `S_law` supported on `[0, 1]`, `S_law([1/2, 1]) ≥ 3/4`,
`κ ∈ (0, 1]`, `L ≥ max(128, 1280 / κ)`, and `κ`-doubling `tailQ(u/2) ≤ tailQ(u)^κ` for
`tailQ(u) ≤ e^{-L/16}`, achieving `(2/3)`-Mahalanobis accuracy forces:
`n ≥ c (d / α² + κ d L / ε + κ d (L / t_L) / (α ε))`
with explicit universal constant `c = 1 / 60000000`. -/
theorem thm_equivariant_mixed {n d : ℕ} [NeZero d] {R : Type*} [MeasurableSpace R]
    {α ε L tL κ : ℝ}
    (hd : 2 ≤ d) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1)
    (hL128 : 128 ≤ L) (hLκ : 1280 / κ ≤ L)
    (hε_lo : Real.exp (-L / 16) ≤ ε) (hε_hi : ε ≤ 1)
    (ρ_R : Measure R) [IsProbabilityMeasure ρ_R]
    (hseed_or_dim : (d : ℝ) ≤ Real.exp (L / 8) ∨ ∃ r₀ : R, ρ_R = Measure.dirac r₀)
    (S_law : Measure ℝ) [IsProbabilityMeasure S_law]
    (hS_supp : S_law (Icc (0 : ℝ) 1)ᶜ = 0)
    (hS_half : (3 / 4 : ℝ) ≤ S_law.real (Icc (1 / 2 : ℝ) 1))
    (L_law : Measure (Vec d)) [IsProbabilityMeasure L_law]
    (hL_nd : IsNonDegenerate L_law) (hL_iso : IsIsotropic L_law)
    (hL_sym : IsSphericallySymmetric L_law) (hL_lc : IsLogConcaveMeasure L_law)
    (htL_pos : 0 < tL) (htL_eq : tailQ L_law tL = Real.exp (-L / 8))
    (hdoubling : ∀ u : ℝ, 0 < u → tailQ L_law u ≤ Real.exp (-L / 16) →
      tailQ L_law (u / 2) ≤ (tailQ L_law u) ^ κ)
    (hrad : ∀ u : ℝ, 12 * Real.sqrt (d : ℝ) ≤ u →
      L_law.real {x : Vec d | u < euclidNorm x} ≤
        4 * Real.exp (-(Real.sqrt (d : ℝ) / 24) * (u - 12 * Real.sqrt (d : ℝ))))
    (hcap : ∀ s : ℝ, 0 ≤ s → s ^ 2 ≤ 1 / 2 →
      L_law.real {x : Vec d | s * euclidNorm x < coord0 x} ≤ Real.exp (-(d : ℝ) * s ^ 2 / 2))
    (p_fn : (Fin n → Vec d) → R → ℝ)
    (b_fn : (Fin n → Vec d) → R → Vec d)
    (V_fn : (Fin n → Vec d) → R → Mat d)
    (hp_meas : Measurable (fun q : (Fin n → Vec d) × R => p_fn q.1 q.2))
    (hb_meas : ∀ a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => b_fn q.1 q.2 a))
    (hV_meas : ∀ j a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j a))
    (hp_range : ∀ D r, 0 ≤ p_fn D r ∧ p_fn D r ≤ 1)
    (hV_psd : ∀ D r, (V_fn D r).PosSemidef)
    (hp_eqv : ∀ (A : Mat d) (a : Vec d) (D : Fin n → Vec d) (r : R), IsUnit A.det →
      p_fn (affineDataset A a D) r = p_fn D r)
    (hb_eqv : ∀ (A : Mat d) (a : Vec d) (D : Fin n → Vec d) (r : R), IsUnit A.det →
      b_fn (affineDataset A a D) r = A.mulVec (b_fn D r) + a)
    (hV_eqv : ∀ (A : Mat d) (a : Vec d) (D : Fin n → Vec d) (r : R), IsUnit A.det →
      V_fn (affineDataset A a D) r = A * V_fn D r * Aᵀ)
    (κ_mech : (Fin n → Vec d) → ProbabilityTheory.Kernel R (ReleaseOut d))
    [∀ D, ProbabilityTheory.IsMarkovKernel (κ_mech D)]
    (hκ_eq : ∀ D r, κ_mech D r = releaseMeasure (p_fn D r) (b_fn D r) (V_fn D r) S_law L_law)
    (hκ_joint : ∀ E : Set (ReleaseOut d), MeasurableSet E →
      Measurable (fun q : (Fin n → Vec d) × R => κ_mech q.1 q.2 E))
    (hDP : IsDP ε (Real.exp (-L)) (jointReleaseMeasure ρ_R κ_mech))
    (hacc : ∀ μ : Vec d, (2 / 3 : ℝ) ≤
      ∫ D, ∫ r, p_fn D r * (S_law.prod L_law).real
        {sx : ℝ × Vec d | euclidNorm ((b_fn D r - μ) + sx.1 • ((CFC.sqrt (V_fn D r)).mulVec sx.2)) ≤ α}
        ∂ρ_R ∂(gaussianSampleMeasure n d μ 1))
    (hacc_marg : ∀ μ : Vec d, (2 / 3 : ℝ) ≤
      ∫ D, (Measure.map Prod.snd (jointReleaseMeasure ρ_R κ_mech D)).real
        {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α}
        ∂(gaussianSampleMeasure n d μ 1))
    (hM_meas : ∀ (g : Vec d × (Fin n → Vec d) → ReleaseOut d → ℝ≥0∞),
      Measurable (fun p : (Vec d × (Fin n → Vec d)) × ReleaseOut d => g p.1 p.2) →
      Measurable (fun p : Vec d × (Fin n → Vec d) =>
        ∫⁻ y, g p y ∂(Measure.map Prod.snd (jointReleaseMeasure ρ_R κ_mech p.2)))) :
    let c : ℝ := 1 / 60000000
    c * ((d : ℝ) / α ^ 2 + κ * (d : ℝ) * L / ε + κ * (d : ℝ) * (L / tL) / (α * ε)) ≤ (n : ℝ) ∧
    (c / 18) * ((d : ℝ) / α ^ 2 + κ * (d : ℝ) * L / ε + κ * (d : ℝ) * min (Real.sqrt L) (Real.sqrt (d : ℝ)) / (α * ε)) ≤ (n : ℝ) := by
  intro c
  classical
  have hL_pos : 0 < L := by linarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.exp_pos _) hε_lo
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let M : (Fin n → Vec d) → Measure (ReleaseOut d) := fun D =>
    Measure.map Prod.snd (jointReleaseMeasure ρ_R κ_mech D)
  have hM_prob : ∀ D, IsProbabilityMeasure (M D) := fun D => by
    dsimp only [M, jointReleaseMeasure]
    exact ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hn_ge1 : 1 ≤ n := sample_size_ge_one_of_acc hα_pos hM_prob hacc_marg
  have hstep1 : 0.32 * (d : ℝ) / α ^ 2 ≤ (n : ℝ) :=
    (bayes_sampling_lower_bound (by omega) hα_pos hn_ge1 hM_prob hM_meas hacc_marg).2 hd
  have htL_ge_half : 1 / 2 ≤ tL :=
    ((tail_cancel_quantile (by linarith) hL_nd hL_iso hL_sym hL_lc).2 tL htL_pos htL_eq).1
  have hquant := universal_quantile_bound (by linarith) hL_nd hL_iso hL_sym hL_lc htL_pos htL_eq
    (fun _ => hrad) (fun _ => hcap)
  have hgs := good_seed_reduction (by linarith : (0 : ℝ) ≤ L) ρ_R κ_mech hκ_joint hDP
  let G : (Fin n → Vec d) → (Fin n → Vec d) → Set R := fun D D' =>
    goodSeeds ε L (fun D r => κ_mech D r) D D'
  have hG_meas : ∀ D D', MeasurableSet (G D D') := fun D D' => by
    have hcomp : Measurable (fun r : R => (D, (D', r))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    exact hcomp hgs.1
  let bad_prob : ℝ := if (d : ℝ) ≤ Real.exp (L / 8) then 2 * Real.exp (-L / 2) else 0
  have hbad_nn : 0 ≤ bad_prob := by dsimp only [bad_prob]; split_ifs <;> positivity
  have hG_bad : ∀ D D', Neighboring D D' → ρ_R.real (G D D')ᶜ ≤ bad_prob := by
    intro D D' hnb
    dsimp only [bad_prob]
    split_ifs with hdim
    · exact hgs.2.1 D D' hnb
    · rcases hseed_or_dim with hdim' | ⟨r₀, hr₀⟩
      · exact absurd hdim' hdim
      · have hmem := hgs.2.2 r₀ hr₀ D D' hnb
        rw [hr₀, Measure.real_def, Measure.dirac_apply' _ (hG_meas D D').compl,
            Set.indicator_of_notMem (show r₀ ∉ (G D D')ᶜ from not_not.mpr hmem), ENNReal.toReal_zero]
  have hbad_le : bad_prob * ((d : ℝ) + 1) + 2 * Real.sqrt (d : ℝ) * bad_prob ≤ 16 * ε / L := by
    dsimp only [bad_prob]
    split_ifs with hdim
    · have := bad_seed_exp_le (by linarith) hdim hε_lo; linarith
    · simp only [zero_mul, mul_zero, add_zero]; positivity
  let η_V : ℝ := 320 * ε / (κ * L)
  let η_b : ℝ := 64 * ε * tL / (κ * L)
  have hκL_pos : 0 < κ * L := mul_pos hκ_pos hL_pos
  have hη_V_pos : 0 < η_V := by positivity
  have hη_V_le : η_V ≤ 1 / 4 := by
    dsimp only [η_V]; rw [div_le_iff₀ hκL_pos]
    have h1 : 1280 ≤ κ * L := (div_le_iff₀ hκ_pos).mp hLκ |>.trans_eq (mul_comm L κ)
    nlinarith
  have hη_b_pos : 0 < η_b := by positivity
  have h16_le : 16 * ε / L ≤ η_V := by
    dsimp only [η_V]
    rw [div_le_div_iff₀ hL_pos hκL_pos]
    nlinarith [mul_pos hε_pos hL_pos]
  have hηV_le_10ηb : η_V ≤ 10 * η_b := by
    dsimp only [η_V, η_b]
    rw [show 10 * (64 * ε * tL / (κ * L)) = (640 * ε * tL) / (κ * L) by ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hκL_pos.le
  have hG_sens_all : ∀ D D' r, Neighboring D D' → r ∈ G D D' →
      0 < max (passWeight L (p_fn D r)) (passWeight L (p_fn D' r)) →
      |passWeight L (p_fn D r) - passWeight L (p_fn D' r)| ≤ 16 * ε / L ∧
      (∀ v : Vec d, |dot v ((V_fn D r - V_fn D' r).mulVec v)| ≤ η_V * dot v ((V_fn D' r).mulVec v) ∧
        |dot v (b_fn D r - b_fn D' r)| ≤ η_b * Real.sqrt (dot v ((V_fn D' r).mulVec v)) ∧
        (dot v ((V_fn D r).mulVec v) = 0 ↔ dot v ((V_fn D' r).mulVec v) = 0) ∧
        (dot v ((V_fn D' r).mulVec v) = 0 → dot v (b_fn D r) = dot v (b_fn D' r))) := by
    intro D D' r _ hr hmax
    have hmax_p : Real.exp (-L / 8) < max (p_fn D r) (p_fn D' r) := by
      rcases lt_max_iff.mp hmax with h1 | h1
      · exact lt_of_lt_of_le ((passWeight_pos_iff hL_pos).mp h1) (le_max_left _ _)
      · exact lt_of_lt_of_le ((passWeight_pos_iff hL_pos).mp h1) (le_max_right _ _)
    have hgood : TwoSidedIndist ε (Real.exp (-L / 2))
        (releaseMeasure (p_fn D r) (b_fn D r) (V_fn D r) S_law L_law)
        (releaseMeasure (p_fn D' r) (b_fn D' r) (V_fn D' r) S_law L_law) := by
      rw [← hκ_eq D r, ← hκ_eq D' r]; exact hr
    obtain ⟨hp_pos, hp'_pos, hlog, hind_prod⟩ := good_seed_conditional_passing_indist
      (by linarith) hε_lo hε_hi (hp_range D r) (hp_range D' r) hmax_p S_law L_law hgood
    refine ⟨passWeight_lip hL_pos hp_pos hp'_pos hlog, ?_⟩
    exact tail_cancel_mixed hκ_pos hκ_le hL128 (by linarith [show 256 / κ ≤ 1280 / κ from div_le_div_of_nonneg_right (by norm_num) hκ_pos.le])
      hε_lo hε_hi hS_supp hS_half hL_nd hL_iso hL_sym hL_lc htL_pos htL_eq hdoubling
      (hV_psd D r) (hV_psd D' r) hind_prod
  have hp_trans : ∀ (t_v : Vec d) (D : Fin n → Vec d) (r : R), p_fn (affineDataset 1 t_v D) r = p_fn D r :=
    fun t_v D r => hp_eqv 1 t_v D r (by simp)
  have hb_trans : ∀ (t_v : Vec d) (D : Fin n → Vec d) (r : R), b_fn (affineDataset 1 t_v D) r = b_fn D r + t_v :=
    fun t_v D r => by simpa using hb_eqv 1 t_v D r (by simp)
  have hV_trans : ∀ (t_v : Vec d) (D : Fin n → Vec d) (r : R), V_fn (affineDataset 1 t_v D) r = V_fn D r :=
    fun t_v D r => by simpa using hV_eqv 1 t_v D r (by simp)
  let μ0 := gaussianSampleMeasure n d 0 1
  have : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  let q_plus : ℝ := ∫ D, ∫ r, passWeight L (p_fn D r) * (if V_fn D r ≠ 0 then (1 : ℝ) else 0) ∂ρ_R ∂μ0
  let q_0 : ℝ := ∫ D, ∫ r, passWeight L (p_fn D r) *
    (if V_fn D r = 0 ∧ euclidNorm (b_fn D r) ≤ α then (1 : ℝ) else 0) ∂ρ_R ∂μ0
  have hstep2 : ((d : ℝ) - 1) * q_plus ≤ (n : ℝ) * (8 * η_V + bad_prob * ((d : ℝ) + 1)) :=
    equivariant_step2_cov_score hd (by linarith) hη_V_pos hη_V_le h16_le hbad_nn ρ_R p_fn V_fn
      hp_meas hV_meas hp_range hV_psd hp_eqv hV_eqv G hG_meas hG_bad
      (fun D D' r hnb hr hmax =>
        let h := hG_sens_all D D' r hnb hr hmax
        ⟨h.1, fun v => (h.2 v).1, fun v => (h.2 v).2.2.1⟩)
  have hstep3 : ((d : ℝ) - 1) / (Real.sqrt 2 * α) * q_0 ≤ (n : ℝ) * (16 * ε / L + 2 * Real.sqrt (d : ℝ) * bad_prob) :=
    equivariant_step3_det_score hd (by linarith) hα_pos hε_pos.le hbad_nn ρ_R p_fn b_fn V_fn
      hp_meas hb_meas hV_meas hp_range hV_psd hp_trans hb_trans hV_trans G hG_meas hG_bad
      (fun D D' r hnb hr hmax => by
        obtain ⟨hlip, hv⟩ := hG_sens_all D D' r hnb hr hmax
        refine ⟨hlip, ?_, ?_⟩
        · rw [← psd_trace_eq_zero_iff (hV_psd D r), ← psd_trace_eq_zero_iff (hV_psd D' r)]
          constructor
          · intro htr0
            have h0 : ∀ k : Fin d, dot (stdBasis k) ((V_fn D' r).mulVec (stdBasis k)) = 0 := fun k =>
              (hv (stdBasis k)).2.2.1.mp (by rw [(psd_trace_eq_zero_iff (hV_psd D r)).mp htr0]; simp [dot])
            simp [Matrix.trace, Matrix.diag_apply]
            exact Finset.sum_eq_zero fun k _ => by simpa [dot, stdBasis, Matrix.mulVec, dotProduct] using h0 k
          · intro htr'0
            have h0 : ∀ k : Fin d, dot (stdBasis k) ((V_fn D r).mulVec (stdBasis k)) = 0 := fun k =>
              (hv (stdBasis k)).2.2.1.mpr (by rw [(psd_trace_eq_zero_iff (hV_psd D' r)).mp htr'0]; simp [dot])
            simp [Matrix.trace, Matrix.diag_apply]
            exact Finset.sum_eq_zero fun k _ => by simpa [dot, stdBasis, Matrix.mulVec, dotProduct] using h0 k
        · intro hV'0
          ext k
          have hk := (hv (stdBasis k)).2.2.2 (by rw [hV'0]; simp [dot])
          simpa [dot, stdBasis] using hk)
  -- Reverse Markov at θ = 23/36 (prob ≥ 1/13) using trace_control_mixed (tr V ≤ 5616 α², B0 ≤ √5618 α ≤ 75 α)
  let P_fn : (Fin n → Vec d) × R → ℝ := fun q =>
    p_fn q.1 q.2 * (S_law.prod L_law).real
      {sx : ℝ × Vec d | euclidNorm (b_fn q.1 q.2 + sx.1 • ((CFC.sqrt (V_fn q.1 q.2)).mulVec sx.2)) ≤ α}
  have hP_meas : Measurable P_fn := by
    have hS_meas : MeasurableSet {y : ReleaseOut d | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm v ≤ α} :=
      measurableSet_inl_ball_zero α
    have hP_eq : ∀ q : (Fin n → Vec d) × R, P_fn q =
        (κ_mech q.1 q.2 {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm v ≤ α}).toReal := by
      intro q
      dsimp only [P_fn]
      rw [hκ_eq q.1 q.2, Measure.real_def]
      dsimp only [releaseMeasure]
      have hm_map : Measurable (fun sx : ℝ × Vec d => Sum.inl (b_fn q.1 q.2 + sx.1 • ((CFC.sqrt (V_fn q.1 q.2)).mulVec sx.2)) : ℝ × Vec d → ReleaseOut d) :=
        measurable_inl.comp (measurable_const.add (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd)))
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS_meas,
                 Set.mem_setOf_eq, reduceCtorEq, false_and, exists_false, Set.indicator_of_notMem,
                 not_false_eq_true, mul_zero, zero_add, Measure.map_apply hm_map hS_meas]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp_range q.1 q.2).1]
      congr 3; ext sx; simp [Set.preimage]
    have hrew : P_fn = fun q => (κ_mech q.1 q.2 {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm v ≤ α}).toReal := by
      ext q; exact hP_eq q
    rw [hrew]
    exact (hκ_joint _ hS_meas).ennreal_toReal
  have hP_nn : ∀ q, 0 ≤ P_fn q := fun q => mul_nonneg (hp_range q.1 q.2).1 ENNReal.toReal_nonneg
  have hP_le1 : ∀ q, P_fn q ≤ 1 := fun q => by
    have h1 : (S_law.prod L_law).real
        {sx : ℝ × Vec d | euclidNorm (b_fn q.1 q.2 + sx.1 • ((CFC.sqrt (V_fn q.1 q.2)).mulVec sx.2)) ≤ α} ≤ 1 := by
      calc (S_law.prod L_law).real _ ≤ (S_law.prod L_law).real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
    calc P_fn q ≤ 1 * 1 := mul_le_mul (hp_range q.1 q.2).2 h1 ENNReal.toReal_nonneg zero_le_one
      _ = 1 := one_mul 1
  have hP_int : Integrable P_fn (μ0.prod ρ_R) :=
    Integrable.of_bound hP_meas.aestronglyMeasurable 1 (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (hP_nn q)]; exact hP_le1 q)
  have hP_E : (2 / 3 : ℝ) ≤ ∫ q, P_fn q ∂(μ0.prod ρ_R) := by
    rw [integral_prod _ hP_int]
    simpa [P_fn, μ0] using hacc 0
  have hrm_13 : (1 / 13 : ℝ) ≤ (μ0.prod ρ_R).real {q | (23 / 36 : ℝ) ≤ P_fn q} := by
    have := reverse_markov_prob (μ0.prod ρ_R) hP_meas hP_nn hP_le1 hP_E (by norm_num : (0 : ℝ) ≤ 23 / 36) (by norm_num)
    linarith
  have hq_sum_ge : (1 / 26 : ℝ) ≤ q_plus + q_0 := by
    let E13 : Set ((Fin n → Vec d) × R) := {q | (23 / 36 : ℝ) ≤ P_fn q}
    have hE13_meas : MeasurableSet E13 := measurableSet_le measurable_const hP_meas
    have hw_meas : Measurable (fun q : (Fin n → Vec d) × R => passWeight L (p_fn q.1 q.2)) :=
      (measurable_passWeight L).comp hp_meas
    have htr_meas : Measurable (fun q : (Fin n → Vec d) × R => (V_fn q.1 q.2).trace) :=
      Finset.measurable_sum Finset.univ fun i _ => hV_meas i i
    have hf1_meas : Measurable (fun q : (Fin n → Vec d) × R =>
        passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 ≠ 0 then (1 : ℝ) else 0)) := by
      have hrew : (fun q : (Fin n → Vec d) × R => passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 ≠ 0 then (1 : ℝ) else 0)) =
          fun q => passWeight L (p_fn q.1 q.2) * (if (V_fn q.1 q.2).trace = 0 then (0 : ℝ) else 1) := by
        ext q; by_cases h0 : (V_fn q.1 q.2).trace = 0
        · rw [if_pos h0, if_neg (not_not.mpr ((psd_trace_eq_zero_iff (hV_psd q.1 q.2)).mp h0))]
        · rw [if_neg h0, if_pos (mt (psd_trace_eq_zero_iff (hV_psd q.1 q.2)).mpr h0)]
      rw [hrew]
      exact hw_meas.mul (Measurable.ite (measurableSet_eq_fun htr_meas measurable_const) measurable_const measurable_const)
    have hf2_meas : Measurable (fun q : (Fin n → Vec d) × R =>
        passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 = 0 ∧ euclidNorm (b_fn q.1 q.2) ≤ α then (1 : ℝ) else 0)) := by
      have hrew : (fun q : (Fin n → Vec d) × R =>
          passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 = 0 ∧ euclidNorm (b_fn q.1 q.2) ≤ α then (1 : ℝ) else 0)) =
          fun q => passWeight L (p_fn q.1 q.2) * (if (V_fn q.1 q.2).trace = 0 ∧ euclidNormSq (b_fn q.1 q.2) ≤ α ^ 2 then (1 : ℝ) else 0) := by
        ext q
        have hiff : (V_fn q.1 q.2 = 0 ∧ euclidNorm (b_fn q.1 q.2) ≤ α) ↔
            ((V_fn q.1 q.2).trace = 0 ∧ euclidNormSq (b_fn q.1 q.2) ≤ α ^ 2) := by
          constructor
          · rintro ⟨hv, hb⟩; exact ⟨(psd_trace_eq_zero_iff (hV_psd q.1 q.2)).mpr hv, by rw [← euclidNorm_sq]; nlinarith [euclidNorm_nonneg (b_fn q.1 q.2)]⟩
          · rintro ⟨htr, hb⟩; exact ⟨(psd_trace_eq_zero_iff (hV_psd q.1 q.2)).mp htr, by
              have h1 : (euclidNorm (b_fn q.1 q.2)) ^ 2 ≤ α ^ 2 := by rw [euclidNorm_sq]; exact hb
              nlinarith [euclidNorm_nonneg (b_fn q.1 q.2)]⟩
        simp only [hiff]
      rw [hrew]
      have hnsq_meas : Measurable (fun q : (Fin n → Vec d) × R => euclidNormSq (b_fn q.1 q.2)) :=
        Finset.measurable_sum Finset.univ fun i _ => (hb_meas i).pow_const 2
      exact hw_meas.mul (Measurable.ite
        ((measurableSet_eq_fun htr_meas measurable_const).inter (measurableSet_le hnsq_meas measurable_const))
        measurable_const measurable_const)
    have hf1_int : Integrable (fun q : (Fin n → Vec d) × R =>
        passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 ≠ 0 then (1 : ℝ) else 0)) (μ0.prod ρ_R) :=
      Integrable.of_bound hf1_meas.aestronglyMeasurable 1 (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (passWeight_nonneg L _)]
        split_ifs <;> simp [passWeight_le_one hL_pos (hp_range q.1 q.2).2])
    have hf2_int : Integrable (fun q : (Fin n → Vec d) × R =>
        passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 = 0 ∧ euclidNorm (b_fn q.1 q.2) ≤ α then (1 : ℝ) else 0)) (μ0.prod ρ_R) :=
      Integrable.of_bound hf2_meas.aestronglyMeasurable 1 (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (passWeight_nonneg L _)]
        split_ifs <;> simp [passWeight_le_one hL_pos (hp_range q.1 q.2).2])
    have hq_prod : q_plus + q_0 = ∫ q, (passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 ≠ 0 then (1 : ℝ) else 0) +
        passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 = 0 ∧ euclidNorm (b_fn q.1 q.2) ≤ α then (1 : ℝ) else 0)) ∂(μ0.prod ρ_R) := by
      rw [integral_add hf1_int hf2_int, integral_prod _ hf1_int, integral_prod _ hf2_int]
    rw [hq_prod]
    have hpt_E13 : ∀ q : (Fin n → Vec d) × R, E13.indicator (fun _ => (1 / 2 : ℝ)) q ≤
        passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 ≠ 0 then (1 : ℝ) else 0) +
        passWeight L (p_fn q.1 q.2) * (if V_fn q.1 q.2 = 0 ∧ euclidNorm (b_fn q.1 q.2) ≤ α then (1 : ℝ) else 0) := by
      intro q
      by_cases hq : q ∈ E13
      · rw [Set.indicator_of_mem hq]
        have htc := trace_control_mixed hS_supp hS_half hL_nd hL_iso hL_sym hL_lc
          (hp_range q.1 q.2) hα_pos (b_fn q.1 q.2) (hV_psd q.1 q.2) hq
        have hw_ge : 1 / 2 ≤ passWeight L (p_fn q.1 q.2) :=
          passWeight_ge_half_of_gt_third (by linarith) (by linarith [htc.1])
        by_cases hV0 : V_fn q.1 q.2 = 0
        · rw [if_neg (not_not.mpr hV0), if_pos ⟨hV0, htc.2.1⟩]; linarith
        · rw [if_pos hV0, if_neg (fun h => hV0 h.1)]; linarith
      · rw [Set.indicator_of_notMem hq]
        have hnn := passWeight_nonneg L (p_fn q.1 q.2)
        split_ifs <;> linarith
    calc (1 / 26 : ℝ) = (1 / 13 : ℝ) * (1 / 2 : ℝ) := by norm_num
      _ ≤ (μ0.prod ρ_R).real E13 * (1 / 2 : ℝ) := by linarith
      _ = ∫ q, E13.indicator (fun _ => (1 / 2 : ℝ)) q ∂(μ0.prod ρ_R) := by
          rw [integral_indicator_const _ hE13_meas, smul_eq_mul]
      _ ≤ ∫ q, _ ∂(μ0.prod ρ_R) := integral_mono ((integrable_const _).indicator hE13_meas) (hf1_int.add hf2_int) hpt_E13
  -- Combine Step 2 + Step 3 → κ d L / ε ≤ 400000 n!
  have hcov_bound : κ * (d : ℝ) * L / ε ≤ 400000 * (n : ℝ) := by
    have hq0_nn : 0 ≤ q_0 := integral_nonneg fun D => integral_nonneg fun r =>
      mul_nonneg (passWeight_nonneg L _) (by split_ifs <;> norm_num)
    have hsqrt2_le : Real.sqrt 2 * α ≤ 2 := by
      have h1 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      nlinarith [Real.sqrt_nonneg 2]
    have hq0_le : q_0 / 2 ≤ q_0 / (Real.sqrt 2 * α) :=
      div_le_div_of_nonneg_left hq0_nn (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hα_pos) hsqrt2_le
    have hlhs_comb : (d : ℝ) / 104 ≤ ((d : ℝ) - 1) * q_plus + ((d : ℝ) - 1) / (Real.sqrt 2 * α) * q_0 := by
      have h1 : ((d : ℝ) - 1) * (1 / 2 * (q_plus + q_0)) ≤ ((d : ℝ) - 1) * q_plus + ((d : ℝ) - 1) / (Real.sqrt 2 * α) * q_0 := by
        have hqp_nn : 0 ≤ q_plus := integral_nonneg fun D => integral_nonneg fun r =>
          mul_nonneg (passWeight_nonneg L _) (by split_ifs <;> norm_num)
        nlinarith [hq0_le, show ((d : ℝ) - 1) / (Real.sqrt 2 * α) * q_0 = ((d : ℝ) - 1) * (q_0 / (Real.sqrt 2 * α)) by ring]
      nlinarith
    have hrhs_comb : ((d : ℝ) - 1) * q_plus + ((d : ℝ) - 1) / (Real.sqrt 2 * α) * q_0 ≤ (n : ℝ) * (10 * η_V) := by
      have h1 : 8 * η_V + bad_prob * ((d : ℝ) + 1) + (16 * ε / L + 2 * Real.sqrt (d : ℝ) * bad_prob) ≤ 10 * η_V := by
        linarith [hbad_le, h16_le]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hcomb : (d : ℝ) / 104 ≤ (n : ℝ) * (10 * (320 * ε / (κ * L))) := le_trans hlhs_comb hrhs_comb
    rw [div_le_iff₀ hε_pos]
    have h1 : κ * (d : ℝ) * L / 104 ≤ (n : ℝ) * (3200 * ε) := by
      have := mul_le_mul_of_nonneg_right hcomb hκL_pos.le
      have hl : (d : ℝ) / 104 * (κ * L) = κ * (d : ℝ) * L / 104 := by ring
      have hr : (n : ℝ) * (10 * (320 * ε / (κ * L))) * (κ * L) = (n : ℝ) * (3200 * ε) := by field_simp; ring
      linarith
    -- 104 * 3200 = 332800 ≤ 400000!
    nlinarith [Nat.cast_nonneg (α := ℝ) n, hε_pos]
  -- Step 4: κ d (L / tL) / (α ε) ≤ 50000000 n!
  have htrans_bound : κ * (d : ℝ) * (L / tL) / (α * ε) ≤ 50000000 * (n : ℝ) := by
    by_cases hηb_big : 1 / 4 < η_b
    · have h1 : κ * (L / tL) / ε < 256 := by
        dsimp only [η_b] at hηb_big
        rw [div_lt_iff₀ hε_pos]
        have h2 := (lt_div_iff₀ hκL_pos).mp hηb_big
        have h3 : κ * (L / tL) = κ * L / tL := by ring
        rw [h3, div_lt_iff₀ htL_pos]; linarith
      have h2 : κ * (d : ℝ) * (L / tL) / (α * ε) ≤ 256 * ((d : ℝ) / α ^ 2) := by
        rw [show κ * (d : ℝ) * (L / tL) / (α * ε) = ((d : ℝ) / α) * (κ * (L / tL) / ε) by ring]
        have hda : (d : ℝ) / α ≤ (d : ℝ) / α ^ 2 := by
          rw [div_le_div_iff₀ hα_pos (sq_pos_of_pos hα_pos)]
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hα_pos.le, hα_le]
        calc (d : ℝ) / α * (κ * (L / tL) / ε) ≤ (d : ℝ) / α * 256 :=
              mul_le_mul_of_nonneg_left h1.le (div_nonneg (Nat.cast_nonneg d) hα_pos.le)
          _ ≤ (d : ℝ) / α ^ 2 * 256 := mul_le_mul_of_nonneg_right hda (by norm_num)
          _ = 256 * ((d : ℝ) / α ^ 2) := mul_comm _ _
      have hstep1' : (d : ℝ) / α ^ 2 ≤ 4 * (n : ℝ) := by
        linarith [hstep1, show 0.32 * (d : ℝ) / α ^ 2 = 0.32 * ((d : ℝ) / α ^ 2) by ring]
      linarith
    · push Not at hηb_big
      let B0 : (Fin n → Vec d) → R → ℝ := fun D r =>
        Real.sqrt (α ^ 2 + (V_fn D r).trace + euclidNormSq (b_fn D r))
      have hstep4 := equivariant_step4_trans_score (by linarith) hα_pos hη_V_pos.le hη_V_le hη_b_pos.le hηb_big
        hηV_le_10ηb h16_le hbad_nn ρ_R p_fn b_fn V_fn hp_meas hb_meas hV_meas hp_range hV_psd
        hp_trans hb_trans hV_trans G hG_meas hG_bad
        (fun D D' r hnb hr hmax =>
          let h := hG_sens_all D D' r hnb hr hmax
          ⟨h.1, fun v => (h.2 v).1, fun v => (h.2 v).2.1⟩)
      let E13 : Set ((Fin n → Vec d) × R) := {q | (23 / 36 : ℝ) ≤ P_fn q}
      have hE13_meas : MeasurableSet E13 := measurableSet_le measurable_const hP_meas
      have hw_meas : Measurable (fun q : (Fin n → Vec d) × R => passWeight L (p_fn q.1 q.2)) :=
        (measurable_passWeight L).comp hp_meas
      have htr_meas : Measurable (fun q : (Fin n → Vec d) × R => (V_fn q.1 q.2).trace) :=
        Finset.measurable_sum Finset.univ fun i _ => hV_meas i i
      have hnsq_meas : Measurable (fun q : (Fin n → Vec d) × R => euclidNormSq (b_fn q.1 q.2)) :=
        Finset.measurable_sum Finset.univ fun i _ => (hb_meas i).pow_const 2
      have hB0_meas : Measurable (fun q : (Fin n → Vec d) × R => B0 q.1 q.2) :=
        Real.continuous_sqrt.measurable.comp ((measurable_const.add htr_meas).add hnsq_meas)
      have hlhs_int : Integrable (fun q : (Fin n → Vec d) × R =>
          passWeight L (p_fn q.1 q.2) / B0 q.1 q.2 * ((d : ℝ) - euclidNormSq (b_fn q.1 q.2) / (B0 q.1 q.2) ^ 2))
          (μ0.prod ρ_R) := by
        have hm : Measurable (fun q : (Fin n → Vec d) × R =>
            passWeight L (p_fn q.1 q.2) / B0 q.1 q.2 * ((d : ℝ) - euclidNormSq (b_fn q.1 q.2) / (B0 q.1 q.2) ^ 2)) :=
          (hw_meas.div hB0_meas).mul (measurable_const.sub (hnsq_meas.div (hB0_meas.pow_const 2)))
        refine Integrable.of_bound hm.aestronglyMeasurable ((d : ℝ) / α) (ae_of_all _ fun q => ?_)
        have hden_pos : 0 < α ^ 2 + (V_fn q.1 q.2).trace + euclidNormSq (b_fn q.1 q.2) := by
          linarith [sq_pos_of_pos hα_pos, psd_trace_nonneg (hV_psd q.1 q.2), euclidNormSq_nonneg (b_fn q.1 q.2)]
        have hB_ge : α ≤ B0 q.1 q.2 := by
          rw [← Real.sqrt_sq hα_pos.le]
          exact Real.sqrt_le_sqrt (by linarith [psd_trace_nonneg (hV_psd q.1 q.2), euclidNormSq_nonneg (b_fn q.1 q.2)])
        have hBsq : (B0 q.1 q.2) ^ 2 = α ^ 2 + (V_fn q.1 q.2).trace + euclidNormSq (b_fn q.1 q.2) :=
          Real.sq_sqrt hden_pos.le
        have hfrac_le : euclidNormSq (b_fn q.1 q.2) / (B0 q.1 q.2) ^ 2 ≤ 1 := by
          rw [hBsq, div_le_one hden_pos]; linarith [sq_pos_of_pos hα_pos, psd_trace_nonneg (hV_psd q.1 q.2)]
        have hfrac_nn : 0 ≤ euclidNormSq (b_fn q.1 q.2) / (B0 q.1 q.2) ^ 2 :=
          div_nonneg (euclidNormSq_nonneg _) (sq_nonneg _)
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (passWeight_nonneg L _) (Real.sqrt_nonneg _)) (by linarith))]
        calc passWeight L (p_fn q.1 q.2) / B0 q.1 q.2 * ((d : ℝ) - euclidNormSq (b_fn q.1 q.2) / (B0 q.1 q.2) ^ 2)
            ≤ (1 / α) * (d : ℝ) := mul_le_mul
              (div_le_div₀ zero_le_one (passWeight_le_one hL_pos (hp_range q.1 q.2).2) hα_pos hB_ge)
              (by linarith) (by linarith) (by positivity)
          _ = (d : ℝ) / α := by ring
      -- On E13 (prob ≥ 1/13): B0 ≤ √5618 α ≤ 75 α, w ≥ 1/2, d - ‖b‖²/B0² ≥ d/2 ⇒ integrand ≥ d / (300 α) ⇒ LHS ≥ d / (3900 α)
      have hlhs_ge : (d : ℝ) / (3900 * α) ≤ ∫ D, ∫ r,
          passWeight L (p_fn D r) / B0 D r * ((d : ℝ) - euclidNormSq (b_fn D r) / (B0 D r) ^ 2) ∂ρ_R ∂μ0 := by
        rw [← integral_prod _ hlhs_int]
        have hpt : ∀ q : (Fin n → Vec d) × R, E13.indicator (fun _ => (d : ℝ) / (300 * α)) q ≤
            passWeight L (p_fn q.1 q.2) / B0 q.1 q.2 * ((d : ℝ) - euclidNormSq (b_fn q.1 q.2) / (B0 q.1 q.2) ^ 2) := by
          intro q
          have hden_pos : 0 < α ^ 2 + (V_fn q.1 q.2).trace + euclidNormSq (b_fn q.1 q.2) := by
            linarith [sq_pos_of_pos hα_pos, psd_trace_nonneg (hV_psd q.1 q.2), euclidNormSq_nonneg (b_fn q.1 q.2)]
          have hBsq : (B0 q.1 q.2) ^ 2 = α ^ 2 + (V_fn q.1 q.2).trace + euclidNormSq (b_fn q.1 q.2) :=
            Real.sq_sqrt hden_pos.le
          have hfrac_le : euclidNormSq (b_fn q.1 q.2) / (B0 q.1 q.2) ^ 2 ≤ 1 := by
            rw [hBsq, div_le_one hden_pos]; linarith [sq_pos_of_pos hα_pos, psd_trace_nonneg (hV_psd q.1 q.2)]
          by_cases hq : q ∈ E13
          · rw [Set.indicator_of_mem hq]
            have htc := trace_control_mixed hS_supp hS_half hL_nd hL_iso hL_sym hL_lc
              (hp_range q.1 q.2) hα_pos (b_fn q.1 q.2) (hV_psd q.1 q.2) hq
            have hw_ge : 1 / 2 ≤ passWeight L (p_fn q.1 q.2) :=
              passWeight_ge_half_of_gt_third (by linarith) (by linarith [htc.1])
            have hB_le : B0 q.1 q.2 ≤ 75 * α := by
              have hbn : euclidNormSq (b_fn q.1 q.2) ≤ α ^ 2 := by
                rw [← euclidNorm_sq]; nlinarith [htc.2.1, euclidNorm_nonneg (b_fn q.1 q.2)]
              calc B0 q.1 q.2 ≤ Real.sqrt ((75 * α) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [htc.2.2])
                _ = 75 * α := Real.sqrt_sq (by linarith)
            have hdiv_ge : (1 / 2 : ℝ) / (75 * α) ≤ passWeight L (p_fn q.1 q.2) / B0 q.1 q.2 :=
              div_le_div₀ (passWeight_nonneg L _) hw_ge (Real.sqrt_pos.mpr hden_pos) hB_le
            calc (d : ℝ) / (300 * α) = (1 / 2 : ℝ) / (75 * α) * ((d : ℝ) / 2) := by ring
              _ ≤ passWeight L (p_fn q.1 q.2) / B0 q.1 q.2 * ((d : ℝ) - euclidNormSq (b_fn q.1 q.2) / (B0 q.1 q.2) ^ 2) :=
                mul_le_mul hdiv_ge (by linarith) (by linarith) (div_nonneg (passWeight_nonneg L _) (Real.sqrt_nonneg _))
          · rw [Set.indicator_of_notMem hq]
            exact mul_nonneg (div_nonneg (passWeight_nonneg L _) (Real.sqrt_nonneg _)) (by linarith)
        calc (d : ℝ) / (3900 * α) = (1 / 13 : ℝ) * ((d : ℝ) / (300 * α)) := by ring
          _ ≤ (μ0.prod ρ_R).real E13 * ((d : ℝ) / (300 * α)) :=
              mul_le_mul_of_nonneg_right hrm_13 (by positivity)
          _ = ∫ q, E13.indicator (fun _ => (d : ℝ) / (300 * α)) q ∂(μ0.prod ρ_R) := by
              rw [integral_indicator_const _ hE13_meas, smul_eq_mul]
          _ ≤ ∫ q, _ ∂(μ0.prod ρ_R) := integral_mono ((integrable_const _).indicator hE13_meas) hlhs_int hpt
      have hbad_le_10ηb : 2 * Real.sqrt (d : ℝ) * bad_prob ≤ 10 * η_b := by
        have h1 : 0 ≤ bad_prob * ((d : ℝ) + 1) := mul_nonneg hbad_nn (by positivity)
        linarith [hbad_le, h16_le, hηV_le_10ηb]
      have hcomb : (d : ℝ) / (3900 * α) ≤ (n : ℝ) * (74 * η_b) :=
        calc (d : ℝ) / (3900 * α) ≤ (n : ℝ) * (64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob) := le_trans hlhs_ge hstep4
          _ ≤ (n : ℝ) * (74 * η_b) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
      -- 3900 * 74 * 64 = 18470400 ≤ 50000000!
      rw [div_le_iff₀ (mul_pos hα_pos hε_pos)]
      have h1 : κ * (d : ℝ) * L / (3900 * α) ≤ (n : ℝ) * (74 * 64 * ε * tL) := by
        have := mul_le_mul_of_nonneg_right hcomb hκL_pos.le
        have hl : (d : ℝ) / (3900 * α) * (κ * L) = κ * (d : ℝ) * L / (3900 * α) := by ring
        have hr : (n : ℝ) * (74 * η_b) * (κ * L) = (n : ℝ) * (74 * 64 * ε * tL) := by dsimp only [η_b]; field_simp
        linarith
      have h2 : κ * (d : ℝ) * (L / tL) ≤ (n : ℝ) * (3900 * 74 * 64 * (α * ε)) := by
        have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 3900 * α / tL)
        have hl : κ * (d : ℝ) * L / (3900 * α) * (3900 * α / tL) = κ * (d : ℝ) * (L / tL) := by field_simp
        have hr : (n : ℝ) * (74 * 64 * ε * tL) * (3900 * α / tL) = (n : ℝ) * (3900 * 74 * 64 * (α * ε)) := by field_simp
        linarith
      have hnn_nαε : 0 ≤ (n : ℝ) * (α * ε) := mul_nonneg (Nat.cast_nonneg n) (mul_pos hα_pos hε_pos).le
      calc κ * (d : ℝ) * (L / tL) ≤ (n : ℝ) * (3900 * 74 * 64 * (α * ε)) := h2
        _ = (3900 * 74 * 64) * ((n : ℝ) * (α * ε)) := by ring
        _ ≤ 50000000 * ((n : ℝ) * (α * ε)) := mul_le_mul_of_nonneg_right (by norm_num) hnn_nαε
        _ = 50000000 * (n : ℝ) * (α * ε) := by ring
  have hstep1' : (d : ℝ) / α ^ 2 ≤ 4 * (n : ℝ) := by
    linarith [hstep1, show 0.32 * (d : ℝ) / α ^ 2 = 0.32 * ((d : ℝ) / α ^ 2) by ring]
  have hmain : c * ((d : ℝ) / α ^ 2 + κ * (d : ℝ) * L / ε + κ * (d : ℝ) * (L / tL) / (α * ε)) ≤ (n : ℝ) := by
    dsimp only [c]
    linarith [hstep1', hcov_bound, htrans_bound]
  refine ⟨hmain, ?_⟩
  have hmin_le : (1 / 18 : ℝ) * (κ * (d : ℝ) * min (Real.sqrt L) (Real.sqrt (d : ℝ)) / (α * ε)) ≤
      κ * (d : ℝ) * (L / tL) / (α * ε) := by
    have := mul_le_mul_of_nonneg_left hquant.2 (div_nonneg (mul_nonneg hκ_pos.le (Nat.cast_nonneg d)) (mul_pos hα_pos hε_pos).le)
    linarith [show κ * (d : ℝ) / (α * ε) * ((1 / 18 : ℝ) * min (Real.sqrt L) (Real.sqrt (d : ℝ))) =
                (1 / 18 : ℝ) * (κ * (d : ℝ) * min (Real.sqrt L) (Real.sqrt (d : ℝ)) / (α * ε)) by ring,
              show κ * (d : ℝ) / (α * ε) * (L / tL) = κ * (d : ℝ) * (L / tL) / (α * ε) by ring]
  have hnn1 : 0 ≤ (d : ℝ) / α ^ 2 := by positivity
  have hnn2 : 0 ≤ κ * (d : ℝ) * L / ε := by positivity
  dsimp only [c] at hmain ⊢
  linarith

end InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier
