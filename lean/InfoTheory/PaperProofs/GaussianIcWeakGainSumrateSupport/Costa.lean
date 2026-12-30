import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.CitedInputs

/-!
# Lemma 1: Costa's concavity in the signal-SNR perspective
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open MeasureTheory ProbabilityTheory Real InfoTheory.Bridge InformationTheory Set Filter Topology
open InfoTheory.Known.Certificates.GaussianInterferenceChannel (cap cap_mono cap_nonneg cap_zero)

variable {n : ℕ} {μ ν : Measure (Vec n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Mutual information, in bits, of a joint law: `D(P_{XY} ‖ P_X × P_Y)`. -/
def miBits {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (J : Measure (α × β)) : ℝ :=
  (klDiv J ((J.map Prod.fst).prod (J.map Prod.snd))).toReal / log 2

/-- Joint law of `(U, √s U + Z)`. -/
def sigLaw (μ : Measure (Vec n)) (s : ℝ) : Measure (Vec n × Vec n) :=
  (μ.prod (awgnNoise n 1)).map fun p => (p.1, √s • p.1 + p.2)

/-- `F_U(s) = (1/n) I(U; √s U + Z)`, in bits. -/
def F (μ : Measure (Vec n)) (s : ℝ) : ℝ := 1 / n * miBits (sigLaw μ s)

/-- `E_U(s) = 2^{2 F_U(s)}`. -/
def EF (μ : Measure (Vec n)) (s : ℝ) : ℝ := 2 ^ (2 * F μ s)

lemma log2_pos' : 0 < log 2 := log_pos (by norm_num)

lemma sigLaw_mi (h : Integrable sqn μ) (s : ℝ) :
    miBits (sigLaw μ s) = (H (scl √s μ) 1 - h0 n 1) / log 2 := by
  have hs := scl_sqn (√s) h
  have m1 : (sigLaw μ s).map Prod.fst = μ := by
    rw [sigLaw, Measure.map_map (by fun_prop) (by fun_prop)]
    exact (measurePreserving_fst (μ := μ) (ν := awgnNoise n 1)).map_eq
  have m2 : (sigLaw μ s).map Prod.snd = out (scl √s μ) 1 := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [sigLaw, Measure.map_map (by fun_prop) (by fun_prop), lintegral_map hf (by fun_prop),
      lintegral_prod _ (by fun_prop), out, Measure.lintegral_conv hf, scl,
      lintegral_map (by fun_prop) (by fun_prop)]
    rfl
  have m3 : (sigLaw μ s).map (fun p => p.2 - √s • p.1) = awgnNoise n 1 := by
    rw [sigLaw, Measure.map_map (by fun_prop) (by fun_prop)]
    have : ((fun p : Vec n × Vec n => p.2 - √s • p.1) ∘
        fun p : Vec n × Vec n => (p.1, √s • p.1 + p.2)) = Prod.snd := by funext p; simp
    rw [this]
    exact (measurePreserving_snd (μ := μ) (ν := awgnNoise n 1)).map_eq
  haveI : IsProbabilityMeasure (sigLaw μ s) := by unfold sigLaw; infer_instance
  have dJ : HasDens (μ.prod volume) (sigLaw μ s) fun p => gd 1 (p.2 - √s • p.1) := by
    refine ⟨by fun_prop, fun _ => gd_pos one_pos _, ?_⟩
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [sigLaw, lintegral_map hf (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
      lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [noise_eq one_pos, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
      ← lintegral_add_left_eq_self _ (-(√s • x))]
    refine lintegral_congr fun y => ?_
    simp [sub_eq_add_neg, add_comm]
  have k := (kl_dens dJ (prod_dens (μ := μ) (out_dens one_pos hs))
    (push_integrable (by fun_prop) m3 (gd_nice one_pos).meas.log
      ((gd_nice one_pos).integrable (noise_sqn 1)))
    (push_integrable (by fun_prop) m2 (dens_nice one_pos hs).meas.log
      ((dens_nice one_pos hs).integrable (out_sqn hs 1)))).2
  rw [push_integral (by fun_prop) m3 (gd_nice one_pos).meas.log,
    push_integral (by fun_prop) m2 (dens_nice one_pos hs).meas.log, noise_entropy one_pos,
    out_int one_pos hs] at k
  rw [miBits, m1, m2, k]; ring

/-- `n F_U(s) ln 2 = h(√s U + Z) - h(Z)`. -/
lemma F_eq (h : Integrable sqn μ) (s : ℝ) :
    F μ s = (H (scl √s μ) 1 - h0 n 1) / (n * log 2) := by
  rw [F, sigLaw_mi h, one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

lemma F_pos_eq (hn : 0 < n) (h : Integrable sqn μ) {s : ℝ} (hs : 0 < s) :
    F μ s = (H μ (1 / s) + n / 2 * log s - h0 n 1) / (n * log 2) := by
  have q : 0 < √s := sqrt_pos.mpr hs
  have e : (√s) ^ 2 * (1 / s) = 1 := by rw [sq_sqrt hs.le]; field_simp
  have k := H_scale (t := 1 / s) q.ne' (by positivity) h
  rw [e, abs_of_pos q, log_sqrt hs.le] at k
  rw [F_eq h, k]; ring

lemma EF_eq (hn : 0 < n) (h : Integrable sqn μ) (s : ℝ) :
    EF μ s = exp (2 / n * (H (scl √s μ) 1 - h0 n 1)) := by
  have : (n : ℝ) ≠ 0 := by positivity
  rw [EF, F_eq h, rpow_def_of_pos (by norm_num)]
  congr 1
  field_simp

lemma F_eq_log (s : ℝ) : F μ s = 1 / 2 * log2 (EF μ s) := by
  rw [EF, log2, log_rpow (by norm_num)]
  field_simp

lemma EF_pos (s : ℝ) : 0 < EF μ s := rpow_pos_of_pos (by norm_num) _

lemma trCov_scl (h : Integrable sqn μ) (c : ℝ) : trCov (scl c μ) = c ^ 2 * trCov μ := by
  have m : mean (scl c μ) = c • mean μ := by
    funext i
    simp only [mean, scl, Pi.smul_apply, smul_eq_mul]
    have k : ∫ x : Vec n, x i ∂(Measure.map (fun x : Vec n => c • x) μ) =
        ∫ x : Vec n, (c • x) i ∂μ :=
      integral_map (φ := fun x : Vec n => c • x) (f := fun x : Vec n => x i) (by fun_prop)
        (measurable_pi_apply i).aestronglyMeasurable
    rw [k]
    simp [integral_const_mul]
  unfold trCov
  rw [m]
  unfold scl
  rw [integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  simp_rw [← smul_sub, sqn_smul]

lemma EF_ge_one (hn : 0 < n) (h : Integrable sqn μ) (s : ℝ) : 1 ≤ EF μ s := by
  rw [EF_eq hn h]
  have := H_ge_noise one_pos (scl_sqn √s h)
  exact Real.one_le_exp (mul_nonneg (by positivity) (by linarith))

/-- Lemma 1(b), first part. -/
lemma EF_le (hn : 0 < n) (h : Integrable sqn μ) {M s : ℝ} (hM : trCov μ ≤ n * M) (hs : 0 ≤ s) :
    EF μ s ≤ 1 + s * M := by
  have n0 : (0 : ℝ) < n := by positivity
  have M0 : 0 ≤ M := by
    have := (trCov_nonneg (μ := μ)).trans hM
    exact nonneg_of_mul_nonneg_right this n0
  have c : trCov (scl √s μ) ≤ n * (s * M) := by
    rw [trCov_scl h, sq_sqrt hs]; nlinarith
  have k := H_le one_pos (scl_sqn √s h) (mul_nonneg hs M0) c
  rw [EF_eq hn h, mul_sub, exp_sub, exp_h0 hn one_pos, div_le_iff₀ (by positivity)]
  refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left k (by positivity))).trans_eq ?_
  rw [exp_h0 hn (by positivity)]; ring

lemma EF_zero (hn : 0 < n) (h : Integrable sqn μ) : EF μ 0 = 1 := by
  refine le_antisymm ?_ (EF_ge_one hn h 0)
  have n0 : (0 : ℝ) < n := by positivity
  have := EF_le (M := trCov μ / n) hn h (by field_simp; exact le_rfl) le_rfl
  simpa using this

/-- Costa's concavity for arbitrary finite-second-moment inputs, including discrete ones: apply
the cited theorem to `X + √δ Z'` and shift. -/
lemma costa_all (hC : CostaConcavity) (hn : 0 < n) (h : Integrable sqn μ) :
    ConcaveOn ℝ (Ioi 0) fun t => exp (2 / n * H μ t) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx : 0 < x := hx
  have hy : 0 < y := hy
  set δ := min x y / 2 with hδ
  have d0 : 0 < δ := by positivity
  have dx : δ < x := by have := min_le_left x y; linarith
  have dy : δ < y := by have := min_le_right x y; linarith
  have k := (hC n (out μ δ) (dens μ δ) hn inferInstance (out_sqn h δ) (by fun_prop)
    (fun x => (dens_pos d0 h x).le) (out_eq d0)
    ((dens_nice d0 h).integrable (out_sqn h δ))).2
    (show x - δ ∈ Ioi 0 from sub_pos.2 dx) (show y - δ ∈ Ioi 0 from sub_pos.2 dy) ha hb hab
  have z : 0 < a • (x - δ) + b • (y - δ) :=
    (convex_Ioi (0 : ℝ)) (sub_pos.2 dx) (sub_pos.2 dy) ha hb hab
  simp only at k
  rw [H_out d0.le (sub_pos.2 dx) h, H_out d0.le (sub_pos.2 dy) h, H_out d0.le z h] at k
  have e : δ + (a • (x - δ) + b • (y - δ)) = a • x + b • y := by
    simp only [smul_eq_mul]; linear_combination (-δ) * hab
  rwa [e, add_sub_cancel, add_sub_cancel] at k

lemma EF_perspective (hn : 0 < n) (h : Integrable sqn μ) {s : ℝ} (hs : 0 < s) :
    EF μ s = s * exp (2 / n * H μ (1 / s)) / (2 * π * exp 1) := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  rw [EF, F_pos_eq hn h hs, rpow_def_of_pos (by norm_num)]
  have e : log 2 * (2 * ((H μ (1 / s) + n / 2 * log s - h0 n 1) / (n * log 2))) =
      log s + 2 / n * H μ (1 / s) - 2 / n * h0 n 1 := by
    have := log2_pos'.ne'
    field_simp
    ring
  rw [e, exp_sub, exp_add, exp_log hs, exp_h0 hn one_pos, mul_one]

lemma EF_concave_pos (hC : CostaConcavity) (hn : 0 < n) (h : Integrable sqn μ) :
    ConcaveOn ℝ (Ioi 0) (EF μ) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx : 0 < x := hx
  have hy : 0 < y := hy
  have hz : 0 < a * x + b * y := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  simp only [smul_eq_mul]
  set z := a * x + b * y
  have k := (costa_all hC hn h).2 (show 1 / x ∈ Ioi 0 from by simp [hx])
    (show 1 / y ∈ Ioi 0 from by simp [hy]) (show 0 ≤ a * x / z by positivity)
    (show 0 ≤ b * y / z by positivity) (by rw [← add_div]; exact div_self hz.ne')
  simp only [smul_eq_mul] at k
  have e : a * x / z * (1 / x) + b * y / z * (1 / y) = 1 / z := by
    field_simp; exact hab
  rw [e] at k
  rw [EF_perspective hn h hx, EF_perspective hn h hy, EF_perspective hn h hz]
  have k2 := mul_le_mul_of_nonneg_left k hz.le
  have p : 0 < 2 * π * exp 1 := by positivity
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) k2) p.le
  field_simp

lemma EF_tendsto_zero (hn : 0 < n) (h : Integrable sqn μ) : ContinuousWithinAt (EF μ) (Ici 0) 0 := by
  have n0 : (0 : ℝ) < n := by positivity
  have t : trCov μ ≤ n * (trCov μ / n) := by field_simp; exact le_rfl
  unfold ContinuousWithinAt
  rw [EF_zero hn h]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun s => 1 + s * (trCov μ / n)) ?_ (Eventually.of_forall fun s => EF_ge_one hn h s)
    (eventually_nhdsWithin_of_forall fun s hs => EF_le hn h t hs)
  have : Continuous fun s : ℝ => 1 + s * (trCov μ / n) := by fun_prop
  have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
  simpa using this

lemma EF_continuousOn (hC : CostaConcavity) (hn : 0 < n) (h : Integrable sqn μ) :
    ContinuousOn (EF μ) (Ici 0) := by
  intro x hx
  rcases (show 0 ≤ x from hx).eq_or_lt with h0 | h0
  · rw [← h0]; exact EF_tendsto_zero hn h
  · exact (((EF_concave_pos hC hn h).continuousOn isOpen_Ioi).continuousAt
      (Ioi_mem_nhds h0)).continuousWithinAt

lemma EF_concave (hC : CostaConcavity) (hn : 0 < n) (h : Integrable sqn μ) :
    ConcaveOn ℝ (Ici 0) (EF μ) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx : 0 ≤ x := hx
  have hy : 0 ≤ y := hy
  have c := EF_continuousOn hC hn h
  have sh (w : ℝ) (hw : 0 ≤ w) : Tendsto (fun δ : ℝ => EF μ (w + δ)) (𝓝[>] 0) (𝓝 (EF μ w)) := by
    have t1 : Tendsto (fun δ : ℝ => w + δ) (𝓝[>] 0) (𝓝[Ici 0] w) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun δ hδ => ?_⟩
      · have : Continuous fun δ : ℝ => w + δ := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      · exact add_nonneg hw (le_of_lt hδ)
    exact (c w hw).tendsto.comp t1
  have hz : 0 ≤ a * x + b * y := by positivity
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto (((sh x hx).const_mul a).add ((sh y hy).const_mul b)) (sh _ hz)
    (eventually_nhdsWithin_of_forall fun δ hδ => ?_)
  have d0 : 0 < δ := hδ
  have k := (EF_concave_pos hC hn h).2 (show x + δ ∈ Ioi 0 from by simp only [mem_Ioi]; positivity)
    (show y + δ ∈ Ioi 0 from by simp only [mem_Ioi]; positivity) ha hb hab
  simp only [smul_eq_mul] at k
  rwa [show a * (x + δ) + b * (y + δ) = a * x + b * y + δ by linear_combination δ * hab] at k

lemma F_mono (hn : 0 < n) (h : Integrable sqn μ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    F μ s ≤ F μ t := by
  rcases hs.eq_or_lt with h0 | h0
  · rw [F_eq_log, F_eq_log, ← h0, EF_zero hn h]
    have := log_nonneg (EF_ge_one hn h t)
    simp only [log2, log_one, zero_div, mul_zero]
    have := log2_pos'
    positivity
  · have t0 := h0.trans_le hst
    rw [F_pos_eq hn h h0, F_pos_eq hn h t0]
    have n0 : (0 : ℝ) < n := by positivity
    refine div_le_div_of_nonneg_right ?_ (mul_pos n0 log2_pos').le
    have k := (H_mono_degraded (s := 1 / t) (t := 1 / s) (by positivity)
      (one_div_le_one_div_of_le h0 hst) h).2
    have e : 1 / s / (1 / t) = t / s := by field_simp
    rw [e, log_div t0.ne' h0.ne'] at k
    linarith

lemma F_concave (hC : CostaConcavity) (hn : 0 < n) (h : Integrable sqn μ) :
    ConcaveOn ℝ (Ici 0) (F μ) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have k := (EF_concave hC hn h).2 hx hy ha hb hab
  have l := strictConcaveOn_log_Ioi.concaveOn.2 (show EF μ x ∈ Ioi 0 from EF_pos x)
    (show EF μ y ∈ Ioi 0 from EF_pos y) ha hb hab
  have p := (convex_Ioi (0 : ℝ)) (show EF μ x ∈ Ioi 0 from EF_pos x)
    (show EF μ y ∈ Ioi 0 from EF_pos y) ha hb hab
  have m := l.trans (log_le_log p k)
  rw [F_eq_log, F_eq_log, F_eq_log]
  simp only [log2, smul_eq_mul] at m ⊢
  have := div_le_div_of_nonneg_right m log2_pos'.le
  rw [add_div] at this
  calc _ = 1 / 2 * (a * log (EF μ x) / log 2 + b * log (EF μ y) / log 2) := by ring
    _ ≤ _ := by linarith

/-- **Lemma 1(a).** -/
theorem lem_costa_a (hC : CostaConcavity) (hn : 0 < n) (h : Integrable sqn μ) :
    ContinuousOn (EF μ) (Ici 0) ∧ MonotoneOn (EF μ) (Ici 0) ∧ ConcaveOn ℝ (Ici 0) (EF μ) ∧
      EF μ 0 = 1 ∧ ConcaveOn ℝ (Ici 0) (F μ) :=
  ⟨EF_continuousOn hC hn h, fun _ hx _ _ hxy => rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (F_mono hn h hx hxy) (by norm_num)), EF_concave hC hn h,
    EF_zero hn h, F_concave hC hn h⟩

lemma cap_ge (hn : 0 < n) (h : Integrable sqn μ) {M s : ℝ} (hM : trCov μ ≤ n * M) (hs : 0 ≤ s) :
    F μ s ≤ cap (s * M) := by
  rw [F_eq_log, cap, log2, log2]
  have := log_le_log (EF_pos s) (EF_le hn h hM hs)
  have := div_le_div_of_nonneg_right this log2_pos'.le
  linarith

/-- **Lemma 1(b).** -/
theorem lem_costa_b (hC : CostaConcavity) (hn : 0 < n) (h : Integrable sqn μ) {M : ℝ}
    (hM : trCov μ ≤ n * M) :
    (∀ s, 0 ≤ s → EF μ s ≤ 1 + s * M) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, F μ 1 - F μ t ≤ cap M - cap (t * M) := by
  refine ⟨fun s hs => EF_le hn h hM hs, fun t ht => ?_⟩
  have n0 : (0 : ℝ) < n := by positivity
  have M0 : 0 ≤ M := nonneg_of_mul_nonneg_right ((trCov_nonneg (μ := μ)).trans hM) n0
  have t0 := ht.1
  have t1 := ht.2
  have k := (EF_concave hC hn h).2 (mem_Ici.2 (le_refl (0 : ℝ)) : (0 : ℝ) ∈ Ici 0)
    (mem_Ici.2 (zero_le_one' ℝ) : (1 : ℝ) ∈ Ici 0) (sub_nonneg.2 t1) t0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, EF_zero hn h] at k
  have u := EF_le hn h hM zero_le_one
  have g1 := EF_ge_one hn h 1
  have gt := EF_pos (μ := μ) t
  rw [one_mul] at u
  have main : EF μ 1 * (1 + t * M) ≤ (1 + M) * EF μ t := by
    have : EF μ 1 * (1 + t * M) ≤ (1 + M) * (1 - t + t * EF μ 1) := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left k (by linarith))
  have tM : 0 < 1 + t * M := by positivity
  have l := log_le_log (mul_pos (EF_pos 1) tM) main
  rw [log_mul (EF_pos 1).ne' tM.ne', log_mul (by linarith) gt.ne'] at l
  rw [F_eq_log, F_eq_log, cap, cap]
  simp only [log2]
  have := div_le_div_of_nonneg_right l log2_pos'.le
  rw [add_div, add_div] at this
  linarith

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
