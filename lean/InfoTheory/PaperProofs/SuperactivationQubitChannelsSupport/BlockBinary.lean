import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrderEquiv
import Lean.Util.CollectAxioms

/- Adapted from BkmOrderEquiv, Lemma 1 (1 ⇒ 3) and its two private integral
   lemmas. Here the ensemble must be binary along the *specified* direction,
   preserving its zero partial trace. Global failure of order is insufficient. -/
noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Block
open scoped BigOperators Matrix ComplexOrder
open Filter Topology MeasureTheory intervalIntegral
open InfoTheory InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

/-- Helper for Lemma 1 (1 ⇒ 3): expand equiprobable binary Holevo info via `relEntNat_eq_bkm_integral`. -/
private lemma holevoNat_binary_perturb_eq {I O : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O] [DecidableEq O] [Nonempty O]
    (M : FaithfulChannelMap I O) {σ X : Matrix I I ℂ} {ε : ℝ}
    (hσ : IsStrictlyPos σ) (hσtr : σ.trace = 1) (hXH : X.IsHermitian) (hXtr : X.trace = 0)
    (hρp_sp : IsStrictlyPos (σ + (ε : ℂ) • X)) (hρm_sp : IsStrictlyPos (σ + ((-ε : ℝ) : ℂ) • X)) :
    holevoNat (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun x => M.toFun (![σ + (ε : ℂ) • X, σ + ((-ε : ℝ) : ℂ) • X] x)) =
      (ε ^ 2 / 2) * ∫ t in (0 : ℝ)..1, (1 - t) *
        (bkmMetric (M.toFun X) (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X) +
         bkmMetric (M.toFun X) (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X)) := by
  let ρp := σ + (ε : ℂ) • X
  let ρm := σ + ((-ε : ℝ) : ℂ) • X
  have hρp_tr : ρp.trace = 1 := by simp [ρp, Matrix.trace_add, Matrix.trace_smul, hσtr, hXtr]
  have hρm_tr : ρm.trace = 1 := by simp [ρm, Matrix.trace_add, Matrix.trace_smul, hσtr, hXtr]
  have havg : ∑ y : Fin 2, ((1 / 2 : ℝ) : ℂ) • ![ρp, ρm] y = σ := by
    rw [Fin.sum_univ_two]
    ext i j
    simp only [ρp, ρm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hMavg : ∑ y : Fin 2, ((1 / 2 : ℝ) : ℂ) • M.toFun (![ρp, ρm] y) = M.toFun σ := by
    rw [← havg, M.map_sum]; refine Finset.sum_congr rfl fun y _ => (M.map_smul _ _).symm
  unfold holevoNat
  rw [hMavg, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp_int := relEntNat_eq_bkm_integral (M.map_strictlyPos hρp_sp) (M.map_strictlyPos hσ)
    (by rw [M.map_trace, hρp_tr]) (by rw [M.map_trace, hσtr])
  have hm_int := relEntNat_eq_bkm_integral (M.map_strictlyPos hρm_sp) (M.map_strictlyPos hσ)
    (by rw [M.map_trace, hρm_tr]) (by rw [M.map_trace, hσtr])
  rw [hp_int, hm_int]
  have hdiff_p : M.toFun ρp - M.toFun σ = (ε : ℂ) • M.toFun X := by
    rw [← M.map_sub]; dsimp only [ρp]; rw [add_sub_cancel_left, M.map_smul]
  have hdiff_m : M.toFun ρm - M.toFun σ = ((-ε : ℝ) : ℂ) • M.toFun X := by
    rw [← M.map_sub]; dsimp only [ρm]; rw [add_sub_cancel_left, M.map_smul]
  have hpath_p : ∀ t : ℝ, ((1 - t : ℝ) : ℂ) • M.toFun σ + (t : ℂ) • M.toFun ρp =
      M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X := fun t => by
    dsimp only [ρp]; rw [M.map_add, M.map_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]; ring
  have hpath_m : ∀ t : ℝ, ((1 - t : ℝ) : ℂ) • M.toFun σ + (t : ℂ) • M.toFun ρm =
      M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X := fun t => by
    dsimp only [ρm]; rw [M.map_add, M.map_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_neg]; ring
  change (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun ρp - M.toFun σ)
      (((1 - t : ℝ) : ℂ) • M.toFun σ + (t : ℂ) • M.toFun ρp)) +
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun ρm - M.toFun σ)
      (((1 - t : ℝ) : ℂ) • M.toFun σ + (t : ℂ) • M.toFun ρm)) = _
  simp_rw [hdiff_p, hdiff_m, hpath_p, hpath_m, bkmMetric_smul_left, neg_sq]
  have hint_p : IntervalIntegrable (fun t : ℝ => (1 - t) * bkmMetric (M.toFun X)
      (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X)) volume 0 1 := by
    have hc : ContinuousOn (fun t : ℝ => (1 - t) * bkmMetric (M.toFun X)
        (((1 - t : ℝ) : ℂ) • M.toFun σ + (t : ℂ) • M.toFun ρp)) (Set.Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).mul
        (bkmMetric_continuousOn_segment (M.map_strictlyPos hρp_sp) (M.map_strictlyPos hσ) (M.map_hermitian hXH))
    exact (hc.congr fun t _ => by rw [hpath_p t]).intervalIntegrable_of_Icc zero_le_one
  have hint_m : IntervalIntegrable (fun t : ℝ => (1 - t) * bkmMetric (M.toFun X)
      (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X)) volume 0 1 := by
    have hc : ContinuousOn (fun t : ℝ => (1 - t) * bkmMetric (M.toFun X)
        (((1 - t : ℝ) : ℂ) • M.toFun σ + (t : ℂ) • M.toFun ρm)) (Set.Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).mul
        (bkmMetric_continuousOn_segment (M.map_strictlyPos hρm_sp) (M.map_strictlyPos hσ) (M.map_hermitian hXH))
    exact (hc.congr fun t _ => by rw [hpath_m t]).intervalIntegrable_of_Icc zero_le_one
  have hpull_p : ∫ t in (0 : ℝ)..1, (1 - t) * (ε ^ 2 * bkmMetric (M.toFun X)
      (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X)) =
      ε ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun X)
        (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  have hpull_m : ∫ t in (0 : ℝ)..1, (1 - t) * (ε ^ 2 * bkmMetric (M.toFun X)
      (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X)) =
      ε ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun X)
        (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hpull_p, hpull_m]
  have hadd : (∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun X) (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X)) +
      (∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun X) (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X)) =
      ∫ t in (0 : ℝ)..1, (1 - t) * (bkmMetric (M.toFun X) (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X) +
        bkmMetric (M.toFun X) (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X)) := by
    rw [← intervalIntegral.integral_add hint_p hint_m]
    refine intervalIntegral.integral_congr fun t _ => by ring
  calc 1 / 2 * (ε ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun X) (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X)) +
        1 / 2 * (ε ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun X) (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X))
      = (ε ^ 2 / 2) * ((∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun X) (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X)) +
        (∫ t in (0 : ℝ)..1, (1 - t) * bkmMetric (M.toFun X) (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X))) := by ring
    _ = _ := by rw [hadd]

/-- Helper for Lemma 1 (1 ⇒ 3): dominated convergence limit of the binary perturbation integral. -/
private lemma tendsto_bkm_binary_integral {I O : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O] [DecidableEq O] [Nonempty O]
    (M : FaithfulChannelMap I O) {σ X : Matrix I I ℂ} {ε₀ : ℝ}
    (hσ : IsStrictlyPos σ) (hXH : X.IsHermitian)
    (hρp0 : IsStrictlyPos (σ + (ε₀ : ℂ) • X)) (hρm0 : IsStrictlyPos (σ + ((-ε₀ : ℝ) : ℂ) • X)) :
    Tendsto (fun n : ℕ =>
      let ε := ε₀ / (n + 1 : ℝ)
      ∫ t in (0 : ℝ)..1, (1 - t) *
        (bkmMetric (M.toFun X) (M.toFun σ + ((t * ε : ℝ) : ℂ) • M.toFun X) +
         bkmMetric (M.toFun X) (M.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M.toFun X)))
      atTop (𝓝 (bkmMetric (M.toFun X) (M.toFun σ))) := by
  let ρp0 := σ + (ε₀ : ℂ) • X
  let ρm0 := σ + ((-ε₀ : ℝ) : ℂ) • X
  have hcont_p := bkmMetric_continuousOn_segment (M.map_strictlyPos hρp0) (M.map_strictlyPos hσ) (M.map_hermitian hXH)
  have hcont_m := bkmMetric_continuousOn_segment (M.map_strictlyPos hρm0) (M.map_strictlyPos hσ) (M.map_hermitian hXH)
  have hlim_val : ∫ t in (0 : ℝ)..1, (1 - t) * (bkmMetric (M.toFun X) (M.toFun σ) + bkmMetric (M.toFun X) (M.toFun σ)) =
      bkmMetric (M.toFun X) (M.toFun σ) := by
    have h1 : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
      have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 1 := continuous_id.intervalIntegrable 0 1
      have hsub : IntervalIntegrable (fun t : ℝ => 1 - t) volume 0 1 := intervalIntegrable_const.sub hid
      have hsym : ∫ t in (0 : ℝ)..1, (1 - t) = ∫ t in (0 : ℝ)..1, t := by
        simpa using intervalIntegral.integral_comp_sub_left (fun x : ℝ => x) (1 : ℝ) (a := 0) (b := 1)
      have hadd : (∫ t in (0 : ℝ)..1, (1 - t)) + (∫ t in (0 : ℝ)..1, t) = 1 := by
        rw [← intervalIntegral.integral_add hsub hid]
        have : (fun t : ℝ => (1 - t) + t) = fun _ => 1 := funext fun t => by ring
        rw [this, intervalIntegral.integral_const]; norm_num
      linarith
    rw [intervalIntegral.integral_mul_const, h1]; ring
  rw [← hlim_val]
  have hreparam_p : ∀ (n : ℕ) (t : ℝ),
      M.toFun σ + ((t * (ε₀ / (n + 1 : ℝ)) : ℝ) : ℂ) • M.toFun X =
        ((1 - t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun σ + ((t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun (σ + (ε₀ : ℂ) • X) := fun n t => by
    rw [M.map_add, M.map_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_div]; ring
  have hreparam_m : ∀ (n : ℕ) (t : ℝ),
      M.toFun σ + ((-(t * (ε₀ / (n + 1 : ℝ))) : ℝ) : ℂ) • M.toFun X =
        ((1 - t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun σ + ((t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun (σ + ((-ε₀ : ℝ) : ℂ) • X) := fun n t => by
    rw [M.map_add, M.map_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_neg]; ring
  obtain ⟨Bp, hBp⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_p
  obtain ⟨Bm, hBm⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_m
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => |Bp| + |Bm| + 1) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun n => ?_
    have hdiv : ContinuousOn (fun t : ℝ => t / (n + 1 : ℝ)) (Set.Icc 0 1) :=
      continuousOn_id.div_const _
    have hmaps : Set.MapsTo (fun t : ℝ => t / (n + 1 : ℝ)) (Set.Icc 0 1) (Set.Icc 0 1) := fun t ht =>
      ⟨div_nonneg ht.1 (by positivity), (div_le_one (by positivity)).mpr (by linarith [ht.2])⟩
    have hc0 := (continuousOn_const (c := (1 : ℝ)) |>.sub continuousOn_id).mul
      ((hcont_p.comp hdiv hmaps).add (hcont_m.comp hdiv hmaps))
    have hmeas0 := (hc0.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
    rw [Set.uIoc_of_le zero_le_one]
    refine hmeas0.congr (Eventually.of_forall fun t => ?_)
    have hp := hreparam_p n t
    have hm := hreparam_m n t
    dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Function.comp_def, id]
    rw [hp, hm]
  · refine Eventually.of_forall fun n => ?_
    refine Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hu : t / (n + 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1.le (by positivity), (div_le_one (by positivity)).mpr (by linarith [ht.2])⟩
    rw [hreparam_p n t, hreparam_m n t, norm_mul, Real.norm_of_nonneg (by linarith [ht.2])]
    have h1 : ‖bkmMetric (M.toFun X) (((1 - t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun σ +
        ((t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun ρp0)‖ ≤ Bp := hBp _ hu
    have h2 : ‖bkmMetric (M.toFun X) (((1 - t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun σ +
        ((t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun ρm0)‖ ≤ Bm := hBm _ hu
    have h1t : 1 - t ≤ 1 := by linarith [ht.1]
    have h0t : 0 ≤ 1 - t := by linarith [ht.2]
    have hnorm_sum : ‖bkmMetric (M.toFun X) (((1 - t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun σ +
        ((t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun ρp0) +
        bkmMetric (M.toFun X) (((1 - t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun σ +
        ((t / (n + 1 : ℝ) : ℝ) : ℂ) • M.toFun ρm0)‖ ≤ |Bp| + |Bm| + 1 := by
      calc _ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ Bp + Bm := add_le_add h1 h2
        _ ≤ |Bp| + |Bm| + 1 := by linarith [le_abs_self Bp, le_abs_self Bm]
    calc (1 - t) * ‖_‖ ≤ 1 * (|Bp| + |Bm| + 1) :=
          mul_le_mul h1t hnorm_sum (norm_nonneg _) zero_le_one
      _ = |Bp| + |Bm| + 1 := one_mul _
  · refine Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htend_u : Tendsto (fun n : ℕ => t / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmem : ∀ n : ℕ, t / (n + 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun n =>
      ⟨div_nonneg ht.1.le (by positivity), (div_le_one (by positivity)).mpr (by linarith [ht.2])⟩
    have htend_in : Tendsto (fun n : ℕ => t / (n + 1 : ℝ)) atTop (𝓝[Set.Icc 0 1] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_u (Eventually.of_forall hmem)
    have hp0 := (hcont_p 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp htend_in
    have hm0 := (hcont_m 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp htend_in
    have hval0 : ((1 - (0 : ℝ) : ℝ) : ℂ) • M.toFun σ + ((0 : ℝ) : ℂ) • M.toFun ρp0 = M.toFun σ := by simp
    have hval0m : ((1 - (0 : ℝ) : ℝ) : ℂ) • M.toFun σ + ((0 : ℝ) : ℂ) • M.toFun ρm0 = M.toFun σ := by simp
    rw [hval0] at hp0
    rw [hval0m] at hm0
    have hcomb := (tendsto_const_nhds (x := 1 - t)).mul (hp0.add hm0)
    refine hcomb.congr fun n => ?_
    dsimp only [Function.comp_def]
    rw [← hreparam_p n t, ← hreparam_m n t]

theorem faithful_interval {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {σ X : Matrix I I ℂ} (hσ : IsStrictlyPos σ) (hXH : X.IsHermitian) :
    ∃ r > 0, ∀ c : ℝ, |c| ≤ r → IsStrictlyPos (σ + (c : ℂ) • X) := by
  let S : Finset ℝ := Finset.univ.image (fun k => hσ.isHermitian.eigenvalues k)
  have hSne : S.Nonempty := Finset.univ_nonempty.image _
  let m₀ : ℝ := S.min' hSne
  have hm₀_pos : 0 < m₀ := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
    dsimp only [m₀]; rw [← hk]; exact hσ.eigenvalues_pos k
  let MX : ℝ := (∑ i : I, ∑ j : I, ‖X i j‖) + 1
  have hMX_pos : 0 < MX := by
    have : 0 ≤ ∑ i : I, ∑ j : I, ‖X i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith
  let ε₀ : ℝ := m₀ / (2 * MX)
  have hε₀_pos : 0 < ε₀ := div_pos hm₀_pos (by linarith)
  have hpm_spos : ∀ c : ℝ, |c| ≤ ε₀ → IsStrictlyPos (σ + (c : ℂ) • X) := by
    intro c hc
    have hH : (σ + (c : ℂ) • X).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        hσ.isHermitian.eq, hXH.eq]; simp
    have heig : ∀ k : I, m₀ / 2 ≤ hH.eigenvalues k := by
      intro k
      let v : I → ℂ := fun i => (hH.eigenvectorUnitary : Matrix I I ℂ) i k
      have hv_norm : star v ⬝ᵥ v = 1 := eigenvec_norm_one hH k
      have hv_re : (star v ⬝ᵥ v).re = 1 := by rw [hv_norm, Complex.one_re]
      have hσ_lb : m₀ ≤ (star v ⬝ᵥ σ.mulVec v).re :=
        isStrictlyPos_quad_lower_bound hσ
          (fun j => Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) v hv_re
      have hv_le : ∀ i : I, ‖v i‖ ≤ 1 := by
        intro i
        have hsq : ‖v i‖ ^ 2 ≤ 1 := by
          rw [← hv_re]
          have hsum : (star v ⬝ᵥ v).re = ∑ j : I, ‖v j‖ ^ 2 := by
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
          rw [hsum]
          exact Finset.single_le_sum (fun j _ => sq_nonneg (‖v j‖)) (Finset.mem_univ i)
        nlinarith [norm_nonneg (v i)]
      have hX_bd : |(star v ⬝ᵥ X.mulVec v).re| ≤ MX := by
        calc |(star v ⬝ᵥ X.mulVec v).re|
            ≤ ‖star v ⬝ᵥ X.mulVec v‖ := Complex.abs_re_le_norm _
          _ = ‖∑ i : I, ∑ j : I, star (v i) * X i j * v j‖ := by
              congr 1; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ i : I, ∑ j : I, ‖X i j‖ := by
              refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)).trans
                (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
              rw [norm_mul, norm_mul, norm_star]
              have : ‖v i‖ * ‖X i j‖ * ‖v j‖ ≤ 1 * ‖X i j‖ * 1 :=
                mul_le_mul (mul_le_mul (hv_le i) le_rfl (norm_nonneg _) zero_le_one)
                  (hv_le j) (norm_nonneg _) (by positivity)
              linarith
          _ ≤ MX := by linarith
      have hquad_eq : (star v ⬝ᵥ (σ + (c : ℂ) • X).mulVec v).re = hH.eigenvalues k := by
        rw [eigenvec_mulVec hH k, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
      rw [← hquad_eq, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
      have herr : |c * (star v ⬝ᵥ X.mulVec v).re| ≤ m₀ / 2 := by
        rw [abs_mul]
        calc |c| * |(star v ⬝ᵥ X.mulVec v).re| ≤ ε₀ * MX :=
              mul_le_mul hc hX_bd (abs_nonneg _) hε₀_pos.le
          _ = m₀ / 2 := by dsimp only [ε₀]; field_simp [hMX_pos.ne']
      linarith [(abs_le.mp herr).1]
    exact ⟨hH.posSemidef_iff_eigenvalues_nonneg.mpr (fun k => le_trans (half_pos hm₀_pos).le (heig k)),
      fun k => lt_of_lt_of_le (half_pos hm₀_pos) (heig k)⟩
  exact ⟨ε₀,hε₀_pos,hpm_spos⟩

theorem binary_gap {I O₁ O₂ : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O₁] [DecidableEq O₁] [Nonempty O₁] [Fintype O₂] [DecidableEq O₂] [Nonempty O₂]
    {M₁ : FaithfulChannelMap I O₁} {M₂ : FaithfulChannelMap I O₂}
    {σ X : Matrix I I ℂ}
    (hσ : IsStrictlyPos σ) (hσtr : σ.trace = 1)
    (hXH : X.IsHermitian) (hXtr : X.trace = 0)
    (hgap : bkmMetric (M₂.toFun X) (M₂.toFun σ) < bkmMetric (M₁.toFun X) (M₁.toFun σ)) :
    ∃ ε : ℝ, 0 < ε ∧ IsStrictlyPos (σ + (ε : ℂ) • X) ∧
      IsStrictlyPos (σ + ((-ε : ℝ) : ℂ) • X) ∧
      let states := ![σ + (ε : ℂ) • X, σ + ((-ε : ℝ) : ℂ) • X]
      holevoNat (fun _ : Fin 2 => 1 / 2) (fun x => M₂.toFun (states x)) <
      holevoNat (fun _ : Fin 2 => 1 / 2) (fun x => M₁.toFun (states x)) := by
  by_contra hno
  obtain ⟨ε₀,hε₀_pos,hpm_spos⟩ := faithful_interval hσ hXH
  have hineq_eps : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (∫ t in (0 : ℝ)..1, (1 - t) *
        (bkmMetric (M₁.toFun X) (M₁.toFun σ + ((t * ε : ℝ) : ℂ) • M₁.toFun X) +
         bkmMetric (M₁.toFun X) (M₁.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M₁.toFun X))) ≤
      (∫ t in (0 : ℝ)..1, (1 - t) *
        (bkmMetric (M₂.toFun X) (M₂.toFun σ + ((t * ε : ℝ) : ℂ) • M₂.toFun X) +
         bkmMetric (M₂.toFun X) (M₂.toFun σ + ((-(t * ε) : ℝ) : ℂ) • M₂.toFun X))) := by
    intro ε hε hεle
    have hρp_sp : IsStrictlyPos (σ + (ε : ℂ) • X) := hpm_spos ε (by rw [abs_of_pos hε]; exact hεle)
    have hρm_sp : IsStrictlyPos (σ + ((-ε : ℝ) : ℂ) • X) := hpm_spos (-ε) (by rw [abs_neg, abs_of_pos hε]; exact hεle)
    have hln := le_of_not_gt (fun hh => hno ⟨ε,hε,hρp_sp,hρm_sp,hh⟩)
    rw [holevoNat_binary_perturb_eq M₁ hσ hσtr hXH hXtr hρp_sp hρm_sp,
      holevoNat_binary_perturb_eq M₂ hσ hσtr hXH hXtr hρp_sp hρm_sp] at hln
    exact le_of_mul_le_mul_left hln (div_pos (sq_pos_of_pos hε) zero_lt_two)
  have hρp0 : IsStrictlyPos (σ + (ε₀ : ℂ) • X) := hpm_spos ε₀ (by rw [abs_of_pos hε₀_pos])
  have hρm0 : IsStrictlyPos (σ + ((-ε₀ : ℝ) : ℂ) • X) := hpm_spos (-ε₀) (by rw [abs_neg, abs_of_pos hε₀_pos])
  apply hgap.not_ge
  exact le_of_tendsto_of_tendsto
    (tendsto_bkm_binary_integral M₁ hσ hXH hρp0 hρm0)
    (tendsto_bkm_binary_integral M₂ hσ hXH hρp0 hρm0)
    (Eventually.of_forall fun n => hineq_eps (ε₀ / (n + 1 : ℝ)) (div_pos hε₀_pos (by positivity))
      (div_le_self hε₀_pos.le (by linarith)))

open Lean in
run_cmd do
  for n in #[``binary_gap, ``faithful_interval] do
   for ax in ← collectAxioms n do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Block
end
