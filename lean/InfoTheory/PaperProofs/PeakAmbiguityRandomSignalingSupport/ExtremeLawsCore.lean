import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.ExtremeLawsTools

/-!
# Extreme Laws Core: Independent Field & Diagonal/Omitted-Shift Transfer

This module proves:
1. `prod_one_sub_tendsto_exp_neg`: `∏ (1 - p_z) → exp(-λ)` when `∑ p_z → λ` and `max p_z → 0`.
2. `full_exceed_sum_tendsto`: `∑_{z ∈ nonexcReps} exp(-(b_N + x)/w_z) → exp(-x)` for all 3 searches.
3. `indep_good_gumbel_and_mean`: Gumbel CDF limit, `E T_N - b_N → γ_E`, and uniform left tail
   for the independent squared peak `T_N = max_{z ∈ G_N} ‖Z₁(B_z)‖²`.
4. `gaussPeakSq_gumbel_and_mean`: transfer from `T_N` to `gaussPeakSq` (`E|M_Z - T| → 0`,
   Gumbel CDF limit, and `E M_Z - b_N → γ_E`) whenever `D_N (log N)² e^{-b_N} → 0`.
-/

open scoped BigOperators Matrix ComplexConjugate NNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling

/-! ### 1. Product-to-Exponential Convergence & Centering Helpers -/

private lemma finset_prod_le_prod {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfg x (Finset.mem_insert_of_mem hx))) hfs hga

private lemma mem_searchShifts_of_mem_nonexcReps {kind : SearchKind} {N : ℕ}
    {z : Fin N × Fin N} (hz : z ∈ nonexcReps kind N) : z ∈ searchShifts kind N := by
  cases kind with
  | aperiodicRanging => exact hz
  | periodicRanging => exact (Finset.mem_filter.mp hz).1
  | jointPeriodic => exact (Finset.mem_filter.mp hz).1

private lemma continuous_max_ZField (v : ℝ) {N : ℕ} (kind : SearchKind)
    (U : Matrix (Fin N) (Fin N) ℂ) (S : Finset (Fin N × Fin N)) :
    Continuous (fun ω : GaussOmega N =>
      S.fold max (0 : ℝ) fun z => ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2) := by
  have hterm : ∀ z : Fin N × Fin N, Continuous (fun ω : GaussOmega N =>
      ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2) := fun z => by
    have hre : Continuous (fun ω : GaussOmega N => (ZField v N (modShiftMat kind N U z) ω).re) := by
      simp_rw [ZField_re_eq_sum]
      have : ∀ s : Finset (GaussIdx N), Continuous (fun ω : GaussOmega N =>
          ∑ idx ∈ s, coeffZRe v N (modShiftMat kind N U z) idx * ω idx) := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (continuous_const.mul (continuous_apply a)).add ih
      exact this Finset.univ
    have him : Continuous (fun ω : GaussOmega N => (ZField v N (modShiftMat kind N U z) ω).im) := by
      simp_rw [ZField_im_eq_sum]
      have : ∀ s : Finset (GaussIdx N), Continuous (fun ω : GaussOmega N =>
          ∑ idx ∈ s, coeffZIm v N (modShiftMat kind N U z) idx * ω idx) := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (continuous_const.mul (continuous_apply a)).add ih
      exact this Finset.univ
    have hsq : (fun ω : GaussOmega N => ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2) =
        fun ω => (ZField v N (modShiftMat kind N U z) ω).re ^ 2 +
          (ZField v N (modShiftMat kind N U z) ω).im ^ 2 := funext fun ω => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hsq]; exact (hre.pow 2).add (him.pow 2)
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun ω : GaussOmega N => (insert a s).fold max (0 : ℝ) fun z =>
        ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2) =
        fun ω => max (‖ZField v N (modShiftMat kind N U a) ω‖ ^ 2)
          (s.fold max (0 : ℝ) fun z => ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2) :=
      funext fun ω => Finset.fold_insert ha
    rw [heq]; exact (hterm a).max ih

private lemma exp_neg_sub_sq_le_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 3) :
    Real.exp (-y - y ^ 2) ≤ 1 - y := by
  have h1 : 1 + (y + y ^ 2) + (y + y ^ 2) ^ 2 / 2 ≤ Real.exp (y + y ^ 2) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ y + y ^ 2) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h2 : 1 ≤ (1 - y) * Real.exp (y + y ^ 2) := by
    have hpoly : 1 ≤ (1 - y) * (1 + (y + y ^ 2) + (y + y ^ 2) ^ 2 / 2) := by
      nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
    exact hpoly.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have heq : -y - y ^ 2 = -(y + y ^ 2) := by ring
  rw [heq, Real.exp_neg]
  calc (Real.exp (y + y ^ 2))⁻¹ = 1 * (Real.exp (y + y ^ 2))⁻¹ := (one_mul _).symm
    _ ≤ ((1 - y) * Real.exp (y + y ^ 2)) * (Real.exp (y + y ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = 1 - y := mul_inv_cancel_right₀ (Real.exp_pos _).ne' _

/-- If `∑_{z ∈ G_N} p_N z → λ` and `max_{z ∈ G_N} p_N z → 0` with `0 ≤ p_N z ≤ 1`,
then `∏_{z ∈ G_N} (1 - p_N z) → exp(-λ)`. -/
lemma prod_one_sub_tendsto_exp_neg {ι : ℕ → Type*} [∀ N, DecidableEq (ι N)] (G : ∀ N, Finset (ι N))
    (p : ∀ N, ι N → ℝ) (lam : ℝ)
    (hp0 : ∀ N, ∀ z ∈ G N, 0 ≤ p N z)
    (hsum : Tendsto (fun N => ∑ z ∈ G N, p N z) atTop (𝓝 lam))
    (hmax : ∀ ε > 0, ∀ᶠ N in atTop, ∀ z ∈ G N, p N z ≤ ε) :
    Tendsto (fun N => ∏ z ∈ G N, (1 - p N z)) atTop (𝓝 (Real.exp (-lam))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt (fun t : ℝ => Real.exp (-t)) lam :=
    (Real.continuous_exp.comp continuous_neg).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have hsum_ev := (Metric.tendsto_atTop.mp hsum (δ / 2) (by positivity))
  have hsum_bdd : ∀ᶠ N in atTop, ∑ z ∈ G N, p N z ≤ |lam| + 1 := by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hsum 1 one_pos
    refine Filter.eventually_atTop.mpr ⟨N₁, fun N hN => ?_⟩
    have h1 := hN₁ N hN
    rw [Real.dist_eq, abs_lt] at h1
    linarith [le_abs_self lam]
  let η : ℝ := min (1 / 3) (δ / (2 * (|lam| + 1) + 1))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have hall := (Filter.eventually_atTop.mpr hsum_ev).and (hsum_bdd.and (hmax η hη_pos))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hS_close, hS_bdd, hpt_le⟩ := hN₀ N hN
  set S : ℝ := ∑ z ∈ G N, p N z
  have hη1 : η ≤ 1 / 3 := min_le_left _ _
  have hη2 : η ≤ δ / (2 * (|lam| + 1) + 1) := min_le_right _ _
  have hprod_le : ∏ z ∈ G N, (1 - p N z) ≤ Real.exp (-S) := by
    calc ∏ z ∈ G N, (1 - p N z)
        ≤ ∏ z ∈ G N, Real.exp (-p N z) :=
          finset_prod_le_prod (G N) _ _
            (fun z hz => by linarith [hpt_le z hz])
            (fun z _ => by linarith [Real.add_one_le_exp (-p N z)])
      _ = Real.exp (∑ z ∈ G N, (-p N z)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-S) := by rw [Finset.sum_neg_distrib]
  have hprod_ge : Real.exp (-(S + η * S)) ≤ ∏ z ∈ G N, (1 - p N z) := by
    have hsq : ∑ z ∈ G N, p N z ^ 2 ≤ η * S := by
      calc ∑ z ∈ G N, p N z ^ 2
          ≤ ∑ z ∈ G N, η * p N z := Finset.sum_le_sum fun z hz => by
            have h0 := hp0 N z hz
            have h1 := hpt_le z hz
            nlinarith
        _ = η * S := (Finset.mul_sum _ _ _).symm
    calc Real.exp (-(S + η * S))
        ≤ Real.exp (-(S + ∑ z ∈ G N, p N z ^ 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (∑ z ∈ G N, (-p N z - p N z ^ 2)) := by
          congr 1; rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
      _ = ∏ z ∈ G N, Real.exp (-p N z - p N z ^ 2) := Real.exp_sum _ _
      _ ≤ ∏ z ∈ G N, (1 - p N z) :=
          finset_prod_le_prod (G N) _ _
            (fun _ _ => (Real.exp_pos _).le) fun z hz =>
            exp_neg_sub_sq_le_one_sub (hp0 N z hz) (le_trans (hpt_le z hz) hη1)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg (hp0 N)
  have hηS_lt : η * S < δ / 2 := by
    have h1 : η * (2 * (|lam| + 1) + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp hη2
    nlinarith
  have hdist1 : dist S lam < δ := lt_trans hS_close (by linarith)
  have hdist2 : dist (S + η * S) lam < δ := by
    rw [Real.dist_eq] at hS_close ⊢
    have h1 := abs_lt.mp hS_close
    rw [abs_lt]; constructor <;> linarith [mul_nonneg hη_pos.le hS_nn]
  have he1 : |Real.exp (-S) - Real.exp (-lam)| < ε := by
    simpa [Real.dist_eq] using hδ hdist1
  have he2 : |Real.exp (-(S + η * S)) - Real.exp (-lam)| < ε := by
    simpa [Real.dist_eq] using hδ hdist2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp he2).1], by linarith [(abs_lt.mp he1).2]⟩

lemma centering_tendsto_atTop (kind : SearchKind) :
    Tendsto (centering kind) atTop atTop := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  cases kind with
  | periodicRanging =>
    have h : Tendsto (fun N : ℕ => (N : ℝ) / 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    exact Real.tendsto_log_atTop.comp h
  | jointPeriodic =>
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ) ^ 2) / 2) atTop atTop := by
      have hsq : Tendsto (fun N : ℕ => (N : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      exact hsq.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    exact Real.tendsto_log_atTop.comp h1
  | aperiodicRanging =>
    have hsub : Tendsto (fun y : ℝ => y - Real.log y) atTop atTop := by
      have hdiv : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
        simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
      have hhalf : ∀ᶠ y : ℝ in atTop, y / 2 ≤ y - Real.log y := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
          hdiv.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with y hy hlt
        have : Real.log y < (1 / 2) * y := (div_lt_iff₀ hy).mp hlt
        linarith
      exact tendsto_atTop_mono' atTop hhalf (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    exact hsub.comp hL

lemma centering_eq_O_log (kind : SearchKind) :
    ∃ C > 0, ∀ N ≥ 2, |centering kind N| ≤ C * Real.log (N : ℝ) := by
  refine ⟨4, by norm_num, fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hL_ge : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN2
  cases kind with
  | periodicRanging =>
    dsimp [centering]
    rw [Real.log_div (by positivity) (by norm_num)]
    rw [abs_of_nonneg (by linarith)]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  | jointPeriodic =>
    dsimp [centering]
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
    push_cast
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [abs_of_nonneg (by linarith)]
    linarith
  | aperiodicRanging =>
    dsimp [centering]
    have hlogL_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith)
    have hlogL_ge : -Real.log (N : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
      have h1 : Real.log (Real.log 2) ≤ Real.log (Real.log (N : ℝ)) :=
        Real.log_le_log (Real.log_pos (by norm_num)) hL_ge
      have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have h3 : Real.log (1 / 2 : ℝ) ≤ Real.log (Real.log 2) := Real.log_le_log (by norm_num) h2
      have h4 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      linarith
    rw [abs_le]; constructor <;> linarith

/-! ### 2. Full Exceedance Sum Limit for All Three Searches -/

/-- For every search kind and fixed `x : ℝ`,
`∑_{z ∈ nonexcReps kind N} exp(-(centering kind N + x) / w_z) → exp(-x)`. -/
lemma full_exceed_sum_tendsto (kind : SearchKind) (x : ℝ) :
    Tendsto (fun N : ℕ =>
      ∑ z ∈ nonexcReps kind N,
        Real.exp (-(centering kind N + x) / shiftWeight kind N z))
      atTop (𝓝 (Real.exp (-x))) := by
  cases kind with
  | aperiodicRanging =>
    simpa [centering] using aperiodic_exceed_sum_tendsto x
  | periodicRanging =>
    have hev : ∀ᶠ N : ℕ in atTop,
        (∑ z ∈ nonexcReps .periodicRanging N,
          Real.exp (-(centering .periodicRanging N + x) / shiftWeight .periodicRanging N z)) =
        (((nonexcReps .periodicRanging N).card : ℝ) / ((N : ℝ) / 2)) * Real.exp (-x) := by
      filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with N hN
      have hNpos : 0 < N := by omega
      have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      have hterm : ∀ z ∈ nonexcReps .periodicRanging N,
          Real.exp (-(centering .periodicRanging N + x) / shiftWeight .periodicRanging N z) =
            ((N : ℝ) / 2)⁻¹ * Real.exp (-x) := fun z _ => by
        rw [shiftWeight_eq .periodicRanging hNpos, div_one, centering, neg_add, Real.exp_add,
            Real.exp_neg, Real.exp_log (by positivity)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
    have hratio : Tendsto (fun N : ℕ => ((nonexcReps .periodicRanging N).card : ℝ) / ((N : ℝ) / 2))
        atTop (𝓝 1) := by
      have hlo : Tendsto (fun N : ℕ => (1 : ℝ) - 2 / (N : ℝ)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun N : ℕ => (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.sub h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        have hc := (card_nonexcReps_periodic hN).1
        rw [le_div_iff₀ (by positivity)]; field_simp [hNpos.ne']; linarith
      · filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        exact (div_le_one (by positivity)).mpr (card_nonexcReps_periodic hN).2
    simpa [one_mul] using (hratio.mul_const (Real.exp (-x))).congr' (hev.mono fun _ h => h.symm)
  | jointPeriodic =>
    have hev : ∀ᶠ N : ℕ in atTop,
        (∑ z ∈ nonexcReps .jointPeriodic N,
          Real.exp (-(centering .jointPeriodic N + x) / shiftWeight .jointPeriodic N z)) =
        (((nonexcReps .jointPeriodic N).card : ℝ) / (((N : ℝ) ^ 2) / 2)) * Real.exp (-x) := by
      filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with N hN
      have hNpos : 0 < N := by omega
      have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      have hterm : ∀ z ∈ nonexcReps .jointPeriodic N,
          Real.exp (-(centering .jointPeriodic N + x) / shiftWeight .jointPeriodic N z) =
            (((N : ℝ) ^ 2) / 2)⁻¹ * Real.exp (-x) := fun z _ => by
        rw [shiftWeight_eq .jointPeriodic hNpos, div_one, centering, neg_add, Real.exp_add,
            Real.exp_neg, Real.exp_log (by positivity)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
    have hratio : Tendsto (fun N : ℕ => ((nonexcReps .jointPeriodic N).card : ℝ) / (((N : ℝ) ^ 2) / 2))
        atTop (𝓝 1) := by
      have hlo : Tendsto (fun N : ℕ => (1 : ℝ) - 4 / (N : ℝ) ^ 2) atTop (𝓝 1) := by
        have h0 : Tendsto (fun N : ℕ => (4 : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.sub h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        have hc := (card_nonexcReps_joint hN).1
        rw [le_div_iff₀ (by positivity)]; field_simp [hNpos.ne']; linarith
      · filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        exact (div_le_one (by positivity)).mpr (card_nonexcReps_joint hN).2
    simpa [one_mul] using (hratio.mul_const (Real.exp (-x))).congr' (hev.mono fun _ h => h.symm)

/-! ### 3. Independent Field Gumbel Law & Mean Asymptotics -/

/-- Continuity and integrability of `G.fold max 0 (fun z => ‖Z1Field v N (B_z) ω‖²)`. -/
lemma continuous_and_integrable_max_Z1 {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {N : ℕ} (hN : 0 < N) (kind : SearchKind)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {G : Finset (Fin N × Fin N)} (hG : G ⊆ nonexcReps kind N) :
    let T : GaussOmega N → ℝ := fun ω =>
      G.fold max (0 : ℝ) fun z => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2
    Continuous T ∧ Integrable T (gaussMeasure N) := by
  intro T
  have hT_cont : Continuous T := by
    have hterm : ∀ z : Fin N × Fin N, Continuous (fun ω : GaussOmega N =>
        ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2) := fun z => by
      have hre : Continuous (fun ω : GaussOmega N => (Z1Field v N (modShiftMat kind N U z) ω).re) := by
        simp_rw [Z1Field_re_eq_sum]
        have : ∀ s : Finset (GaussIdx N), Continuous (fun ω : GaussOmega N =>
            ∑ idx ∈ s, coeffZ1Re v N (modShiftMat kind N U z) idx * ω idx) := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (continuous_const.mul (continuous_apply a)).add ih
        exact this Finset.univ
      have him : Continuous (fun ω : GaussOmega N => (Z1Field v N (modShiftMat kind N U z) ω).im) := by
        simp_rw [Z1Field_im_eq_sum]
        have : ∀ s : Finset (GaussIdx N), Continuous (fun ω : GaussOmega N =>
            ∑ idx ∈ s, coeffZ1Im v N (modShiftMat kind N U z) idx * ω idx) := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (continuous_const.mul (continuous_apply a)).add ih
        exact this Finset.univ
      have hsq : (fun ω : GaussOmega N => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2) =
          fun ω => (Z1Field v N (modShiftMat kind N U z) ω).re ^ 2 +
            (Z1Field v N (modShiftMat kind N U z) ω).im ^ 2 := funext fun ω => by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hsq]; exact (hre.pow 2).add (him.pow 2)
    have : ∀ s : Finset (Fin N × Fin N), Continuous (fun ω : GaussOmega N =>
        s.fold max (0 : ℝ) fun z => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have heq : (fun ω : GaussOmega N => (insert a s).fold max (0 : ℝ) fun z =>
            ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2) =
            fun ω => max (‖Z1Field v N (modShiftMat kind N U a) ω‖ ^ 2)
              (s.fold max (0 : ℝ) fun z => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2) :=
          funext fun ω => Finset.fold_insert ha
        rw [heq]; exact (hterm a).max ih
    exact this G
  have hT_nn : ∀ ω, 0 ≤ T ω := fun ω => zero_le_fold_max _ _
  have hT_int : Integrable T (gaussMeasure N) := by
    refine ⟨hT_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : (∫⁻ ω, ‖T ω‖ₑ ∂(gaussMeasure N)) = ∫⁻ ω, ENNReal.ofReal (T ω) ∂(gaussMeasure N) :=
      lintegral_congr fun ω => Real.eNorm_eq_ofReal (hT_nn ω)
    rw [hrew, MeasureTheory.lintegral_eq_lintegral_meas_lt (gaussMeasure N) (ae_of_all _ hT_nn)
        hT_cont.measurable.aemeasurable]
    have htail : ∀ u : ℝ, 0 ≤ u → (gaussMeasure N).real {ω | u < T ω} ≤ (G.card : ℝ) * Real.exp (-u) := by
      intro u hu
      have hcompl : {ω : GaussOmega N | u < T ω} = {ω | T ω ≤ u}ᶜ := by ext ω; simp
      have hms : MeasurableSet {ω : GaussOmega N | T ω ≤ u} :=
        isClosed_le hT_cont continuous_const |>.measurableSet
      rw [hcompl, probReal_compl_eq_one_sub hms, prob_max_Z1_le hv0 hv1 hN kind hU hG hu]
      -- 1 - ∏_{z ∈ G} (1 - exp(-u/w_z)) ≤ ∑_{z ∈ G} exp(-u/w_z) ≤ G.card * exp(-u)
      have hprod_ge : 1 - ∑ z ∈ G, Real.exp (-u / shiftWeight kind N z) ≤
          ∏ z ∈ G, (1 - Real.exp (-u / shiftWeight kind N z)) := by
        have hsum_nn : ∀ s : Finset (Fin N × Fin N), s ⊆ nonexcReps kind N →
            1 - ∑ z ∈ s, Real.exp (-u / shiftWeight kind N z) ≤
              ∏ z ∈ s, (1 - Real.exp (-u / shiftWeight kind N z)) := by
          intro s hs; induction s using Finset.induction_on with
          | empty => simp
          | insert a s' ha ih =>
            rw [Finset.sum_insert ha, Finset.prod_insert ha]
            have ha_mem := hs (Finset.mem_insert_self a s')
            have hs'_sub : s' ⊆ nonexcReps kind N := fun z hz => hs (Finset.mem_insert_of_mem hz)
            have hw_pos : 0 < shiftWeight kind N a := by
              rw [shiftWeight_eq kind hN]
              cases kind with
              | periodicRanging => norm_num
              | jointPeriodic => norm_num
              | aperiodicRanging =>
                have hlt : (a.1.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr a.1.isLt
                have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
                linarith [(div_lt_one hNpos).mpr hlt]
            have he_le1 : Real.exp (-u / shiftWeight kind N a) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hw_pos.le)
            have he_nn : 0 ≤ Real.exp (-u / shiftWeight kind N a) := (Real.exp_pos _).le
            have hih := ih hs'_sub
            have hsum_nonneg : 0 ≤ ∑ z ∈ s', Real.exp (-u / shiftWeight kind N z) :=
              Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
            nlinarith
        exact hsum_nn G hG
      have hsum_le : ∑ z ∈ G, Real.exp (-u / shiftWeight kind N z) ≤ (G.card : ℝ) * Real.exp (-u) := by
        calc ∑ z ∈ G, Real.exp (-u / shiftWeight kind N z)
            ≤ ∑ _z ∈ G, Real.exp (-u) := Finset.sum_le_sum fun z hz => by
              refine Real.exp_le_exp.mpr ?_
              have hw_pos : 0 < shiftWeight kind N z := by
                rw [shiftWeight_eq kind hN]
                cases kind with
                | periodicRanging => norm_num
                | jointPeriodic => norm_num
                | aperiodicRanging =>
                  have hlt : (z.1.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr z.1.isLt
                  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
                  linarith [(div_lt_one hNpos).mpr hlt]
              have hw_le1 : shiftWeight kind N z ≤ 1 := by
                rw [shiftWeight_eq kind hN]
                cases kind with
                | periodicRanging => norm_num
                | jointPeriodic => norm_num
                | aperiodicRanging =>
                  have : 0 ≤ (z.1.val : ℝ) / (N : ℝ) := by positivity
                  linarith
              rw [neg_div]
              have : u ≤ u / shiftWeight kind N z :=
                (le_div_iff₀ hw_pos).mpr (by nlinarith)
              linarith
          _ = (G.card : ℝ) * Real.exp (-u) := by rw [Finset.sum_const, nsmul_eq_mul]
      linarith
    calc ∫⁻ u in Set.Ioi (0 : ℝ), (gaussMeasure N) {ω | u < T ω}
        ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((G.card : ℝ) * Real.exp (-u)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussMeasure N) _)]
          exact ENNReal.ofReal_le_ofReal (htail u (le_of_lt hu))
      _ < ⊤ := by
          have hint : IntegrableOn (fun u : ℝ => (G.card : ℝ) * Real.exp ((-1 : ℝ) * u)) (Set.Ioi 0) volume :=
            (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
          have hrew2 : (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((G.card : ℝ) * Real.exp (-u))) =
              ∫⁻ u in Set.Ioi (0 : ℝ), ‖(G.card : ℝ) * Real.exp ((-1 : ℝ) * u)‖ₑ :=
            lintegral_congr fun u => by
              rw [neg_one_mul]; exact (Real.eNorm_eq_ofReal (by positivity)).symm
          rw [hrew2]; exact hint.2
  exact ⟨hT_cont, hT_int⟩

/-- Independent field Gumbel law, mean asymptotics, and uniform left tail on any good subset
`G_N ⊆ nonexcReps kind N` with `(nonexcReps \ G_N).card * exp(-b_N) → 0`. -/
lemma indep_good_gumbel_and_mean (kind : SearchKind) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (U : ∀ N, Matrix (Fin N) (Fin N) ℂ) (hU : ∀ N, U N ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (G : ∀ N, Finset (Fin N × Fin N)) (hG : ∀ N, G N ⊆ nonexcReps kind N)
    (homit : Tendsto (fun N => ((nonexcReps kind N \ G N).card : ℝ) * Real.exp (-centering kind N))
      atTop (𝓝 0)) :
    let T : ∀ N, GaussOmega N → ℝ := fun N ω =>
      (G N).fold max (0 : ℝ) fun z => ‖Z1Field v N (modShiftMat kind N (U N) z) ω‖ ^ 2
    (∀ x : ℝ, Tendsto (fun N => (gaussMeasure N).real {ω | T N ω - centering kind N ≤ x})
      atTop (𝓝 (Real.exp (-Real.exp (-x))))) ∧
    Tendsto (fun N => (∫ ω, T N ω ∂(gaussMeasure N)) - centering kind N)
      atTop (𝓝 Real.eulerMascheroniConstant) ∧
    (∀ᶠ N : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ centering kind N →
      (gaussMeasure N).real {ω | T N ω ≤ centering kind N - x} ≤
        Real.exp (-(1 / 2) * Real.exp x)) := by
  intro T
  have hw_bounds : ∀ {N : ℕ}, 0 < N → ∀ z ∈ nonexcReps kind N,
      0 < shiftWeight kind N z ∧ shiftWeight kind N z ≤ 1 := fun {N} hN z _ => by
    rw [shiftWeight_eq kind hN]
    cases kind with
    | periodicRanging => norm_num
    | jointPeriodic => norm_num
    | aperiodicRanging =>
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hlt : (z.1.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr z.1.isLt
      have hdiv_lt : (z.1.val : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr hlt
      have hdiv_nn : 0 ≤ (z.1.val : ℝ) / (N : ℝ) := by positivity
      exact ⟨by linarith, by linarith⟩
  -- Exceedance sum over G N converges to exp(-x) for every x
  have hexceed : ∀ x : ℝ, Tendsto (fun N : ℕ =>
      ∑ z ∈ G N, Real.exp (-(centering kind N + x) / shiftWeight kind N z))
      atTop (𝓝 (Real.exp (-x))) := by
    intro x
    have hfull := full_exceed_sum_tendsto kind x
    have hdiff_0 : Tendsto (fun N : ℕ =>
        ∑ z ∈ nonexcReps kind N \ G N,
          Real.exp (-(centering kind N + x) / shiftWeight kind N z)) atTop (𝓝 0) := by
      have hup : Tendsto (fun N : ℕ =>
          (((nonexcReps kind N \ G N).card : ℝ) * Real.exp (-centering kind N)) * Real.exp (-x))
          atTop (𝓝 0) := by simpa using homit.mul_const (Real.exp (-x))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Filter.Eventually.of_forall fun N => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
        (centering_tendsto_atTop kind).eventually_ge_atTop (-x)] with N hN hbx
      have hu_nn : 0 ≤ centering kind N + x := by linarith
      calc ∑ z ∈ nonexcReps kind N \ G N,
            Real.exp (-(centering kind N + x) / shiftWeight kind N z)
          ≤ ∑ _z ∈ nonexcReps kind N \ G N, Real.exp (-(centering kind N + x)) := by
            refine Finset.sum_le_sum fun z hz => Real.exp_le_exp.mpr ?_
            have ⟨hw0, hw1⟩ := hw_bounds hN z (Finset.mem_sdiff.mp hz).1
            rw [neg_div]
            have : centering kind N + x ≤ (centering kind N + x) / shiftWeight kind N z :=
              (le_div_iff₀ hw0).mpr (by nlinarith)
            linarith
        _ = ((nonexcReps kind N \ G N).card : ℝ) * Real.exp (-(centering kind N + x)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (((nonexcReps kind N \ G N).card : ℝ) * Real.exp (-centering kind N)) * Real.exp (-x) := by
            rw [neg_add, Real.exp_add]; ring
    have hsub := hfull.sub hdiff_0
    simp only [sub_zero] at hsub
    refine hsub.congr fun N => ?_
    have hsum_sdiff := Finset.sum_sdiff (hG N)
      (f := fun z => Real.exp (-(centering kind N + x) / shiftWeight kind N z))
    linarith
  -- Part 1: CDF convergence for every x
  have hcdf : ∀ x : ℝ, Tendsto (fun N => (gaussMeasure N).real {ω | T N ω - centering kind N ≤ x})
      atTop (𝓝 (Real.exp (-Real.exp (-x)))) := by
    intro x
    have hprod := prod_one_sub_tendsto_exp_neg G
      (fun N z => Real.exp (-(centering kind N + x) / shiftWeight kind N z)) (Real.exp (-x))
      (fun _ _ _ => (Real.exp_pos _).le) (hexceed x) ?_
    · refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
        (centering_tendsto_atTop kind).eventually_ge_atTop (-x)] with N hN hbx
      have hset : {ω : GaussOmega N | T N ω - centering kind N ≤ x} =
          {ω | T N ω ≤ centering kind N + x} := by ext ω; simp only [Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
      rw [hset, prob_max_Z1_le hv0 hv1 hN kind (hU N) (hG N) (by linarith)]
    · intro ε hε
      have hexp0 : Tendsto (fun N => Real.exp (-(centering kind N + x))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((centering_tendsto_atTop kind).atTop_add tendsto_const_nhds))
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
        (centering_tendsto_atTop kind).eventually_ge_atTop (-x),
        hexp0.eventually (Iio_mem_nhds hε)] with N hN hbx hexp_lt z hz
      have ⟨hw0, hw1⟩ := hw_bounds hN z (hG N hz)
      have h1 : Real.exp (-(centering kind N + x) / shiftWeight kind N z) ≤
          Real.exp (-(centering kind N + x)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div]
        have : centering kind N + x ≤ (centering kind N + x) / shiftWeight kind N z :=
          (le_div_iff₀ hw0).mpr (by nlinarith)
        linarith
      exact h1.trans hexp_lt.le
  -- Part 3: Uniform left tail for 0 ≤ x ≤ b_N (proved before Part 2 so Part 2 can use it!)
  have hS0 := hexceed 0
  simp only [add_zero, neg_zero, Real.exp_zero] at hS0
  have hS0_ge : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) ≤ ∑ z ∈ G N, Real.exp (-centering kind N / shiftWeight kind N z) :=
    hS0.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hS0_le : ∀ᶠ N : ℕ in atTop, ∑ z ∈ G N, Real.exp (-centering kind N / shiftWeight kind N z) ≤ 2 :=
    hS0.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hleft_tail : ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ centering kind N →
      (gaussMeasure N).real {ω | T N ω ≤ centering kind N - x} ≤
        Real.exp (-(1 / 2) * Real.exp x) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hS0_ge] with N hN hS0g x hx0 hxb
    rw [prob_max_Z1_le hv0 hv1 hN kind (hU N) (hG N) (by linarith)]
    have hprod_le : ∏ z ∈ G N, (1 - Real.exp (-(centering kind N - x) / shiftWeight kind N z)) ≤
        Real.exp (-∑ z ∈ G N, Real.exp (-(centering kind N - x) / shiftWeight kind N z)) := by
      calc ∏ z ∈ G N, (1 - Real.exp (-(centering kind N - x) / shiftWeight kind N z))
          ≤ ∏ z ∈ G N, Real.exp (-Real.exp (-(centering kind N - x) / shiftWeight kind N z)) :=
            finset_prod_le_prod (G N) _ _ (fun z hz => by
              have ⟨hw0, _⟩ := hw_bounds hN z (hG N hz)
              have : Real.exp (-(centering kind N - x) / shiftWeight kind N z) ≤ 1 :=
                Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hw0.le)
              linarith) (fun z _ => by linarith [Real.add_one_le_exp (-Real.exp (-(centering kind N - x) / shiftWeight kind N z))])
        _ = Real.exp (-∑ z ∈ G N, Real.exp (-(centering kind N - x) / shiftWeight kind N z)) := by
            rw [← Real.exp_sum, Finset.sum_neg_distrib]
    have hsum_ge : (1 / 2) * Real.exp x ≤
        ∑ z ∈ G N, Real.exp (-(centering kind N - x) / shiftWeight kind N z) := by
      have hpt : ∀ z ∈ G N, Real.exp x * Real.exp (-centering kind N / shiftWeight kind N z) ≤
          Real.exp (-(centering kind N - x) / shiftWeight kind N z) := fun z hz => by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have ⟨hw0, hw1⟩ := hw_bounds hN z (hG N hz)
        have h1 : x ≤ x / shiftWeight kind N z := (le_div_iff₀ hw0).mpr (by nlinarith)
        have h2 : -(centering kind N - x) / shiftWeight kind N z =
            -centering kind N / shiftWeight kind N z + x / shiftWeight kind N z := by ring
        linarith
      calc (1 / 2) * Real.exp x
          ≤ (∑ z ∈ G N, Real.exp (-centering kind N / shiftWeight kind N z)) * Real.exp x :=
            mul_le_mul_of_nonneg_right hS0g (Real.exp_pos _).le
        _ = Real.exp x * ∑ z ∈ G N, Real.exp (-centering kind N / shiftWeight kind N z) := mul_comm _ _
        _ = ∑ z ∈ G N, Real.exp x * Real.exp (-centering kind N / shiftWeight kind N z) := Finset.mul_sum _ _ _
        _ ≤ ∑ z ∈ G N, Real.exp (-(centering kind N - x) / shiftWeight kind N z) := Finset.sum_le_sum hpt
    exact hprod_le.trans (Real.exp_le_exp.mpr (by linarith))
  -- Part 2: Mean asymptotics E T_N - b_N → γ_E via tail integration + DCT
  have hmean : Tendsto (fun N => (∫ ω, T N ω ∂(gaussMeasure N)) - centering kind N)
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    let gR : ℕ → ℝ → ℝ := fun N x => (gaussMeasure N).real {ω | centering kind N + x < T N ω}
    let gL : ℕ → ℝ → ℝ := fun N x =>
      if x < centering kind N then (gaussMeasure N).real {ω | T N ω ≤ centering kind N - x} else 0
    have hsplit_mean : ∀ᶠ N : ℕ in atTop,
        (∫ ω, T N ω ∂(gaussMeasure N)) - centering kind N =
          (∫ x in Set.Ioi (0 : ℝ), gR N x) - (∫ x in Set.Ioi (0 : ℝ), gL N x) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
        (centering_tendsto_atTop kind).eventually_gt_atTop (0 : ℝ)] with N hN hb_pos
      have ⟨hT_cont, hT_int⟩ := continuous_and_integrable_max_Z1 hv0 hv1 hN kind (hU N) (hG N)
      have hT_nn : ∀ ω, 0 ≤ T N ω := fun ω => zero_le_fold_max _ _
      rw [expect_eq_integral_tail hT_nn hT_int]
      let f : ℝ → ℝ := fun u => (gaussMeasure N).real {ω | u < T N ω}
      have hf_int : IntegrableOn f (Set.Ioi 0) volume := by
        have hanti : Antitone f := fun a b hab => measureReal_mono fun ω hω => lt_of_le_of_lt hab hω
        refine ⟨hanti.measurable.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have hlc := MeasureTheory.lintegral_eq_lintegral_meas_lt (gaussMeasure N) (ae_of_all _ hT_nn)
          hT_cont.measurable.aemeasurable
        have heq : ∫⁻ u in Set.Ioi (0 : ℝ), ‖f u‖ₑ = ∫⁻ u in Set.Ioi (0 : ℝ), (gaussMeasure N) {ω | u < T N ω} :=
          lintegral_congr fun u => by rw [Real.eNorm_eq_ofReal measureReal_nonneg]; exact ENNReal.ofReal_toReal (measure_ne_top _ _)
        rw [heq, ← hlc]
        have hrew : (∫⁻ ω, ENNReal.ofReal (T N ω) ∂(gaussMeasure N)) = ∫⁻ ω, ‖T N ω‖ₑ ∂(gaussMeasure N) :=
          lintegral_congr fun ω => (Real.eNorm_eq_ofReal (hT_nn ω)).symm
        rw [hrew]; exact hT_int.2
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (centering kind N) ∪ Set.Ioi (centering kind N) :=
        (Set.Ioc_union_Ioi_eq_Ioi hb_pos.le).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) (centering kind N)) (Set.Ioi (centering kind N)) :=
        Set.Ioc_disjoint_Ioi le_rfl
      have hsplit_f : ∫ u in Set.Ioi (0 : ℝ), f u =
          (∫ u in Set.Ioc (0 : ℝ) (centering kind N), f u) +
          (∫ u in Set.Ioi (centering kind N), f u) := by
        rw [hunion, setIntegral_union hdisj measurableSet_Ioi
            (hf_int.mono_set Set.Ioc_subset_Ioi_self) (hf_int.mono_set (Set.Ioi_subset_Ioi hb_pos.le))]
      have hR : ∫ u in Set.Ioi (centering kind N), f u = ∫ x in Set.Ioi (0 : ℝ), gR N x := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
            ← integral_add_right_eq_self (Set.indicator (Set.Ioi (centering kind N)) f) (centering kind N)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        by_cases hx : 0 < x
        · have hx' : centering kind N < x + centering kind N := by linarith
          simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), Set.indicator_of_mem (Set.mem_Ioi.mpr hx'), f, gR]
          rw [add_comm]
        · have hx' : ¬ centering kind N < x + centering kind N := by linarith
          simp [Set.indicator_of_notMem, Set.mem_Ioi, hx, hx']
      have hL : ∫ u in Set.Ioc (0 : ℝ) (centering kind N), f u =
          centering kind N - ∫ x in Set.Ioi (0 : ℝ), gL N x := by
        have hcomp_eq : ∀ u : ℝ, f u = 1 - (gaussMeasure N).real {ω | T N ω ≤ u} := fun u => by
          have hc : {ω : GaussOmega N | u < T N ω} = {ω | T N ω ≤ u}ᶜ := by ext ω; simp
          have hms : MeasurableSet {ω : GaussOmega N | T N ω ≤ u} :=
            isClosed_le hT_cont continuous_const |>.measurableSet
          dsimp [f]; rw [hc, probReal_compl_eq_one_sub hms]
        have hcdf_int : IntegrableOn (fun u : ℝ => (gaussMeasure N).real {ω | T N ω ≤ u})
            (Set.Ioc 0 (centering kind N)) volume := by
          have hmono : Monotone (fun u : ℝ => (gaussMeasure N).real {ω | T N ω ≤ u}) := fun a b hab =>
            measureReal_mono fun ω hω => le_trans hω hab
          refine Integrable.mono' (((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc (μ := volume)).mono_set
              Set.Ioc_subset_Icc_self) hmono.measurable.aestronglyMeasurable ?_
          filter_upwards with u
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq (by simp)
        have hsub1 : ∫ u in Set.Ioc (0 : ℝ) (centering kind N), f u =
            centering kind N - ∫ u in Set.Ioc (0 : ℝ) (centering kind N),
              (gaussMeasure N).real {ω | T N ω ≤ u} := by
          simp_rw [hcomp_eq]
          have h1 := integral_sub
            ((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            hcdf_int
          simpa [setIntegral_const, Real.volume_real_Ioc_of_le hb_pos.le] using h1
        rw [hsub1]; congr 1
        have hflip : ∫ u in Set.Ioc (0 : ℝ) (centering kind N), (gaussMeasure N).real {ω | T N ω ≤ u} =
            ∫ x in Set.Ioc (0 : ℝ) (centering kind N), (gaussMeasure N).real {ω | T N ω ≤ centering kind N - x} := by
          rw [← intervalIntegral.integral_of_le hb_pos.le, ← intervalIntegral.integral_of_le hb_pos.le]
          have hcomp := intervalIntegral.integral_comp_sub_left
            (fun u : ℝ => (gaussMeasure N).real {ω | T N ω ≤ u}) (centering kind N)
            (a := (0 : ℝ)) (b := centering kind N)
          simpa using hcomp.symm
        rw [hflip]
        have hunion2 : Set.Ioi (0 : ℝ) = Set.Ioo 0 (centering kind N) ∪ Set.Ici (centering kind N) :=
          (Set.Ioo_union_Ici_eq_Ioi hb_pos).symm
        have hdisj2 : Disjoint (Set.Ioo (0 : ℝ) (centering kind N)) (Set.Ici (centering kind N)) :=
          Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt_of_ge (Set.mem_Ici.mp hx2) hx1.2
        have hgL_Ioo : IntegrableOn (gL N) (Set.Ioo 0 (centering kind N)) volume := by
          have hanti : Antitone (fun x : ℝ => (gaussMeasure N).real {ω | T N ω ≤ centering kind N - x}) :=
            fun a b hab => measureReal_mono fun ω hω => le_trans hω (sub_le_sub_left hab _)
          have hint : IntegrableOn (fun x : ℝ => (gaussMeasure N).real {ω | T N ω ≤ centering kind N - x})
              (Set.Ioo 0 (centering kind N)) volume := by
            refine Integrable.mono' (((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc (μ := volume)).mono_set
                Set.Ioo_subset_Icc_self) hanti.measurable.aestronglyMeasurable ?_
            filter_upwards with x
            rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
            exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq (by simp)
          exact hint.congr_fun (fun x hx => by simp [gL, hx.2]) measurableSet_Ioo
        have hgL_Ici : IntegrableOn (gL N) (Set.Ici (centering kind N)) volume :=
          (integrableOn_zero (μ := volume) (s := Set.Ici (centering kind N))).congr_fun
            (fun x hx => by simp [gL, not_lt.mpr (Set.mem_Ici.mp hx)]) measurableSet_Ici
        rw [hunion2, setIntegral_union hdisj2 measurableSet_Ici hgL_Ioo hgL_Ici]
        have hzero : ∫ x in Set.Ici (centering kind N), gL N x = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun x hx => by simp [gL, not_lt.mpr (Set.mem_Ici.mp hx)]
        rw [hzero, add_zero, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun x hx => by simp [gL, hx.2]
      have hf_eq : (∫ t in Set.Ioi (0 : ℝ), (gaussMeasure N).real {ω | t < T N ω}) = ∫ u in Set.Ioi (0 : ℝ), f u := rfl
      rw [hf_eq, hsplit_f, hR, hL]; ring
    -- DCT for gR → 1 - exp(-exp(-x)) and gL → exp(-exp(x))
    have hlimR : Tendsto (fun N : ℕ => ∫ x in Set.Ioi (0 : ℝ), gR N x) atTop
        (𝓝 (∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-Real.exp (-x))))) := by
      -- Restrict to N ≥ N₁ where b_N > 0 and S_0 ≤ 2
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
        ((Filter.eventually_ge_atTop (1 : ℕ)).and
          (((centering_tendsto_atTop kind).eventually_gt_atTop (0 : ℝ)).and hS0_le))
      suffices hshift : Tendsto (fun k : ℕ => ∫ x in Set.Ioi (0 : ℝ), gR (k + N₁) x) atTop
          (𝓝 (∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-Real.exp (-x))))) by
        exact (tendsto_add_atTop_iff_nat N₁).mp hshift
      refine tendsto_integral_of_dominated_convergence (fun x : ℝ => 2 * Real.exp ((-1 : ℝ) * x)) ?_
          ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul 2) ?_ ?_
      · intro k
        have hanti : Antitone (gR (k + N₁)) := fun a b hab =>
          measureReal_mono fun ω hω => lt_of_le_of_lt (add_le_add (le_refl _) hab) hω
        exact hanti.measurable.aestronglyMeasurable
      · intro k
        obtain ⟨hN_pos, hb_pos, hS0l⟩ := hN₁ (k + N₁) (Nat.le_add_left N₁ k)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx_pos : 0 < x := Set.mem_Ioi.mp hx
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, neg_one_mul]
        have ⟨hT_cont, _⟩ := continuous_and_integrable_max_Z1 hv0 hv1 hN_pos kind (hU (k + N₁)) (hG (k + N₁))
        have hc : {ω : GaussOmega (k + N₁) | centering kind (k + N₁) + x < T (k + N₁) ω} =
            {ω | T (k + N₁) ω ≤ centering kind (k + N₁) + x}ᶜ := by ext ω; simp
        have hms : MeasurableSet {ω : GaussOmega (k + N₁) | T (k + N₁) ω ≤ centering kind (k + N₁) + x} :=
          isClosed_le hT_cont continuous_const |>.measurableSet
        rw [hc, probReal_compl_eq_one_sub hms,
            prob_max_Z1_le hv0 hv1 hN_pos kind (hU (k + N₁)) (hG (k + N₁)) (by linarith)]
        -- 1 - ∏ (1 - p_z) ≤ ∑ p_z ≤ exp(-x) * S_0 ≤ 2 * exp(-x)
        have hprod_ge : 1 - ∑ z ∈ G (k + N₁), Real.exp (-(centering kind (k + N₁) + x) / shiftWeight kind (k + N₁) z) ≤
            ∏ z ∈ G (k + N₁), (1 - Real.exp (-(centering kind (k + N₁) + x) / shiftWeight kind (k + N₁) z)) := by
          have : ∀ s : Finset (Fin (k + N₁) × Fin (k + N₁)), s ⊆ nonexcReps kind (k + N₁) →
              1 - ∑ z ∈ s, Real.exp (-(centering kind (k + N₁) + x) / shiftWeight kind (k + N₁) z) ≤
                ∏ z ∈ s, (1 - Real.exp (-(centering kind (k + N₁) + x) / shiftWeight kind (k + N₁) z)) := by
            intro s hs; induction s using Finset.induction_on with
            | empty => simp
            | insert a s' ha ih =>
              rw [Finset.sum_insert ha, Finset.prod_insert ha]
              have ⟨hw0, _⟩ := hw_bounds hN_pos a (hs (Finset.mem_insert_self a s'))
              have he1 : Real.exp (-(centering kind (k + N₁) + x) / shiftWeight kind (k + N₁) a) ≤ 1 :=
                Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hw0.le)
              have he0 : 0 ≤ Real.exp (-(centering kind (k + N₁) + x) / shiftWeight kind (k + N₁) a) := (Real.exp_pos _).le
              have hih := ih (fun z hz => hs (Finset.mem_insert_of_mem hz))
              have hs0 : 0 ≤ ∑ z ∈ s', Real.exp (-(centering kind (k + N₁) + x) / shiftWeight kind (k + N₁) z) :=
                Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
              nlinarith
          exact this (G (k + N₁)) (hG (k + N₁))
        have hsum_le : ∑ z ∈ G (k + N₁), Real.exp (-(centering kind (k + N₁) + x) / shiftWeight kind (k + N₁) z) ≤
            2 * Real.exp (-x) := by
          have hpt : ∀ z ∈ G (k + N₁),
              Real.exp (-(centering kind (k + N₁) + x) / shiftWeight kind (k + N₁) z) ≤
                Real.exp (-x) * Real.exp (-centering kind (k + N₁) / shiftWeight kind (k + N₁) z) := fun z hz => by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have ⟨hw0, hw1⟩ := hw_bounds hN_pos z (hG (k + N₁) hz)
            have h1 : x ≤ x / shiftWeight kind (k + N₁) z := (le_div_iff₀ hw0).mpr (by nlinarith)
            have h2 : -(centering kind (k + N₁) + x) / shiftWeight kind (k + N₁) z =
                -centering kind (k + N₁) / shiftWeight kind (k + N₁) z - x / shiftWeight kind (k + N₁) z := by ring
            linarith
          calc ∑ z ∈ G (k + N₁), Real.exp (-(centering kind (k + N₁) + x) / shiftWeight kind (k + N₁) z)
              ≤ ∑ z ∈ G (k + N₁), Real.exp (-x) * Real.exp (-centering kind (k + N₁) / shiftWeight kind (k + N₁) z) :=
                Finset.sum_le_sum hpt
            _ = Real.exp (-x) * ∑ z ∈ G (k + N₁), Real.exp (-centering kind (k + N₁) / shiftWeight kind (k + N₁) z) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ Real.exp (-x) * 2 := mul_le_mul_of_nonneg_left hS0l (Real.exp_pos _).le
            _ = 2 * Real.exp (-x) := mul_comm _ _
        linarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hcdf x)).comp (tendsto_add_atTop_nat N₁)
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k _
        have hN_pos : 0 < k + N₁ := by omega
        have ⟨hT_cont, _⟩ := continuous_and_integrable_max_Z1 hv0 hv1 hN_pos kind (hU (k + N₁)) (hG (k + N₁))
        have hc : {ω : GaussOmega (k + N₁) | centering kind (k + N₁) + x < T (k + N₁) ω} =
            {ω | T (k + N₁) ω - centering kind (k + N₁) ≤ x}ᶜ := by
          ext ω; simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]; constructor <;> intro h <;> linarith
        have hms : MeasurableSet {ω : GaussOmega (k + N₁) | T (k + N₁) ω - centering kind (k + N₁) ≤ x} :=
          isClosed_le (hT_cont.sub continuous_const) continuous_const |>.measurableSet
        dsimp [gR, Function.comp_def]
        rw [hc, probReal_compl_eq_one_sub hms]
    have hlimL : Tendsto (fun N : ℕ => ∫ x in Set.Ioi (0 : ℝ), gL N x) atTop
        (𝓝 (∫ x in Set.Ioi (0 : ℝ), Real.exp (-Real.exp x))) := by
      have hdom_int : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2) * Real.exp x)) (Set.Ioi 0) volume := by
        have hdom2 : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) (Set.Ioi 0) volume :=
          integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0
        refine hdom2.mono' (Real.continuous_exp.comp (continuous_const.mul Real.continuous_exp)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp x])
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hleft_tail
      suffices hshift : Tendsto (fun k : ℕ => ∫ x in Set.Ioi (0 : ℝ), gL (k + N₂) x) atTop
          (𝓝 (∫ x in Set.Ioi (0 : ℝ), Real.exp (-Real.exp x))) by
        exact (tendsto_add_atTop_iff_nat N₂).mp hshift
      refine tendsto_integral_of_dominated_convergence (fun x : ℝ => Real.exp (-(1 / 2) * Real.exp x)) ?_
          hdom_int ?_ ?_
      · intro k
        have hanti : Antitone (fun x : ℝ => (gaussMeasure (k + N₂)).real
            {ω | T (k + N₂) ω ≤ centering kind (k + N₂) - x}) :=
          fun a b hab => measureReal_mono fun ω hω => le_trans hω (sub_le_sub_left hab _)
        exact (hanti.measurable.ite measurableSet_Iio measurable_const).aestronglyMeasurable
      · intro k
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        dsimp [gL]
        split_ifs with hlt
        · rw [abs_of_nonneg measureReal_nonneg]
          exact hN₂ (k + N₂) (Nat.le_add_left N₂ k) x (le_of_lt (Set.mem_Ioi.mp hx)) hlt.le
        · rw [abs_zero]; exact (Real.exp_pos _).le
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        have h1 := (hcdf (-x)).comp (tendsto_add_atTop_nat N₂)
        simp only [neg_neg] at h1
        refine h1.congr' ?_
        filter_upwards [((centering_tendsto_atTop kind).comp (tendsto_add_atTop_nat N₂)).eventually_gt_atTop x] with k hk
        dsimp only [Function.comp_def] at hk ⊢
        dsimp only [gL]
        simp only [hk, ↓reduceIte]
        congr 1; ext ω; simp only [Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
    rw [← gumbel_mean_eq_eulerMascheroni]
    exact (hlimR.sub hlimL).congr' (hsplit_mean.mono fun _ h => h.symm)
  exact ⟨hcdf, hmean, hleft_tail⟩

/-! ### 4. Transfer from Independent Field `T` to Full Gaussian Peak `M_Z` -/

private lemma expect_omitted_pos_part_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {N : ℕ} (hN_pos : 0 < N) (kind : SearchKind)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {G : Finset (Fin N × Fin N)} {a : ℝ} (ha : 0 < a) :
    let O : Finset (Fin N × Fin N) := (nonexcReps kind N \ G) ∪ excShifts kind hN_pos
    let B : GaussOmega N → ℝ := fun ω =>
      O.fold max (0 : ℝ) fun z => ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2
    ∫ ω, max (B ω - a) 0 ∂(gaussMeasure N) ≤
      ((nonexcReps kind N \ G).card : ℝ) * Real.exp (-a) + 6 * Real.exp (-a / 2) := by
  intro O B
  let Y1 : GaussOmega N → ℝ := fun ω => max (B ω - a) 0
  have hB_cont : Continuous B := continuous_max_ZField v kind U O
  have hB_le_MZ : ∀ ω, B ω ≤ gaussPeakSq kind v N U ω := fun ω =>
    (Finset.fold_max_le (gaussPeakSq kind v N U ω)).mpr ⟨zero_le_fold_max _ _, fun z hz => by
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact le_fold_max_of_mem (mem_searchShifts_of_mem_nonexcReps (Finset.mem_sdiff.mp h1).1) _
      · have hzS : z ∈ searchShifts kind N := by
          cases kind with
          | aperiodicRanging => simp [excShifts] at h2
          | periodicRanging => exact (Finset.mem_filter.mp h2).1
          | jointPeriodic => exact (Finset.mem_filter.mp h2).1
        exact le_fold_max_of_mem hzS _⟩
  have hY1_int : Integrable Y1 (gaussMeasure N) :=
    (integrable_gaussPeakSq hv0 hv1 hN_pos kind hU).mono'
      ((hB_cont.sub continuous_const).max continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [hB_le_MZ ω]) (zero_le_fold_max _ _))
  have hw_bounds : ∀ z ∈ nonexcReps kind N,
      0 < shiftWeight kind N z ∧ shiftWeight kind N z ≤ 1 := fun z _ => by
    rw [shiftWeight_eq kind hN_pos]
    cases kind with
    | periodicRanging => norm_num
    | jointPeriodic => norm_num
    | aperiodicRanging =>
      have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hlt : (z.1.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr z.1.isLt
      have hdiv_lt : (z.1.val : ℝ) / (N : ℝ) < 1 := (div_lt_one hNreal).mpr hlt
      have hdiv_nn : 0 ≤ (z.1.val : ℝ) / (N : ℝ) := by positivity
      exact ⟨by linarith, by linarith⟩
  rw [expect_eq_integral_tail (fun _ => le_max_right _ _) hY1_int]
  have htail_Y1 : ∀ t : ℝ, 0 < t →
      (gaussMeasure N).real {ω | t < Y1 ω} ≤
        ((nonexcReps kind N \ G).card : ℝ) * Real.exp (-(a + t)) +
          3 * Real.exp (-(a + t) / 2) := by
    intro t ht
    have hsub : {ω : GaussOmega N | t < Y1 ω} ⊆
        (⋃ z ∈ nonexcReps kind N \ G, {ω | ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2 > a + t}) ∪
        (⋃ z ∈ excShifts kind hN_pos, {ω | ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2 > a + t}) := by
      intro ω hω
      have hBt : a + t < B ω := by
        have h1 : t < max (B ω - a) 0 := hω
        by_cases h0 : B ω - a ≤ 0
        · rw [max_eq_right h0] at h1; linarith
        · push Not at h0; rw [max_eq_left h0.le] at h1; linarith
      by_contra hno
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_lt] at hno
      have hle : B ω ≤ a + t := (Finset.fold_max_le (a + t)).mpr
        ⟨by linarith, fun z hz => by
          rcases Finset.mem_union.mp hz with h1 | h2
          · exact hno.1 z h1
          · exact hno.2 z h2⟩
      linarith
    have hbi1 : (gaussMeasure N).real
        (⋃ z ∈ nonexcReps kind N \ G, {ω | ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2 > a + t}) ≤
        ∑ z ∈ nonexcReps kind N \ G, (gaussMeasure N).real
          {ω | ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2 > a + t} := by
      simp_rw [Measure.real]; rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) (measure_biUnion_finset_le _ _)
    have hbi2 : (gaussMeasure N).real
        (⋃ z ∈ excShifts kind hN_pos, {ω | ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2 > a + t}) ≤
        ∑ z ∈ excShifts kind hN_pos, (gaussMeasure N).real
          {ω | ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2 > a + t} := by
      simp_rw [Measure.real]; rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) (measure_biUnion_finset_le _ _)
    have hord_tail := (lemma2_structure_indep_and_tail hv0 hv1 hN_pos kind hU).2.2
    have hsum1 : ∑ z ∈ nonexcReps kind N \ G, (gaussMeasure N).real
        {ω | ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2 > a + t} ≤
        ((nonexcReps kind N \ G).card : ℝ) * Real.exp (-(a + t)) := by
      calc _ ≤ ∑ _z ∈ nonexcReps kind N \ G, Real.exp (-(a + t)) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hrep := (Finset.mem_sdiff.mp hz).1
            have h1 := hord_tail z hrep (a + t) (by linarith)
            have ⟨hw0, hw1⟩ := hw_bounds z hrep
            refine h1.trans (Real.exp_le_exp.mpr ?_)
            rw [neg_div]
            have : a + t ≤ (a + t) / shiftWeight kind N z := (le_div_iff₀ hw0).mpr (by nlinarith)
            linarith
        _ = ((nonexcReps kind N \ G).card : ℝ) * Real.exp (-(a + t)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ z ∈ excShifts kind hN_pos, (gaussMeasure N).real
        {ω | ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2 > a + t} ≤
        3 * Real.exp (-(a + t) / 2) := by
      calc _ ≤ ∑ _z ∈ excShifts kind hN_pos, Real.exp (-(a + t) / 2) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hzS : z ∈ searchShifts kind N := by
              cases kind with
              | aperiodicRanging => simp [excShifts] at hz
              | periodicRanging => exact (Finset.mem_filter.mp hz).1
              | jointPeriodic => exact (Finset.mem_filter.mp hz).1
            exact prob_ZField_sq_gt_le_two hv0 hv1 hN_pos kind hU z (by linarith)
        _ = ((excShifts kind hN_pos).card : ℝ) * Real.exp (-(a + t) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * Real.exp (-(a + t) / 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_excShifts_le_three kind hN_pos) (Real.exp_pos _).le
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add (hbi1.trans hsum1) (hbi2.trans hsum2)))
  have hint1 : IntegrableOn (fun t : ℝ => ((nonexcReps kind N \ G).card : ℝ) * Real.exp (-(a + t)))
      (Set.Ioi 0) volume := by
    have hrew : (fun t : ℝ => ((nonexcReps kind N \ G).card : ℝ) * Real.exp (-(a + t))) =
        fun t => (((nonexcReps kind N \ G).card : ℝ) * Real.exp (-a)) * Real.exp ((-1 : ℝ) * t) :=
      funext fun t => by rw [show -(a + t) = -a + (-1 : ℝ) * t by ring, Real.exp_add]; ring
    rw [hrew]; exact (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
  have hint2 : IntegrableOn (fun t : ℝ => 3 * Real.exp (-(a + t) / 2)) (Set.Ioi 0) volume := by
    have hrew : (fun t : ℝ => 3 * Real.exp (-(a + t) / 2)) =
        fun t => (3 * Real.exp (-a / 2)) * Real.exp (-(1 / 2 : ℝ) * t) :=
      funext fun t => by rw [show -(a + t) / 2 = -a / 2 + -(1 / 2 : ℝ) * t by ring, Real.exp_add]; ring
    rw [hrew]; exact (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _
  have hY1_tail_int : IntegrableOn (fun t : ℝ => (gaussMeasure N).real {ω | t < Y1 ω}) (Set.Ioi 0) volume := by
    have hanti : Antitone (fun t : ℝ => (gaussMeasure N).real {ω | t < Y1 ω}) := fun x y hxy =>
      measureReal_mono fun ω hω => lt_of_le_of_lt hxy hω
    exact (hint1.add hint2).mono' hanti.measurable.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact htail_Y1 t ht)
  calc ∫ t in Set.Ioi (0 : ℝ), (gaussMeasure N).real {ω | t < Y1 ω}
      ≤ ∫ t in Set.Ioi (0 : ℝ), (((nonexcReps kind N \ G).card : ℝ) * Real.exp (-(a + t)) +
          3 * Real.exp (-(a + t) / 2)) :=
        setIntegral_mono_on hY1_tail_int (hint1.add hint2) measurableSet_Ioi htail_Y1
    _ = ((nonexcReps kind N \ G).card : ℝ) * Real.exp (-a) + 6 * Real.exp (-a / 2) := by
        have h1 : ∫ t in Set.Ioi (0 : ℝ), ((nonexcReps kind N \ G).card : ℝ) * Real.exp (-(a + t)) =
            ((nonexcReps kind N \ G).card : ℝ) * Real.exp (-a) := by
          have hrew : (fun t : ℝ => ((nonexcReps kind N \ G).card : ℝ) * Real.exp (-(a + t))) =
              fun t => (((nonexcReps kind N \ G).card : ℝ) * Real.exp (-a)) * Real.exp ((-1 : ℝ) * t) :=
            funext fun t => by rw [show -(a + t) = -a + (-1 : ℝ) * t by ring, Real.exp_add]; ring
          rw [hrew, integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0]; simp
        have h2 : ∫ t in Set.Ioi (0 : ℝ), 3 * Real.exp (-(a + t) / 2) = 6 * Real.exp (-a / 2) := by
          have hrew : (fun t : ℝ => 3 * Real.exp (-(a + t) / 2)) =
              fun t => (3 * Real.exp (-a / 2)) * Real.exp (-(1 / 2 : ℝ) * t) :=
            funext fun t => by rw [show -(a + t) / 2 = -a / 2 + -(1 / 2 : ℝ) * t by ring, Real.exp_add]; ring
          rw [hrew, integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0]; norm_num; ring
        rw [integral_add hint1 hint2, h1, h2]

/-- Under the diagonal energy condition `D_N (log N)² exp(-b_N) → 0`,
`M_Z = gaussPeakSq kind v N (U N)` satisfies the Gumbel limit and mean asymptotics
`E M_Z = b_N + γ_E + o(1)`. -/
lemma gaussPeakSq_gumbel_and_mean (kind : SearchKind) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (U : ∀ N, Matrix (Fin N) (Fin N) ℂ) (hU : ∀ N, U N ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hD : Tendsto (fun N =>
      (∑ z ∈ nonexcReps kind N, diagEnergy kind N (U N) z) *
        (Real.log (N : ℝ)) ^ 2 * Real.exp (-centering kind N)) atTop (𝓝 0)) :
    (∀ x : ℝ, Tendsto (fun N =>
      (gaussMeasure N).real {ω | gaussPeakSq kind v N (U N) ω - centering kind N ≤ x})
      atTop (𝓝 (Real.exp (-Real.exp (-x))))) ∧
    Tendsto (fun N => (∫ ω, gaussPeakSq kind v N (U N) ω ∂(gaussMeasure N)) - centering kind N)
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  let D : ℕ → ℝ := fun N => ∑ z ∈ nonexcReps kind N, diagEnergy kind N (U N) z
  let δ : ℕ → ℝ := fun N =>
    (Real.log (N : ℝ))⁻¹ * Real.sqrt ((D N + 1) * Real.exp (-centering kind N))
  let G : ∀ N, Finset (Fin N × Fin N) := fun N =>
    (nonexcReps kind N).filter fun z => diagEnergy kind N (U N) z ≤ δ N
  have hG_sub : ∀ N, G N ⊆ nonexcReps kind N := fun N => Finset.filter_subset _ _
  have hD_nn : ∀ N, 0 ≤ D N := fun N => Finset.sum_nonneg fun z _ => by unfold diagEnergy; positivity
  -- (D N + 1) * (log N)² * exp(-b_N) → 0
  have hL2_exp0 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2 * Real.exp (-centering kind N)) atTop (𝓝 0) := by
    have hlog2_div_N : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => Real.log y / y ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
        simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero
      have h2 := (h1.comp tendsto_natCast_atTop_atTop).pow 2
      simp only [zero_pow (by norm_num : 2 ≠ 0)] at h2
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      dsimp [Function.comp_def]
      rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
      norm_num
    have hdom : Tendsto (fun N : ℕ => 2 * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using hlog2_div_N.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Filter.Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop (10 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hexp_le : Real.exp (-centering kind N) ≤ 2 / (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      cases kind with
      | periodicRanging =>
        dsimp [centering]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      | jointPeriodic =>
        dsimp [centering]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        have hN10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hsq2 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ 2 := hsq.trans (by nlinarith)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq2
      | aperiodicRanging =>
        dsimp [centering]
        rw [show -(Real.log (N : ℝ) - Real.log (Real.log (N : ℝ))) = -Real.log (N : ℝ) + Real.log (Real.log (N : ℝ)) by ring,
            Real.exp_add, Real.exp_neg, Real.exp_log hNpos, Real.exp_log hL_pos]
        have hL_le : Real.log (N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
          have h1 : Real.log ((N : ℝ) ^ (1 / 2 : ℝ)) ≤ (N : ℝ) ^ (1 / 2 : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos _)
          rw [Real.log_rpow hNpos] at h1; linarith
        have hN_eq : (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
        rw [inv_mul_eq_div, div_le_div_iff₀ hNpos (by positivity)]
        nlinarith [hN_eq]
    calc (Real.log (N : ℝ)) ^ 2 * Real.exp (-centering kind N)
        ≤ (Real.log (N : ℝ)) ^ 2 * (2 / (N : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
      _ = 2 * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
  have hD1_lim : Tendsto (fun N : ℕ =>
      (D N + 1) * (Real.log (N : ℝ)) ^ 2 * Real.exp (-centering kind N)) atTop (𝓝 0) := by
    have hadd := hD.add hL2_exp0
    simp only [add_zero] at hadd
    exact hadd.congr fun N => by dsimp [D]; ring
  -- δ_N * (log N)² → 0
  have hδL2_0 : Tendsto (fun N : ℕ => δ N * (Real.log (N : ℝ)) ^ 2) atTop (𝓝 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hD1_lim
    rw [Real.sqrt_zero] at hsq
    refine hsq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with N hN
    have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    dsimp [δ, Function.comp_def]
    rw [show (D N + 1) * (Real.log (N : ℝ)) ^ 2 * Real.exp (-centering kind N) =
        (Real.log (N : ℝ)) ^ 2 * ((D N + 1) * Real.exp (-centering kind N)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL_pos.le]
    field_simp [hL_pos.ne']
  -- Omitted ordinary shifts satisfy (nonexcReps \ G).card * exp(-b_N) → 0
  have homit : Tendsto (fun N =>
      ((nonexcReps kind N \ G N).card : ℝ) * Real.exp (-centering kind N)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδL2_0
      (Filter.Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with N hN
    have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hδ_pos : 0 < δ N := mul_pos (inv_pos.mpr hL_pos)
      (Real.sqrt_pos.mpr (mul_pos (by linarith [hD_nn N]) (Real.exp_pos _)))
    -- Markov: card * δ_N ≤ ∑_{z ∈ nonexcReps \ G} d_z ≤ D_N
    have hmarkov : ((nonexcReps kind N \ G N).card : ℝ) * δ N ≤ D N := by
      calc ((nonexcReps kind N \ G N).card : ℝ) * δ N
          = ∑ _z ∈ nonexcReps kind N \ G N, δ N := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ nonexcReps kind N \ G N, diagEnergy kind N (U N) z := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hnot : ¬ diagEnergy kind N (U N) z ≤ δ N := fun hle =>
              (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1, hle⟩)
            linarith
        _ ≤ ∑ z ∈ nonexcReps kind N, diagEnergy kind N (U N) z :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by unfold diagEnergy; positivity
    have hcard_le : ((nonexcReps kind N \ G N).card : ℝ) ≤ D N / δ N :=
      (le_div_iff₀ hδ_pos).mpr hmarkov
    have hbound : (D N / δ N) * Real.exp (-centering kind N) ≤ δ N * (Real.log (N : ℝ)) ^ 2 := by
      have hsq : Real.sqrt ((D N + 1) * Real.exp (-centering kind N)) ^ 2 =
          (D N + 1) * Real.exp (-centering kind N) :=
        Real.sq_sqrt (mul_nonneg (by linarith [hD_nn N]) (Real.exp_pos _).le)
      have hsqrt_pos : 0 < Real.sqrt ((D N + 1) * Real.exp (-centering kind N)) :=
        Real.sqrt_pos.mpr (mul_pos (by linarith [hD_nn N]) (Real.exp_pos _))
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (inv_pos.mpr hL_pos) hsqrt_pos)]
      have hlhs : (Real.log (N : ℝ))⁻¹ * Real.sqrt ((D N + 1) * Real.exp (-centering kind N)) *
          (Real.log (N : ℝ)) ^ 2 *
          ((Real.log (N : ℝ))⁻¹ * Real.sqrt ((D N + 1) * Real.exp (-centering kind N))) =
          (D N + 1) * Real.exp (-centering kind N) := by
        have hne : Real.log (N : ℝ) ≠ 0 := hL_pos.ne'
        calc _ = ((Real.log (N : ℝ))⁻¹ * Real.log (N : ℝ)) ^ 2 *
              Real.sqrt ((D N + 1) * Real.exp (-centering kind N)) ^ 2 := by ring
          _ = 1 ^ 2 * ((D N + 1) * Real.exp (-centering kind N)) := by
              rw [inv_mul_cancel₀ hne, hsq]
          _ = (D N + 1) * Real.exp (-centering kind N) := by ring
      rw [hlhs]
      nlinarith [Real.exp_pos (-centering kind N)]
    exact (mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le).trans hbound
  -- Apply independent field theorem on G N
  let T : ∀ N, GaussOmega N → ℝ := fun N ω =>
    (G N).fold max (0 : ℝ) fun z => ‖Z1Field v N (modShiftMat kind N (U N) z) ω‖ ^ 2
  let T' : ∀ N, GaussOmega N → ℝ := fun N ω =>
    (G N).fold max (0 : ℝ) fun z => ‖ZField v N (modShiftMat kind N (U N) z) ω‖ ^ 2
  have ⟨hT_cdf, hT_mean, hT_left⟩ := indep_good_gumbel_and_mean kind hv0 hv1 U hU G hG_sub homit
  -- Show E|T' - T| → 0
  have hT'_diff : Tendsto (fun N => ∫ ω, |T' N ω - T N ω| ∂(gaussMeasure N)) atTop (𝓝 0) := by
    have hED_bound : ∀ᶠ N : ℕ in atTop,
        ∫ ω, ((G N).fold max (0 : ℝ) fun z => ‖RField v N (modShiftMat kind N (U N) z) ω‖ ^ 2)
          ∂(gaussMeasure N) ≤ 4 * δ N * (Real.log (4 * (N : ℝ) ^ 2 + 1) + 1) := by
      filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with N hN
      have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hδ_pos : 0 < δ N := mul_pos (inv_pos.mpr hL_pos)
        (Real.sqrt_pos.mpr (mul_pos (by linarith [hD_nn N]) (Real.exp_pos _)))
      exact (expect_max_RField_sq_le hv0 hv1 (by omega) kind (U N) hδ_pos
        (fun z hz => (Finset.mem_filter.mp hz).2)).2
    have hET_le : ∀ᶠ N : ℕ in atTop,
        ∫ ω, T N ω ∂(gaussMeasure N) ≤ (|Real.eulerMascheroniConstant| + 6) * Real.log (N : ℝ) := by
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hT_mean 1 one_pos
      filter_upwards [Filter.eventually_ge_atTop (max N₁ 10)] with N hN
      have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
      rw [Real.dist_eq, abs_lt] at h1
      have hN10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hN)
      have hNpos : (0 : ℝ) < N := by linarith
      have hL_ge : 1 ≤ Real.log (N : ℝ) := by
        have := Real.exp_one_lt_d9
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ (N : ℝ))
      have hc_le : centering kind N ≤ 4 * Real.log (N : ℝ) := by
        cases kind with
        | periodicRanging =>
          dsimp [centering]; rw [Real.log_div hNpos.ne' (by norm_num)]
          linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
        | jointPeriodic =>
          dsimp [centering]; rw [Real.log_div (pow_ne_zero 2 hNpos.ne') (by norm_num), Real.log_pow]
          push_cast; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
        | aperiodicRanging =>
          dsimp [centering]
          have hlogL_ge : -Real.log (N : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
            have := Real.log_le_log (by norm_num : (0 : ℝ) < 1) hL_ge
            rw [Real.log_one] at this; linarith
          linarith
      have hγ_le : Real.eulerMascheroniConstant ≤ |Real.eulerMascheroniConstant| := le_abs_self _
      have h1_hi : (∫ ω, T N ω ∂(gaussMeasure N)) - centering kind N - Real.eulerMascheroniConstant < 1 := h1.2
      have hmul : (|Real.eulerMascheroniConstant| + 1) * 1 ≤ (|Real.eulerMascheroniConstant| + 1) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_left hL_ge (by positivity)
      linarith
    let Cγ : ℝ := |Real.eulerMascheroniConstant| + 6
    have hCγ_pos : 0 < Cγ := by positivity
    have hupper_0 : Tendsto (fun N : ℕ =>
        2 * Real.sqrt ((Cγ * Real.log (N : ℝ)) * (4 * δ N * (Real.log (4 * (N : ℝ) ^ 2 + 1) + 1))) +
          4 * δ N * (Real.log (4 * (N : ℝ) ^ 2 + 1) + 1)) atTop (𝓝 0) := by
      have hδL_0 : Tendsto (fun N : ℕ => δ N * (Real.log (4 * (N : ℝ) ^ 2 + 1) + 1)) atTop (𝓝 0) := by
        have hdom := hδL2_0.const_mul 4
        simp only [mul_zero] at hdom
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
        · filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with N hN
          have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
          have hδ_nn : 0 ≤ δ N := mul_nonneg (inv_nonneg.mpr hL_pos.le) (Real.sqrt_nonneg _)
          have : 0 ≤ Real.log (4 * (N : ℝ) ^ 2 + 1) := Real.log_nonneg (by nlinarith)
          positivity
        · filter_upwards [Filter.eventually_ge_atTop (10 : ℕ)] with N hN
          have hN10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hL_ge1 : 1 ≤ Real.log (N : ℝ) := by
            have := Real.exp_one_lt_d9
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ (N : ℝ))
          have hlog4 : Real.log (4 * (N : ℝ) ^ 2 + 1) + 1 ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
            have hle : 4 * (N : ℝ) ^ 2 + 1 ≤ (N : ℝ) ^ 3 := by nlinarith
            have hl : Real.log (4 * (N : ℝ) ^ 2 + 1) ≤ 3 * Real.log (N : ℝ) := by
              have h1 := Real.log_le_log (by positivity) hle
              rw [Real.log_pow] at h1; push_cast at h1; exact h1
            nlinarith
          have hδ_nn : 0 ≤ δ N := mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.sqrt_nonneg _)
          nlinarith
      have hprod_0 : Tendsto (fun N : ℕ =>
          (Cγ * Real.log (N : ℝ)) * (4 * δ N * (Real.log (4 * (N : ℝ) ^ 2 + 1) + 1))) atTop (𝓝 0) := by
        have hdom := hδL2_0.const_mul (16 * Cγ)
        simp only [mul_zero] at hdom
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
        · filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with N hN
          have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
          have hδ_nn : 0 ≤ δ N := mul_nonneg (inv_nonneg.mpr hL_pos.le) (Real.sqrt_nonneg _)
          have : 0 ≤ Real.log (4 * (N : ℝ) ^ 2 + 1) := Real.log_nonneg (by nlinarith)
          positivity
        · filter_upwards [Filter.eventually_ge_atTop (10 : ℕ)] with N hN
          have hN10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hL_ge1 : 1 ≤ Real.log (N : ℝ) := by
            have := Real.exp_one_lt_d9
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ (N : ℝ))
          have hlog4 : Real.log (4 * (N : ℝ) ^ 2 + 1) + 1 ≤ 4 * Real.log (N : ℝ) := by
            have hle : 4 * (N : ℝ) ^ 2 + 1 ≤ (N : ℝ) ^ 3 := by nlinarith
            have hl : Real.log (4 * (N : ℝ) ^ 2 + 1) ≤ 3 * Real.log (N : ℝ) := by
              have h1 := Real.log_le_log (by positivity) hle
              rw [Real.log_pow] at h1; push_cast at h1; exact h1
            linarith
          have hδ_nn : 0 ≤ δ N := mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.sqrt_nonneg _)
          have h1 : Cγ * Real.log (N : ℝ) * (4 * δ N * (Real.log (4 * (N : ℝ) ^ 2 + 1) + 1)) ≤
              Cγ * Real.log (N : ℝ) * (4 * δ N * (4 * Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog4 (by positivity)) (by positivity)
          linarith [show Cγ * Real.log (N : ℝ) * (4 * δ N * (4 * Real.log (N : ℝ))) =
            16 * Cγ * (δ N * (Real.log (N : ℝ)) ^ 2) by ring]
      have hsqrt_0 : Tendsto (fun N : ℕ =>
          2 * Real.sqrt ((Cγ * Real.log (N : ℝ)) * (4 * δ N * (Real.log (4 * (N : ℝ) ^ 2 + 1) + 1))))
          atTop (𝓝 0) := by
        have h1 := ((Real.continuous_sqrt.tendsto 0).comp hprod_0).const_mul 2
        simpa [Real.sqrt_zero] using h1
      simpa [mul_assoc] using hsqrt_0.add (hδL_0.const_mul 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_0
      (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop (3 : ℕ), hED_bound, hET_le] with N hN hED hET
    have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hδ_pos : 0 < δ N := mul_pos (inv_pos.mpr hL_pos)
      (Real.sqrt_pos.mpr (mul_pos (by linarith [hD_nn N]) (Real.exp_pos _)))
    have ⟨_, hT_int⟩ := continuous_and_integrable_max_Z1 hv0 hv1 (by omega) kind (hU N) (hG_sub N)
    have ⟨hD_int, _⟩ := expect_max_RField_sq_le hv0 hv1 (by omega) kind (U N) (G := G N) hδ_pos
      (fun z hz => (Finset.mem_filter.mp hz).2)
    -- Apply expect_abs_peak_diff_le with f = Z1Field, g = -RField (so f + g = ZField, ‖g‖ = ‖RField‖)
    have hfg : ∀ ω z, Z1Field v N (modShiftMat kind N (U N) z) ω +
        (-RField v N (modShiftMat kind N (U N) z) ω) =
        ZField v N (modShiftMat kind N (U N) z) ω := fun ω z => by unfold Z1Field; ring
    have hT'_int : Integrable (T' N) (gaussMeasure N) :=
      (integrable_gaussPeakSq hv0 hv1 (by omega) kind (hU N)).mono'
        (continuous_max_ZField v kind (U N) (G N)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_fold_max _ _)]
          refine (Finset.fold_max_le (gaussPeakSq kind v N (U N) ω)).mpr ⟨zero_le_fold_max _ _, fun z hz => ?_⟩
          exact le_fold_max_of_mem (mem_searchShifts_of_mem_nonexcReps (hG_sub N hz)) _)
    have hdiff := expect_abs_peak_diff_le (gaussMeasure N) (G N)
      (fun ω z => Z1Field v N (modShiftMat kind N (U N) z) ω)
      (fun ω z => -RField v N (modShiftMat kind N (U N) z) ω)
      hT_int (by simpa only [hfg] using hT'_int) (by simpa only [norm_neg] using hD_int)
    simp only [hfg, norm_neg] at hdiff
    have hET_nn : 0 ≤ ∫ ω, T N ω ∂(gaussMeasure N) := integral_nonneg fun _ => zero_le_fold_max _ _
    have hED_nn : 0 ≤ ∫ ω, ((G N).fold max (0 : ℝ) fun z =>
        ‖RField v N (modShiftMat kind N (U N) z) ω‖ ^ 2) ∂(gaussMeasure N) :=
      integral_nonneg fun _ => zero_le_fold_max _ _
    have hmul_le := mul_le_mul hET hED hED_nn (by positivity)
    have hsqrt_le := Real.sqrt_le_sqrt hmul_le
    linarith
  -- Show E|M_Z - T'| → 0 via omitted + exceptional shifts
  have hMZ_diff : Tendsto (fun N =>
      ∫ ω, |gaussPeakSq kind v N (U N) ω - T' N ω| ∂(gaussMeasure N)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Choose K > 0 large enough that ∫_{x > K} exp(-(1/2) * exp(x)) dx < ε / 3
    have hdom_int : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2) * Real.exp x)) (Set.Ioi 0) volume := by
      have hdom2 : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) (Set.Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0
      refine hdom2.mono' (Real.continuous_exp.comp (continuous_const.mul Real.continuous_exp)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp x])
    have htail_K : Tendsto (fun K : ℝ => ∫ x in Set.Ioi K, Real.exp (-(1 / 2) * Real.exp x)) atTop (𝓝 0) := by
      have hdom_le : ∀ K : ℝ, 0 ≤ K →
          ∫ x in Set.Ioi K, Real.exp (-(1 / 2) * Real.exp x) ≤ 2 * Real.exp (-(1 / 2) * K) := fun K hK => by
        calc ∫ x in Set.Ioi K, Real.exp (-(1 / 2) * Real.exp x)
            ≤ ∫ x in Set.Ioi K, Real.exp (-(1 / 2 : ℝ) * x) :=
              setIntegral_mono_on (hdom_int.mono_set (Set.Ioi_subset_Ioi hK))
                (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) K) measurableSet_Ioi
                fun x _ => Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp x])
          _ = 2 * Real.exp (-(1 / 2) * K) := by
              rw [integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) K]; ring
      have h2e0 : Tendsto (fun K : ℝ => 2 * Real.exp (-(1 / 2) * K)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun K : ℝ => Real.exp (-(1 / 2) * K)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
        simpa using h1.const_mul 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2e0
        (Filter.Eventually.of_forall fun _ => setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le)
        (Filter.eventually_ge_atTop (0 : ℝ) |>.mono hdom_le)
    obtain ⟨K, hK_pos, hK_lt⟩ : ∃ K : ℝ, 0 < K ∧ ∫ x in Set.Ioi K, Real.exp (-(1 / 2) * Real.exp x) < ε / 3 := by
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (htail_K.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3)))
      exact ⟨max K₀ 1, by positivity, hK₀ (max K₀ 1) (le_max_left _ _)⟩
    -- For this fixed K, eventually:
    -- (a) omitted.card * exp(-(b_N - K)) + 6 * exp(-(b_N - K)/2) < ε / 3
    -- (b) E|T' - T| < ε / 3
    -- (c) b_N > K and hT_left holds
    have hB_lim : Tendsto (fun N : ℕ =>
        ((nonexcReps kind N \ G N).card : ℝ) * Real.exp (-(centering kind N - K)) +
          6 * Real.exp (-(centering kind N - K) / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ =>
          (((nonexcReps kind N \ G N).card : ℝ) * Real.exp (-centering kind N)) * Real.exp K) atTop (𝓝 0) := by
        simpa using homit.mul_const (Real.exp K)
      have h1' : Tendsto (fun N : ℕ =>
          ((nonexcReps kind N \ G N).card : ℝ) * Real.exp (-(centering kind N - K))) atTop (𝓝 0) :=
        h1.congr fun N => by rw [show -(centering kind N - K) = -centering kind N + K by ring, Real.exp_add]; ring
      have h2 : Tendsto (fun N : ℕ => 6 * Real.exp (-(centering kind N - K) / 2)) atTop (𝓝 0) := by
        have harg : Tendsto (fun N : ℕ => -(centering kind N - K) / 2) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp ((centering_tendsto_atTop kind).atTop_add tendsto_const_nhds)).atBot_div_const
            (by norm_num : (0 : ℝ) < 2)
        simpa using (Real.tendsto_exp_atBot.comp harg).const_mul 6
      simpa using h1'.add h2
    have hall := (Filter.eventually_ge_atTop (1 : ℕ)).and
      (((centering_tendsto_atTop kind).eventually_gt_atTop K).and
        (hT_left.and
          ((hB_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3))).and
            (hT'_diff.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3))))))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hall
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨hN_pos, hbK, hleft_N, hB_lt, hT'_lt⟩ := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    -- Let O = (nonexcReps \ G) ∪ excShifts, B = max_{z ∈ O} ‖Z(B_z)‖²
    let O : Finset (Fin N × Fin N) := (nonexcReps kind N \ G N) ∪ excShifts kind hN_pos
    let B : GaussOmega N → ℝ := fun ω =>
      O.fold max (0 : ℝ) fun z => ‖ZField v N (modShiftMat kind N (U N) z) ω‖ ^ 2
    -- Pointwise: T' ω ≤ M_Z ω ≤ max (T' ω) (B ω)
    have hT'_le_MZ : ∀ ω, T' N ω ≤ gaussPeakSq kind v N (U N) ω := fun ω =>
      (Finset.fold_max_le (gaussPeakSq kind v N (U N) ω)).mpr ⟨zero_le_fold_max _ _, fun z hz =>
        le_fold_max_of_mem (mem_searchShifts_of_mem_nonexcReps (hG_sub N hz)) _⟩
    have hMZ_le_max : ∀ ω, gaussPeakSq kind v N (U N) ω ≤ max (T' N ω) (B ω) := fun ω => by
      refine (Finset.fold_max_le (max (T' N ω) (B ω))).mpr
        ⟨le_max_of_le_left (zero_le_fold_max _ _), fun z hz => ?_⟩
      by_cases hE : z ∈ excShifts kind hN_pos
      · exact le_max_of_le_right (le_fold_max_of_mem (Finset.mem_union_right _ hE) _)
      · cases kind with
        | aperiodicRanging =>
          have hrep : z ∈ nonexcReps .aperiodicRanging N := hz
          by_cases hGmem : z ∈ G N
          · exact le_max_of_le_left (le_fold_max_of_mem hGmem _)
          · exact le_max_of_le_right (le_fold_max_of_mem (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hrep, hGmem⟩)) _)
        | periodicRanging =>
          rcases mem_nonexcReps_or_negShift hN_pos .periodicRanging hz hE with hrep | hneg
          · by_cases hGmem : z ∈ G N
            · exact le_max_of_le_left (le_fold_max_of_mem hGmem _)
            · exact le_max_of_le_right (le_fold_max_of_mem (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hrep, hGmem⟩)) _)
          · rw [← norm_ZField_negShift hN_pos .periodicRanging (Or.inl rfl) (U N) z ω]
            by_cases hGmem : negShift N z ∈ G N
            · exact le_max_of_le_left (le_fold_max_of_mem hGmem _)
            · exact le_max_of_le_right (le_fold_max_of_mem (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hneg, hGmem⟩)) _)
        | jointPeriodic =>
          rcases mem_nonexcReps_or_negShift hN_pos .jointPeriodic hz hE with hrep | hneg
          · by_cases hGmem : z ∈ G N
            · exact le_max_of_le_left (le_fold_max_of_mem hGmem _)
            · exact le_max_of_le_right (le_fold_max_of_mem (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hrep, hGmem⟩)) _)
          · rw [← norm_ZField_negShift hN_pos .jointPeriodic (Or.inr rfl) (U N) z ω]
            by_cases hGmem : negShift N z ∈ G N
            · exact le_max_of_le_left (le_fold_max_of_mem hGmem _)
            · exact le_max_of_le_right (le_fold_max_of_mem (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hneg, hGmem⟩)) _)
    -- Hence 0 ≤ M_Z - T' ≤ max (B - (b_N - K)) 0 + max ((b_N - K) - T') 0
    -- ≤ max (B - (b_N - K)) 0 + |T' - T| + max ((b_N - K) - T) 0
    let Y1 : GaussOmega N → ℝ := fun ω => max (B ω - (centering kind N - K)) 0
    let Y2 : GaussOmega N → ℝ := fun ω => max ((centering kind N - K) - T N ω) 0
    have hpt_bound : ∀ ω, |gaussPeakSq kind v N (U N) ω - T' N ω| ≤ Y1 ω + |T' N ω - T N ω| + Y2 ω := fun ω => by
      rw [abs_of_nonneg (sub_nonneg.mpr (hT'_le_MZ ω))]
      have h1 := hMZ_le_max ω
      dsimp [Y1, Y2]
      rcases le_total (T' N ω) (B ω) with hle | hle
      · rw [max_eq_right hle] at h1
        have h2 : B ω - (centering kind N - K) ≤ max (B ω - (centering kind N - K)) 0 := le_max_left _ _
        have h3 : (centering kind N - K) - T N ω ≤ max ((centering kind N - K) - T N ω) 0 := le_max_left _ _
        have h4 : T N ω - T' N ω ≤ |T' N ω - T N ω| := by rw [abs_sub_comm]; exact le_abs_self _
        linarith
      · rw [max_eq_left hle] at h1
        have h2 : 0 ≤ max (B ω - (centering kind N - K)) 0 := le_max_right _ _
        have h3 : 0 ≤ max ((centering kind N - K) - T N ω) 0 := le_max_right _ _
        have h4 : 0 ≤ |T' N ω - T N ω| := abs_nonneg _
        linarith
    -- Integrability of Y1, Y2, |T' - T|
    have hB_cont : Continuous B := continuous_max_ZField v kind (U N) O
    have hB_le_MZ : ∀ ω, B ω ≤ gaussPeakSq kind v N (U N) ω := fun ω =>
      (Finset.fold_max_le (gaussPeakSq kind v N (U N) ω)).mpr ⟨zero_le_fold_max _ _, fun z hz => by
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact le_fold_max_of_mem (mem_searchShifts_of_mem_nonexcReps (Finset.mem_sdiff.mp h1).1) _
        · have hzS : z ∈ searchShifts kind N := by
            cases kind with
            | aperiodicRanging => simp [excShifts] at h2
            | periodicRanging => exact (Finset.mem_filter.mp h2).1
            | jointPeriodic => exact (Finset.mem_filter.mp h2).1
          exact le_fold_max_of_mem hzS _⟩
    have hY1_int : Integrable Y1 (gaussMeasure N) :=
      (integrable_gaussPeakSq hv0 hv1 hN_pos kind (hU N)).mono'
        ((hB_cont.sub continuous_const).max continuous_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [hB_le_MZ ω]) (zero_le_fold_max _ _))
    have ⟨hT_cont, hT_int⟩ := continuous_and_integrable_max_Z1 hv0 hv1 hN_pos kind (hU N) (hG_sub N)
    have hY2_int : Integrable Y2 (gaussMeasure N) :=
      (integrable_const (centering kind N - K)).mono'
        ((continuous_const.sub hT_cont).max continuous_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [zero_le_fold_max (G N) (fun z => ‖Z1Field v N (modShiftMat kind N (U N) z) ω‖ ^ 2)]) (by linarith))
    have hT'_int : Integrable (T' N) (gaussMeasure N) :=
      (integrable_gaussPeakSq hv0 hv1 hN_pos kind (hU N)).mono'
        (continuous_max_ZField v kind (U N) (G N)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_fold_max _ _)]; exact hT'_le_MZ ω)
    have hdiff_int : Integrable (fun ω => |T' N ω - T N ω|) (gaussMeasure N) := (hT'_int.sub hT_int).abs
    -- Bound E Y1 via expect_omitted_pos_part_le
    have hEY1 : ∫ ω, Y1 ω ∂(gaussMeasure N) ≤
        ((nonexcReps kind N \ G N).card : ℝ) * Real.exp (-(centering kind N - K)) +
          6 * Real.exp (-(centering kind N - K) / 2) :=
      expect_omitted_pos_part_le hv0 hv1 hN_pos kind (hU N) (G := G N) (by linarith)
    -- Bound E Y2 via tail integration + hleft_N
    have hEY2 : ∫ ω, Y2 ω ∂(gaussMeasure N) ≤ ∫ x in Set.Ioi K, Real.exp (-(1 / 2) * Real.exp x) := by
      rw [expect_eq_integral_tail (fun _ => le_max_right _ _) hY2_int]
      have hshift : ∫ t in Set.Ioi (0 : ℝ), (gaussMeasure N).real {ω | t < Y2 ω} =
          ∫ x in Set.Ioi K, (gaussMeasure N).real {ω | x - K < Y2 ω} := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
            ← integral_add_right_eq_self (Set.indicator (Set.Ioi K) (fun x => (gaussMeasure N).real {ω | x - K < Y2 ω})) K]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        by_cases ht : 0 < t
        · have ht' : K < t + K := by linarith
          simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), Set.indicator_of_mem (Set.mem_Ioi.mpr ht')]
        · have ht' : ¬ K < t + K := by linarith
          simp [Set.indicator_of_notMem, Set.mem_Ioi, ht, ht']
      rw [hshift]
      have hpt_Y2 : ∀ x ∈ Set.Ioi K,
          (gaussMeasure N).real {ω | x - K < Y2 ω} ≤ Real.exp (-(1 / 2) * Real.exp x) := by
        intro x hx
        have hxK : K < x := Set.mem_Ioi.mp hx
        by_cases hxb : x ≤ centering kind N
        · have hsub : {ω : GaussOmega N | x - K < Y2 ω} ⊆ {ω | T N ω ≤ centering kind N - x} := by
            intro ω hω
            show T N ω ≤ centering kind N - x
            have h1 : x - K < max ((centering kind N - K) - T N ω) 0 := hω
            by_cases h0 : (centering kind N - K) - T N ω ≤ 0
            · rw [max_eq_right h0] at h1; linarith
            · push Not at h0; rw [max_eq_left h0.le] at h1; linarith
          exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hleft_N x (by linarith) hxb)
        · push Not at hxb
          have hempty : {ω : GaussOmega N | x - K < Y2 ω} = ∅ := by
            ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt, Y2]
            exact max_le (by linarith [zero_le_fold_max (G N) (fun z => ‖Z1Field v N (modShiftMat kind N (U N) z) ω‖ ^ 2)])
              (by linarith)
          rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
      have hY2_tail_int : IntegrableOn (fun x : ℝ => (gaussMeasure N).real {ω | x - K < Y2 ω}) (Set.Ioi K) volume := by
        have hanti : Antitone (fun x : ℝ => (gaussMeasure N).real {ω | x - K < Y2 ω}) := fun a b hab =>
          measureReal_mono fun ω hω => lt_of_le_of_lt (sub_le_sub_right hab K) hω
        exact (hdom_int.mono_set (Set.Ioi_subset_Ioi hK_pos.le)).mono' hanti.measurable.aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
              rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact hpt_Y2 x hx)
      exact setIntegral_mono_on hY2_tail_int (hdom_int.mono_set (Set.Ioi_subset_Ioi hK_pos.le))
        measurableSet_Ioi hpt_Y2
    have hadd12 : Integrable (fun ω => Y1 ω + |T' N ω - T N ω|) (gaussMeasure N) := hY1_int.add hdiff_int
    have hsum_int : Integrable (fun ω => Y1 ω + |T' N ω - T N ω| + Y2 ω) (gaussMeasure N) :=
      hadd12.add hY2_int
    have hmono : ∫ ω, |gaussPeakSq kind v N (U N) ω - T' N ω| ∂(gaussMeasure N) ≤
        ∫ ω, (Y1 ω + |T' N ω - T N ω| + Y2 ω) ∂(gaussMeasure N) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        hsum_int (Filter.Eventually.of_forall hpt_bound)
    have hadd_eq : ∫ ω, (Y1 ω + |T' N ω - T N ω| + Y2 ω) ∂(gaussMeasure N) =
        (∫ ω, Y1 ω ∂(gaussMeasure N)) + (∫ ω, |T' N ω - T N ω| ∂(gaussMeasure N)) +
          ∫ ω, Y2 ω ∂(gaussMeasure N) := by
      rw [integral_add hadd12 hY2_int, integral_add hY1_int hdiff_int]
    linarith
  -- Combine E|M_Z - T'| → 0 and E|T' - T| → 0 to get E|M_Z - T| → 0
  have hL1_0 : Tendsto (fun N => ∫ ω, |gaussPeakSq kind v N (U N) ω - T N ω| ∂(gaussMeasure N)) atTop (𝓝 0) := by
    have hsum := hMZ_diff.add hT'_diff
    simp only [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have ⟨_, hT_int⟩ := continuous_and_integrable_max_Z1 hv0 hv1 hN kind (hU N) (hG_sub N)
    have hMZ_int := integrable_gaussPeakSq hv0 hv1 hN kind (hU N)
    have hT'_int : Integrable (T' N) (gaussMeasure N) :=
      hMZ_int.mono' (continuous_max_ZField v kind (U N) (G N)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_fold_max _ _)]
          exact (Finset.fold_max_le (gaussPeakSq kind v N (U N) ω)).mpr ⟨zero_le_fold_max _ _, fun z hz =>
            le_fold_max_of_mem (mem_searchShifts_of_mem_nonexcReps (hG_sub N hz)) _⟩)
    calc ∫ ω, |gaussPeakSq kind v N (U N) ω - T N ω| ∂(gaussMeasure N)
        ≤ ∫ ω, (|gaussPeakSq kind v N (U N) ω - T' N ω| + |T' N ω - T N ω|) ∂(gaussMeasure N) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            ((hMZ_int.sub hT'_int).abs.add (hT'_int.sub hT_int).abs)
            (Filter.Eventually.of_forall fun ω => abs_sub_le _ _ _)
      _ = (∫ ω, |gaussPeakSq kind v N (U N) ω - T' N ω| ∂(gaussMeasure N)) +
            ∫ ω, |T' N ω - T N ω| ∂(gaussMeasure N) :=
          integral_add (hMZ_int.sub hT'_int).abs (hT'_int.sub hT_int).abs
  -- Conclude both CDF limit and mean asymptotics for M_Z
  constructor
  · intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont : ContinuousAt (fun y : ℝ => Real.exp (-Real.exp (-y))) x :=
      (Real.continuous_exp.comp (Real.continuous_exp.comp continuous_neg).neg).continuousAt
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by positivity)
    have h1 := Metric.tendsto_atTop.mp (hT_cdf (x + η / 2)) (ε / 4) (by positivity)
    have h2 := Metric.tendsto_atTop.mp (hT_cdf (x - η / 2)) (ε / 4) (by positivity)
    have h3 := Metric.tendsto_atTop.mp hL1_0 ((η / 2) * (ε / 4)) (by positivity)
    obtain ⟨N₁, hN₁⟩ := h1
    obtain ⟨N₂, hN₂⟩ := h2
    obtain ⟨N₃, hN₃⟩ := h3
    refine ⟨max (max N₁ N₂) (max N₃ 1), fun N hN => ?_⟩
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN_pos : 0 < N := by have : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN; omega
    have hmarkov : (gaussMeasure N).real {ω | η / 2 < |gaussPeakSq kind v N (U N) ω - T N ω|} ≤ ε / 4 := by
      have ⟨_, hT_int⟩ := continuous_and_integrable_max_Z1 hv0 hv1 hN_pos kind (hU N) (hG_sub N)
      have hdiff_int := ((integrable_gaussPeakSq hv0 hv1 hN_pos kind (hU N)).sub hT_int).abs
      have hmul := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdiff_int (η / 2)
      have hsub : {ω : GaussOmega N | η / 2 < |gaussPeakSq kind v N (U N) ω - T N ω|} ⊆
          {ω | η / 2 ≤ |gaussPeakSq kind v N (U N) ω - T N ω|} := fun ω h =>
        le_of_lt (show η / 2 < |gaussPeakSq kind v N (U N) ω - T N ω| from h)
      have hle : (η / 2) * (gaussMeasure N).real {ω | η / 2 < |gaussPeakSq kind v N (U N) ω - T N ω|} ≤
          ∫ ω, |gaussPeakSq kind v N (U N) ω - T N ω| ∂(gaussMeasure N) :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) (by positivity)).trans hmul
      have hL1_lt := hN₃ N hN3
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hL1_lt
      nlinarith
    have hup : (gaussMeasure N).real {ω | gaussPeakSq kind v N (U N) ω - centering kind N ≤ x} ≤
        (gaussMeasure N).real {ω | T N ω - centering kind N ≤ x + η / 2} + ε / 4 := by
      have hsub : {ω : GaussOmega N | gaussPeakSq kind v N (U N) ω - centering kind N ≤ x} ⊆
          {ω | T N ω - centering kind N ≤ x + η / 2} ∪
          {ω | η / 2 < |gaussPeakSq kind v N (U N) ω - T N ω|} := by
        intro ω hω
        by_cases hbig : η / 2 < |gaussPeakSq kind v N (U N) ω - T N ω|
        · exact Or.inr hbig
        · push Not at hbig
          have h1 := (abs_le.mp hbig).1
          exact Or.inl (by simp only [Set.mem_setOf_eq] at hω ⊢; linarith)
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (add_le_add (le_refl _) hmarkov))
    have hlo : (gaussMeasure N).real {ω | T N ω - centering kind N ≤ x - η / 2} - ε / 4 ≤
        (gaussMeasure N).real {ω | gaussPeakSq kind v N (U N) ω - centering kind N ≤ x} := by
      have hsub : {ω : GaussOmega N | T N ω - centering kind N ≤ x - η / 2} ⊆
          {ω | gaussPeakSq kind v N (U N) ω - centering kind N ≤ x} ∪
          {ω | η / 2 < |gaussPeakSq kind v N (U N) ω - T N ω|} := by
        intro ω hω
        by_cases hbig : η / 2 < |gaussPeakSq kind v N (U N) ω - T N ω|
        · exact Or.inr hbig
        · push Not at hbig
          have h1 := (abs_le.mp hbig).2
          exact Or.inl (by simp only [Set.mem_setOf_eq] at hω ⊢; linarith)
      have h1 := (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (add_le_add (le_refl _) hmarkov))
      linarith
    have hc1 : |Real.exp (-Real.exp (-(x + η / 2))) - Real.exp (-Real.exp (-x))| < ε / 2 := by
      have hd : dist (x + η / 2) x < η := by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith
      simpa [Real.dist_eq] using hη hd
    have hc2 : |Real.exp (-Real.exp (-(x - η / 2))) - Real.exp (-Real.exp (-x))| < ε / 2 := by
      have hd : dist (x - η / 2) x < η := by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith
      simpa [Real.dist_eq] using hη hd
    have ht1 := hN₁ N hN1; rw [Real.dist_eq, abs_lt] at ht1
    have ht2 := hN₂ N hN2; rw [Real.dist_eq, abs_lt] at ht2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(abs_lt.mp hc2).1], by linarith [(abs_lt.mp hc1).2]⟩
  · -- Mean asymptotics
    have hdiff_mean : Tendsto (fun N =>
        (∫ ω, gaussPeakSq kind v N (U N) ω ∂(gaussMeasure N)) -
          (∫ ω, T N ω ∂(gaussMeasure N))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL1_0 ε hε
      refine ⟨max N₀ 1, fun N hN => ?_⟩
      have hN_pos : 0 < N := by have : 1 ≤ N := le_trans (le_max_right _ _) hN; omega
      have ⟨_, hT_int⟩ := continuous_and_integrable_max_Z1 hv0 hv1 hN_pos kind (hU N) (hG_sub N)
      have hMZ_int := integrable_gaussPeakSq hv0 hv1 hN_pos kind (hU N)
      rw [Real.dist_eq, sub_zero, ← integral_sub hMZ_int hT_int]
      have h1 : |∫ ω, (gaussPeakSq kind v N (U N) ω - T N ω) ∂(gaussMeasure N)| ≤
          ∫ ω, |gaussPeakSq kind v N (U N) ω - T N ω| ∂(gaussMeasure N) :=
        abs_integral_le_integral_abs
      have h2 := hN₀ N (le_trans (le_max_left _ _) hN)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h2
      exact lt_of_le_of_lt h1 h2
    have hadd := hT_mean.add hdiff_mean
    simp only [add_zero] at hadd
    exact hadd.congr fun N => by ring

end InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling
