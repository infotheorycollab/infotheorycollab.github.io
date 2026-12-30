import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.CouplingAndDeficit

/-!
# Lemma 3: Pinning Under Near Equality

Proves:
- `diffEntropy_le_gaussian_vec`: Vector Gaussian maximum-entropy bound `h_n(ν) ≤ ½ ln(2π e v)`
  for any probability density `ν = p dx` on `ℝⁿ` with `(1/n) ∫ |x|² dν ≤ v`.
- `awgn_mi_le_capacity`: For a codebook `x : Fin M → ℝⁿ` with `|x(w)|² ≤ n`,
  `(1/n) I(W; √S • X + N) ≤ ½ ln(1 + S)`.
- **Lemma 3 (`lemma_3`)**: Under `r := i(X; Y, J) ≥ b - ε` (`ε ≥ 0`) with `S12 < Λ`:
  1. `h_n(Z | S) = ½ ln(2π e d)` and `d_min(ε) ≤ d ≤ k ≤ min 1 (k_max ε)`;
  2. `i(X; Y | J) ≥ ½ ln(1 + S13) - ε - ½ ln(k_max ε / a)` and `i(X; Z | J) ≤ U0 + ε`.
-/

open MeasureTheory ProbabilityTheory Real InformationTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-! ### Vector Gaussian maximum-entropy bound -/

/-- **Vector Gaussian maximum-entropy bound**: for any probability measure `ν = p dx` on `ℝⁿ`
(`n > 0`) with finite second moment `(1/n) ∫ |x|² dν ≤ v` (`v > 0`) and finite differential
entropy `h_n = -(1/n) ∫ log p dν`, we have `h_n ≤ ½ ln(2π e v)`. -/
theorem diffEntropy_le_gaussian_vec {n : ℕ} (hn : 0 < n) {v : ℝ} (hv : 0 < v)
    {ν : Measure (V n)} [IsProbabilityMeasure ν]
    {p : V n → ℝ} (hp_meas : Measurable p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hν : ν = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hsq : Integrable (nsq : V n → ℝ) ν)
    (hlog : Integrable (fun x => Real.log (p x)) ν)
    (hpow : (1 / (n : ℝ)) * ∫ x, nsq x ∂ν ≤ v) :
    -(1 / (n : ℝ)) * ∫ x, Real.log (p x) ∂ν ≤ (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set c := (Real.sqrt v)⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hv)
  have hsmul : Measurable (fun x : V n => c • x) := by fun_prop
  have hinv : Measurable (fun y : V n => c⁻¹ • y) := by fun_prop
  set νc : Measure (V n) := ν.map (fun x => c • x)
  haveI : IsProbabilityMeasure νc :=
    ⟨by rw [Measure.map_apply hsmul MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let pc : V n → ℝ := fun y => c⁻¹ ^ n * p (c⁻¹ • y)
  have hpc_meas : Measurable pc := measurable_const.mul (hp_meas.comp hinv)
  have hpc_nonneg : ∀ y, 0 ≤ pc y := fun y => mul_nonneg (by positivity) (hp_nonneg _)
  have hνc_wd : νc = volume.withDensity (fun y => ENNReal.ofReal (pc y)) := by
    rw [show νc = (volume.withDensity fun x => ENNReal.ofReal (p x)).map (fun x => c • x) by rw [← hν]]
    exact map_smul_withDensity hp_meas hp_nonneg hc
  have hsq_c : Integrable (nsq : V n → ℝ) νc := by
    rw [integrable_map_measure measurable_nsq.aestronglyMeasurable hsmul.aemeasurable]
    exact (hsq.const_mul (c ^ 2)).congr (ae_of_all _ fun x => by simp [nsq_smul])
  have hms_pos : MeasurableSet {x : V n | ¬ 0 < p x} :=
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) hp_meas).compl
  have hp_pos_ae : ∀ᵐ x ∂ν, 0 < p x := by
    rw [ae_iff, hν, withDensity_apply _ hms_pos]
    calc ∫⁻ x in {x : V n | ¬ 0 < p x}, ENNReal.ofReal (p x)
        = ∫⁻ _x in {x : V n | ¬ 0 < p x}, (0 : ℝ≥0∞) :=
          setLIntegral_congr_fun hms_pos fun x hx => by simp [ENNReal.ofReal_of_nonpos (not_lt.mp hx)]
      _ = 0 := by simp
  have hlog_eq_ae : (fun x : V n => Real.log (pc (c • x))) =ᵐ[ν]
      fun x => -(n : ℝ) * Real.log c + Real.log (p x) := by
    filter_upwards [hp_pos_ae] with x hpx
    dsimp [pc]
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
      Real.log_mul (by positivity) hpx.ne', Real.log_pow, Real.log_inv]
    ring
  have hlog_c : Integrable (fun y => Real.log (pc y)) νc := by
    rw [integrable_map_measure hpc_meas.log.aestronglyMeasurable hsmul.aemeasurable]
    exact (integrable_congr hlog_eq_ae).mpr ((integrable_const (-(n : ℝ) * Real.log c)).add hlog)
  obtain ⟨_, hkl_eq⟩ := klDiv_withDensity_gam_one hpc_meas hpc_nonneg hνc_wd hsq_c hlog_c
  have hkl_nonneg : 0 ≤ (klDiv νc (gam n 1)).toReal := ENNReal.toReal_nonneg
  rw [hkl_eq] at hkl_nonneg
  have hlog_eval : ∫ y, Real.log (pc y) ∂νc = -(n : ℝ) * Real.log c + ∫ x, Real.log (p x) ∂ν := by
    rw [integral_map hsmul.aemeasurable hpc_meas.log.aestronglyMeasurable,
      integral_congr_ae hlog_eq_ae, integral_add (integrable_const (-(n : ℝ) * Real.log c)) hlog,
      integral_const, probReal_univ, one_smul]
  have hsq_eval : ∫ y, nsq y ∂νc = c ^ 2 * ∫ x, nsq x ∂ν := by
    rw [integral_map hsmul.aemeasurable measurable_nsq.aestronglyMeasurable]
    simp_rw [nsq_smul, integral_const_mul]
  rw [hlog_eval, hsq_eval] at hkl_nonneg
  have hc_sq : c ^ 2 = v⁻¹ := by dsimp [c]; rw [inv_pow, Real.sq_sqrt hv.le]
  have hlog_c_eq : Real.log c = -(1 / 2 : ℝ) * Real.log v := by
    dsimp [c]; rw [Real.log_inv, Real.log_sqrt hv.le]; ring
  have hsq_le : c ^ 2 * ∫ x, nsq x ∂ν ≤ (n : ℝ) := by
    rw [hc_sq]
    have h1 : ∫ x, nsq x ∂ν ≤ (n : ℝ) * v := by
      have := mul_le_mul_of_nonneg_left hpow hn'.le
      field_simp [hn'.ne'] at this
      linarith
    calc v⁻¹ * ∫ x, nsq x ∂ν ≤ v⁻¹ * ((n : ℝ) * v) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hv.le)
      _ = (n : ℝ) := by field_simp [hv.ne']
  have hlog_expand : Real.log (2 * Real.pi * Real.exp 1 * v) =
      Real.log (2 * Real.pi) + 1 + Real.log v := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have h2pie : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    rw [Real.log_mul h2pie.ne' hv.ne', Real.log_mul h2pi.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [hlog_expand]
  rw [hlog_c_eq] at hkl_nonneg
  have hmain : -(∫ x, Real.log (p x) ∂ν) ≤ (n : ℝ) / 2 * (Real.log (2 * Real.pi) + 1 + Real.log v) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hmain hn'.le
  calc -(1 / (n : ℝ)) * ∫ x, Real.log (p x) ∂ν
      = -(∫ x, Real.log (p x) ∂ν) / (n : ℝ) := by ring
    _ ≤ (n : ℝ) / 2 * (Real.log (2 * Real.pi) + 1 + Real.log v) / (n : ℝ) := hdiv
    _ = (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1 + Real.log v) := by field_simp [hn'.ne']

/-! ### AWGN mutual information capacity bound for a finite codebook -/

/-- Exact posterior of `W` given `Y = √S • x(W) + N` (`N ~ N(0, I_n)`):
`Q(w | y) = gd 1 (y - √S x(w)) / ∑_{w'} gd 1 (y - √S x(w'))`. -/
noncomputable def awgnPost {n M : ℕ} (x : Fin M → V n) (S : ℝ) (w : Fin M) (y : V n) : ℝ :=
  gd 1 (y - Real.sqrt S • x w) / ∑ w' : Fin M, gd 1 (y - Real.sqrt S • x w')

lemma awgnPost_pos {n M : ℕ} [NeZero M] (x : Fin M → V n) (S : ℝ) (w : Fin M) (y : V n) :
    0 < awgnPost x S w y := by
  unfold awgnPost
  exact div_pos (gd_pos zero_lt_one _)
    (Finset.sum_pos (fun _ _ => gd_pos zero_lt_one _) Finset.univ_nonempty)

lemma awgnPost_sum_one {n M : ℕ} [NeZero M] (x : Fin M → V n) (S : ℝ) (y : V n) :
    ∑ w : Fin M, awgnPost x S w y = 1 := by
  unfold awgnPost
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ => gd_pos zero_lt_one _) Finset.univ_nonempty).ne'

lemma measurable_awgnPost {n M : ℕ} (x : Fin M → V n) (S : ℝ) (w : Fin M) :
    Measurable (awgnPost x S w) := by
  unfold awgnPost
  exact (measurable_gd 1 |>.comp (measurable_id.sub measurable_const)).div
    (Finset.measurable_sum _ fun w' _ =>
      measurable_gd 1 |>.comp (measurable_id.sub measurable_const))

lemma lintegral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma lintegral_gam_shift_one {n : ℕ} (a : V n) {g : V n → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : V n, g (a + z) ∂(gam n 1) = ∫⁻ y : V n, g y * ENNReal.ofReal (gd 1 (y - a)) := by
  have hg' : Measurable (fun z : V n => g (a + z)) := hg.comp (measurable_const.add measurable_id)
  rw [gam_eq_withDensity zero_lt_one,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gd 1).ennreal_ofReal hg']
  have htrans := lintegral_add_left_eq_self (μ := (volume : Measure (V n)))
    (fun y : V n => g y * ENNReal.ofReal (gd 1 (y - a))) a
  rw [← htrans]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, add_sub_cancel_left, mul_comm]

lemma isPost_awgnPost {n M : ℕ} [NeZero M] (x : Fin M → V n) (S : ℝ) :
    IsPost ((unif (Fin M)).prod (gam n 1)) Prod.fst
      (fun p : Fin M × V n => Real.sqrt S • x p.1 + p.2) (awgnPost x S) := by
  have hYm : Measurable (fun p : Fin M × V n => Real.sqrt S • x p.1 + p.2) :=
    ((measurable_const (a := Real.sqrt S)).smul ((measurable_of_finite x).comp measurable_fst)).add
      measurable_snd
  refine ⟨fun w => measurable_awgnPost x S w, fun w y => (awgnPost_pos x S w y).le,
    fun y => awgnPost_sum_one x S y, fun h hh => ?_⟩
  have hlhs : ∫⁻ p : Fin M × V n, h p.1 (Real.sqrt S • x p.1 + p.2) ∂((unif (Fin M)).prod (gam n 1)) =
      (M : ℝ≥0∞)⁻¹ * ∑ w : Fin M, ∫⁻ y : V n, h w y * ENNReal.ofReal (gd 1 (y - Real.sqrt S • x w)) := by
    have hm0 : Measurable (fun q : Fin M × V n => h q.1 q.2) :=
      measurable_from_prod_countable_right (f := fun q : Fin M × V n => h q.1 q.2) fun w => hh w
    have hm : Measurable (fun p : Fin M × V n => h p.1 (Real.sqrt S • x p.1 + p.2)) :=
      hm0.comp (measurable_fst.prodMk hYm)
    rw [lintegral_prod _ hm.aemeasurable]
    simp only [unif, lintegral_smul_measure, lintegral_count, Fintype.card_fin, tsum_fintype,
      smul_eq_mul]
    refine congrArg ((M : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun w _ => ?_)
    exact lintegral_gam_shift_one (Real.sqrt S • x w) (hh w)
  have hsum_meas : Measurable (fun y : V n => ∑ u : Fin M, ENNReal.ofReal (awgnPost x S u y) * h u y) :=
    Finset.measurable_sum _ fun u _ => ((measurable_awgnPost x S u).ennreal_ofReal).mul (hh u)
  have hrhs : ∫⁻ p : Fin M × V n,
      ∑ u : Fin M, ENNReal.ofReal (awgnPost x S u (Real.sqrt S • x p.1 + p.2)) *
        h u (Real.sqrt S • x p.1 + p.2) ∂((unif (Fin M)).prod (gam n 1)) =
      (M : ℝ≥0∞)⁻¹ * ∑ w : Fin M, ∫⁻ y : V n, h w y * ENNReal.ofReal (gd 1 (y - Real.sqrt S • x w)) := by
    have hcomp : Measurable (fun p : Fin M × V n =>
        ∑ u : Fin M, ENNReal.ofReal (awgnPost x S u (Real.sqrt S • x p.1 + p.2)) *
          h u (Real.sqrt S • x p.1 + p.2)) := hsum_meas.comp hYm
    rw [lintegral_prod _ hcomp.aemeasurable]
    simp only [unif, lintegral_smul_measure, lintegral_count, Fintype.card_fin, tsum_fintype,
      smul_eq_mul]
    refine congrArg ((M : ℝ≥0∞)⁻¹ * ·) ?_
    have hstep : ∀ w : Fin M,
        ∫⁻ z : V n, ∑ u : Fin M, ENNReal.ofReal (awgnPost x S u (Real.sqrt S • x w + z)) *
          h u (Real.sqrt S • x w + z) ∂(gam n 1) =
        ∫⁻ y : V n, (∑ u : Fin M, ENNReal.ofReal (awgnPost x S u y) * h u y) *
          ENNReal.ofReal (gd 1 (y - Real.sqrt S • x w)) := fun w =>
      lintegral_gam_shift_one (Real.sqrt S • x w) hsum_meas
    simp_rw [hstep]
    rw [← lintegral_finset_sum' Finset.univ
      (f := fun w y => (∑ u : Fin M, ENNReal.ofReal (awgnPost x S u y) * h u y) *
        ENNReal.ofReal (gd 1 (y - Real.sqrt S • x w)))
      (fun w _ => hsum_meas.mul ((measurable_gd 1).comp (measurable_id.sub measurable_const)).ennreal_ofReal)]
    rw [← lintegral_finset_sum' Finset.univ
      (f := fun u y => h u y * ENNReal.ofReal (gd 1 (y - Real.sqrt S • x u)))
      (fun u _ => (hh u).mul ((measurable_gd 1).comp (measurable_id.sub measurable_const)).ennreal_ofReal)]
    refine lintegral_congr fun y => ?_
    rw [← Finset.mul_sum]
    have hsum_gd : ∑ w : Fin M, ENNReal.ofReal (gd 1 (y - Real.sqrt S • x w)) =
        ENNReal.ofReal (∑ w : Fin M, gd 1 (y - Real.sqrt S • x w)) :=
      (ENNReal.ofReal_sum_of_nonneg fun w _ => (gd_pos zero_lt_one _).le).symm
    rw [hsum_gd, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold awgnPost
    have hden : 0 < ∑ w' : Fin M, gd 1 (y - Real.sqrt S • x w') :=
      Finset.sum_pos (fun _ _ => gd_pos zero_lt_one _) Finset.univ_nonempty
    rw [mul_comm (ENNReal.ofReal _ * h u y), ← mul_assoc,
      ← ENNReal.ofReal_mul hden.le, mul_div_cancel₀ _ hden.ne', mul_comm]
  rw [hlhs, hrhs]

/-- **AWGN capacity upper bound** for a codebook `x : Fin M → ℝⁿ` with `|x(w)|² ≤ n`:
`(1/n) I(W; √S • x(W) + N) ≤ ½ ln(1 + S)`. -/
theorem awgn_mi_le_capacity {n M : ℕ} [NeZero M] (hn : 0 < n) {S : ℝ} (hS : 0 ≤ S)
    (x : Fin M → V n) (hpow : ∀ w, nsq (x w) ≤ (n : ℝ)) :
    (1 / (n : ℝ)) * mi ((unif (Fin M)).prod (gam n 1)) Prod.fst
        (fun p : Fin M × V n => Real.sqrt S • x p.1 + p.2) ≤
      (1 / 2 : ℝ) * Real.log (1 + S) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1S : 0 < 1 + S := by linarith
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  set μ := (unif (Fin M)).prod (gam n 1)
  set Y : Fin M × V n → V n := fun p => Real.sqrt S • x p.1 + p.2
  have hYm : Measurable Y :=
    ((measurable_const (a := Real.sqrt S)).smul ((measurable_of_finite x).comp measurable_fst)).add
      measurable_snd
  have hPost : IsPost μ Prod.fst Y (awgnPost x S) := isPost_awgnPost x S
  -- By Gibbs: mi = log M - condEnt ≤ log M + E[log awgnPost] ? Wait: condEnt = -E[log awgnPost]!
  -- Even simpler: compare mixture density p_Y(y) = (1/M) ∑_w gd 1 (y - √S x w) with gd (1 + S) y!
  -- Because log(gd 1 (Y - √S X) / p_Y(Y)) = log(gd 1 (Y - √S X) / gd (1+S) Y) - log(p_Y(Y) / gd (1+S) Y),
  -- and E[log(gd (1+S) Y / p_Y(Y))] ≤ 0 by integral_log_nonpos!
  -- Wait: H(W | Y) = -E[log awgnPost(W | Y)] = log M - E[log(gd 1 (Y - √S X) / p_Y(Y))],
  -- so mi(W; Y) = E[log(gd 1 (Y - √S X) / p_Y(Y))]!
  have hcond_ge : -∫ p : Fin M × V n, Real.log (awgnPost x S p.1 (Y p)) ∂μ ≤
      condEnt μ Prod.fst Y := by
    -- Actually condEnt = -E[log awgnPost] because IsPost.gibbs gives both directions,
    -- and we ONLY need condEnt ≥ -E[log awgnPost]! Wait: we want mi = log M - condEnt ≤ ½ n ln(1+S),
    -- so we need condEnt ≥ log M - ½ n ln(1+S)!
    -- By hPost.gibbs applied to R = perturbed post: -E[log awgnPost] ≤ condEnt!
    have hP := isPost_post (μ := μ) (U := Prod.fst) (O := Y) measurable_fst hYm
    have hstep : ∀ ε : ℝ, 0 < ε →
        -∫ p : Fin M × V n, Real.log (awgnPost x S p.1 (Y p)) ∂μ ≤
          condEnt μ Prod.fst Y + Real.log (1 + (M : ℝ) * ε) := by
      intro ε hε
      have hden : 0 < 1 + (M : ℝ) * ε := by positivity
      let R : Fin M → V n → ℝ := fun u y =>
        (post μ Prod.fst Y u y + ε) / (1 + (M : ℝ) * ε)
      have hRm : ∀ u, Measurable (R u) := fun u =>
        ((hP.meas u).add measurable_const).div_const _
      have hR0 : ∀ u y, 0 < R u y := fun u y => div_pos (by linarith [hP.nonneg u y]) hden
      have hR1 : ∀ y, ∑ u, R u y ≤ 1 := fun y => by
        simp only [R, ← Finset.sum_div, Finset.sum_add_distrib, hP.sum_one, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_self hden.ne', le_refl]
      have hRint : Integrable (fun p : Fin M × V n => Real.log (R p.1 (Y p))) μ := by
        refine Integrable.mono' (integrable_const (max |Real.log (ε / (1 + (M : ℝ) * ε))|
          |Real.log ((1 + ε) / (1 + (M : ℝ) * ε))|))
          ((measurable_eval_finite hRm measurable_fst hYm).log.aestronglyMeasurable)
          (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs]
        have hlo : ε / (1 + (M : ℝ) * ε) ≤ R p.1 (Y p) :=
          div_le_div_of_nonneg_right (by linarith [hP.nonneg p.1 (Y p)]) hden.le
        have hhi : R p.1 (Y p) ≤ (1 + ε) / (1 + (M : ℝ) * ε) :=
          div_le_div_of_nonneg_right (by linarith [hP.le_one p.1 (Y p)]) hden.le
        have hloglo := Real.log_le_log (div_pos hε hden) hlo
        have hloghi := Real.log_le_log (hR0 _ _) hhi
        rw [abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) hloglo),
          le_trans hloghi (le_trans (le_abs_self _) (le_max_right _ _))⟩
      have hg := hPost.gibbs measurable_fst hYm hRm hR0 hR1 hRint
      have hPint := hP.integrable_log measurable_fst hYm
      have hae : ∀ᵐ p ∂μ, Real.log (post μ Prod.fst Y p.1 (Y p)) - Real.log (1 + (M : ℝ) * ε) ≤
          Real.log (R p.1 (Y p)) := by
        filter_upwards [hP.pos_ae measurable_fst hYm] with p hpos
        dsimp [R]
        rw [Real.log_div (by linarith) hden.ne']
        have := Real.log_le_log hpos (by linarith : post μ Prod.fst Y p.1 (Y p) ≤
          post μ Prod.fst Y p.1 (Y p) + ε)
        linarith
      have hsub : Integrable (fun p : Fin M × V n =>
          Real.log (post μ Prod.fst Y p.1 (Y p)) - Real.log (1 + (M : ℝ) * ε)) μ :=
        hPint.sub (integrable_const _)
      have hint : ∫ p : Fin M × V n,
          (Real.log (post μ Prod.fst Y p.1 (Y p)) - Real.log (1 + (M : ℝ) * ε)) ∂μ ≤
          ∫ p : Fin M × V n, Real.log (R p.1 (Y p)) ∂μ := integral_mono_ae hsub hRint hae
      rw [integral_sub hPint (integrable_const _), integral_const, probReal_univ, one_smul] at hint
      unfold condEnt; linarith
    have hlim : Tendsto (fun ε : ℝ => condEnt μ Prod.fst Y + Real.log (1 + (M : ℝ) * ε))
        (𝓝[>] 0) (𝓝 (condEnt μ Prod.fst Y)) := by
      have h10 : (1 : ℝ) + (M : ℝ) * 0 ≠ 0 := by simp
      have hc : ContinuousAt (fun ε : ℝ => condEnt μ Prod.fst Y + Real.log (1 + (M : ℝ) * ε)) 0 :=
        continuousAt_const.add ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).log h10)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hstep ε hε)
  -- Now bound log M + E[log awgnPost] ≤ (n/2) log(1 + S)
  -- Observe: log M + log awgnPost(w | y) = log(gd 1 (y - √S x w) / gd (1+S) y) + log(gd (1+S) y / p_Y(y))
  let pY : V n → ℝ := fun y => (M : ℝ)⁻¹ * ∑ w' : Fin M, gd 1 (y - Real.sqrt S • x w')
  have hpY_pos : ∀ y, 0 < pY y := fun y =>
    mul_pos (inv_pos.mpr hMpos) (Finset.sum_pos (fun _ _ => gd_pos zero_lt_one _) Finset.univ_nonempty)
  have hpY_m : Measurable pY := by dsimp [pY]; fun_prop
  have hlog_ratio : ∫ p : Fin M × V n, Real.log (gd (1 + S) (Y p) / pY (Y p)) ∂μ ≤ 0 := by
    have hq_m : Measurable (fun y : V n => gd (1 + S) y / pY y) :=
      (measurable_gd (1 + S)).div hpY_m
    have hm : Measurable (fun p : Fin M × V n => gd (1 + S) (Y p) / pY (Y p)) := hq_m.comp hYm
    refine integral_log_nonpos hm.aestronglyMeasurable
      (ae_of_all _ fun p => div_pos (gd_pos h1S _) (hpY_pos _)) ?_
    rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    simp only [unif, lintegral_smul_measure, lintegral_count, Fintype.card_fin, tsum_fintype,
      smul_eq_mul]
    have hstep : ∀ w : Fin M,
        ∫⁻ z : V n, ENNReal.ofReal (gd (1 + S) (Real.sqrt S • x w + z) /
            pY (Real.sqrt S • x w + z)) ∂(gam n 1) =
        ∫⁻ y : V n, ENNReal.ofReal (gd (1 + S) y / pY y) *
            ENNReal.ofReal (gd 1 (y - Real.sqrt S • x w)) := fun w =>
      lintegral_gam_shift_one (Real.sqrt S • x w) hq_m.ennreal_ofReal
    simp only [Y]
    simp_rw [hstep]
    rw [← lintegral_finset_sum' Finset.univ
      (f := fun w y => ENNReal.ofReal (gd (1 + S) y / pY y) * ENNReal.ofReal (gd 1 (y - Real.sqrt S • x w)))
      (fun w _ => hq_m.ennreal_ofReal.mul ((measurable_gd 1).comp (measurable_id.sub measurable_const)).ennreal_ofReal)]
    have hsum_m : Measurable (fun y : V n =>
        ∑ w : Fin M, ENNReal.ofReal (gd (1 + S) y / pY y) *
          ENNReal.ofReal (gd 1 (y - Real.sqrt S • x w))) :=
      Finset.measurable_sum _ fun w _ =>
        hq_m.ennreal_ofReal.mul ((measurable_gd 1).comp (measurable_id.sub measurable_const)).ennreal_ofReal
    rw [← lintegral_const_mul _ hsum_m]
    have hcongr : ∀ y : V n,
        (M : ℝ≥0∞)⁻¹ * ∑ w : Fin M, ENNReal.ofReal (gd (1 + S) y / pY y) *
          ENNReal.ofReal (gd 1 (y - Real.sqrt S • x w)) =
        ENNReal.ofReal (gd (1 + S) y) := by
      intro y
      rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun w _ => (gd_pos zero_lt_one _).le),
        ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_inv_of_pos hMpos,
        mul_comm (ENNReal.ofReal (M : ℝ)⁻¹), mul_assoc,
        ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => (gd_pos zero_lt_one _).le),
        mul_comm _ (M : ℝ)⁻¹, ← ENNReal.ofReal_mul (div_nonneg (gd_pos h1S _).le (hpY_pos _).le)]
      congr 1
      exact div_mul_cancel₀ _ (hpY_pos y).ne'
    simp_rw [hcongr]
    have h1 : ∫⁻ y : V n, ENNReal.ofReal (gd (1 + S) y) = (gam n (1 + S)) Set.univ := by
      rw [gam_eq_withDensity h1S, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [h1, measure_univ]
  -- Compute E[log(gd 1 (Y - √S X) / gd (1+S) Y)] ≤ (n/2) log(1 + S)
  have hlog_gd : ∀ p : Fin M × V n,
      Real.log (gd 1 (Y p - Real.sqrt S • x p.1) / gd (1 + S) (Y p)) =
        (n : ℝ) / 2 * Real.log (1 + S) + nsq (Y p) / (2 * (1 + S)) - nsq p.2 / 2 := by
    intro p
    have hdiff : Y p - Real.sqrt S • x p.1 = p.2 := by dsimp [Y]; abel
    rw [hdiff, Real.log_div (gd_pos zero_lt_one _).ne' (gd_pos h1S _).ne', log_gd_one]
    have hlog1S : Real.log (gd (1 + S) (Y p)) =
        -((n : ℝ) / 2) * Real.log (2 * Real.pi * (1 + S)) - nsq (Y p) / (2 * (1 + S)) := by
      unfold gd
      have hpos : 0 < 2 * Real.pi * (1 + S) := by positivity
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, one_div, Real.log_inv,
        Real.log_sqrt hpos.le, Real.log_exp]
      ring
    rw [hlog1S, Real.log_mul (by positivity : (2 * Real.pi : ℝ) ≠ 0) h1S.ne']
    ring
  -- Pointwise identity: log M + log(awgnPost) = log(gd 1 / gd(1+S)) + log(gd(1+S) / pY)
  have hpt_id : ∀ p : Fin M × V n,
      Real.log (M : ℝ) + Real.log (awgnPost x S p.1 (Y p)) =
        Real.log (gd 1 (Y p - Real.sqrt S • x p.1) / gd (1 + S) (Y p)) +
          Real.log (gd (1 + S) (Y p) / pY (Y p)) := by
    intro p
    unfold awgnPost pY
    have hg1 := gd_pos zero_lt_one (Y p - Real.sqrt S • x p.1)
    have hg2 := gd_pos h1S (Y p)
    have hsum := Finset.sum_pos (fun w' _ => gd_pos zero_lt_one (Y p - Real.sqrt S • x w'))
      Finset.univ_nonempty
    rw [Real.log_div hg1.ne' hsum.ne', Real.log_div hg1.ne' hg2.ne',
      Real.log_div hg2.ne' (mul_pos (inv_pos.mpr hMpos) hsum).ne',
      Real.log_mul (inv_pos.mpr hMpos).ne' hsum.ne', Real.log_inv]
    ring
  -- Integrability of nsq (Y p) and nsq p.2
  have hsq_N : Integrable (fun p : Fin M × V n => nsq p.2) μ :=
    integrable_nsq_gam_one.comp_snd (unif (Fin M))
  have hsq_X : Integrable (fun p : Fin M × V n => nsq (x p.1)) μ := by
    refine Integrable.mono' (integrable_const (n : ℝ))
      ((measurable_nsq.comp ((measurable_of_finite x).comp measurable_fst)).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
    exact hpow p.1
  have hdot_XN : Integrable (fun p : Fin M × V n => dot (x p.1) p.2) μ := by
    refine ((hsq_X.add hsq_N).div_const 2).mono'
      ((measurable_dot.comp (((measurable_of_finite x).comp measurable_fst).prodMk
        measurable_snd)).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]; exact abs_dot_le _ _
  have hsq_Y_eq : ∀ p : Fin M × V n,
      nsq (Y p) = S * nsq (x p.1) + 2 * Real.sqrt S * dot (x p.1) p.2 + nsq p.2 := fun p => by
    dsimp [Y]; rw [nsq_add, nsq_smul, Real.sq_sqrt hS, dot_smul_left]; ring
  have hsq_Y : Integrable (fun p : Fin M × V n => nsq (Y p)) μ := by
    simp_rw [hsq_Y_eq]
    exact ((hsq_X.const_mul S).add (hdot_XN.const_mul (2 * Real.sqrt S))).add hsq_N
  have hgd_int : Integrable (fun p : Fin M × V n =>
      Real.log (gd 1 (Y p - Real.sqrt S • x p.1) / gd (1 + S) (Y p))) μ := by
    simp_rw [hlog_gd]
    exact ((integrable_const _).add (hsq_Y.div_const _)).sub (hsq_N.div_const 2)
  have hpost_int : Integrable (fun p : Fin M × V n => Real.log (awgnPost x S p.1 (Y p))) μ :=
    hPost.integrable_log measurable_fst hYm
  have hratio_int : Integrable (fun p : Fin M × V n => Real.log (gd (1 + S) (Y p) / pY (Y p))) μ := by
    have heq : (fun p : Fin M × V n => Real.log (gd (1 + S) (Y p) / pY (Y p))) =
        fun p => (Real.log (M : ℝ) + Real.log (awgnPost x S p.1 (Y p))) -
          Real.log (gd 1 (Y p - Real.sqrt S • x p.1) / gd (1 + S) (Y p)) := by
      funext p; linarith [hpt_id p]
    rw [heq]
    exact ((integrable_const _).add hpost_int).sub hgd_int
  -- Compute E[nsq Y] ≤ n * (1 + S)
  have hEY : ∫ p : Fin M × V n, nsq (Y p) ∂μ ≤ (n : ℝ) * (1 + S) := by
    simp_rw [hsq_Y_eq]
    have h12 : Integrable (fun p : Fin M × V n =>
        S * nsq (x p.1) + 2 * Real.sqrt S * dot (x p.1) p.2) μ :=
      (hsq_X.const_mul S).add (hdot_XN.const_mul (2 * Real.sqrt S))
    rw [integral_add h12 hsq_N, integral_add (hsq_X.const_mul S) (hdot_XN.const_mul _),
      integral_const_mul, integral_const_mul]
    have hEX : ∫ p : Fin M × V n, nsq (x p.1) ∂μ ≤ (n : ℝ) := by
      calc ∫ p : Fin M × V n, nsq (x p.1) ∂μ
          ≤ ∫ _p : Fin M × V n, (n : ℝ) ∂μ := integral_mono hsq_X (integrable_const _) fun p => hpow p.1
        _ = (n : ℝ) := by simp
    have hEdot : ∫ p : Fin M × V n, dot (x p.1) p.2 ∂μ = 0 := by
      rw [integral_prod _ hdot_XN]
      simp [integral_dot_const_gam_one]
    have hEN : ∫ p : Fin M × V n, nsq p.2 ∂μ = (n : ℝ) := by
      rw [integral_prod _ hsq_N]
      simp [integral_nsq_gam_one]
    rw [hEdot, hEN]
    nlinarith
  have hEN : ∫ p : Fin M × V n, nsq p.2 ∂μ = (n : ℝ) := by
    rw [integral_prod _ hsq_N]
    simp [integral_nsq_gam_one]
  -- Combine everything
  have hsum_int : Real.log (M : ℝ) + ∫ p : Fin M × V n, Real.log (awgnPost x S p.1 (Y p)) ∂μ ≤
      (n : ℝ) / 2 * Real.log (1 + S) := by
    have heq_int : Real.log (M : ℝ) + ∫ p : Fin M × V n, Real.log (awgnPost x S p.1 (Y p)) ∂μ =
        ∫ p : Fin M × V n, Real.log (gd 1 (Y p - Real.sqrt S • x p.1) / gd (1 + S) (Y p)) ∂μ +
          ∫ p : Fin M × V n, Real.log (gd (1 + S) (Y p) / pY (Y p)) ∂μ := by
      rw [← integral_add hgd_int hratio_int]
      simp_rw [← hpt_id]
      rw [integral_add (integrable_const _) hpost_int, integral_const, probReal_univ, one_smul]
    rw [heq_int]
    have hgd_eval : ∫ p : Fin M × V n,
        Real.log (gd 1 (Y p - Real.sqrt S • x p.1) / gd (1 + S) (Y p)) ∂μ ≤
        (n : ℝ) / 2 * Real.log (1 + S) := by
      simp_rw [hlog_gd]
      have h12 : Integrable (fun p : Fin M × V n =>
          (n : ℝ) / 2 * Real.log (1 + S) + nsq (Y p) / (2 * (1 + S))) μ :=
        (integrable_const _).add (hsq_Y.div_const _)
      rw [integral_sub h12 (hsq_N.div_const 2), integral_add (integrable_const _) (hsq_Y.div_const _),
        integral_const, probReal_univ, one_smul, integral_div, integral_div, hEN]
      have hdiv : (∫ p : Fin M × V n, nsq (Y p) ∂μ) / (2 * (1 + S)) ≤ (n : ℝ) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    linarith
  -- Finally relate to mi
  unfold mi
  rw [condEnt_unif_prod M]
  have hmi_le : Real.log (M : ℝ) - condEnt μ Prod.fst Y ≤ (n : ℝ) / 2 * Real.log (1 + S) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hmi_le hn'.le
  calc (1 / (n : ℝ)) * (Real.log (M : ℝ) - condEnt μ Prod.fst Y)
      = (Real.log (M : ℝ) - condEnt μ Prod.fst Y) / (n : ℝ) := by ring
    _ ≤ ((n : ℝ) / 2 * Real.log (1 + S)) / (n : ℝ) := hdiv
    _ = (1 / 2 : ℝ) * Real.log (1 + S) := by field_simp [hn'.ne']

/-! ### Lemma 3 (Pinning): Algebraic & information-theoretic core -/

/-- Bundled pinning inequalities for a code's information quantities, matching **Lemma 3**
of the paper:
given `r := i(X; Y, J) ≥ b - ε` (`ε ≥ 0`), `H_n(J | X)`, `d = exp(-2 H_n(J | X))`, and `k`
satisfying the elementary coupling bounds `d ≤ k ≤ 1` and the Bai–Wu–Özgür auxiliary bound
`b - ε ≤ ½ ln((1 + S12)(V0 - 2 α ρ √k) / (1 - ρ²))`, all parts of Lemma 3 hold. -/
theorem lemma_3_core (p : RelayParams) {ε r hJX d k iXYJ iXJ iXY_J iXZ iXZ_J : ℝ}
    (hε : 0 ≤ ε)
    (hnear : p.b - ε ≤ r)
    (hd_def : d = Real.exp (-2 * hJX))
    (hk_ge_d : d ≤ k)
    (hk_le_one : k ≤ 1)
    (h_bwo : p.b - ε ≤ (1 / 2 : ℝ) * Real.log
      ((1 + p.S12) * (p.V0 - 2 * p.alpha * p.rho * Real.sqrt k) / (1 - p.rho ^ 2)))
    (h_V0_pos : 0 < p.V0 - 2 * p.alpha * p.rho * Real.sqrt k)
    (hr_eq : r = iXYJ)
    (h_chain_Y : iXYJ = iXJ + iXY_J)
    (h_chain_Z : iXZ = iXJ + iXZ_J)
    (h_r_upper : r ≤ (1 / 2 : ℝ) * Real.log (1 + p.S13) + p.c0 - hJX)
    (h_iXJ_upper : iXJ ≤ p.c0 - hJX)
    (h_iXY_J_upper : iXY_J ≤ (1 / 2 : ℝ) * Real.log (1 + p.S13))
    (h_iXZ_upper : iXZ ≤ (1 / 2 : ℝ) * Real.log (1 + p.S12)) :
    (p.dMin ε ≤ d ∧ d ≤ k ∧ k ≤ min 1 (p.kMax ε)) ∧
    ((1 / 2 : ℝ) * Real.log (1 + p.S13) - ε - (1 / 2 : ℝ) * Real.log (p.kMax ε / p.a) ≤ iXY_J ∧
      iXZ_J ≤ p.U0 + ε) := by
  have hd_pos : 0 < d := by rw [hd_def]; exact Real.exp_pos _
  have hk_nonneg : 0 ≤ k := le_trans hd_pos.le hk_ge_d
  have h12 : 0 < 1 + p.S12 := p.one_add_S12_pos
  have h13 : 0 < 1 + p.S13 := p.one_add_S13_pos
  have hrho_pos : 0 < p.rho := p.rho_pos
  have hrho_lt : p.rho < 1 := p.rho_lt_one
  have h1mr2 : 0 < 1 - p.rho ^ 2 := by nlinarith
  have halpha : 0 < p.alpha := p.alpha_pos
  have ha : 0 < p.a := p.a_pos
  -- 1a. d_min(ε) ≤ d
  have hd_ge : p.dMin ε ≤ d := by
    unfold RelayParams.dMin
    rw [hd_def]
    have h1 : -2 * hJX ≥ Real.log p.a - 2 * ε := by
      have hb := p.b_eq_c0_add
      rw [Real.log_mul ha.ne' h13.ne'] at hb
      linarith
    calc p.a * Real.exp (-2 * ε)
        = Real.exp (Real.log p.a) * Real.exp (-2 * ε) := by rw [Real.exp_log ha]
      _ = Real.exp (Real.log p.a - 2 * ε) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-2 * hJX) := Real.exp_le_exp.mpr h1
  -- 1b. k ≤ k_max(ε)
  have hk_le_kMax : k ≤ p.kMax ε := by
    have h2b : 2 * (p.b - ε) ≤
        Real.log ((1 + p.S12) * (p.V0 - 2 * p.alpha * p.rho * Real.sqrt k) / (1 - p.rho ^ 2)) := by
      linarith
    have harg_pos : 0 < (1 + p.S12) * (p.V0 - 2 * p.alpha * p.rho * Real.sqrt k) / (1 - p.rho ^ 2) :=
      div_pos (mul_pos h12 h_V0_pos) h1mr2
    have hexp : Real.exp (2 * (p.b - ε)) ≤
        (1 + p.S12) * (p.V0 - 2 * p.alpha * p.rho * Real.sqrt k) / (1 - p.rho ^ 2) := by
      have h1 := Real.exp_le_exp.mpr h2b
      rwa [Real.exp_log harg_pos] at h1
    have hmul : Real.exp (2 * (p.b - ε)) * (1 - p.rho ^ 2) / (1 + p.S12) ≤
        p.V0 - 2 * p.alpha * p.rho * Real.sqrt k := by
      rw [div_le_iff₀ h12]
      have h1 := (le_div_iff₀ h1mr2).mp hexp
      linarith
    have hsqrt_le : Real.sqrt k ≤ p.sqrtKMax ε := by
      unfold RelayParams.sqrtKMax
      rw [le_div_iff₀ (by positivity : 0 < 2 * p.alpha * p.rho)]
      linarith
    unfold RelayParams.kMax
    have hsqrt_nn : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
    have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk_nonneg
    nlinarith
  -- 2a. i(X; Y | J) ≥ ½ ln(1 + S13) - ε - ½ ln(k_max(ε)/a)
  have hkMax_pos : 0 < p.kMax ε := lt_of_lt_of_le (p.dMin_pos ε) (le_trans hd_ge (le_trans hk_ge_d hk_le_kMax))
  have hiXJ_le : iXJ ≤ p.c0 + (1 / 2 : ℝ) * Real.log (p.kMax ε) := by
    have hlogd : -hJX = (1 / 2 : ℝ) * Real.log d := by
      rw [hd_def, Real.log_exp]; ring
    have hlog_le : Real.log d ≤ Real.log (p.kMax ε) :=
      Real.log_le_log hd_pos (le_trans hk_ge_d hk_le_kMax)
    linarith
  have hiXY_J_ge : (1 / 2 : ℝ) * Real.log (1 + p.S13) - ε -
      (1 / 2 : ℝ) * Real.log (p.kMax ε / p.a) ≤ iXY_J := by
    have hb := p.b_eq_c0_add
    rw [Real.log_mul ha.ne' h13.ne'] at hb
    rw [Real.log_div hkMax_pos.ne' ha.ne']
    linarith
  -- 2b. i(X; Z | J) ≤ U0 + ε
  have hiXZ_J_le : iXZ_J ≤ p.U0 + ε := by
    have hb := p.b_eq_c0_add
    rw [Real.log_mul ha.ne' h13.ne'] at hb
    have hU0 : p.U0 = (1 / 2 : ℝ) * Real.log (1 + p.S12) - p.c0 - (1 / 2 : ℝ) * Real.log p.a := by
      unfold RelayParams.U0 RelayParams.c0
      rw [Real.log_div h12.ne' (mul_pos ha p.one_add_S23_pos).ne',
        Real.log_mul ha.ne' p.one_add_S23_pos.ne']
      ring
    linarith
  exact ⟨⟨hd_ge, hk_ge_d, le_min hk_le_one hk_le_kMax⟩, ⟨hiXY_J_ge, hiXZ_J_le⟩⟩

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
