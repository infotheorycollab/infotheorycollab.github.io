import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.Barrier

/-!
# Theorem 7: duality and the exact value of the genie-mixture linear program
-/

noncomputable section
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate.Barrier

open MeasureTheory Real Set

/-- Indicator of `(g, 1]`. -/
def ind (g t : ℝ) : ℝ := if t ∈ Ioc g 1 then 1 else 0

/-- The dual witness `ψ* = 1 - 1_{(g,1]}`. -/
def psi (g t : ℝ) : ℝ := 1 - ind g t

lemma below_clp {g a t : ℝ} (g1 : g < 1) : below a t * ind g t = below (clp g a) t - below g t := by
  unfold below ind clp
  by_cases h1 : t ≤ g
  · have a1 : t ≤ min 1 (max g a) := le_min (h1.trans g1.le) (h1.trans (le_max_left _ _))
    simp [h1, a1, not_lt.mpr h1]
  · by_cases h2 : t ≤ 1
    · by_cases h3 : t ≤ a
      · have a1 : t ≤ min 1 (max g a) := le_min h2 (h3.trans (le_max_right _ _))
        simp [h1, h2, h3, a1, not_le.mp h1]
      · have a1 : ¬ t ≤ min 1 (max g a) := by
          rw [le_min_iff, le_max_iff]; tauto
        simp [h1, h3, a1]
    · have a1 : ¬ t ≤ min 1 (max g a) := by rw [le_min_iff]; tauto
      simp [h1, h2, a1]

lemma ind_eq {g t : ℝ} (g1 : g < 1) : ind g t = below 1 t - below g t := by
  unfold below ind
  by_cases h1 : t ≤ g
  · simp [h1, h1.trans g1.le, not_lt.mpr h1]
  · by_cases h2 : t ≤ 1 <;> simp [h1, h2, not_le.mp h1]

lemma genie_facts (ω : Idx) : 0 < dd ω ∧ 0 < ee ω ∧ 0 < sg ω ∧ ee ω ≤ 1 ∧ ee ω ≤ sg ω ∧
    (∀ p, ω = Sum.inl p → ee ω * dd ω ≤ sg ω ∧
      4 * dd ω * ee ω = 4 * sg ω - (1 + sg ω - dd ω) ^ 2) := by
  rcases ω with ⟨⟨s, hs⟩, ⟨r, hr⟩⟩ | u
  · have hs : 0 < s := hs
    have r1 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have d0 : 0 < 1 + s ^ 2 - 2 * r * s := by nlinarith [sq_nonneg (s - r)]
    have s2 : 0 < s ^ 2 := by positivity
    have e : s ^ 2 * (1 - r ^ 2) / (1 + s ^ 2 - 2 * r * s) * (1 + s ^ 2 - 2 * r * s) =
      s ^ 2 * (1 - r ^ 2) := div_mul_cancel₀ _ d0.ne'
    refine ⟨d0, div_pos (mul_pos s2 r1) d0, s2, ?_, ?_, fun p _ => ⟨?_, ?_⟩⟩
    · change s ^ 2 * (1 - r ^ 2) / (1 + s ^ 2 - 2 * r * s) ≤ 1
      rw [div_le_one d0]; nlinarith [sq_nonneg (1 - r * s)]
    · change s ^ 2 * (1 - r ^ 2) / (1 + s ^ 2 - 2 * r * s) ≤ s ^ 2
      rw [div_le_iff₀ d0]; nlinarith [mul_nonneg s2.le (sq_nonneg (s - r))]
    · change s ^ 2 * (1 - r ^ 2) / (1 + s ^ 2 - 2 * r * s) * (1 + s ^ 2 - 2 * r * s) ≤ s ^ 2
      rw [e]; nlinarith [mul_nonneg s2.le (sq_nonneg r)]
    · change 4 * (1 + s ^ 2 - 2 * r * s) * (s ^ 2 * (1 - r ^ 2) / (1 + s ^ 2 - 2 * r * s)) = _
      have : 4 * (1 + s ^ 2 - 2 * r * s) * (s ^ 2 * (1 - r ^ 2) / (1 + s ^ 2 - 2 * r * s)) =
        4 * (s ^ 2 * (1 - r ^ 2)) := by linear_combination 4 * e
      rw [this]
      change _ = 4 * s ^ 2 - (1 + s ^ 2 - (1 + s ^ 2 - 2 * r * s)) ^ 2
      ring
  · refine ⟨one_pos, one_pos, one_pos, le_rfl, le_rfl, fun p h => by cases h⟩

lemma dd_meas : Measurable dd := by
  unfold dd; refine Measurable.sumElim ?_ measurable_const; fun_prop

lemma sg_meas : Measurable sg := by
  unfold sg; refine Measurable.sumElim ?_ measurable_const; fun_prop

lemma ee_meas : Measurable ee := by
  unfold ee
  have h1 : Measurable fun p : Ioi (0 : ℝ) × Ioo (-1 : ℝ) 1 =>
    (p.1 : ℝ) ^ 2 * (1 - (p.2 : ℝ) ^ 2) := by fun_prop
  have h2 : Measurable fun p : Ioi (0 : ℝ) × Ioo (-1 : ℝ) 1 =>
    1 + (p.1 : ℝ) ^ 2 - 2 * p.2 * p.1 := by fun_prop
  exact Measurable.sumElim (h1.div h2) measurable_const

/-- `1` on genies and `0` on DPI. -/
def flag : Idx → ℝ := Sum.elim (fun _ => 1) fun _ => 0

lemma flag_meas : Measurable flag := Measurable.sumElim measurable_const measurable_const

lemma ker_eq (g : ℝ) (ω : Idx) (t : ℝ) : ker g ω t =
    flag ω * ((below (g * dd ω) t - below 1 t) + (below (sg ω) t - below (ee ω) t)) -
      (1 - flag ω) * ind g t := by
  rcases ω with p | u
  · simp only [ker, flag, Sum.elim_inl]; ring
  · simp [ker, flag, ind]

lemma ind_meas (g : ℝ) : Measurable (ind g) :=
  Measurable.ite measurableSet_Ioc measurable_const measurable_const

lemma ker_meas (g : ℝ) : Measurable fun p : Idx × ℝ => ker g p.1 p.2 := by
  simp_rw [ker_eq]
  have b (f : Idx → ℝ) (hf : Measurable f) : Measurable fun p : Idx × ℝ => below (f p.1) p.2 :=
    below_meas.comp ((hf.comp measurable_fst).prodMk measurable_snd)
  have b1 := b _ (dd_meas.const_mul g)
  have b2 := b _ sg_meas
  have b3 := b _ ee_meas
  have b4 := b (fun _ => 1) measurable_const
  have b5 : Measurable fun p : Idx × ℝ => flag p.1 := flag_meas.comp measurable_fst
  have b6 : Measurable fun p : Idx × ℝ => ind g p.2 := (ind_meas g).comp measurable_snd
  exact (b5.mul ((b1.sub b4).add (b2.sub b3))).sub ((measurable_const.sub b5).mul b6)

/-- Scale integrals of the kernels, plain and against the dual witness. -/
lemma ker_integrals {g : ℝ} (g0 : 0 < g) (g1 : g < 1) (ω : Idx) :
    IntegrableOn (fun t => ker g ω t / t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), ‖ker g ω t / t‖ ≤ |log g| + (|log (dd ω)| + log (sg ω / ee ω)) ∧
    (∀ p, ω = Sum.inl p → ∫ t in Ioi (0 : ℝ), ker g ω t * psi g t / t =
      log (g * dd ω) + log (sg ω / ee ω) - log (clp g (g * dd ω)) -
        log (clp g (sg ω) / clp g (ee ω))) ∧
    (ω = Sum.inr () → ∫ t in Ioi (0 : ℝ), ker g ω t * psi g t / t = 0) := by
  obtain ⟨d0, e0, s0, -, es, -⟩ := genie_facts ω
  have gd0 : 0 < g * dd ω := mul_pos g0 d0
  have le0 : 0 ≤ log (sg ω / ee ω) := log_nonneg ((one_le_div e0).mpr es)
  have cp (x : ℝ) : 0 < clp g x := lt_min one_pos (g0.trans_le (le_max_left _ _))
  rcases ω with p | u
  · obtain ⟨i1, v1, a1⟩ := below_diff gd0 one_pos
    obtain ⟨i2, v2, a2⟩ := below_diff s0 e0
    obtain ⟨i3, v3, -⟩ := below_diff (cp (g * dd (Sum.inl p))) (cp 1)
    obtain ⟨i4, v4, -⟩ := below_diff (cp (sg (Sum.inl p))) (cp (ee (Sum.inl p)))
    have e (t : ℝ) : ker g (Sum.inl p) t / t =
        (below (g * dd (Sum.inl p)) t - below 1 t) / t +
        (below (sg (Sum.inl p)) t - below (ee (Sum.inl p)) t) / t := by
      rw [ker_eq]; simp only [flag, Sum.elim_inl]; ring
    refine ⟨(i1.add i2).congr (ae_of_all _ fun t => (e t).symm), ?_, fun _ _ => ?_,
      fun h => by cases h⟩
    · have : ∫ t in Ioi (0 : ℝ), ‖ker g (Sum.inl p) t / t‖ ≤
          |log (g * dd (Sum.inl p) / 1)| + |log (sg (Sum.inl p) / ee (Sum.inl p))| := by
        rw [← a1, ← a2, ← integral_add i1.abs i2.abs]
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (i1.abs.add i2.abs)
          (ae_of_all _ fun t => ?_)
        simp only [Pi.add_apply]
        rw [e t, norm_eq_abs]
        exact abs_add_le _ _
      rw [div_one, log_mul g0.ne' d0.ne', abs_of_nonneg le0] at this
      linarith [abs_add_le (log g) (log (dd (Sum.inl p)))]
    · have f (t : ℝ) : ker g (Sum.inl p) t * psi g t / t =
          ((below (g * dd (Sum.inl p)) t - below 1 t) / t +
          (below (sg (Sum.inl p)) t - below (ee (Sum.inl p)) t) / t) -
          ((below (clp g (g * dd (Sum.inl p))) t - below (clp g 1) t) / t +
          (below (clp g (sg (Sum.inl p))) t - below (clp g (ee (Sum.inl p))) t) / t) := by
        have q1 := below_clp (a := g * dd (Sum.inl p)) (t := t) g1
        have q2 := below_clp (a := 1) (t := t) g1
        have q3 := below_clp (a := sg (Sum.inl p)) (t := t) g1
        have q4 := below_clp (a := ee (Sum.inl p)) (t := t) g1
        rw [ker_eq, psi]
        simp only [flag, Sum.elim_inl]
        linear_combination (-(1 / t)) * (q1 - q2 + q3 - q4)
      simp_rw [f]
      have i12 : IntegrableOn (fun t => (below (g * dd (Sum.inl p)) t - below 1 t) / t +
          (below (sg (Sum.inl p)) t - below (ee (Sum.inl p)) t) / t) (Ioi 0) := i1.add i2
      have i34 : IntegrableOn (fun t =>
          (below (clp g (g * dd (Sum.inl p))) t - below (clp g 1) t) / t +
          (below (clp g (sg (Sum.inl p))) t - below (clp g (ee (Sum.inl p))) t) / t) (Ioi 0) :=
        i3.add i4
      rw [integral_sub i12 i34, integral_add i1 i2, integral_add i3 i4,
        v1, v2, v3, v4, clp_high g1.le le_rfl]
      simp only [div_one]
      ring
  · obtain ⟨i1, v1, a1⟩ := below_diff one_pos g0
    have e (t : ℝ) : ker g (Sum.inr u) t / t = -((below 1 t - below g t) / t) := by
      rw [ker_eq, ind_eq g1]; simp only [flag, Sum.elim_inr]; ring
    refine ⟨i1.neg.congr (ae_of_all _ fun t => (e t).symm), ?_, fun p h => (by cases h), fun _ => ?_⟩
    · simp_rw [e, norm_neg, norm_eq_abs]
      rw [a1, one_div, log_inv, abs_neg]
      linarith [abs_nonneg (log (dd (Sum.inr u)))]
    · have f (t : ℝ) : ker g (Sum.inr u) t * psi g t / t = 0 := by
        rw [ker_eq, psi]
        simp only [flag, Sum.elim_inr, ind]
        split_ifs <;> simp
      simp_rw [f]; simp

/-- Dual feasibility: every genie has dual value at least `½ log₂(1/g)`. -/
lemma dual_value {g : ℝ} (h45 : 4 / 5 < g) (g1 : g < 1) (hb : 0 ≤ 4 * g ^ 3 - 4 * g + 1) (ω : Idx) :
    1 / 2 * log2 (1 / g) ≤ -(1 / 2) * log2 (g * dd ω) +
      1 / (2 * log 2) * ∫ t in Ioi (0 : ℝ), ker g ω t * psi g t / t := by
  have g0 : 0 < g := by linarith
  have l2 : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨d0, e0, s0, e1, es, k⟩ := genie_facts ω
  have cp (x : ℝ) : 0 < clp g x := lt_min one_pos (g0.trans_le (le_max_left _ _))
  obtain ⟨-, -, v1, v2⟩ := ker_integrals g0 g1 ω
  rcases ω with p | u
  · obtain ⟨k1, k2⟩ := k p rfl
    rw [v1 p rfl]
    have f := dual_feasible h45 g1 hb s0 d0 e0 e1 es k1 k2
    have l := log_le_log (mul_pos (mul_pos e0 (cp _)) (cp _)) f
    rw [log_mul (mul_pos e0 (cp _)).ne' (cp _).ne', log_mul e0.ne' (cp _).ne',
      log_mul (mul_pos g0 s0).ne' (cp _).ne', log_mul g0.ne' s0.ne'] at l
    rw [log_div s0.ne' e0.ne', log_div (cp _).ne' (cp _).ne', one_div g]
    simp only [log2, log_inv]
    have : 0 ≤ 1 / (2 * log 2) := by positivity
    have := mul_le_mul_of_nonneg_left l this
    have e1 (x : ℝ) : 1 / 2 * (x / log 2) = 1 / (2 * log 2) * x := by field_simp
    have e2 (x : ℝ) : -(1 / 2) * (x / log 2) = -(1 / (2 * log 2) * x) := by field_simp
    rw [e1, e2]
    nlinarith
  · rw [v2 rfl]
    simp only [dd, Sum.elim_inr, log2, mul_one, one_div g, log_inv, mul_zero, neg_div]
    linarith

/-- Weak duality for every integrable mixture. -/
lemma objective_ge {g : ℝ} (h45 : 4 / 5 < g) (g1 : g < 1) (hb : 0 ≤ 4 * g ^ 3 - 4 * g + 1)
    {μ : Measure Idx} (hμ : Mix μ) : 1 / 2 * log2 (1 / g) ≤ objective g μ := by
  obtain ⟨hp, hi⟩ := hμ
  have g0 : 0 < g := by linarith
  have l2 : 0 < log 2 := log_pos (by norm_num)
  set τ := volume.restrict (Ioi (0 : ℝ)) with hτ
  have m1 : Measurable fun p : Idx × ℝ => ker g p.1 p.2 / p.2 := (ker_meas g).div measurable_snd
  have psm : Measurable (psi g) := measurable_const.sub (ind_meas g)
  have ps0 (t : ℝ) : 0 ≤ psi g t ∧ psi g t ≤ 1 := by
    unfold psi ind; split_ifs <;> norm_num
  have I1 : Integrable (fun p : Idx × ℝ => ker g p.1 p.2 / p.2) (μ.prod τ) := by
    rw [integrable_prod_iff m1.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun ω => (ker_integrals g0 g1 ω).1, ?_⟩
    refine Integrable.mono' ((integrable_const |log g|).add hi)
      m1.aestronglyMeasurable.norm.integral_prod_right' (ae_of_all _ fun ω => ?_)
    rw [norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (ker_integrals g0 g1 ω).2.1
  have I2 : Integrable (fun p : Idx × ℝ => ker g p.1 p.2 * psi g p.2 / p.2) (μ.prod τ) := by
    refine Integrable.mono I1 (((ker_meas g).mul (psm.comp measurable_snd)).div
      measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [show ker g p.1 p.2 * psi g p.2 / p.2 = ker g p.1 p.2 / p.2 * psi g p.2 by ring, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [norm_of_nonneg (ps0 _).1]; exact (ps0 _).2
  have A : Integrable (fun ω => -(1 / 2) * log2 (g * dd ω)) μ := by
    have : Integrable (fun ω => log (dd ω)) μ := by
      refine Integrable.mono' hi dd_meas.log.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      obtain ⟨-, e0, -, -, es, -⟩ := genie_facts ω
      rw [norm_eq_abs]
      linarith [log_nonneg ((one_le_div e0).mpr es)]
    refine (((integrable_const (log g)).add this).const_mul (-(1 / 2) / log 2)).congr
      (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, log2]
    rw [log_mul g0.ne' (genie_facts ω).1.ne']; ring
  have swap : ∫ t, ∫ ω, ker g ω t * psi g t / t ∂μ ∂τ = ∫ ω, ∫ t, ker g ω t * psi g t / t ∂τ ∂μ :=
    (integral_integral_swap I2).symm
  have M : ∫ t, ∫ ω, ker g ω t * psi g t / t ∂μ ∂τ ≤ ∫ t, max (∫ ω, ker g ω t ∂μ) 0 / t ∂τ := by
    refine integral_mono_ae I2.integral_prod_right ?_ ?_
    · refine Integrable.mono' I1.norm.integral_prod_right ?_ ?_
      · have : StronglyMeasurable fun t => ∫ ω, ker g ω t ∂μ :=
          (ker_meas g).stronglyMeasurable.integral_prod_left'
        exact ((this.measurable.max measurable_const).div measurable_id).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
        have ht : 0 < t := ht
        rw [norm_of_nonneg (div_nonneg (le_max_right _ _) ht.le)]
        have e : ∫ ω, ‖ker g ω t / t‖ ∂μ = (∫ ω, ‖ker g ω t‖ ∂μ) / t := by
          rw [← integral_div]
          simp_rw [norm_div, norm_of_nonneg ht.le]
        rw [e]
        refine div_le_div_of_nonneg_right (max_le ?_ (integral_nonneg fun _ => norm_nonneg _)) ht.le
        exact (le_abs_self _).trans (norm_integral_le_integral_norm _)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
      have ht : 0 < t := ht
      simp only
      rw [integral_div, integral_mul_const]
      refine div_le_div_of_nonneg_right ?_ ht.le
      rcases le_total 0 (∫ ω, ker g ω t ∂μ) with h | h
      · rw [max_eq_left h]; exact mul_le_of_le_one_right h (ps0 t).2
      · rw [max_eq_right h]; exact mul_nonpos_of_nonpos_of_nonneg h (ps0 t).1
  have W := I2.integral_prod_left
  have low : 1 / 2 * log2 (1 / g) ≤ ∫ ω, (-(1 / 2) * log2 (g * dd ω) +
      1 / (2 * log 2) * ∫ t, ker g ω t * psi g t / t ∂τ) ∂μ := by
    have := integral_mono (μ := μ) (integrable_const (1 / 2 * log2 (1 / g)))
      (A.add (W.const_mul (1 / (2 * log 2)))) (dual_value h45 g1 hb)
    simpa using this
  rw [integral_add A (W.const_mul _), integral_const_mul (1 / (2 * log 2))] at low
  unfold objective
  have := mul_le_mul_of_nonneg_left (swap ▸ M) (show 0 ≤ 1 / (2 * log 2) by positivity)
  linarith

lemma dirac_int (f : Idx → ℝ) (hf : Measurable f) :
    ∫ ω, f ω ∂(Measure.dirac (Sum.inr () : Idx)) = f (Sum.inr ()) :=
  integral_dirac' f _ hf.stronglyMeasurable

lemma mix_dirac : Mix (Measure.dirac (Sum.inr () : Idx)) := by
  have m0 : Measurable fun ω : Idx => |log (dd ω)| := continuous_abs.measurable.comp dd_meas.log
  have m1 : Measurable fun ω : Idx => |log (dd ω)| + log (sg ω / ee ω) :=
    m0.add (sg_meas.div ee_meas).log
  exact ⟨inferInstance, integrable_dirac' m1.stronglyMeasurable enorm_lt_top⟩

lemma ker_inr (g t : ℝ) : max (ker g (Sum.inr ()) t) 0 / t = 0 := by
  have : max (ker g (Sum.inr ()) t) 0 = 0 := by
    simp only [ker, Sum.elim_inr]
    split_ifs <;> simp
  rw [this, zero_div]

lemma dpi_cost (g : ℝ) : ∫ ω, -(1 / 2) * log2 (g * dd ω) ∂(Measure.dirac (Sum.inr () : Idx)) =
    1 / 2 * log2 (1 / g) := by
  have m2 : Measurable fun ω => -(1 / 2) * log2 (g * dd ω) := by
    unfold log2; exact ((dd_meas.const_mul g).log.div_const _).const_mul _
  rw [dirac_int _ m2]
  have : dd (Sum.inr ()) = 1 := rfl
  rw [this, mul_one, one_div g, log2, log2, log_inv]
  ring

lemma dpi_ker (g t : ℝ) :
    max (∫ ω, ker g ω t ∂(Measure.dirac (Sum.inr () : Idx))) 0 / t = 0 := by
  have pm : Measurable fun ω : Idx => (ω, t) := measurable_prodMk_right
  have m3 : Measurable fun ω : Idx => ker g ω t := by
    have h : Measurable ((fun p : Idx × ℝ => ker g p.1 p.2) ∘ fun ω : Idx => (ω, t)) :=
      (ker_meas g).comp pm
    exact h
  rw [dirac_int _ m3]
  exact ker_inr g t

lemma objective_of {g c : ℝ} {μ : Measure Idx} (h₁ : ∫ ω, -(1 / 2) * log2 (g * dd ω) ∂μ = c)
    (h₂ : ∀ t : ℝ, max (∫ ω, ker g ω t ∂μ) 0 / t = 0) : objective g μ = c := by
  unfold objective
  rw [h₁]
  simp only [h₂, integral_zero, mul_zero, add_zero]

/-- The point mass on DPI attains `½ log₂(1/g)`. -/
lemma objective_dpi (g : ℝ) :
    objective g (Measure.dirac (Sum.inr () : Idx)) = 1 / 2 * log2 (1 / g) :=
  objective_of (dpi_cost g) (dpi_ker g)

/-- **Theorem 7.**  `g_bar` is the root of `4g³ - 4g + 1` in `(1/2, 1)`; on `[g_bar, 1)` the
infimum over all integrable genie mixtures is attained by DPI and equals `½ log₂(1/g)`. -/
theorem thm_barrier : ∃ gbar ∈ Ioo (0.8375654352 : ℝ) 0.8375654354,
    (∀ x ∈ Ioo (1 / 2 : ℝ) 1, 4 * x ^ 3 - 4 * x + 1 = 0 ↔ x = gbar) ∧
    ∀ g ∈ Ico gbar 1, IsLeast (objective g '' {μ | Mix μ}) (1 / 2 * log2 (1 / g)) ∧
      LPbase g = 1 / 2 * log2 (1 / g) := by
  let f : ℝ → ℝ := fun x => 4 * x ^ 3 - 4 * x + 1
  have fc : Continuous f := by fun_prop
  obtain ⟨r, hr, fr⟩ := intermediate_value_Ioo (show (0.8375654352 : ℝ) ≤ 0.8375654354 by norm_num)
    fc.continuousOn (show (0 : ℝ) ∈ Ioo (f 0.8375654352) (f 0.8375654354) from by
      constructor <;> norm_num [f])
  have fr : 4 * r ^ 3 - 4 * r + 1 = 0 := fr
  have r0 := hr.1
  have r1 := hr.2
  have nn (g : ℝ) (h : r ≤ g) : 0 ≤ 4 * g ^ 3 - 4 * g + 1 := by
    have : 0 ≤ (g - r) * (g ^ 2 + g * r + r ^ 2 - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  refine ⟨r, hr, fun x hx => ⟨fun h => ?_, fun h => h ▸ fr⟩, fun g hg => ?_⟩
  · have : (x - r) * (x ^ 2 + x * r + r ^ 2 - 1) = 0 := by linarith [h, fr]
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · nlinarith [hx.1]
  · have h45 : 4 / 5 < g := by have := hg.1; norm_num at r0; linarith
    have L : IsLeast (objective g '' {μ | Mix μ}) (1 / 2 * log2 (1 / g)) :=
      ⟨⟨Measure.dirac (Sum.inr () : Idx), mix_dirac, objective_dpi g⟩, by
        rintro _ ⟨μ, hμ, rfl⟩; exact objective_ge h45 hg.2 (nn g hg.1) hμ⟩
    exact ⟨L, L.csInf_eq⟩

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate.Barrier
end
