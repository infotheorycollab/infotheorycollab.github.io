import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Reference

/-! # Proposition 1: the exact variational identity, existence of an optimal prior, and the
optimality conditions derived from it -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Interval

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

lemma mem_range_succ' {n s : ℕ} : s ∈ Finset.range (n + 1) ↔ s ≤ n := by simp [Nat.lt_succ_iff]

/-! ### Outputs -/

lemma integrable_binW {ν : Measure ℝ} (h : IsInput ν) (n s : ℕ) :
    Integrable (fun p => binW n p s) ν := h.integrable (continuous_binW n s).continuousOn

lemma out_nonneg {ν : Measure ℝ} (h : IsInput ν) (n s : ℕ) : 0 ≤ out n ν s :=
  integral_nonneg_of_ae (h.ae_mem.mono fun p hp => binW_nonneg hp.1 hp.2 s)

lemma out_smul (n : ℕ) (ν : Measure ℝ) {t : ℝ} (ht : 0 ≤ t) (s : ℕ) :
    out n (ENNReal.ofReal t • ν) s = t * out n ν s := by
  unfold out; rw [integral_smul_measure, ENNReal.toReal_ofReal ht, smul_eq_mul]

lemma out_sum {ν : Measure ℝ} (h : IsInput ν) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), out n ν s = ν.real univ := by
  unfold out
  rw [← integral_finsetSum _ fun s _ => integrable_binW h n s]
  simp [binW_sum]

lemma continuous_mul_log_div {b : ℝ} (hb : 0 < b) : Continuous fun a : ℝ => a * Real.log (a / b) := by
  have : (fun a : ℝ => a * Real.log (a / b)) = fun a => a * Real.log a - a * Real.log b := by
    ext a
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [Real.log_div ha hb.ne']; ring
  rw [this]
  have := Real.continuous_mul_log
  fun_prop

/-- `I_n(π) = -∫ R_n dπ - ∑_s Q_π(s) ln(Q_π(s)/v_{n,s})`. -/
theorem mi_eq {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsPrior π) :
    mi n π = -∫ p, RR n p ∂π -
      ∑ s ∈ Finset.range (n + 1), out n π s * Real.log (out n π s / vv n s) := by
  have hi := h.isInput
  have hint : ∀ s ∈ Finset.range (n + 1),
      Integrable (fun p => binW n p s * Real.log (binW n p s / vv n s)) π := fun s hs =>
    hi.integrable (((continuous_mul_log_div (vv_pos (mem_range_succ'.1 hs))).comp
      (continuous_binW n s)).continuousOn)
  have h1 : ∫ p, RR n p ∂π =
      -∑ s ∈ Finset.range (n + 1), ∫ p, binW n p s * Real.log (binW n p s / vv n s) ∂π := by
    rw [← integral_finsetSum _ hint, ← integral_neg]
    refine integral_congr_ae (hi.ae_mem.mono fun p hp => ?_)
    simp only [sum_log_reference n hn hp.1 hp.2, neg_neg]
  have key : ∀ s ∈ Finset.range (n + 1),
      (fun p => binW n p s * Real.log (binW n p s / out n π s)) =ᵐ[π]
        fun p => binW n p s * Real.log (binW n p s / vv n s) -
          binW n p s * Real.log (out n π s / vv n s) := by
    intro s hs
    have hv := vv_pos (mem_range_succ'.1 hs)
    rcases (out_nonneg hi n s).eq_or_lt with h0 | h0
    · have := (integral_eq_zero_iff_of_nonneg_ae
        (hi.ae_mem.mono fun p hp => binW_nonneg hp.1 hp.2 s) (integrable_binW hi n s)).1 h0.symm
      filter_upwards [this] with p hp
      simp only [Pi.zero_apply] at hp
      simp [hp]
    · refine Eventually.of_forall fun p => ?_
      simp only
      rcases eq_or_ne (binW n p s) 0 with hw | hw
      · simp [hw]
      · rw [Real.log_div hw h0.ne', Real.log_div hw hv.ne', Real.log_div h0.ne' hv.ne']; ring
  have hint2 : ∀ s ∈ Finset.range (n + 1),
      Integrable (fun p => binW n p s * Real.log (binW n p s / out n π s)) π := fun s hs =>
    ((hint s hs).sub ((integrable_binW hi n s).mul_const _)).congr (key s hs).symm
  unfold mi kl
  rw [integral_finsetSum _ hint2, h1, neg_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [integral_congr_ae (key s hs), integral_sub (hint s hs)
    ((integrable_binW hi n s).mul_const _), integral_mul_const]
  rfl

/-- **Proposition 1, identity**: `F_n(tπ) = Z_n + t (ln t - 1 - I_n(π))`. -/
theorem Fn_scale {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsPrior π) {t : ℝ} (ht : 0 ≤ t) :
    Fn n (ENNReal.ofReal t • π) = ZZ n + t * (Real.log t - 1 - mi n π) := by
  have hi := h.isInput
  have hp := h.prob
  have hsum : ∑ s ∈ Finset.range (n + 1), out n π s = 1 := by rw [out_sum hi]; simp
  have key : ∀ s ∈ Finset.range (n + 1), Hent (out n (ENNReal.ofReal t • π) s) (vv n s) =
      t * Real.log t * out n π s + t * (out n π s * Real.log (out n π s / vv n s))
        - t * out n π s + vv n s := by
    intro s hs
    have hv := vv_pos (mem_range_succ'.1 hs)
    rw [out_smul n π ht]
    unfold Hent
    rcases ht.eq_or_lt with rfl | ht
    · simp
    rcases (out_nonneg hi n s).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [mul_div_assoc, Real.log_mul ht.ne' (by positivity)]; ring
  unfold Fn
  rw [Finset.sum_congr rfl key, integral_smul_measure, ENNReal.toReal_ofReal ht, smul_eq_mul,
    mi_eq hn h]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  unfold ZZ; ring

lemma Fn_nonneg {n : ℕ} {ν : Measure ℝ} (h : IsInput ν) : 0 ≤ Fn n ν := by
  refine add_nonneg (Finset.sum_nonneg fun s hs => Hent_nonneg (out_nonneg h n s)
    (vv_pos (mem_range_succ'.1 hs))) (integral_nonneg_of_ae
      (h.ae_mem.mono fun p hp => RR_nonneg n hp.1 hp.2))

lemma IsPrior.smul_isInput {π : Measure ℝ} (h : IsPrior π) (t : ℝ) :
    IsInput (ENNReal.ofReal t • π) := by
  have := h.prob
  exact ⟨by constructor; simp, by simp [h.supp]⟩

/-- **Lemma 1(c)**, for each prior: `e^{I_n(π)} ≤ Z_n`. -/
lemma exp_mi_le {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsPrior π) :
    Real.exp (mi n π) ≤ ZZ n := by
  have h1 := Fn_nonneg (n := n) (h.smul_isInput (Real.exp (mi n π)))
  rw [Fn_scale hn h (Real.exp_pos _).le, Real.log_exp] at h1
  linarith

lemma isPrior_dirac {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : IsPrior (Measure.dirac p) :=
  ⟨inferInstance, by rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; simp [hp.1, hp.2]⟩

lemma bddAbove_mi {n : ℕ} (hn : 1 ≤ n) :
    BddAbove {I : ℝ | ∃ π : Measure ℝ, IsPrior π ∧ I = mi n π} := by
  refine ⟨Real.log (ZZ n), ?_⟩
  rintro _ ⟨π, h, rfl⟩
  exact (Real.le_log_iff_exp_le (ZZ_pos n)).2 (exp_mi_le hn h)

lemma mi_le_Cap {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsPrior π) : mi n π ≤ Cap n :=
  le_csSup (bddAbove_mi hn) ⟨π, h, rfl⟩

/-- **Lemma 1(c)**: `C_n ≤ ln Z_n`. -/
theorem Cap_le_log_ZZ {n : ℕ} (hn : 1 ≤ n) : Cap n ≤ Real.log (ZZ n) := by
  apply csSup_le
  · exact ⟨_, Measure.dirac 0, isPrior_dirac (by simp), rfl⟩
  · rintro _ ⟨π, h, rfl⟩
    exact (Real.le_log_iff_exp_le (ZZ_pos n)).2 (exp_mi_le hn h)

/-! ### Existence of a maximizer -/

/-- The capacity is attained. -/
theorem exists_isCapAch {n : ℕ} (hn : 1 ≤ n) : ∃ π : Measure ℝ, IsCapAch n π := by
  let I01 := Icc (0 : ℝ) 1
  have hmeas : Measurable (Subtype.val : I01 → ℝ) := measurable_subtype_coe
  let Φ : ProbabilityMeasure I01 → Measure ℝ := fun P => (P : Measure I01).map Subtype.val
  have hΦ : ∀ P, IsPrior (Φ P) := fun P =>
    ⟨(Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance, by
      simp only [Φ]
      rw [Measure.map_apply hmeas measurableSet_Icc.compl]
      convert measure_empty (μ := (P : Measure I01))
      ext x; simpa using x.2⟩
  have hint : ∀ f : ℝ → ℝ, ContinuousOn f I01 →
      Continuous fun P : ProbabilityMeasure I01 => ∫ p, f p ∂(Φ P) := by
    intro f hf
    let g : BoundedContinuousFunction I01 ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.1 hf⟩
    have e : (fun P : ProbabilityMeasure I01 => ∫ p, f p ∂(Φ P)) =
        fun P : ProbabilityMeasure I01 => ∫ x, g x ∂(P : Measure I01) := by
      ext P
      exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).integral_map f
    rw [e]
    exact continuous_iff_continuousAt.2 fun P =>
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id) g
  have hcont : Continuous fun P => mi n (Φ P) := by
    have e : (fun P => mi n (Φ P)) = fun P => -∫ p, RR n p ∂(Φ P) -
        ∑ s ∈ Finset.range (n + 1), out n (Φ P) s * Real.log (out n (Φ P) s / vv n s) := by
      ext P; exact mi_eq hn (hΦ P)
    rw [e]
    refine (hint _ (continuousOn_RR n hn)).neg.sub (continuous_finsetSum _ fun s hs => ?_)
    exact (continuous_mul_log_div (vv_pos (mem_range_succ'.1 hs))).comp
      (hint _ (continuous_binW n s).continuousOn)
  have : Nonempty (ProbabilityMeasure I01) := ⟨⟨Measure.dirac ⟨0, by simp [I01]⟩, inferInstance⟩⟩
  obtain ⟨P, -, hP⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  refine ⟨Φ P, hΦ P, le_antisymm (mi_le_Cap hn (hΦ P)) (csSup_le ⟨_, _, hΦ P, rfl⟩ ?_)⟩
  rintro _ ⟨π, hπ, rfl⟩
  have hπp := hπ.prob
  have hr := hπ.isInput.restrict_eq
  have hmap : (π.comap (Subtype.val : I01 → ℝ)).map Subtype.val = π := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap, Subtype.range_coe]; exact hr
  have hprob : IsProbabilityMeasure (π.comap (Subtype.val : I01 → ℝ)) := by
    constructor
    have := congrArg (fun μ : Measure ℝ => μ univ) hmap
    simp only [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ] at this
    exact this
  let P' : ProbabilityMeasure I01 := ⟨π.comap (Subtype.val : I01 → ℝ), hprob⟩
  have h3 : mi n (Φ P') ≤ mi n (Φ P) := hP (mem_univ P')
  have e : Φ P' = π := hmap
  rwa [e] at h3

/-! ### The minimum of `F_n` -/

lemma nuStar_isInput {n : ℕ} {π : Measure ℝ} (h : IsPrior π) : IsInput (nuStar n π) :=
  h.smul_isInput _

lemma isInput_eq_smul {ν : Measure ℝ} (h : IsInput ν) (h0 : ν ≠ 0) :
    ∃ (t : ℝ) (π : Measure ℝ), 0 < t ∧ IsPrior π ∧ ν = ENNReal.ofReal t • π := by
  have hf := h.finite
  have hne : NeZero ν := ⟨h0⟩
  have hu : ν univ ≠ 0 := by simpa using h0
  have ht : ν univ ≠ ∞ := measure_ne_top _ _
  refine ⟨(ν univ).toReal, (ν univ)⁻¹ • ν, ENNReal.toReal_pos hu ht, ⟨inferInstance, ?_⟩, ?_⟩
  · simp [h.supp]
  · rw [ENNReal.ofReal_toReal ht, smul_smul, ENNReal.mul_inv_cancel hu ht, one_smul]

lemma mul_log_sub_ge {t I : ℝ} (ht : 0 < t) : -Real.exp I ≤ t * (Real.log t - 1 - I) := by
  have h := Real.add_one_le_exp (I - Real.log t)
  rw [Real.exp_sub, Real.exp_log ht, le_div_iff₀ ht] at h
  linarith

lemma mul_log_sub_eq {t I : ℝ} (ht : 0 < t) (h : t * (Real.log t - 1 - I) = -Real.exp I) :
    t = Real.exp I := by
  by_contra hne
  have h1 : I - Real.log t ≠ 0 := fun h0 => hne (by
    rw [show I = Real.log t by linarith, Real.exp_log ht])
  have h2 := Real.add_one_lt_exp h1
  rw [Real.exp_sub, Real.exp_log ht, lt_div_iff₀ ht] at h2
  linarith

/-- **Proposition 1, minimum**: `F_n(ν) ≥ Z_n - e^{C_n}` for every finite nonnegative `ν` on `[0,1]`. -/
theorem Fn_ge {n : ℕ} (hn : 1 ≤ n) {ν : Measure ℝ} (h : IsInput ν) :
    ZZ n - Real.exp (Cap n) ≤ Fn n ν := by
  rcases eq_or_ne ν 0 with rfl | h0
  · have h1 := Fn_scale hn (isPrior_dirac (p := 0) (by simp)) (t := 0) le_rfl
    simp only [ENNReal.ofReal_zero, zero_smul, zero_mul, add_zero] at h1
    rw [h1]; linarith [Real.exp_pos (Cap n)]
  · obtain ⟨t, π, ht, hπ, rfl⟩ := isInput_eq_smul h h0
    rw [Fn_scale hn hπ ht.le]
    have h1 := mul_log_sub_ge (I := mi n π) ht
    have h2 := Real.exp_le_exp.2 (mi_le_Cap hn hπ)
    linarith

/-- **Proposition 1, attainment**: `F_n(e^{C_n} π) = Z_n - e^{C_n}` for capacity-achieving `π`. -/
theorem Fn_nuStar {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsCapAch n π) :
    Fn n (nuStar n π) = ZZ n - Real.exp (Cap n) := by
  unfold nuStar
  rw [Fn_scale hn h.1 (Real.exp_pos _).le, Real.log_exp, h.2]; ring

/-- **Proposition 1, equality case**: the minimizers are exactly the measures `e^{C_n} π` with `π`
capacity achieving. -/
theorem Fn_eq_min_iff {n : ℕ} (hn : 1 ≤ n) {ν : Measure ℝ} (h : IsInput ν) :
    Fn n ν = ZZ n - Real.exp (Cap n) ↔ ∃ π, IsCapAch n π ∧ ν = nuStar n π := by
  constructor
  · intro he
    rcases eq_or_ne ν 0 with rfl | h0
    · have h1 := Fn_scale hn (isPrior_dirac (p := 0) (by simp)) (t := 0) le_rfl
      simp only [ENNReal.ofReal_zero, zero_smul, zero_mul, add_zero] at h1
      rw [h1] at he; linarith [Real.exp_pos (Cap n)]
    · obtain ⟨t, π, ht, hπ, rfl⟩ := isInput_eq_smul h h0
      rw [Fn_scale hn hπ ht.le] at he
      have h1 := mul_log_sub_ge (I := mi n π) ht
      have h2 := Real.exp_le_exp.2 (mi_le_Cap hn hπ)
      have h3 : Real.exp (mi n π) = Real.exp (Cap n) := by linarith
      have h4 := mul_log_sub_eq ht (I := mi n π) (by linarith)
      refine ⟨π, ⟨hπ, Real.exp_injective h3⟩, ?_⟩
      unfold nuStar; rw [h4, h3]
  · rintro ⟨π, hπ, rfl⟩; exact Fn_nuStar hn hπ

/-! ### Optimality conditions, derived from Proposition 1 -/

lemma aa_eq_out (n : ℕ) (π : Measure ℝ) (s : ℕ) : aa n π s = out n (nuStar n π) s := by
  unfold aa nuStar; rw [out_smul _ _ (Real.exp_pos _).le]

lemma aa_nonneg {n : ℕ} {π : Measure ℝ} (h : IsPrior π) (s : ℕ) : 0 ≤ aa n π s := by
  rw [aa_eq_out]; exact out_nonneg (nuStar_isInput h) n s

lemma perturb {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsCapAch n π) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ RR n p + ∑ s ∈ Finset.range (n + 1),
      binW n p s * Real.log ((aa n π s + ε * binW n p s) / vv n s) := by
  have hν := nuStar_isInput (n := n) h.1
  have hd := (isPrior_dirac hp).smul_isInput ε
  have hsum : IsInput (nuStar n π + ENNReal.ofReal ε • Measure.dirac p) := by
    have := hν.finite; have := hd.finite
    exact ⟨inferInstance, by simp [hν.supp, hd.supp]⟩
  have h1 := Fn_ge hn hsum
  rw [← Fn_nuStar hn h] at h1
  have hout : ∀ s, out n (nuStar n π + ENNReal.ofReal ε • Measure.dirac p) s =
      aa n π s + ε * binW n p s := by
    intro s
    have e2 : out n (ENNReal.ofReal ε • Measure.dirac p) s = ε * binW n p s := by
      rw [out_smul _ _ hε.le]; unfold out; rw [integral_dirac]
    rw [aa_eq_out, ← e2]
    exact integral_add_measure (integrable_binW hν n s) (integrable_binW hd n s)
  have hR : ∫ q, RR n q ∂(nuStar n π + ENNReal.ofReal ε • Measure.dirac p) =
      ∫ q, RR n q ∂(nuStar n π) + ε * RR n p := by
    rw [integral_add_measure (hν.integrable (continuousOn_RR n hn))
      (hd.integrable (continuousOn_RR n hn)), integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal hε.le, smul_eq_mul]
  unfold Fn at h1
  rw [hR] at h1
  simp only [hout, ← aa_eq_out] at h1
  have h2 : ∑ s ∈ Finset.range (n + 1), Hent (aa n π s + ε * binW n p s) (vv n s) -
      ∑ s ∈ Finset.range (n + 1), Hent (aa n π s) (vv n s) ≤
      ε * ∑ s ∈ Finset.range (n + 1),
        binW n p s * Real.log ((aa n π s + ε * binW n p s) / vv n s) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    rcases (binW_nonneg hp.1 hp.2 s (n := n)).eq_or_lt with hw | hw
    · simp [← hw]
    · have := Hent_add_sub_le (aa_nonneg (n := n) h.1 s) (vv_pos (mem_range_succ'.1 hs)) (mul_pos hε hw)
      linarith
  have h3 : 0 ≤ ε * (RR n p + ∑ s ∈ Finset.range (n + 1),
      binW n p s * Real.log ((aa n π s + ε * binW n p s) / vv n s)) := by linarith
  exact nonneg_of_mul_nonneg_right h3 hε

/-- Every output of a capacity-achieving prior is positive. -/
theorem aa_pos {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsCapAch n π) {s : ℕ} (hs : s ≤ n) :
    0 < aa n π s := by
  by_contra hcon
  have h0 : aa n π s = 0 := le_antisymm (not_lt.1 hcon) (aa_nonneg h.1 s)
  have hp : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set W := fun s => binW n (1 / 2) s with hW
  have hWpos : ∀ t ≤ n, 0 < W t := fun t ht => binW_pos (by norm_num) (by norm_num) ht
  set M := RR n (1 / 2) + ∑ t ∈ Finset.range (n + 1),
    W t * Real.log ((aa n π t + W t) / vv n t) with hM
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ M + W s * Real.log ε := by
    intro ε hε h1
    have h2 := perturb hn h hp hε
    have h3 : ∑ t ∈ Finset.range (n + 1), W t * Real.log ((aa n π t + ε * W t) / vv n t) ≤
        ∑ t ∈ Finset.range (n + 1), W t * Real.log ((aa n π t + W t) / vv n t) +
          W s * Real.log ε := by
      have hsr : s ∈ Finset.range (n + 1) := mem_range_succ'.2 hs
      rw [← Finset.add_sum_erase _ _ hsr, ← Finset.add_sum_erase _ (fun t =>
        W t * Real.log ((aa n π t + W t) / vv n t)) hsr]
      have hvs := vv_pos hs
      have hws := hWpos s hs
      have e1 : W s * Real.log ((aa n π s + ε * W s) / vv n s) =
          W s * Real.log ((aa n π s + W s) / vv n s) + W s * Real.log ε := by
        rw [h0, zero_add, zero_add, mul_div_assoc, Real.log_mul hε.ne' (by positivity)]; ring
      have e2 : ∑ t ∈ (Finset.range (n + 1)).erase s,
          W t * Real.log ((aa n π t + ε * W t) / vv n t) ≤
          ∑ t ∈ (Finset.range (n + 1)).erase s, W t * Real.log ((aa n π t + W t) / vv n t) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have htn := mem_range_succ'.1 (Finset.mem_of_mem_erase ht)
        have hvt := vv_pos htn
        have hwt := hWpos t htn
        have hat := aa_nonneg (n := n) h.1 t
        have : ε * W t ≤ W t := by nlinarith
        gcongr
      linarith
    linarith
  have hws := hWpos s hs
  have hM0 : 0 ≤ M := by simpa using key 1 one_pos le_rfl
  have := key (Real.exp (-(M + 1) / W s)) (Real.exp_pos _) (by
    rw [Real.exp_le_one_iff]; apply div_nonpos_of_nonpos_of_nonneg <;> linarith)
  rw [Real.log_exp, mul_div_cancel₀ _ hws.ne'] at this
  linarith

/-- The finite slack function `R_n(p) + ∑_s W_{n,p}(s) ln(a_{n,s}/v_{n,s})`; it equals
`C_n - D(W_{n,p} ‖ Q_n^*)`, see `Cap_sub_kl`. -/
noncomputable def Gn (n : ℕ) (π : Measure ℝ) (p : ℝ) : ℝ :=
  RR n p + ∑ s ∈ Finset.range (n + 1), binW n p s * Real.log (aa n π s / vv n s)

lemma Cap_sub_kl {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsCapAch n π) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) : Cap n - kl n p (out n π) = Gn n π p := by
  have key : ∀ s ∈ Finset.range (n + 1), binW n p s * Real.log (binW n p s / out n π s) =
      Cap n * binW n p s + binW n p s * Real.log (binW n p s / vv n s) -
        binW n p s * Real.log (aa n π s / vv n s) := by
    intro s hs
    have hv := vv_pos (mem_range_succ'.1 hs)
    have ha := aa_pos hn h (mem_range_succ'.1 hs)
    have hq : 0 < out n π s := pos_of_mul_pos_right ha (Real.exp_pos _).le
    rcases eq_or_ne (binW n p s) 0 with hw | hw
    · simp [hw]
    · unfold aa
      rw [Real.log_div hw hq.ne', Real.log_div hw hv.ne', Real.log_div (by positivity) hv.ne',
        Real.log_mul (Real.exp_ne_zero _) hq.ne', Real.log_exp]; ring
  unfold kl Gn
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    binW_sum, sum_log_reference n hn hp.1 hp.2]
  ring

lemma continuousOn_Gn {n : ℕ} (hn : 1 ≤ n) (π : Measure ℝ) : ContinuousOn (Gn n π) (Icc 0 1) :=
  (continuousOn_RR n hn).add (continuous_finsetSum _ fun s _ =>
    (continuous_binW n s).mul continuous_const).continuousOn

/-- **Optimality conditions, inequality**: `D(W_{n,p} ‖ Q_n^*) ≤ C_n` on `[0,1]`. -/
theorem Gn_nonneg {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsCapAch n π) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) : 0 ≤ Gn n π p := by
  have hlim : Tendsto (fun ε : ℝ => RR n p + ∑ s ∈ Finset.range (n + 1),
      binW n p s * Real.log ((aa n π s + ε * binW n p s) / vv n s)) (𝓝[>] 0) (𝓝 (Gn n π p)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    unfold Gn
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun s hs => tendsto_const_nhds.mul ?_)
    have hv := vv_pos (mem_range_succ'.1 hs)
    have ha := aa_pos hn h (mem_range_succ'.1 hs)
    have hc : ContinuousAt (fun ε : ℝ => Real.log ((aa n π s + ε * binW n p s) / vv n s)) 0 := by
      apply ContinuousAt.log (by fun_prop)
      simp only [zero_mul, add_zero]; positivity
    simpa using hc.tendsto
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => perturb hn h hp hε)

lemma integral_Gn {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsCapAch n π) :
    ∫ p, Gn n π p ∂π = 0 := by
  have hi := h.1.isInput
  have hp := h.1.prob
  have e1 : ∫ p, Gn n π p ∂π = ∫ p, RR n p ∂π +
      ∑ s ∈ Finset.range (n + 1), out n π s * Real.log (aa n π s / vv n s) := by
    unfold Gn
    rw [integral_add (hi.integrable (continuousOn_RR n hn))
      (integrable_finsetSum _ fun s _ => (integrable_binW hi n s).mul_const _),
      integral_finsetSum _ fun s _ => (integrable_binW hi n s).mul_const _]
    simp only [integral_mul_const]; rfl
  have e2 : ∀ s ∈ Finset.range (n + 1), out n π s * Real.log (aa n π s / vv n s) =
      Cap n * out n π s + out n π s * Real.log (out n π s / vv n s) := by
    intro s hs
    have hv := vv_pos (mem_range_succ'.1 hs)
    have ha := aa_pos hn h (mem_range_succ'.1 hs)
    have hq : 0 < out n π s := pos_of_mul_pos_right ha (Real.exp_pos _).le
    unfold aa
    rw [mul_div_assoc, Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]; ring
  have hsum : ∑ s ∈ Finset.range (n + 1), out n π s = 1 := by rw [out_sum hi]; simp
  rw [e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  have := mi_eq hn h.1
  rw [h.2] at this
  linarith

/-- **Optimality conditions, equality**: `D(W_{n,p} ‖ Q_n^*) = C_n` on the support of `π`. -/
theorem Gn_eq_zero {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ} (h : IsCapAch n π) {p : ℝ}
    (hp : p ∈ π.support) : p ∈ Icc (0 : ℝ) 1 ∧ Gn n π p = 0 := by
  have hi := h.1.isInput
  have hp1 : p ∈ Icc (0 : ℝ) 1 :=
    Measure.support_subset_of_isClosed isClosed_Icc (by rw [mem_ae_iff]; exact h.1.supp) hp
  refine ⟨hp1, le_antisymm ?_ (Gn_nonneg hn h hp1)⟩
  by_contra hcon
  have hpos : 0 < Gn n π p := not_le.1 hcon
  have h0 : ∀ᵐ q ∂π, Gn n π q = 0 := by
    have := (integral_eq_zero_iff_of_nonneg_ae
      (hi.ae_mem.mono fun q hq => Gn_nonneg hn h hq) (hi.integrable (continuousOn_Gn hn π))).1
      (integral_Gn hn h)
    exact this
  have hnb : {q | 0 < Gn n π q} ∈ 𝓝[Icc 0 1] p :=
    (continuousOn_Gn hn π p hp1).eventually (lt_mem_nhds hpos)
  obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnb
  have hUpos := (Measure.mem_support_iff_forall p).1 hp U hU
  have : π U = 0 := by
    have hz : ∀ᵐ q ∂π, q ∉ U := by
      filter_upwards [h0, hi.ae_mem] with q h1 h2 h3
      have : 0 < Gn n π q := hUs ⟨h3, h2⟩
      linarith
    simpa [ae_iff] using hz
  exact hUpos.ne' this

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
