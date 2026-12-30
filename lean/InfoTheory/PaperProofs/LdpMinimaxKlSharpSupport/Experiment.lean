import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GeneralizedKL
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Statistical experiments under generalized KL loss

`mRisk P h v` is the risk of the rule `v` for the parameter value `h` under the law `P`,
`mmx P H` the minimax risk of an experiment over strictly positive measurable rules, and
`bayes P H w` the Bayes risk of a finitely supported prior. The main result here is the
simulation (garbling) inequality.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {Ω Ω' W Θ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace W]
  [Fintype ι]

/-- Total generalized KL loss `∑ i, φ(h_i, v_i)`. -/
noncomputable def loss (h v : ι → ℝ) : ℝ := ∑ i, phi (h i) (v i)

lemma loss_nonneg {h v : ι → ℝ} (hh : ∀ i, 0 ≤ h i) (hv : ∀ i, 0 < v i) : 0 ≤ loss h v :=
  Finset.sum_nonneg fun i _ => phi_nonneg (hh i) (hv i)

/-- Strictly positive measurable decision rules. -/
abbrev Rule (Ω ι : Type*) [MeasurableSpace Ω] :=
  {v : Ω → ι → ℝ // Measurable v ∧ ∀ x i, 0 < v x i}

namespace Rule
lemma meas (v : Rule Ω ι) : Measurable v.1 := v.2.1
lemma pos (v : Rule Ω ι) (x : Ω) (i : ι) : 0 < v.1 x i := v.2.2 x i
lemma meas_i (v : Rule Ω ι) (i : ι) : Measurable fun x => v.1 x i :=
  (measurable_pi_apply i).comp v.meas
/-- Constant rule `1`. -/
def one : Rule Ω ι := ⟨fun _ _ => 1, measurable_const, fun _ _ => one_pos⟩
instance : Nonempty (Rule Ω ι) := ⟨one⟩
end Rule

lemma measurable_phi (h : ℝ) : Measurable (phi h) := by
  unfold phi
  split_ifs
  · exact measurable_id
  · fun_prop

lemma measurable_loss (h : ι → ℝ) : Measurable (loss h) := by
  unfold loss
  exact Finset.measurable_sum _ fun i _ => (measurable_phi (h i)).comp (measurable_pi_apply i)

lemma Rule.meas_phi (v : Rule Ω ι) (h : ℝ) (i : ι) :
    Measurable fun x => ENNReal.ofReal (phi h (v.1 x i)) :=
  ((measurable_phi h).comp (v.meas_i i)).ennreal_ofReal

lemma Rule.meas_loss (v : Rule Ω ι) (h : ι → ℝ) :
    Measurable fun x => ENNReal.ofReal (loss h (v.1 x)) :=
  ((measurable_loss h).comp v.meas).ennreal_ofReal

/-- Risk of rule `v` at parameter value `h` under law `P`. -/
noncomputable def mRisk (P : Measure Ω) (h : ι → ℝ) (v : Ω → ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (loss h (v x)) ∂P

/-- Minimax risk of the experiment `P` with (nonnegative) targets `H`. -/
noncomputable def mmx (P : Θ → Measure Ω) (H : Θ → ι → ℝ) : ℝ≥0∞ :=
  ⨅ v : Rule Ω ι, ⨆ θ, mRisk (P θ) (H θ) v.1

/-- Bayes risk of the finite prior putting mass `w j` on `(P j, h j)`. -/
noncomputable def bayes {J : Type*} [Fintype J] (P : J → Measure Ω) (h : J → ι → ℝ)
    (w : J → ℝ≥0) : ℝ≥0∞ :=
  ⨅ v : Rule Ω ι, ∑ j, (w j : ℝ≥0∞) * mRisk (P j) (h j) v.1

lemma mRisk_eq_sum {P : Measure Ω} {h : ι → ℝ} (hh : ∀ i, 0 ≤ h i) (v : Rule Ω ι) :
    mRisk P h v.1 = ∑ i, ∫⁻ x, ENNReal.ofReal (phi (h i) (v.1 x i)) ∂P := by
  unfold mRisk loss
  rw [← lintegral_finsetSum _ fun i _ => v.meas_phi (h i) i]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => phi_nonneg (hh i) (v.pos x i)]

lemma mRisk_map {P : Measure Ω} {T : Ω → Ω'} (hT : Measurable T) (h : ι → ℝ)
    (v : Rule Ω' ι) : mRisk (P.map T) h v.1 = mRisk P h (fun x => v.1 (T x)) := by
  unfold mRisk
  rw [lintegral_map (v.meas_loss h) hT]

/-- Pull a rule back along a measurable statistic. -/
def Rule.comp (v : Rule Ω' ι) {T : Ω → Ω'} (hT : Measurable T) : Rule Ω ι :=
  ⟨fun x => v.1 (T x), v.meas.comp hT, fun x i => v.pos (T x) i⟩

lemma mmx_le_risk {P : Θ → Measure Ω} {H : Θ → ι → ℝ} (v : Rule Ω ι) :
    mmx P H ≤ ⨆ θ, mRisk (P θ) (H θ) v.1 := iInf_le _ v

lemma bayes_le {J : Type*} [Fintype J] {P : J → Measure Ω} {h : J → ι → ℝ}
    {w : J → ℝ≥0} (v : Rule Ω ι) :
    bayes P h w ≤ ∑ j, (w j : ℝ≥0∞) * mRisk (P j) (h j) v.1 := iInf_le _ v

/-- Every finite prior gives a lower bound for the minimax risk. -/
lemma bayes_le_mmx {J : Type*} [Fintype J] {P : Θ → Measure Ω} {H : Θ → ι → ℝ}
    (θ : J → Θ) (w : J → ℝ≥0) (hw : ∑ j, w j = 1) :
    bayes (fun j => P (θ j)) (fun j => H (θ j)) w ≤ mmx P H := by
  refine le_iInf fun v => (bayes_le v).trans ?_
  calc ∑ j, (w j : ℝ≥0∞) * mRisk (P (θ j)) (H (θ j)) v.1
      ≤ ∑ j, (w j : ℝ≥0∞) * ⨆ t, mRisk (P t) (H t) v.1 :=
        Finset.sum_le_sum fun j _ => by gcongr; exact le_iSup (fun t => mRisk (P t) (H t) v.1) _
    _ = ⨆ t, mRisk (P t) (H t) v.1 := by
        rw [← Finset.sum_mul, ← ENNReal.coe_finsetSum, hw, ENNReal.coe_one, one_mul]

/-! ### Pointwise inequalities for `φ` -/

/-- Coercivity: `v ≤ 2 φ(h,v) + 2 h log 2`. -/
lemma le_two_phi {h v : ℝ} (hh : 0 ≤ h) (hv : 0 < v) :
    v ≤ 2 * phi h v + 2 * h * Real.log 2 := by
  rcases hh.eq_or_lt with rfl | hp
  · simp; linarith
  · rw [phi_of_pos hp]
    have h1 : Real.log (v / (2 * h)) ≤ v / (2 * h) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log (v / (2 * h)) = -Real.log (h / v) - Real.log 2 := by
      rw [Real.log_div hv.ne' (by positivity), Real.log_mul two_ne_zero hp.ne',
        Real.log_div hp.ne' hv.ne']; ring
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * h)
    have h4 : 2 * h * (v / (2 * h) - 1) = v - 2 * h := by field_simp
    rw [h2] at h3
    nlinarith

/-- Tangent line inequality for `v ↦ φ(h,v)` at `m`. -/
lemma phi_tangent {h m v : ℝ} (hh : 0 ≤ h) (hm : 0 < m) (hv : 0 < v) :
    phi h m + (1 - h / m) * (v - m) ≤ phi h v := by
  rcases hh.eq_or_lt with rfl | hp
  · simp
  · rw [phi_of_pos hp, phi_of_pos hp, Real.log_div hp.ne' hm.ne', Real.log_div hp.ne' hv.ne']
    have h1 : Real.log (v / m) ≤ v / m - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hv.ne' hm.ne'] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hp.le
    have h4 : (1 - h / m) * (v - m) = v - m - h * (v / m - 1) := by field_simp
    rw [h4]; nlinarith

/-! ### Averaging a rule over auxiliary randomness -/

/-- Average of a positive function, with value `1` when it is not integrable. -/
noncomputable def avgPos (μ : Measure W) (f : W → ℝ) : ℝ :=
  open Classical in if Integrable f μ then ∫ y, f y ∂μ else 1

lemma avgPos_pos {μ : Measure W} [IsProbabilityMeasure μ] {f : W → ℝ} (hf : ∀ y, 0 < f y) :
    0 < avgPos μ f := by
  unfold avgPos
  split_ifs with hi
  · rw [integral_pos_iff_support_of_nonneg (fun y => (hf y).le) hi]
    have : Function.support f = univ := by ext y; simp [(hf y).ne']
    simp [this]
  · exact one_pos

/-- Jensen's inequality for `φ(h,·)`, valid without integrability assumptions. -/
lemma phi_avgPos_le {μ : Measure W} [IsProbabilityMeasure μ] {f : W → ℝ}
    (hfm : Measurable f) (hf : ∀ y, 0 < f y) {h : ℝ} (hh : 0 ≤ h) :
    ENNReal.ofReal (phi h (avgPos μ f)) ≤ ∫⁻ y, ENNReal.ofReal (phi h (f y)) ∂μ := by
  have hmphi : Measurable fun y => phi h (f y) := (measurable_phi h).comp hfm
  by_cases htop : ∫⁻ y, ENNReal.ofReal (phi h (f y)) ∂μ = ∞
  · rw [htop]; exact le_top
  have hpi : Integrable (fun y => phi h (f y)) μ := by
    refine ⟨hmphi.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => phi_nonneg hh (hf y))]
    exact lt_top_iff_ne_top.mpr htop
  have hfi : Integrable f μ := by
    refine ((hpi.const_mul 2).add (integrable_const (2 * h * Real.log 2))).mono'
      hfm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (hf y).le]
    exact le_two_phi hh (hf y)
  have hm : avgPos μ f = ∫ y, f y ∂μ := by simp [avgPos, hfi]
  have hmpos : 0 < ∫ y, f y ∂μ := hm ▸ avgPos_pos hf
  rw [← ofReal_integral_eq_lintegral_ofReal hpi (ae_of_all _ fun y => phi_nonneg hh (hf y)), hm]
  refine ENNReal.ofReal_le_ofReal ?_
  set m := ∫ y, f y ∂μ
  have hlin : Integrable (fun y => phi h m + (1 - h / m) * (f y - m)) μ :=
    (integrable_const _).add ((hfi.sub (integrable_const _)).const_mul _)
  calc phi h m = ∫ y, (phi h m + (1 - h / m) * (f y - m)) ∂μ := by
        have h1 : Integrable (fun y => (1 - h / m) * (f y - m)) μ :=
          (hfi.sub (integrable_const _)).const_mul _
        rw [integral_add (integrable_const _) h1, integral_const_mul,
          integral_sub hfi (integrable_const _)]
        simp [m]
    _ ≤ _ := integral_mono hlin hpi fun y => phi_tangent hh hmpos (hf y)

/-- **Simulation lemma.** If `P'` is the image of `P ⊗ ρ` under a fixed map `T`, then any rule
for `P'` can be replaced by a rule for `P` with no larger risk, for all targets at once. -/
theorem exists_rule_of_sim {ρ : Measure W} [IsProbabilityMeasure ρ] {T : Ω × W → Ω'}
    (hT : Measurable T) (v' : Rule Ω' ι) :
    ∃ v : Rule Ω ι, ∀ (P : Measure Ω) [SFinite P] (h : ι → ℝ), (∀ i, 0 ≤ h i) →
      mRisk P h v.1 ≤ mRisk ((P.prod ρ).map T) h v'.1 := by
  classical
  have hv'T : ∀ i, Measurable fun p : Ω × W => v'.1 (T p) i := fun i => (v'.meas_i i).comp hT
  have hmeas : ∀ i, Measurable fun x => avgPos ρ fun w => v'.1 (T (x, w)) i := by
    intro i
    unfold avgPos
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_integrable (f := fun x w => v'.1 (T (x, w)) i)
        (hv'T i).stronglyMeasurable
    · exact ((hv'T i).stronglyMeasurable.integral_prod_right
        (f := fun x w => v'.1 (T (x, w)) i)).measurable
  let V : Rule Ω ι := ⟨fun x i => avgPos ρ fun w => v'.1 (T (x, w)) i, measurable_pi_iff.mpr hmeas,
    fun x i => avgPos_pos fun w => v'.pos _ i⟩
  refine ⟨V, fun P _ h hh => ?_⟩
  rw [mRisk_eq_sum hh V, mRisk_eq_sum hh v']
  refine Finset.sum_le_sum fun i _ => ?_
  have hm := v'.meas_phi (h i) i
  have hm2 : Measurable fun p : Ω × W => ENNReal.ofReal (phi (h i) (v'.1 (T p) i)) := hm.comp hT
  rw [lintegral_map hm hT, lintegral_prod _ hm2.aemeasurable]
  exact lintegral_mono fun x => phi_avgPos_le
    ((hv'T i).comp measurable_prodMk_left) (fun w => v'.pos _ i) (hh i)

theorem mmx_le_of_sim {ρ : Measure W} [IsProbabilityMeasure ρ] {T : Ω × W → Ω'}
    (hT : Measurable T) {P : Θ → Measure Ω} [∀ θ, SFinite (P θ)] {P' : Θ → Measure Ω'}
    {H : Θ → ι → ℝ} (hH : ∀ θ i, 0 ≤ H θ i) (hP : ∀ θ, P' θ = ((P θ).prod ρ).map T) :
    mmx P H ≤ mmx P' H := by
  refine le_iInf fun v' => ?_
  obtain ⟨v, hv⟩ := exists_rule_of_sim (ρ := ρ) hT v'
  refine (mmx_le_risk v).trans (iSup_mono fun θ => ?_)
  rw [hP θ]; exact hv (P θ) (H θ) (hH θ)

theorem mmx_le_of_map {T : Ω → Ω'} (hT : Measurable T) {P : Θ → Measure Ω}
    {P' : Θ → Measure Ω'} {H : Θ → ι → ℝ} (hP : ∀ θ, P' θ = (P θ).map T) :
    mmx P H ≤ mmx P' H := by
  refine le_iInf fun v' => (mmx_le_risk (v'.comp hT)).trans (iSup_mono fun θ => ?_)
  rw [hP θ, mRisk_map hT]; rfl

/-- Homogeneity: scaling all targets scales the risk. -/
theorem mmx_smul {P : Θ → Measure Ω} {H : Θ → ι → ℝ} {c : ℝ} (hc : 0 < c) :
    mmx P (fun θ i => c * H θ i) = ENNReal.ofReal c * mmx P H := by
  have key : ∀ (c : ℝ), 0 < c → ∀ (H : Θ → ι → ℝ),
      mmx P (fun θ i => c * H θ i) ≤ ENNReal.ofReal c * mmx P H := by
    intro c hc H
    unfold mmx
    rw [ENNReal.mul_iInf_of_ne (by simpa using hc) ENNReal.ofReal_ne_top]
    refine le_iInf fun v => ?_
    refine (iInf_le _ (⟨fun x i => c * v.1 x i,
      measurable_pi_iff.mpr fun i => (v.meas_i i).const_mul c,
      fun x i => mul_pos hc (v.pos x i)⟩ : Rule Ω ι)).trans ?_
    rw [ENNReal.mul_iSup]
    refine iSup_mono fun θ => ?_
    unfold mRisk
    rw [← lintegral_const_mul _ (v.meas_loss _)]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul hc.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [loss, Finset.mul_sum, phi_homog hc]
  refine le_antisymm (key c hc H) ?_
  have h2 := key c⁻¹ (inv_pos.mpr hc) (fun θ i => c * H θ i)
  simp only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
  calc ENNReal.ofReal c * mmx P H
      ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * mmx P fun θ i => c * H θ i) := by gcongr
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne']; simp

/-! ### Clipping -/

/-- Clip a rule into `[η, B]`. -/
noncomputable def Rule.clip (v : Rule Ω ι) (η B : ℝ) (hη : 0 < η) (hB : 0 < B) : Rule Ω ι :=
  ⟨fun x i => min (max (v.1 x i) η) B,
    measurable_pi_iff.mpr fun i => ((v.meas_i i).max measurable_const).min measurable_const,
    fun _ _ => lt_min (lt_max_of_lt_right hη) hB⟩

lemma phi_clip_le {h v η B : ℝ} (hh : 0 ≤ h) (hhB : h ≤ B) (hη : 0 < η) (hηB : η ≤ B)
    (hv : 0 < v) : phi h (min (max v η) B) ≤ phi h v + η := by
  have hB : 0 < B := hη.trans_le hηB
  rcases le_total v η with h1 | h1
  · rw [max_eq_right h1, min_eq_left hηB]
    linarith [phi_clip_lower_le hh hv h1]
  · rw [max_eq_left h1]
    rcases le_total v B with h2 | h2
    · rw [min_eq_left h2]; linarith
    · rw [min_eq_right h2]; linarith [phi_clip_upper_le hh hB hhB h2]

lemma mRisk_clip_le {P : Measure Ω} [IsProbabilityMeasure P] {h : ι → ℝ} {η B : ℝ}
    (hh : ∀ i, 0 ≤ h i) (hhB : ∀ i, h i ≤ B) (hη : 0 < η) (hηB : η ≤ B) (v : Rule Ω ι) :
    mRisk P h (v.clip η B hη (hη.trans_le hηB)).1 ≤
      mRisk P h v.1 + ENNReal.ofReal (Fintype.card ι * η) := by
  unfold mRisk
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal (loss h (v.1 x)) + ENNReal.ofReal (Fintype.card ι * η)) ∂P := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_add (loss_nonneg hh (v.pos x)) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc loss h ((v.clip η B hη (hη.trans_le hηB)).1 x)
            ≤ ∑ i, (phi (h i) (v.1 x i) + η) := Finset.sum_le_sum fun i _ =>
              phi_clip_le (hh i) (hhB i) hη hηB (v.pos x i)
          _ = _ := by simp [loss, Finset.sum_add_distrib]
    _ = _ := by
        rw [lintegral_add_right _ measurable_const]; simp

lemma loss_clip_le {h : ι → ℝ} {η B : ℝ} (hh : ∀ i, 0 ≤ h i) (hhB : ∀ i, h i ≤ B)
    (hη : 0 < η) (hηB : η ≤ B) (v : Rule Ω ι) (x : Ω) :
    loss h ((v.clip η B hη (hη.trans_le hηB)).1 x) ≤ Fintype.card ι * (B ^ 2 / η) := by
  have : ∀ i, phi (h i) (min (max (v.1 x i) η) B) ≤ B ^ 2 / η := by
    intro i
    have h1 : η ≤ min (max (v.1 x i) η) B := le_min (le_max_right _ _) hηB
    have h2 : min (max (v.1 x i) η) B ≤ B := min_le_right _ _
    refine (phi_le_quad (hh i) (hη.trans_le h1)).trans ?_
    have h3 : (h i - min (max (v.1 x i) η) B) ^ 2 ≤ B ^ 2 := by
      have := hh i; have := hhB i
      apply sq_le_sq'
      · linarith
      · linarith
    exact div_le_div₀ (sq_nonneg _) h3 hη h1
  calc _ ≤ ∑ _i : ι, B ^ 2 / η := Finset.sum_le_sum fun i _ => this i
    _ = _ := by simp

lemma mRisk_lt_top_of_bdd {P : Measure Ω} [IsProbabilityMeasure P] {h : ι → ℝ}
    {v : Ω → ι → ℝ} {C : ℝ} (hC : ∀ x, loss h (v x) ≤ C) : mRisk P h v ≤ ENNReal.ofReal C := by
  unfold mRisk
  calc _ ≤ ∫⁻ _, ENNReal.ofReal C ∂P := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hC x)
    _ = _ := by simp

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
