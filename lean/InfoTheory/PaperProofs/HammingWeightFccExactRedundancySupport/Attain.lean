module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.CompactDual

/-! # Attainment of the dual infimum

Translated tents test positivity of the limit. Differences of dilated
tents test the first moment, without a compactness theorem on measures.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Complex Real Set
open scoped Topology FourierTransform RealInnerProductSpace
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
variable {f F g : ℝ → ℝ} {u U : ℕ → ℝ → ℝ} {a : ℝ}

def phase (y w : ℝ) := cexp (↑(-2*π*y*w)*I)
theorem ft_shift (f : ℝ → ℝ) (y w : ℝ) :
    𝓕 (cm (fun x => f (x-y))) w = phase y w * 𝓕 (cm f) w := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ ℝ) (cm f) (-y)) w
  change 𝓕 (cm (fun x => f (x-y))) w = Real.fourierChar ⟪-y,w⟫ • 𝓕 (cm f) w at h
  rw [h,Circle.smul_def,Real.fourierChar_apply,smul_eq_mul,phase,Real.inner_apply]
  congr 4
  ring

theorem phase_norm (y w : ℝ) : ‖phase y w‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem tent_shift_int (r y : ℝ) :
    Integrable (𝓕 (cm (fun x => tent r (x-y)))) := by
  have hh : 𝓕 (cm (fun x => tent r (x-y))) = fun w => phase y w * cm (fun z =>
      spec (box r) z ^ 2) w := by
    funext w
    rw [ft_shift,(tent_pair r).ft]
  rw [hh]
  exact (cInt (tent_int r)).bdd_mul (c := 1)
    (by unfold phase; fun_prop) (ae_of_all _ fun w => (phase_norm _ _).le)

theorem Minimizing.Fbound (h : Minimizing u U F a) :
    Integrable F ∧ (∫ x, F x) ≤ a := by
  have hh (e : ℝ) (he : a < e) : Integrable F ∧ (∫ x, F x) ≤ e := by
    apply fatou (u := U) (fun n => (h.valid n).freq)
      (fun n => (h.valid n).hat_int (h.valid n).freq) h.point
    filter_upwards [h.zero.eventually (gt_mem_nhds he)] with n hn
    rw [(h.valid n).dual_origin ((h.valid n).hat_int (h.valid n).freq)]
    exact le_of_lt hn
  exact ⟨(hh (a+1) (by linarith)).1,le_of_forall_gt_imp_ge_of_dense (fun e he => (hh e he).2)⟩

theorem Minimizing.even (h : Minimizing u U F a) (x : ℝ) : F (-x) = F x := by
  apply tendsto_nhds_unique (h.point _)
  apply (h.point x).congr'
  filter_upwards with n
  exact ((Pair.reverse (h.valid n).toPair
    ((h.valid n).hat_int (h.valid n).freq)).even x).symm

theorem exchange (hg : Integrable g) (hF : Integrable F) (he : 𝓕 (cm F) = cm f) :
    (∫ x, 𝓕 (cm g) x * cm F x) = ↑(∫ x, g x * f x) := by
  rw [← integral_complex_ofReal]
  simp only [ofReal_mul]
  change _ = ∫ x, cm g x • cm f x
  rw [← he]
  simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner (cInt hg) (cInt hF))

theorem Minimizing.test (h : Minimizing u U F a) (hg : Integrable g)
    (hG : Integrable (𝓕 (cm g))) :
    Tendsto (fun n => ∫ x, g x * u n x) atTop (𝓝 (∫ x, g x * spec F x)) := by
  have hh : Tendsto (fun n => ∫ x, 𝓕 (cm g) x * cm (U n) x) atTop
      (𝓝 (∫ x, 𝓕 (cm g) x * cm F x)) := by
    refine tendsto_integral_of_dominated_convergence _ ?_ hG.norm ?_ ?_
    · intro n
      exact hG.1.mul (cInt ((h.valid n).hat_int (h.valid n).freq)).1
    · intro n
      filter_upwards with x
      rw [norm_mul,cm,norm_real,Real.norm_eq_abs,abs_of_nonneg ((h.valid n).freq _)]
      exact mul_le_of_le_one_right (norm_nonneg _) ((h.valid n).range x).2
    · filter_upwards with x
      exact ((h.point x).ofReal).const_mul _
  have heq (n : ℕ) := exchange hg ((h.valid n).hat_int (h.valid n).freq)
    ((h.valid n).inv ((h.valid n).hat_int (h.valid n).freq))
  simp_rw [heq,exchange hg h.Fbound.1 (real_spec h.even)] at hh
  exact Complex.continuous_re.continuousAt.tendsto.comp hh

theorem Minimizing.cont_spec (h : Minimizing u U F a) : Continuous (spec F) := by
  have h' : Continuous (𝓕 (cm F)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (cInt h.Fbound.1)
  exact Complex.continuous_re.comp h'

theorem Minimizing.int_prod (h : Minimizing u U F a) (hg : Integrable g) :
    Integrable (fun x => g x * spec F x) := by
  apply hg.mul_bdd h.cont_spec.aestronglyMeasurable (c := ∫ t, ‖F t‖)
  filter_upwards with x
  have hh := Real.norm_fourier_le_integral_norm (cm F) x
  rw [real_spec h.even] at hh
  simpa only [cm,norm_real] using hh

theorem Minimizing.spec_pos (h : Minimizing u U F a) (y : ℝ) : 0 ≤ spec F y := by
  by_contra! hy
  obtain ⟨b,hb,hb'⟩ := exists_between hy
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp
    (h.cont_spec.continuousAt (x := y) (gt_mem_nhds hb))
  have hi : Integrable (fun x => tent r (x-y)) := (tent_pair r).int.comp_sub_right y
  have hpos : 0 ≤ ∫ x, tent r (x-y) * spec F x :=
    ge_of_tendsto (h.test hi (tent_shift_int r y)) (Eventually.of_forall fun n =>
      integral_nonneg fun x => mul_nonneg (tent_pos r _) ((h.valid n).pos _))
  have hh : (∫ x, tent r (x-y) * spec F x) ≤ ∫ x, tent r (x-y) * b := by
    refine integral_mono (h.int_prod hi) (hi.mul_const _) ?_
    intro x
    by_cases hx : |x-y| < r
    · have hlt : spec F x < b := he (by rwa [Metric.mem_ball,Real.dist_eq])
      exact mul_le_mul_of_nonneg_left hlt.le (tent_pos _ _)
    · simp [tent,max_eq_right (sub_nonpos.mpr (not_lt.mp hx))]
  rw [integral_mul_const,integral_sub_right_eq_self,tent_area hr.le] at hh
  exact (not_lt_of_ge (hpos.trans hh)) (mul_neg_of_pos_of_neg (by positivity) hb')

theorem Minimizing.tent_test (h : Minimizing u U F a) (r : ℝ) :
    Tendsto (fun n => ∫ x, tent r x * u n x) atTop (𝓝 (∫ x, tent r x * spec F x)) :=
  h.test (tent_pair r).int (by rw [(tent_pair r).ft]; exact cInt (tent_int r))

theorem Minimizing.spec_int (h : Minimizing u U F a) : Integrable (spec F) := by
  let r := fun n : ℕ => (n:ℝ) + 1
  let v := fun n : ℕ => fun x => (r n)⁻¹ * (tent (r n) x * spec F x)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hr' : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine (fatou (u := v) (c := 1) (fun n x => mul_nonneg (inv_nonneg.mpr (hr n).le)
    (mul_nonneg (tent_pos _ _) (h.spec_pos x)))
      (fun n => (h.int_prod (tent_pair _).int).const_mul _) ?_ ?_).1
  · intro x
    have hh := ((tendsto_inv_atTop_zero.comp hr').mul_const |x|)
    have hh' : Tendsto (fun n => (1-(r n)⁻¹ * |x|)*spec F x) atTop (𝓝 (spec F x)) := by
      simpa only [zero_mul,sub_zero,one_mul] using! (hh.const_sub 1).mul_const (spec F x)
    apply hh'.congr'
    filter_upwards [hr'.eventually (eventually_ge_atTop |x|)] with n hn
    unfold v tent
    rw [max_eq_left (sub_nonneg.mpr hn),← mul_assoc,mul_sub,inv_mul_cancel₀ (hr n).ne']
  · filter_upwards with n
    unfold v
    rw [integral_const_mul,inv_mul_le_iff₀ (hr n),mul_one]
    apply le_of_tendsto (h.tent_test (r n))
    filter_upwards with k
    have hh : (∫ x, (r n)*u k x) = r n := by
      rw [integral_const_mul,(h.valid k).mass,mul_one]
    exact (integral_mono_of_nonneg (ae_of_all _ fun x =>
      mul_nonneg (tent_pos (r n) x) ((h.valid k).pos x)) ((h.valid k).int.const_mul (r n))
      (ae_of_all _ fun x => mul_le_mul_of_nonneg_right
        (max_le (sub_le_self _ (abs_nonneg _)) (hr n).le) ((h.valid k).pos x))).trans hh.le

theorem Minimizing.pair (h : Minimizing u U F a) : Pair (spec F) F where
  cont := h.cont_spec
  vanish := Complex.continuous_re.continuousAt.tendsto.comp (Real.zero_at_infty_fourier (cm F))
  even y := by
    have he : 𝓕⁻ (cm F) = 𝓕 (cm F) := by
      rw [Real.fourierInv_eq_fourier_comp_neg]
      simp only [cm,h.even]
      rfl
    rw [spec,← Real.fourierInv_eq_fourier_neg,he]
    rfl
  int := h.spec_int
  ft := by
    have he : 𝓕⁻ (cm F) = 𝓕 (cm F) := by
      rw [Real.fourierInv_eq_fourier_comp_neg]
      simp only [cm,h.even]
      rfl
    have hi : Integrable (𝓕 (cm F)) := by rw [real_spec h.even]; exact cInt h.spec_int
    have hc : Continuous (cm F) := Complex.continuous_ofReal.comp h.cont
    rw [← real_spec h.even,← he,Real.fourierInv_comm,hc.fourierInv_fourier_eq (cInt h.Fbound.1) hi]

def clipAbs (r x : ℝ) := tent (2*r) x - 2 * tent r x

theorem clip_between {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : clipAbs r x ∈ Icc 0 |x| := by
  unfold clipAbs tent
  rw [mem_Icc]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg x]

theorem clip_integrable (hf : Integrable f) (r : ℝ) :
    Integrable (fun x => tent r x * f x) :=
  hf.bdd_mul (tent_cont r).aestronglyMeasurable (c := |r|)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (tent_pos _ _)]
      exact max_le ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self _)) (abs_nonneg _))

theorem clip_eq (hf : Integrable f) (r : ℝ) :
    (∫ x, clipAbs r x * f x) = (∫ x, tent (2*r) x * f x) - 2 * ∫ x, tent r x * f x := by
  simp only [clipAbs,sub_mul,mul_assoc]
  rw [integral_sub (clip_integrable hf _) ((clip_integrable hf _).const_mul _),integral_const_mul]

theorem Minimizing.moment (h : Minimizing u U F a) :
    Integrable (fun x => |x| * spec F x) ∧
      Line.moment (spec F) ≤ (sInf {d | dual d}-4*a)/2 := by
  let v (n : ℕ) (x : ℝ) := clipAbs n x * spec F x
  refine fatou (u := v) (fun n x => mul_nonneg (clip_between (by positivity) _).1
    (h.spec_pos x)) ?_ ?_ ?_
  · intro n
    simp only [v,clipAbs,sub_mul,mul_assoc]
    exact (clip_integrable h.spec_int _).sub ((clip_integrable h.spec_int _).const_mul _)
  · intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
    change |x| ≤ (n:ℝ) at hn
    unfold v clipAbs tent
    rw [max_eq_left (by linarith : 0 ≤ 2*n - |x|), max_eq_left (sub_nonneg.mpr hn)]
    ring
  · filter_upwards with n
    unfold v
    rw [clip_eq h.spec_int]
    apply le_of_tendsto_of_tendsto
      ((h.tent_test _).sub ((h.tent_test _).const_mul 2)) ((h.value.sub (h.zero.const_mul 4)).div_const 2)
    filter_upwards with k
    rw [← clip_eq (h.valid k).int,cost,show
      (4 * u k 0 + 2 * Line.moment (u k) - 4 * u k 0)/2 = Line.moment (u k) by ring]
    apply integral_mono_of_nonneg _ (h.valid k).finite
    · exact ae_of_all _ fun x => mul_le_mul_of_nonneg_right (clip_between (by positivity) _).2
        ((h.valid k).pos x)
    · exact ae_of_all _ fun x => mul_nonneg (clip_between (by positivity) _).1 ((h.valid k).pos x)

theorem attainment : ∃ f F, Dual f F ∧ Integrable F ∧ cost f = sInf {d | dual d} ∧
    2*f 0 = moment f ∧ moment f = sInf {d | dual d}/4 := by
  obtain ⟨u,U,F,a,h⟩ := minimizing
  have hf : Dual (spec F) F := by
    refine ⟨h.pair,h.spec_pos,fun x => ge_of_tendsto (h.point x)
      (Eventually.of_forall fun n => (h.valid n).freq x),?_,h.moment.1⟩
    rw [h.pair.origin]
    apply tendsto_nhds_unique (h.point 0)
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    exact (h.valid n).mass.symm.trans (h.valid n).origin
  have he : cost (spec F) = sInf {d | dual d} := by
    apply le_antisymm _ (csInf_le dual_lower ⟨_,_,hf,rfl⟩)
    have h0 := h.Fbound.2
    rw [hf.dual_origin h.Fbound.1] at h0
    unfold cost
    linarith [h.moment.2]
  exact ⟨_,_,hf,h.Fbound.1,he,hf.balance he⟩
