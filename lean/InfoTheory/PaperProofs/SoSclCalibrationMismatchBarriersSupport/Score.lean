import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ListConverse
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ProductBits
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Truncated

/-! Derive the BSC mixture law directly from a normalized symmetric channel. -/
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Prefix.Code.Binary
open MeasureTheory Real Dispersion Cdf Filter
open scoped Classical ENNReal

universe u
variable {Y : Type u} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    (B : Binary ν)

def noise := ν.withDensity fun y => ENNReal.ofReal (B.w 0 y)

def mixture (ν : Measure Y) := (2 : ℝ≥0∞)⁻¹ • ν

def cross (y : Y) := min (B.w 0 y) (B.w 1 y)

def entropy := ∫ y, H (B.cross y) ∂mixture ν

def score (y : Y) := raw B.entropy (B.w 0 y)

omit [IsFiniteMeasure ν] in
instance : IsProbabilityMeasure B.noise := by
  constructor
  rw [noise,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (B.int 0) (Eventually.of_forall (B.pos 0)), B.norm]
  simp

include B in
theorem mix_probability : IsProbabilityMeasure (mixture ν) := by
  constructor
  have h := B.mass
  unfold Measure.real at h
  have e : ν Set.univ = 2 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν Set.univ), h]; norm_num
  simp [mixture,e,ENNReal.inv_mul_cancel]

omit [IsFiniteMeasure ν] in
theorem box (y : Y) : B.cross y ∈ Set.Icc (0:ℝ) (1/2) := by
  refine ⟨le_min (B.pos 0 y) (B.pos 1 y),?_⟩
  unfold cross
  rcases le_total (B.w 0 y) (B.w 1 y) with e|e
  · rw [min_eq_left e]; linarith [B.sum y]
  rw [min_eq_right e]; linarith [B.sum y]

theorem score_law : ScoreLaw B.noise (mixture ν) B.score B.cross B.entropy := by
  have := B.mix_probability
  have iq : Integrable (fun y => H (B.cross y)) (mixture ν) := by
    apply (integrable_const (1:ℝ)).mono'
    · exact ((binEntropy_continuous.measurable.comp
        ((B.measurable 0).min (B.measurable 1))).div_const (log 2)).aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    have hl : 0 < log 2 := log_pos (by norm_num)
    have hu : B.cross y ≤ 1 := (B.box y).2.trans (by norm_num)
    rw [H,norm_eq_abs,abs_of_nonneg (div_nonneg (binEntropy_nonneg (B.box y).1 hu) hl.le)]
    exact (div_le_one hl).mpr binEntropy_le_log_two
  refine ⟨measurable_const.add ((B.measurable 0).log.div_const _), ?_,B.box,iq,rfl,?_⟩
  · intro y
    have he : B.entropy ≤ 1 := by
      unfold entropy
      simpa using integral_mono iq (integrable_const (1:ℝ)) (fun y =>
        (div_le_one (log_pos (by norm_num : (1:ℝ)<2))).mpr (binEntropy_le_log_two (p := B.cross y)))
    have hn := log_nonpos (B.pos 0 y) (show B.w 0 y ≤ 1 by linarith [B.sum y,B.pos 1 y])
    exact (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hn
      (log_nonneg (by norm_num)))).trans he
  intro f _ hf
  let F (y : Y) := B.w 0 y * f (B.score y)
  have iF : Integrable F ν := by
    rw [noise, integrable_withDensity_iff_integrable_smul' (B.measurable 0).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hf
    simpa [F,ENNReal.toReal_ofReal (B.pos 0 _)] using hf
  have eq (y : Y) : pair (B.cross y) (fun p => f (raw B.entropy p)) =
      F y + F (B.turn 1 y) := by
    unfold pair cross F score
    rw [B.cov,zero_add]
    rcases le_total (B.w 0 y) (B.w 1 y) with e|e
    · rw [min_eq_left e,show 1-B.w 0 y=B.w 1 y by linarith [B.sum y]]
    rw [min_eq_right e,show 1-B.w 1 y=B.w 0 y by linarith [B.sum y],add_comm]
  simp_rw [eq]
  have iG : Integrable (fun y => F (B.turn 1 y)) ν := (B.keep 1).integrable_comp_of_integrable iF
  refine ⟨(iF.add iG).smul_measure (by simp),?_⟩
  rw [noise,integral_withDensity_eq_integral_toReal_smul (B.measurable 0).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),mixture,integral_smul_measure,
    integral_add iF iG,(B.keep 1).integral_comp' F]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (B.pos 0 _),ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,F]
  ring


variable {M : ℕ}
def word (u : Fin M → ZMod 2) (y : Fin M → Y) := ∏ j, B.w (u j) (y j)

omit [IsFiniteMeasure ν] in
theorem word_pos (u : Fin M → ZMod 2) (y : Fin M → Y) : 0 ≤ B.word u y :=
  Finset.prod_nonneg fun _ _ => B.pos _ _

omit [IsFiniteMeasure ν] in
theorem word_meas (u : Fin M → ZMod 2) : Measurable (B.word u) :=
  Finset.measurable_fun_prod Finset.univ (f := fun j (y : Fin M → Y) => B.w (u j) (y j))
    fun j _ => (B.measurable (u j)).comp (measurable_pi_apply j)

theorem word_int (u : Fin M → ZMod 2) : Integrable (B.word u) (product ν M) :=
  Integrable.fintype_prod_dep (f := fun j => B.w (u j)) fun _ => B.int _

theorem noise_product (M : ℕ) :
    iid B.noise M = (product ν M).withDensity (fun y => ENNReal.ofReal (B.word 0 y)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (B.word_int 0).integrableOn
      (Eventually.of_forall (B.word_pos 0)),product,Measure.restrict_pi_pi]
  unfold word
  simp only [Pi.zero_apply]
  rw [integral_fintype_prod_eq_prod (fun _ : Fin M => B.w 0)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ =>
    integral_nonneg (μ := ν.restrict (s j)) (B.pos 0))]
  apply Finset.prod_congr rfl
  intro j _
  rw [noise,withDensity_apply _ (hs j),← ofReal_integral_eq_lintegral_ofReal
    (B.int 0).integrableOn (Eventually.of_forall (B.pos 0))]


def threshold (M K L : ℕ) (h : ℝ) :=
  K - (M:ℝ)*(1-h) - log L / log 2 - (log M / log 2)/2

omit [IsFiniteMeasure ν] in
theorem likelihood {K L : ℕ} (hm : 0 < M) (hl : 0 < L) (y : Fin M → Y)
    (hs : ∑ j, B.score (y j) ≤ threshold M K L B.entropy) :
    B.word 0 y / 2^K ≤ (1/√(M:ℝ)/L)*(1/2^M) := by
  rcases (B.word_pos 0 y).eq_or_lt with hz | hp
  · rw [← hz,zero_div]; positivity
  have m : (0:ℝ) < M := by positivity
  have l : (0:ℝ) < L := by positivity
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have nz (j : Fin M) (_ : j ∈ Finset.univ) : B.w 0 (y j) ≠ 0 := by
    intro hz
    apply hp.ne'
    unfold word
    exact Finset.prod_eq_zero (Finset.mem_univ j) hz
  have hw : log (B.word 0 y) = ∑ j, log (B.w 0 (y j)) := log_prod nz
  simp only [score,raw,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div,← hw,threshold] at hs
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_div hp.ne' (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_div (by positivity) l.ne',log_div one_ne_zero (by positivity),
    log_div one_ne_zero (by positivity),log_sqrt m.le,log_pow,log_one]
  have e := mul_le_mul_of_nonneg_right hs h2.le
  field_simp at e
  linarith


theorem integral_zero {K L : ℕ} (hm : 0 < M) (hl : 0 < L)
    (u : Fin M → ZMod 2) :
    (iid B.noise M).real {ω | ∑ j, B.score (ω j) ≤ threshold M K L B.entropy} / 2^K ≤
    ∫ y, ({y | B.word u y / 2^K ≤ (1/√(M:ℝ)/L)*(1/2^M)} : Set (Fin M → Y)).indicator
      (fun y => B.word u y / 2^K) y ∂product ν M := by
  let S := {ω : Fin M → Y | ∑ j, B.score (ω j) ≤ threshold M K L B.entropy}
  let t := (1/√(M:ℝ)/L)*(1/2^M)
  let T (u : Fin M → ZMod 2) := {y | B.word u y / 2^K ≤ t}
  let F (u : Fin M → ZMod 2) := (T u).indicator (fun y => B.word u y / 2^K)
  have hs : MeasurableSet S := measurableSet_le
    (Finset.measurable_fun_sum _ fun j _ => B.score_law.measurable.comp (measurable_pi_apply j))
    measurable_const
  have ht (u : Fin M → ZMod 2) : MeasurableSet (T u) :=
    measurableSet_le ((B.word_meas u).div_const _) measurable_const
  have e : (iid B.noise M).real S = ∫ y in S, B.word 0 y ∂product ν M := by
    unfold Measure.real
    rw [B.noise_product,withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal (B.word_int 0).integrableOn
        (Eventually.of_forall (B.word_pos 0)),ENNReal.toReal_ofReal (integral_nonneg (B.word_pos 0))]
  let g : (Fin M → Y) ≃ᵐ (Fin M → Y) := MeasurableEquiv.piCongrRight fun j => B.turn (u j)
  have hg : MeasurePreserving g (product ν M) (product ν M) :=
    measurePreserving_pi _ _ (f := fun j => B.turn (u j)) fun j => B.keep _
  have eg (y : Fin M → Y) : B.word 0 (g y) = B.word u y := by
    apply Finset.prod_congr rfl
    intro j _
    change B.w 0 (B.turn (u j) (y j)) = _
    rw [B.cov,zero_add]
  have eq (y : Fin M → Y) : F u y = F 0 (g y) := by
    simp [F,T,Set.indicator,eg]
  change (iid B.noise M).real S / 2^K ≤ ∫ y, F u y ∂product ν M
  simp_rw [eq]
  rw [hg.integral_comp' (F 0),e,← integral_indicator hs,← integral_div]
  apply integral_mono (((B.word_int 0).indicator hs).div_const _)
    (((B.word_int 0).div_const _).indicator (ht 0))
  intro y
  by_cases hy : y ∈ S
  · have h : y ∈ T 0 := B.likelihood hm hl y hy
    simp [h,hy]
  simp only [Set.indicator_of_notMem hy,zero_div]
  exact Set.indicator_nonneg (fun y _ => div_nonneg (B.word_pos 0 y) (by positivity)) _


variable {C : Type*} [Fintype C] {K L : ℕ}

/-- Probability of list failure, averaging over equiprobable messages. -/
def errorList (K : ℕ) (enc : C → Fin M → ZMod 2) (list : (Fin M → Y) → Finset C) :=
  ∫ y, ∑ c, ({y | c ∉ list y} : Set (Fin M → Y)).indicator
    (fun y => B.word (enc c) y / 2^K) y ∂product ν M

theorem meta_converse (hm : 0 < M) (hl : 0 < L) (enc : C → Fin M → ZMod 2)
    (dim : Fintype.card C = 2^K) (list : (Fin M → Y) → Finset C)
    (size : ∀ y, (list y).card ≤ L) (meas : ∀ c, MeasurableSet {y | c ∉ list y}) :
    (iid B.noise M).real {ω | ∑ j, B.score (ω j) ≤ threshold M K L B.entropy} -
      1/√(M:ℝ) ≤ B.errorList K enc list := by
  let w (c : C) (y : Fin M → Y) := B.word (enc c) y / 2^K
  let q (_ : Fin M → Y) := (1:ℝ)/2^M
  let t := 1/√(M:ℝ)/L
  have : IsFiniteMeasure (product ν M) := by unfold product; infer_instance
  have norm : (∫ y, q y ∂product ν M) = 1 := by
    have h := B.mass
    unfold Measure.real at h
    unfold q product
    rw [integral_const,Measure.real,Measure.pi_univ]
    simp [h,smul_eq_mul]
  have iw (c : C) : Integrable (w c) (product ν M) := (B.word_int _).div_const _
  have h := ListBound.converse w q t L list iw
    (fun c y => div_nonneg (B.word_pos _ _) (by positivity))
    (integrable_const _) (fun y => by unfold q; positivity) norm
    (by unfold t; positivity) size meas
  have ht : t*L = 1/√(M:ℝ) := div_mul_cancel₀ _ (by positivity)
  rw [ht] at h
  apply le_trans _ h
  refine sub_le_sub ?_ le_rfl
  let F (c : C) := ({y | w c y ≤ t*q y} : Set (Fin M → Y)).indicator (w c)
  have iF (c : C) : Integrable (F c) (product ν M) :=
    (iw c).indicator (measurableSet_le ((B.word_meas _).div_const _) measurable_const)
  rw [integral_finsetSum _ (f := F) (fun c _ => iF c)]
  have e := Finset.sum_le_sum (s := Finset.univ) (fun c _ =>
    B.integral_zero (K:=K) hm hl (enc c))
  have eq (x : ℝ) : 2^K * (x/2^K) = x := by field_simp
  simpa [F,w,t,q,dim,eq] using e


/-- Lemma 1(c), with one explicitly cited input, for arbitrary measurable
list decoding. The law is the zero-input channel by BMS symmetry. -/
theorem list_lower (be : Shevtsova.{u}) (hm : 16 ≤ M) (hl : 0 < L)
    (enc : C → Fin M → ZMod 2) (dim : Fintype.card C = 2^K)
    (list : (Fin M → Y) → Finset C) (size : ∀ y, (list y).card ≤ L)
    (meas : ∀ c, MeasurableSet {y | c ∉ list y}) {δ : ℝ} (hd : 0 < δ)
    (he : δ ≤ B.entropy*(1-B.entropy))
    (tail : 22*(log (M:ℝ)/log 2)/(M:ℝ)^2 ≤ B.entropy*(1-B.entropy)) :
    let b := log (M:ℝ)/log 2
    let Z := fun y => max (B.score y) (-(2*b))
    let a := ∫ y, Z y ∂B.noise
    let V := ∫ y, (Z y-a)^2 ∂B.noise
    a ≤ 2*b/(M:ℝ)^2 ∧ B.entropy*(1-B.entropy)/2 ≤ V ∧
    Φ ((threshold M K L B.entropy-2*b/M)/√((M:ℝ)*V)) - 4*b/√((M:ℝ)*δ) -
      1/√(M:ℝ) ≤ B.errorList K enc list := by
  have := B.mix_probability
  obtain ⟨ha,hv,hi⟩ := Cdf.tail_lower B.score_law be hm hd he tail (threshold M K L B.entropy)
  exact ⟨ha,hv,(sub_le_sub hi le_rfl).trans (B.meta_converse (by omega) hl enc dim list size meas)⟩

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Prefix.Code.Binary
