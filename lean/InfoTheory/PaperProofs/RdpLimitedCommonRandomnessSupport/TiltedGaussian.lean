import Mathlib.Probability.Moments.Tilted
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.ZeroCommunication

/-!
# Zero-message Gaussian reverse KL via exponential tilting

A negative quadratic tilt realizes equality in the Gibbs variational
inequality and tensorizes exactly on product Gaussian sources.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness
open Classical

/-- Single-letter log moment generating function of the squared norm, for negative tilts. -/
noncomputable def logPartition {d : ℕ} (lam : Fin d → ℝ) (t : ℝ) :=
  ∑ i, -(Real.log (1 - 2*t*lam i))/2

/-- Total second moment under the tilted Gaussian law. -/
noncomputable def tiltedEnergy {d : ℕ} (lam : Fin d → ℝ) (t : ℝ) :=
  ∑ i, lam i / (1 - 2*t*lam i)

/-- Reverse KL in bits per vector sample for a negative tilt. -/
noncomputable def tiltedBudget {d : ℕ} (lam : Fin d → ℝ) (t : ℝ) :=
  (t * tiltedEnergy lam t - logPartition lam t) / Real.log 2

private noncomputable def blockPower {d n : ℕ} (x : Fin n → Fin d → ℝ) :=
  ∑ j, ∑ i, (x j i)^2

private lemma scalar_partition {v t : ℝ} (hv : 0 < v) (ht : t < 0) :
    (∫ x, Real.exp (t * x^2) ∂gaussianReal 0 v.toNNReal) =
      Real.exp (-(Real.log (1-2*t*v))/2) := by
  have hvn : v.toNNReal ≠ 0 := by exact_mod_cast (Real.toNNReal_pos.mpr hv).ne'
  have hp : 0 < 1-2*t*v := by nlinarith
  have hb : 0 < 1/(2*v)-t := sub_pos.mpr (ht.trans (by positivity))
  rw [integral_gaussianReal_eq_integral_smul hvn]
  simp only [gaussianPDFReal, smul_eq_mul, Real.coe_toNNReal _ hv.le, sub_zero,
    mul_assoc, ← Real.exp_add]
  have he : ∀ x : ℝ, -x^2/(2*v)+t*x^2 = -(1/(2*v)-t)*x^2 := by intro x; ring
  simp_rw [he]
  rw [integral_const_mul, integral_gaussian]
  have hpos : 0 < (Real.sqrt (2 * (Real.pi * v)))⁻¹ * Real.sqrt (Real.pi / (1/(2*v)-t)) := by positivity
  rw [← Real.exp_log hpos]
  apply congrArg Real.exp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_inv,
    Real.log_sqrt (by positivity),Real.log_sqrt (by positivity)]
  have h : 2*(Real.pi*v) = Real.pi/(1/(2*v)-t) * (1-2*t*v) := by
    rw [div_mul_eq_mul_div,eq_div_iff hb.ne']
    field_simp
  rw [h,Real.log_mul (by positivity) hp.ne', mul_assoc (2:ℝ) t v]
  ring


private lemma block_partition {d n : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) {t : ℝ} (ht : t < 0) :
    cgf blockPower (GeneralCode.iidMeasure (vecGaussMeasure lam) n) t =
      n * logPartition lam t := by
  have hs : (∫ x, Real.exp (t * (∑ i : Fin d, (x i)^2)) ∂vecGaussMeasure lam) =
      Real.exp (logPartition lam t) := by
    unfold vecGaussMeasure logPartition
    simp_rw [Finset.mul_sum,Real.exp_sum]
    rw [integral_fintype_prod_eq_prod (fun _ : Fin d => fun x : ℝ => Real.exp (t * x^2))]
    exact Finset.prod_congr rfl fun i _ => scalar_partition (hlam i) ht
  unfold cgf mgf blockPower GeneralCode.iidMeasure
  simp_rw [Finset.mul_sum,Real.exp_sum] at hs ⊢
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => fun x : Fin d → ℝ =>
    ∏ i, Real.exp (t*(x i)^2))]
  simp only [hs,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.log_pow,Real.log_exp]


private lemma logPartition_deriv {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) {t : ℝ} (ht : t < 0) :
    HasDerivAt (logPartition lam) (tiltedEnergy lam t) t := by
  unfold logPartition tiltedEnergy
  apply HasDerivAt.fun_sum
  intro i _
  have hp : 0 < 1-2*t*lam i := by nlinarith [hlam i]
  have h := (((hasDerivAt_const t (1:ℝ)).sub
    (((hasDerivAt_id' t).const_mul (2:ℝ)).mul_const (lam i))).log hp.ne').neg.div_const (2:ℝ)
  convert h using 1
  simp only [Pi.sub_apply]
  ring


private lemma block_integrable {d n : ℕ} (lam : Fin d → ℝ)
    {t : ℝ} (ht : t < 0) :
    Integrable (fun x => Real.exp (t * blockPower x))
      (GeneralCode.iidMeasure (vecGaussMeasure lam) n) := by
  have : IsProbabilityMeasure (GeneralCode.iidMeasure (vecGaussMeasure lam) n) := by
    unfold GeneralCode.iidMeasure; infer_instance
  refine Integrable.mono' (integrable_const 1) (by apply Measurable.aestronglyMeasurable; unfold blockPower; fun_prop)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg ht.le (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)


private lemma tilted_block {d n : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) {t : ℝ} (ht : t < 0) :
    let M := GeneralCode.iidMeasure (vecGaussMeasure lam) n
    let Q := M.tilted (fun x => t * blockPower x)
    IsProbabilityMeasure Q ∧ Integrable blockPower Q ∧
      (∫ x, blockPower x ∂Q) = n * tiltedEnergy lam t ∧
      klDiv Q M = ENNReal.ofReal ((n : ℝ) * (t * tiltedEnergy lam t - logPartition lam t)) := by
  intro M Q
  have : IsProbabilityMeasure M := by unfold M GeneralCode.iidMeasure; infer_instance
  have hi := block_integrable (n := n) lam ht
  have hQ : IsProbabilityMeasure Q := isProbabilityMeasure_tilted hi
  have hmem : t ∈ interior (integrableExpSet blockPower M) := by
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [gt_mem_nhds ht] with u hu
    exact block_integrable lam hu
  have hq : Integrable blockPower Q := (memLp_tilted_mul hmem 1).integrable (by simp)
  have hder : HasDerivAt (cgf blockPower M) (n * tiltedEnergy lam t) t := by
    apply ((logPartition_deriv hlam ht).const_mul (n : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with u hu
    exact block_partition hlam hu
  have hE : (∫ x, blockPower x ∂Q) = n * tiltedEnergy lam t :=
    (integral_tilted_mul_self hmem).trans hder.deriv
  refine ⟨hQ,hq,hE,?_⟩
  have hac : Q ≪ M := tilted_absolutelyContinuous _ _
  have hll : llr Q M =ᵐ[Q] fun x => t * blockPower x - n * logPartition lam t := by
    have h := llr_tilted_left (Measure.AbsolutelyContinuous.rfl (μ := M)) hi
      (by apply Measurable.aemeasurable; unfold blockPower; fun_prop)
    refine hac.ae_le ?_
    filter_upwards [h,llr_self M] with x hx hx'
    rw [hx,hx',Pi.zero_apply,add_zero]
    exact congrArg (fun z => t * blockPower x - z) (block_partition (n := n) hlam ht)
  have hi' := (hq.const_mul t).sub (integrable_const (n * logPartition lam t))
  rw [klDiv_of_ac_of_integrable hac (hi'.congr hll.symm),integral_congr_ae hll,
    integral_sub (hq.const_mul t) (integrable_const _),integral_const_mul,hE,integral_const]
  simp only [probReal_univ,smul_eq_mul,one_mul,add_sub_cancel_right]
  congr 1
  ring


/-- Comparing the output law with the exponential tilt gives the supporting
line at the prescribed slope. The reference measure is the entire source block. -/
private lemma tilted_gibbs {d n : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) {t : ℝ} (ht : t < 0)
    (Q : Measure (Fin n → Fin d → ℝ)) [IsProbabilityMeasure Q]
    (hq : Integrable blockPower Q)
    (hdiv : klDiv Q (GeneralCode.iidMeasure (vecGaussMeasure lam) n) ≠ ⊤) :
    t * (∫ y, blockPower y ∂Q) - n * logPartition lam t ≤
      (klDiv Q (GeneralCode.iidMeasure (vecGaussMeasure lam) n)).toReal := by
  let M := GeneralCode.iidMeasure (vecGaussMeasure lam) n
  have : IsProbabilityMeasure M := by unfold M GeneralCode.iidMeasure; infer_instance
  have hi := block_integrable (n := n) lam ht
  have hT : IsProbabilityMeasure (M.tilted (fun x => t * blockPower x)) :=
    isProbabilityMeasure_tilted hi
  obtain ⟨hac,hll⟩ := klDiv_ne_top_iff.mp hdiv
  have hQT := hac.trans (absolutelyContinuous_tilted hi)
  have h := ENNReal.toReal_nonneg (a := klDiv Q (M.tilted (fun x => t * blockPower x)))
  rw [toReal_klDiv_of_measure_eq hQT (by simp),
    integral_llr_tilted_right hac (hq.const_mul t) hi hll,integral_const_mul] at h
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  rw [← block_partition (n := n) hlam ht]
  unfold cgf mgf
  linarith


private lemma power_integral {d n : ℕ}
    (Q : Measure (Fin n → Fin d → ℝ)) :
    (∫⁻ y, (∑ j, sqEuclidDist (y j) 0) ∂Q) =
      ∫⁻ y, ENNReal.ofReal (blockPower y) ∂Q := by
  apply lintegral_congr
  intro x
  unfold blockPower
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [sqEuclidDist]


private lemma tilted_budget_nonneg {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) {t : ℝ} (ht : t < 0) :
    0 ≤ t * tiltedEnergy lam t - logPartition lam t := by
  unfold tiltedEnergy logPartition
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro i _
  have hp : 0 < 1-2*t*lam i := by nlinarith [hlam i]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have h1 : t * (lam i / (1 - 2*t*lam i)) = ((1-2*t*lam i)⁻¹-1)/2 := by
    rw [← mul_div_assoc,eq_div_iff (by norm_num : (2:ℝ) ≠ 0),div_mul_eq_mul_div,
      div_eq_iff hp.ne',sub_mul,inv_mul_cancel₀ hp.ne']
    ring
  rw [h1]
  linarith


private lemma tilted_code {d n : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hn : 0 < n) {Rc t : ℝ} (hRc : 0 ≤ Rc) (ht : t < 0) :
    ∃ C : GeneralCode (Fin d → ℝ) n 0 Rc ⊤,
      C.distortion (vecGaussMeasure lam) sqEuclidDist =
        (((∑ i, lam i) + tiltedEnergy lam t : ℝ) : EReal) ∧
      generalPerRKL (vecGaussMeasure lam) n (C.outputMeasure (vecGaussMeasure lam)) =
        (tiltedBudget lam t : EReal) := by
  let μ := vecGaussMeasure lam
  let M := GeneralCode.iidMeasure μ n
  let Q := M.tilted (fun x => t * blockPower x)
  obtain ⟨hQ,hq,hE,hkl⟩ := tilted_block (n := n) hlam ht
  have : IsProbabilityMeasure Q := hQ
  obtain ⟨C,hC⟩ := zero_message_output hRc μ Q
  have hpos : 0 ≤ tiltedEnergy lam t := by
    exact Finset.sum_nonneg fun i _ => div_nonneg (hlam i).le (by nlinarith [hlam i])
  have hV : 0 ≤ ∑ i,lam i := Finset.sum_nonneg fun i _ => (hlam i).le
  have h0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hb := tilted_budget_nonneg hlam ht
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C,?_,?_⟩
  · rw [gauss_zero_distortion hlam hn hRc]
    rw [show C.outputMeasure (vecGaussMeasure lam) = Q from hC,power_integral,
      ← ofReal_integral_eq_lintegral_ofReal hq
        (Eventually.of_forall fun x => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _),hE,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
      ← mul_assoc, ENNReal.inv_mul_cancel h0 (by simp),one_mul,
      ← ENNReal.ofReal_add hV hpos,EReal.coe_ennreal_ofReal,max_eq_left (add_nonneg hV hpos)]
  · unfold generalPerRKL tiltedBudget
    rw [show C.outputMeasure (vecGaussMeasure lam) = Q from hC,hkl,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,← mul_div_assoc,
      ← mul_assoc, ENNReal.inv_mul_cancel h0 (by simp),one_mul,
      ← ENNReal.ofReal_div_of_pos hlog,EReal.coe_ennreal_ofReal,
      max_eq_left (div_nonneg hb hlog.le)]


private lemma tilted_lower {d n : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hn : 0 < n) {Rc t D P : ℝ} (hRc : 0 ≤ Rc) (ht : t < 0)
    (C : GeneralCode (Fin d → ℝ) n 0 Rc ⊤)
    (hd : C.distortion (vecGaussMeasure lam) sqEuclidDist ≤ (D : EReal))
    (hp : generalPerRKL (vecGaussMeasure lam) n (C.outputMeasure (vecGaussMeasure lam)) ≤
      (P : EReal)) :
    t * (D - ∑ i,lam i) - logPartition lam t ≤ P * Real.log 2 := by
  let μ := vecGaussMeasure lam
  let M := GeneralCode.iidMeasure μ n
  let Q := C.outputMeasure μ
  let V := ∑ i,lam i
  let L := ENNReal.ofReal (Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : L ≠ 0 := (ENNReal.ofReal_pos.mpr hlog).ne'
  have hLf : L ≠ ⊤ := ENNReal.ofReal_ne_top
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => (hlam i).le
  have h0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hn' : 0 < (n : ℝ) := by positivity
  have : IsProbabilityMeasure Q := C.isProbabilityMeasure_outputMeasure μ hRc
  have : IsProbabilityMeasure M := by unfold M GeneralCode.iidMeasure; infer_instance
  rw [gauss_zero_distortion hlam hn hRc,power_integral] at hd
  let I := ∫⁻ y, ENNReal.ofReal (blockPower y) ∂Q
  change ((ENNReal.ofReal V + (n : ℝ≥0∞)⁻¹ * I).toEReal) ≤ _ at hd
  have hfin := (not_congr EReal.coe_ennreal_eq_top_iff).mp (hd.trans_lt (EReal.coe_lt_top D)).ne
  have hi : I ≠ ⊤ := by
    intro hh
    rw [hh, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (by simp)), add_top] at hfin
    exact hfin rfl
  have hb : ∀ y : Fin n → Fin d → ℝ, 0 ≤ blockPower y := fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : Integrable blockPower Q :=
    (lintegral_ofReal_ne_top_iff_integrable (by apply Measurable.aestronglyMeasurable; unfold blockPower; fun_prop)
      (Eventually.of_forall hb)).mp hi
  rw [← EReal.coe_ennreal_toReal hfin,EReal.coe_le_coe_iff,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness),ENNReal.toReal_ofReal hV,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast] at hd
  have hie : I.toReal = ∫ y, blockPower y ∂Q :=
    (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hb) hq.aestronglyMeasurable).symm
  rw [hie, ← div_eq_inv_mul] at hd
  have hI := (div_le_iff₀ hn').mp (le_sub_left_of_add_le hd)
  change ((n : ℝ≥0∞)⁻¹ * (klDiv Q M / L)).toEReal ≤ _ at hp
  have hK := (not_congr EReal.coe_ennreal_eq_top_iff).mp (hp.trans_lt (EReal.coe_lt_top P)).ne
  have hdiv : klDiv Q M ≠ ⊤ := by
    intro hh
    rw [hh,ENNReal.top_div_of_ne_top hLf,ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (by simp))] at hK
    exact hK rfl
  rw [← EReal.coe_ennreal_toReal hK,EReal.coe_le_coe_iff,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast, ENNReal.toReal_div,
    show L.toReal = Real.log 2 from ENNReal.toReal_ofReal hlog.le, ← div_eq_inv_mul] at hp
  have hKL := (div_le_iff₀ hlog).mp ((div_le_iff₀ hn').mp hp)
  have h := tilted_gibbs hlam ht Q hq hdiv
  apply (mul_le_mul_iff_right₀ hn').mp
  linarith [mul_le_mul_of_nonpos_left hI ht.le]


/-- Every strictly negative tilt gives a point of the exact operational
zero-message reverse KL curve. The decoder uses no shared seed. -/
theorem gauss_rkl_zero_tilt {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) {Rc t : ℝ} (hRc : 0 ≤ Rc) (ht : t < 0) :
    generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerRKL (vecGaussMeasure lam)) 0 Rc ⊤ (tiltedBudget lam t) =
      (((∑ i, lam i) + tiltedEnergy lam t : ℝ) : EReal) := by
  apply le_antisymm
  · choose C hD hP using fun n => tilted_code hlam (Nat.succ_pos n) hRc ht
    refine sInf_le ⟨_,rfl,C,limsup_le_of_eventually_le ?_,limsup_le_of_eventually_le ?_⟩
    · exact Eventually.of_forall fun n => (hD n).le
    · exact Eventually.of_forall fun n => (hP n).le
  · apply le_sInf
    rintro _ ⟨D,rfl,C,hD,hP⟩
    apply EReal.coe_le_coe_iff.mpr
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h : t * (D - ∑ i,lam i) - logPartition lam t ≤ tiltedBudget lam t * Real.log 2 := by
      apply le_of_forall_pos_le_add
      intro ε he
      let δ := ε / (Real.log 2 - t)
      have hδ : 0 < δ := div_pos he (by linarith)
      have hδe : δ * (Real.log 2 - t) = ε := div_mul_cancel₀ _ (by linarith)
      obtain ⟨n,hd,hp⟩ := ((eventually_le_of_limsup_le hδ hD).and
        (eventually_le_of_limsup_le hδ hP)).exists
      have hl := tilted_lower hlam (Nat.succ_pos n) hRc ht (C n) hd hp
      linarith
    rw [tiltedBudget,div_mul_cancel₀ _ hlog.ne'] at h
    by_contra! hlt
    have hh := mul_lt_mul_of_neg_left
      (show D - (∑ i,lam i) < tiltedEnergy lam t by linarith) ht
    linarith


/-- One positive-variance mode makes the KL budget unbounded as the tilt
decreases. Continuity supplies a parameter for every positive budget. -/
private lemma budget_range {d : ℕ} (hd : 0 < d) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) {P : ℝ} (hp : 0 < P) :
    ∃ t : ℝ, t < 0 ∧ tiltedBudget lam t = P := by
  let i : Fin d := ⟨0,hd⟩
  let z := 2*P*Real.log 2+1
  let a := -(Real.exp z)/(2*lam i)
  have hi := hlam i
  have ha : a < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) (by positivity)
  have h0 : tiltedBudget lam 0 = 0 := by simp [tiltedBudget,logPartition]
  have hpos : ∀ j, 0 < 1-2*a*lam j := fun j => by nlinarith [hlam j]
  have heq : ∀ j, a * (lam j / (1-2*a*lam j)) = ((1-2*a*lam j)⁻¹-1)/2 := by
    intro j
    rw [← mul_div_assoc,eq_div_iff (by norm_num : (2:ℝ) ≠ 0),div_mul_eq_mul_div,
      div_eq_iff (hpos j).ne',sub_mul,inv_mul_cancel₀ (hpos j).ne']
    ring
  have hlo : P ≤ tiltedBudget lam a := by
    unfold tiltedBudget tiltedEnergy logPartition
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),Finset.mul_sum,← Finset.sum_sub_distrib]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ i))
    · rw [heq]
      have h1 : 2*a*lam i = -Real.exp z := by unfold a; field_simp
      have h2 : z ≤ Real.log (1-2*a*lam i) := (Real.le_log_iff_exp_le (hpos i)).mpr (by linarith)
      have h3 := inv_pos.mpr (hpos i)
      unfold z at h2
      linarith
    · rw [heq]
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (hpos j))
      rw [Real.log_inv] at h
      linarith
  have hc : ContinuousOn (tiltedBudget lam) (Set.Icc a 0) := by
    intro t ht
    have hne : ∀ j, 1-2*t*lam j ≠ 0 := fun j => by nlinarith [hlam j,ht.2]
    apply ContinuousAt.continuousWithinAt
    unfold tiltedBudget tiltedEnergy logPartition
    fun_prop (disch := first | exact hne _ | positivity)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' ha.le hc (show P ∈ Set.Icc _ _ from ⟨by linarith,hlo⟩)
  exact ⟨t,lt_of_le_of_ne ht.2 (by intro h; subst t; linarith),he⟩


/-- At every positive reverse KL budget the optimum is reached by an
independent Gaussian tilt. The parameter describes the whole curve. -/
theorem gauss_rkl_zero_communication {d : ℕ} (hd : 0 < d) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) {Rc P : ℝ} (hRc : 0 ≤ Rc) (hp : 0 < P) :
    ∃ t : ℝ, t < 0 ∧ tiltedBudget lam t = P ∧
      generalDStar (vecGaussMeasure lam) sqEuclidDist
        (generalPerRKL (vecGaussMeasure lam)) 0 Rc ⊤ P =
        (((∑ i, lam i) + tiltedEnergy lam t : ℝ) : EReal) := by
  obtain ⟨t,ht,he⟩ := budget_range hd hlam hp
  subst P
  exact ⟨t,ht,rfl,gauss_rkl_zero_tilt hlam hRc ht⟩


/-- Zero communication and vanishing normalized reverse KL force an
output energy at least that of the source. Independent resampling attains it. -/
theorem gauss_rkl_zero_endpoint {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) {Rc : ℝ} (hRc : 0 ≤ Rc) :
    generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerRKL (vecGaussMeasure lam)) 0 Rc ⊤ 0 =
      ((2 * (∑ i,lam i) : ℝ) : EReal) := by
  let μ := vecGaussMeasure lam
  let V := ∑ i,lam i
  have hc : ContinuousAt (tiltedEnergy lam) 0 := by
    unfold tiltedEnergy
    fun_prop (disch := simp)
  apply le_antisymm
  · have hb : ContinuousAt (tiltedBudget lam) 0 := by
      unfold tiltedBudget logPartition
      fun_prop (disch := simp)
    have hb0 : tiltedBudget lam 0 = 0 := by simp [tiltedBudget,logPartition]
    refine sInf_le ⟨_,rfl,?_⟩
    unfold GeneralAchievable
    apply diagonal_codes (A := fun n => GeneralCode (Fin d → ℝ) (n+1) 0 Rc ⊤)
      (D := fun n C => C.distortion μ sqEuclidDist)
      (P := fun n C => generalPerRKL μ (n+1) (C.outputMeasure μ))
    · intro n
      obtain ⟨C,_⟩ := tilted_code hlam (Nat.succ_pos n) hRc (by norm_num : (-1:ℝ)<0)
      exact ⟨C⟩
    intro ε he
    have hev : ∀ᶠ t in 𝓝[<] (0:ℝ), tiltedBudget lam t < ε :=
      (hb.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by rwa [hb0]))
    obtain ⟨t,ht,hε⟩ := ((show ∀ᶠ t in 𝓝[<] (0:ℝ), t < 0 from self_mem_nhdsWithin).and hev).exists
    have hw : tiltedEnergy lam t ≤ V := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact div_le_self (hlam i).le (by nlinarith [hlam i])
    apply Eventually.of_forall
    intro n
    obtain ⟨C,hD,hP⟩ := tilted_code hlam (Nat.succ_pos n) hRc ht
    refine ⟨C,hD.le.trans (EReal.coe_le_coe_iff.mpr ?_),hP.le.trans
      (EReal.coe_le_coe_iff.mpr (by linarith))⟩
    change V + tiltedEnergy lam t ≤ 2*V
    linarith
  · have ht : Tendsto (fun t => ((V+tiltedEnergy lam t : ℝ) : EReal)) (𝓝[<] (0:ℝ))
        (𝓝 ((2*V : ℝ) : EReal)) := by
      apply EReal.tendsto_coe.mpr
      have h := (tendsto_const_nhds (x := V)).add
        (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0)))
      simpa [tiltedEnergy,V,two_mul] using h
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hneg : t < 0 := ht'
    rw [← gauss_rkl_zero_tilt hlam hRc hneg]
    apply le_sInf
    rintro _ ⟨D,rfl,C,hD,hP⟩
    exact sInf_le ⟨D,rfl,C,hD,hP.trans (EReal.coe_le_coe_iff.mpr
      (div_nonneg (tilted_budget_nonneg hlam hneg) (Real.log_nonneg (by norm_num))))⟩


end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
