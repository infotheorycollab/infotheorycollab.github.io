import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianList
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.CellLift

/-!
# Gaussian test channels

Tilt a product of independent Gaussian vectors by the information density.
Completing the square in either direction identifies the two marginals
and gives the first moments needed after quantization.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.TestChannel
open Classical GaussianList

abbrev Vec (d : ℕ) := Fin d → ℝ

variable {d : ℕ} {v w l a : Vec d}

noncomputable def shift (a w : Vec d) :=
  Measure.pi (fun i => gaussianReal (a i) (w i).toNNReal)

instance (a w : Vec d) : IsProbabilityMeasure (shift a w) := by
  unfold shift;infer_instance

noncomputable def info (v w a x : Vec d) :=
  ∑ i, score (v i) (w i) (a i) (x i)

private lemma scalar_shift {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (a : ℝ) :
    (gaussianReal 0 v.toNNReal).withDensity (fun x => ENNReal.ofReal (Real.exp (score v w a x))) =
      gaussianReal a w.toNNReal := by
  have hvn : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hwn : w.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hw).ne'
  have he : ∀ x : ℝ, gaussianPDFReal 0 v.toNNReal x *
      Real.exp (score v w a x) = gaussianPDFReal a w.toNNReal x := by
    intro x
    unfold score gaussianPDFReal
    rw [Real.coe_toNNReal _ hv.le,Real.coe_toNNReal _ hw.le,sub_zero,
      mul_assoc,← Real.exp_add,
      show -x^2/(2*v)+(x^2/(2*v)-(x-a)^2/(2*w)+Real.log (v/w)/2) =
        Real.log (v/w)/2+ -(x-a)^2/(2*w) by ring,
      Real.exp_add,Real.exp_half,Real.exp_log (by positivity),← mul_assoc]
    congr 1
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),
      Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),Real.sqrt_div hv.le]
    field_simp
  rw [gaussianReal_of_var_ne_zero _ hvn,gaussianReal_of_var_ne_zero _ hwn,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold score;fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply,gaussianPDF,← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),he]

lemma shift_density (hv : ∀ i,0 < v i) (hw : ∀ i,0 < w i) (a : Vec d) :
    (vecGaussMeasure v).withDensity (fun x => ENNReal.ofReal (Real.exp (info v w a x))) =
      shift a w := by
  let M := fun i => gaussianReal 0 (v i).toNNReal
  let N := fun i => gaussianReal (a i) (w i).toNNReal
  let f := fun i x => Real.exp (score (v i) (w i) (a i) x)
  have hm : ∀ i,Measurable (f i) := by intro i;unfold f score;fun_prop
  have hf : ∀ i S,MeasurableSet S → (∫ x in S, f i x ∂M i) = (N i S).toReal := by
    intro i S hS
    have hh := scalar_shift (hv i) (hw i) (a i)
    unfold N
    rw [← hh,withDensity_apply _ hS]
    exact integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (hm i).aestronglyMeasurable
  have hfull : (∫ x,Real.exp (info v w a x) ∂vecGaussMeasure v) = 1 := by
    unfold info vecGaussMeasure
    simp_rw [Real.exp_sum]
    rw [integral_fintype_prod_eq_prod f]
    refine Finset.prod_eq_one fun i _ => ?_
    simpa using hf i Set.univ MeasurableSet.univ
  have hi : Integrable (fun x => Real.exp (info v w a x)) (vecGaussMeasure v) :=
    Integrable.of_integral_ne_zero (by rw [hfull];norm_num)
  symm
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS),
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  unfold info vecGaussMeasure
  simp_rw [Real.exp_sum]
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod f]
  have he : ∀ i, (∫ x in S i,f i x ∂M i) = (N i (S i)).toReal := fun i => hf i _ (hS i)
  change ENNReal.ofReal (∏ i, ∫ x in S i,f i x ∂M i) = _
  simp_rw [he]
  rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
  exact Finset.prod_congr rfl fun i _ => ENNReal.ofReal_toReal (measure_ne_top _ _)

lemma density_kl {X : Type*} [MeasurableSpace X] {M Q : Measure X}
    [IsProbabilityMeasure M] [IsProbabilityMeasure Q] {f : X → ℝ}
    (hf : Measurable f) (hi : Integrable f Q)
    (he : M.withDensity (fun x => ENNReal.ofReal (Real.exp (f x))) = Q) :
    klDiv Q M = ENNReal.ofReal (∫ x,f x ∂Q) := by
  have ha : Q ≪ M := he ▸ withDensity_absolutelyContinuous _ _
  have hll : llr Q M =ᵐ[Q] f := by
    have hh : Q.rnDeriv M =ᵐ[M] fun x => ENNReal.ofReal (Real.exp (f x)) :=
      he ▸ Measure.rnDeriv_withDensity M (hf.exp.ennreal_ofReal)
    filter_upwards [ha.ae_le hh] with x hx
    rw [llr,hx,ENNReal.toReal_ofReal (Real.exp_pos _).le,Real.log_exp]
  rw [klDiv_of_ac_of_integrable ha (hi.congr hll.symm),integral_congr_ae hll,
    probReal_univ,probReal_univ,add_sub_cancel_right]

lemma moment (hv : ∀ i,0 < v i) (i : Fin d) :
    Integrable (fun x => (x i)^2) (vecGaussMeasure v) ∧
      (∫ x,(x i)^2 ∂vecGaussMeasure v) = v i := by
  refine ⟨integrable_comp_eval (μ := fun j => gaussianReal 0 (v j).toNNReal)
    (f := fun x : ℝ => x^2) (i := i) (memLp_id_gaussianReal 2).integrable_sq,?_⟩
  unfold vecGaussMeasure
  rw [integral_comp_eval (μ := fun j => gaussianReal 0 (v j).toNNReal)
    (i := i) (f := fun x : ℝ => x^2) (measurable_id.pow_const 2).aestronglyMeasurable]
  have h := variance_fun_id_gaussianReal (μ := 0) (v := (v i).toNNReal)
  rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at h
  simpa [Real.coe_toNNReal _ (hv i).le] using h

lemma marginal_kl (hv : ∀ i,0 < v i) (hl : ∀ i,0 < l i) :
    klDiv (vecGaussMeasure v) (vecGaussMeasure l) =
      ENNReal.ofReal ((∑ i,phi2 (v i/l i)) * Real.log 2) := by
  have hi : ∀ i, Integrable (fun x : Vec d => score (l i) (v i) 0 (x i)) (vecGaussMeasure v) := by
    intro i
    simp only [score,sub_zero]
    exact (((moment hv i).1.div_const _).sub ((moment hv i).1.div_const _)).add (integrable_const _)
  rw [density_kl (f := info l v 0) (by unfold info score Vec;fun_prop)
    (integrable_finsetSum _ (fun i _ => hi i)) (shift_density hl hv 0)]
  unfold info
  simp only [Pi.zero_apply]
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi' := (moment hv i).1
  simp only [score,sub_zero]
  rw [integral_add (show Integrable (fun x : Vec d => (x i)^2/(2*l i)-(x i)^2/(2*v i))
    (vecGaussMeasure v) from (hi'.div_const _).sub (hi'.div_const _)) (integrable_const _),
    integral_sub (hi'.div_const _) (hi'.div_const _),integral_div,integral_div,
    (moment hv i).2,integral_const,probReal_univ,smul_eq_mul,one_mul]
  have hh := hv i
  have hj := hl i
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold phi2
  rw [Real.log_div hj.ne' hh.ne',Real.log_div hh.ne' hj.ne']
  field_simp
  ring

noncomputable def logRatio (v w a : Vec d) (b : Vec d × Vec d) :=
  info v w (fun i => a i*b.1 i) b.2

noncomputable def joint (v w a : Vec d) :=
  ((vecGaussMeasure (fun _ : Fin d => 1)).prod (vecGaussMeasure v)).withDensity
    (fun b => ENNReal.ofReal (Real.exp (logRatio v w a b)))

lemma joint_lintegral (hv : ∀ i,0 < v i) (hw : ∀ i,0 < w i) (a : Vec d)
    (f : Vec d × Vec d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b,f b ∂joint v w a) = ∫⁻ z, ∫⁻ x,f (z,x) ∂shift (fun i => a i*z i) w
      ∂vecGaussMeasure (fun _ : Fin d => 1) := by
  let g := fun b => ENNReal.ofReal (Real.exp (logRatio v w a b))
  have hg : Measurable g := by unfold g logRatio info score Vec;fun_prop
  unfold joint
  rw [lintegral_withDensity_eq_lintegral_mul _ hg hf,lintegral_prod _ (hg.mul hf).aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [← shift_density hv hw (fun i => a i*z i),lintegral_withDensity_eq_lintegral_mul _
    (by unfold info score Vec;fun_prop) (show Measurable (fun x => f (z,x)) from hf.comp measurable_prodMk_left)]
  rfl

lemma joint_fst (hv : ∀ i,0 < v i) (hw : ∀ i,0 < w i) (a : Vec d) :
    (joint v w a).map Prod.fst = vecGaussMeasure (fun _ : Fin d => 1) := by
  ext S hS
  rw [Measure.map_apply measurable_fst hS,← lintegral_indicator_one
    (measurable_fst hS)]
  simp only [Pi.one_def]
  rw [joint_lintegral hv hw a _ (measurable_const.indicator (measurable_fst hS))]
  have he : ∀ z : Vec d, (∫⁻ x, (Prod.fst ⁻¹' S).indicator (fun _ => (1:ℝ≥0∞)) (z,x)
      ∂shift (fun i => a i*z i) w) = S.indicator (fun _ => (1:ℝ≥0∞)) z := by
    intro z
    by_cases h : z ∈ S <;> simp [Set.indicator,h]
  simp_rw [he]
  exact lintegral_indicator_one hS

lemma joint_snd (hv : ∀ i,0 < v i) (hw : ∀ i,0 < w i)
    (ha : ∀ i,(a i)^2+w i=v i) :
    (joint v w a).map Prod.snd = vecGaussMeasure v := by
  let W := fun i => w i/v i
  let F := fun x : Vec d => fun i => a i/v i*x i
  have hW : ∀ i, 0 < W i := fun i => div_pos (hw i) (hv i)
  have he : ∀ z x : Vec d, logRatio v w a (z,x) =
      info (fun _ => 1) W (F x) z := by
    intro z x
    unfold logRatio info
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hv i
    have hj := hw i
    simp only [score,W,F,one_div,inv_div]
    field_simp
    linear_combination ((x i)^2-(z i)^2*v i) * ha i
  ext S hS
  rw [Measure.map_apply measurable_snd hS]
  unfold joint
  rw [withDensity_apply _ (measurable_snd hS),← lintegral_indicator (measurable_snd hS),
    lintegral_prod_symm _ ((show Measurable (fun b => ENNReal.ofReal (Real.exp (logRatio v w a b))) by unfold logRatio info score Vec; fun_prop).indicator (measurable_snd hS)).aemeasurable]
  have hg : ∀ x : Vec d, (∫⁻ z, (Prod.snd ⁻¹' S).indicator
        (fun b => ENNReal.ofReal (Real.exp (logRatio v w a b))) (z,x)
      ∂vecGaussMeasure (fun _ => 1)) = S.indicator (fun _ => (1:ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ S
    · simp only [Set.indicator,Set.mem_preimage,hx,ite_true,he]
      have hh := shift_density (fun _ : Fin d => zero_lt_one) hW (F x)
      have ht := congrArg (fun M : Measure (Vec d) => M Set.univ) hh
      simpa [withDensity_apply] using ht
    · simp [Set.indicator,hx]
  simp_rw [hg]
  exact lintegral_indicator_one hS

lemma joint_integral (hv : ∀ i,0 < v i) (hw : ∀ i,0 < w i) (a : Vec d)
    {f : Vec d × Vec d → ℝ} (hf : Integrable f (joint v w a)) :
    (∫ b,f b ∂joint v w a) = ∫ z, ∫ x,f (z,x) ∂shift (fun i => a i*z i) w
      ∂vecGaussMeasure (fun _ : Fin d => 1) := by
  let g := fun b => ENNReal.ofReal (Real.exp (logRatio v w a b))
  have hg : Measurable g := by unfold g logRatio info score Vec;fun_prop
  rw [joint,integral_withDensity_eq_integral_toReal_smul hg
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_prod _ ((integrable_withDensity_iff_integrable_smul' hg
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← shift_density hv hw (fun i => a i*z i),integral_withDensity_eq_integral_toReal_smul
    (by unfold info score;fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

lemma joint_coordinate (hv : ∀ i,0 < v i) (hw : ∀ i,0 < w i)
    (ha : ∀ i,(a i)^2+w i=v i) (i : Fin d) :
    Integrable (fun b => (b.2 i)^2) (joint v w a) ∧
      (∫ b,(b.2 i)^2 ∂joint v w a) = v i := by
  have h := (moment hv i).1
  rw [← joint_snd hv hw ha] at h
  refine ⟨h.comp_measurable measurable_snd,?_⟩
  exact (integral_map measurable_snd.aemeasurable h.aestronglyMeasurable).symm.trans
    (by rw [joint_snd hv hw ha]; exact (moment hv i).2)

lemma joint_error (hv : ∀ i,0 < v i) (hw : ∀ i,0 < w i)
    (ha : ∀ i,(a i)^2+w i=v i) (i : Fin d) :
    Integrable (fun b => (b.2 i-a i*b.1 i)^2) (joint v w a) ∧
      (∫ b,(b.2 i-a i*b.1 i)^2 ∂joint v w a) = w i := by
  have h := (moment (fun _ : Fin d => zero_lt_one) i).1
  rw [← joint_fst hv hw a] at h
  have hi := (h.comp_measurable measurable_fst).const_mul ((a i)^2)
  have hx := (joint_coordinate hv hw ha i).1
  have he : Integrable (fun b => (b.2 i-a i*b.1 i)^2) (joint v w a) := by
    apply ((hx.add hi).const_mul 2).mono'
      (by apply Measurable.aestronglyMeasurable;fun_prop)
    apply Eventually.of_forall
    intro b
    change ‖(b.2 i-a i*b.1 i)^2‖ ≤ 2*((b.2 i)^2+(a i)^2*(b.1 i)^2)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (b.2 i+a i*b.1 i)]
  refine ⟨he,?_⟩
  rw [joint_integral hv hw a he]
  have heq : ∀ z : Vec d,
      (∫ x,(x i-a i*z i)^2 ∂shift (fun j => a j*z j) w) = w i := by
    intro z
    unfold shift
    rw [integral_comp_eval (μ := fun j => gaussianReal (a j*z j) (w j).toNNReal)
      (f := fun x : ℝ => (x-a i*z i)^2) (i := i) (by apply Measurable.aestronglyMeasurable;fun_prop)]
    have hv' := variance_fun_id_gaussianReal (μ := a i*z i) (v := (w i).toNNReal)
    rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at hv'
    simpa [Real.coe_toNNReal _ (hw i).le] using hv'
  simp [heq]

lemma joint_probability (hv : ∀ i,0 < v i) (hw : ∀ i,0 < w i)
    (a : Vec d) : IsProbabilityMeasure (joint v w a) := by
  constructor
  have h := joint_fst hv hw a
  have hh := congrArg (fun M : Measure (Vec d) => M Set.univ) h
  simpa [Measure.map_apply measurable_fst] using hh

lemma joint_mean (hv : ∀ i,0 < v i) (hw : ∀ i,0 < w i)
    (ha : ∀ i,(a i)^2+w i=v i) (i : Fin d)
    {S : Set (Vec d)} (hS : MeasurableSet S) :
    (∫ b in Prod.fst ⁻¹' S,b.2 i ∂joint v w a) =
      a i * ∫ z in S,z i ∂vecGaussMeasure (fun _ : Fin d => 1) := by
  have := joint_probability hv hw a
  have hi : Integrable (fun b : Vec d × Vec d => b.2 i) (joint v w a) :=
    ((memLp_two_iff_integrable_sq
      (by apply Measurable.aestronglyMeasurable;fun_prop)).mpr
      (joint_coordinate hv hw ha i).1).integrable (by norm_num)
  rw [← integral_indicator (measurable_fst hS),← integral_indicator hS,
    joint_integral hv hw a (hi.indicator (measurable_fst hS)),← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ S
  · simp only [Set.indicator,Set.mem_preimage,hz,ite_true,shift]
    rw [integral_comp_eval (μ := fun j => gaussianReal (a j*z j) (w j).toNNReal)
      (f := fun x : ℝ => x) (i := i) (by apply Measurable.aestronglyMeasurable;fun_prop)]
    exact integral_id_gaussianReal
  · simp [Set.indicator,hz]

lemma joint_kl (hv : ∀ i,0 < v i) (hw : ∀ i,0 < w i)
    (ha : ∀ i,(a i)^2+w i=v i) :
    klDiv (joint v w a) ((vecGaussMeasure (fun _ => 1)).prod (vecGaussMeasure v)) =
      ENNReal.ofReal (∑ i, Real.log (v i/w i)/2) := by
  have := joint_probability hv hw a
  let g := fun i (b : Vec d × Vec d) => score (v i) (w i) (a i*b.1 i) (b.2 i)
  have hi : ∀ i,Integrable (g i) (joint v w a) :=
    fun i => ((((joint_coordinate hv hw ha i).1.div_const _).sub
      ((joint_error hv hw ha i).1.div_const _)).add (integrable_const _))
  rw [density_kl (Q := joint v w a) (M := (vecGaussMeasure (fun _ => 1)).prod (vecGaussMeasure v)) (f := logRatio v w a) (by unfold logRatio info score Vec;fun_prop)
    (integrable_finsetSum Finset.univ (fun i _ => hi i)) rfl]
  change ENNReal.ofReal (∫ b,∑ i,g i b ∂joint v w a) = _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hx,hx'⟩ := joint_coordinate hv hw ha i
  obtain ⟨he,he'⟩ := joint_error hv hw ha i
  unfold g score
  rw [integral_add (show Integrable (fun b => (b.2 i)^2/(2*v i) -
        (b.2 i-a i*b.1 i)^2/(2*w i)) (joint v w a) from
      (hx.div_const _).sub (he.div_const _)) (integrable_const _),
    integral_sub (hx.div_const _) (he.div_const _),integral_div,integral_div,hx',he',
    integral_const,probReal_univ,smul_eq_mul,one_mul]
  have hi1 := hv i
  have hi2 := hw i
  field_simp
  ring

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.TestChannel
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.TestChannel
open Classical CellLift

variable {A K : Type} [Fintype A] [Fintype K]

lemma finite_ext {P Q : ProbDist A} (h : ∀ a,P.pmf a=Q.pmf a) : P=Q := by
  cases P;cases Q;congr;funext a;exact h a

lemma fst_map (P : ProbDist (A × K)) : P.fst = P.map Prod.fst := by
  apply finite_ext;intro a
  change ∑ k : K, P.pmf (a,k) = ∑ p : A × K, if p.1 = a then P.pmf p else 0
  rw [Fintype.sum_prod_type,Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma snd_map (P : ProbDist (A × K)) : P.snd = P.map Prod.snd := by
  apply finite_ext;intro k
  change ∑ a : A, P.pmf (a,k) = ∑ p : A × K, if p.2 = k then P.pmf p else 0
  rw [Fintype.sum_prod_type]
  simp

noncomputable def combine (P Q : ProbDist (A × K)) : ProbDist (A × K × A) where
  pmf t := P.pmf (t.1,t.2.1) * (condFst Q t.2.1).pmf t.2.2
  nonneg _ := by exact mul_nonneg (P.nonneg _) ((condFst Q _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type,← Finset.mul_sum,ProbDist.sum_one,mul_one]
    simpa [Fintype.sum_prod_type] using P.sum_one

lemma combine_left (P Q : ProbDist (A × K)) :
    (combine P Q).map (fun t => (t.1,t.2.1)) = P := by
  apply finite_ext; rintro ⟨a,k⟩
  unfold ProbDist.map
  dsimp only
  rw [Fintype.sum_prod_type,Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single k]
    · simp [combine,← Finset.mul_sum,ProbDist.sum_one]
    · intro j _ hj;simp [hj]
    · simp
  · intro b _ hb;simp [hb]
  · simp

lemma combine_right {P Q : ProbDist (A × K)} (h : P.snd=Q.snd) :
    (combine P Q).map (fun t => (t.2.2,t.2.1)) = Q := by
  apply finite_ext; rintro ⟨a,k⟩
  unfold ProbDist.map
  dsimp only
  rw [Fintype.sum_prod_type,joint_pmf_eq_snd_mul_condFst Q a k,← h]
  change _ = (∑ x,P.pmf (x,k)) * _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_eq_single k]
  · simp [combine]
  · intro j _ hj;simp [hj]
  · simp

lemma combine_mc {P Q : ProbDist (A × K)} (h : P.snd=Q.snd) :
    IsMarkovChain (combine P Q) := by
  have hk : (combine P Q).map (fun t => t.2.1) = Q.snd := by
    conv_rhs => rw [snd_map,← combine_right h,map_comp_eq]
    rfl
  rw [isMarkovChain_iff_poly]
  intro x k y
  rw [combine_left,combine_right h,hk,joint_pmf_eq_snd_mul_condFst Q y k]
  change P.pmf (x,k) * (condFst Q k).pmf y * _ = _
  ring

lemma combine_cost (P Q : ProbDist (A × K)) (f g : A → ℝ) :
    expectDist (combine P Q) (fun t => f t.1*g t.2.2) =
      ∑ k,P.snd.pmf k * expectDist (condFst P k) f * expectDist (condFst Q k) g := by
  unfold expectDist
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum _ _ (P.snd.pmf k),Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [combine,joint_pmf_eq_snd_mul_condFst P x k]
  ring

variable [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace K] [MeasurableSingletonClass K]
  {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Z} {M : Measure (Z × X)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure M]
  {q : X → A} {e : Z → K}

omit [Fintype A] [Fintype K] [MeasurableSingletonClass A] [MeasurableSingletonClass K] in
lemma pair_m (hq : Measurable q) (he : Measurable e) :
    Measurable (fun b : Z × X => (q b.2,e b.1)) := by
  exact (hq.comp measurable_snd).prodMk (he.comp measurable_fst)

lemma bins (hq : Measurable q) (he : Measurable e)
    (hx : M.map Prod.snd = μ) (hz : M.map Prod.fst = ν) :
    (quantized M (pair_m hq he)).fst = quantized μ hq ∧
    (quantized M (pair_m hq he)).snd = quantized ν he := by
  constructor
  · rw [fst_map]
    apply finite_ext; intro a
    have hh := congrArg (fun L : Measure A => (L {a}).toReal)
      (show toMeasure ((quantized M (pair_m hq he)).map Prod.fst) = toMeasure (quantized μ hq) by
        rw [toMeasure_map,quantized_measure,quantized_measure,← hx,
          Measure.map_map hq measurable_snd,Measure.map_map measurable_fst (pair_m hq he)]
        rfl)
    simpa only [toMeasure_singleton,ENNReal.toReal_ofReal (ProbDist.nonneg _ _)] using hh
  · rw [snd_map]
    apply finite_ext; intro k
    have hh := congrArg (fun L : Measure K => (L {k}).toReal)
      (show toMeasure ((quantized M (pair_m hq he)).map Prod.snd) = toMeasure (quantized ν he) by
        rw [toMeasure_map,quantized_measure,quantized_measure,← hz,
          Measure.map_map he measurable_fst,Measure.map_map measurable_snd (pair_m hq he)]
        rfl)
    simpa only [toMeasure_singleton,ENNReal.toReal_ofReal (ProbDist.nonneg _ _)] using hh

lemma bins_prod (hq : Measurable q) (he : Measurable e) :
    quantized (ν.prod μ) (pair_m hq he) = (quantized μ hq).prod (quantized ν he) := by
  apply finite_ext; rintro ⟨a,k⟩
  have hs : (fun b : Z × X => (q b.2,e b.1)) ⁻¹' {(a,k)}
      = (e ⁻¹' {k}) ×ˢ (q ⁻¹' {a}) := by ext; simp [and_comm]
  simp only [quantized,ProbDist.prod,measureReal_def,hs,Measure.prod_prod,ENNReal.toReal_mul]
  exact mul_comm _ _

lemma bins_rate (hq : Measurable q) (he : Measurable e)
    (hx : M.map Prod.snd = μ) (hz : M.map Prod.fst = ν) {R : ℝ} (hR : 0 ≤ R)
    (hKL : klDiv M (ν.prod μ) ≤ ENNReal.ofReal (R*Real.log 2)) :
    mutualInfo (quantized M (pair_m hq he)) ≤ R := by
  rw [mutualInfo_eq_klDivergence,(bins hq he hx hz).1,(bins hq he hx hz).2,← bins_prod]
  exact (quantized_rkl (pair_m hq he) hKL hR).2

variable {d : ℕ} {v r : Vec d}

noncomputable def gain (v r : Vec d) : Vec d :=
  fun i => Real.sqrt (v i*(1-(2:ℝ)^(-(2*r i))))

noncomputable def noise (v r : Vec d) : Vec d :=
  fun i => v i*(2:ℝ)^(-(2*r i))

lemma noise_pos (hv : ∀ i,0 < v i) (r : Vec d) : ∀ i,0 < noise v r i := by
  exact fun i => mul_pos (hv i) (rpow_neg_two_pos _)

lemma gain_sq (hv : ∀ i,0 < v i) (hr : ∀ i,0 ≤ r i) :
    ∀ i,(gain v r i)^2+noise v r i=v i := by
  intro i
  unfold gain noise
  rw [Real.sq_sqrt (mul_nonneg (hv i).le (sub_nonneg.mpr (rpow_neg_two_le_one (hr i))))]
  ring

noncomputable def channel (v r : Vec d) := joint v (noise v r) (gain v r)

lemma channel_kl (hv : ∀ i,0 < v i) (hr : ∀ i,0 ≤ r i) :
    klDiv (channel v r) ((vecGaussMeasure (fun _ => 1)).prod (vecGaussMeasure v)) =
      ENNReal.ofReal ((∑ i,r i)*Real.log 2) := by
  rw [channel,joint_kl hv (noise_pos hv r) (gain_sq hv hr),Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold noise
  rw [Real.log_div (hv i).ne' (mul_pos (hv i) (rpow_neg_two_pos _)).ne',
    Real.log_mul (hv i).ne' (rpow_neg_two_pos _).ne',Real.log_rpow (by norm_num : (0:ℝ)<2)]
  ring

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.TestChannel
