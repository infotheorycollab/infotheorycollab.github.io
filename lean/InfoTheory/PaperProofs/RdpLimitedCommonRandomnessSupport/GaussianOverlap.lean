import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.VectorTransport

/-!
# Gaussian overlap converse without transportation inequalities

Each branch of the TV split is dominated by a scaled Gaussian. Testing
this domination with a finite list of shifted Gaussians yields simultaneous
bounds on energy deficit and normalized prediction error.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.GaussianList
open Classical

variable {d n : ℕ} {I X : Type*} [Fintype I] [MeasurableSpace X]

private lemma tests_of_domination {M Q : Measure X} [IsProbabilityMeasure M] [IsProbabilityMeasure Q]
    {p : I → Measure X} (hp : ∑ m,p m = Q)
    {c B : ℝ} (hc : 0 ≤ c) (hm : ∀ m,p m ≤ ENNReal.ofReal c • M)
    (hb : (Fintype.card I:ℝ) * c ≤ Real.exp B) :
    AdmitsTests M p B := by
  intro g hi hg
  have hle := cell_le hp
  have : ∀ m, IsFiniteMeasure (p m) := fun m => isFiniteMeasure_of_le _ (hle m)
  let H := fun m x => Real.exp (g m x)
  have hH : ∀ m, Integrable (H m) M :=
    fun m => Integrable.of_integral_ne_zero (by rw [hg];norm_num)
  have hs := fun m => (hH m).smul_measure (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top
  have hh := fun m => (hs m).mono_measure (hm m)
  have hbase : ∀ m, (∫ x, H m x ∂p m) ≤ c := by
    intro m
    apply (integral_mono_measure (hm m)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) (hs m)).trans

    rw [integral_smul_measure,hg,ENNReal.toReal_ofReal hc,smul_eq_mul,mul_one]
  have hnorm : ∑ m, (p m).real Set.univ = 1 := by
    have hu : ∑ m,p m Set.univ = 1 := by
      simpa [FunLike.coe_sum] using congrArg (fun μ : Measure X => μ Set.univ) hp
    simp only [measureReal_def,← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),hu,
      ENNReal.toReal_one]
  have hbound : ∀ m, (∫ x,g m x ∂p m) ≤ (p m).real Set.univ * (B-1) + c / Real.exp B := by
    intro m
    refine le_trans (integral_mono (hi m) (show Integrable
      (fun x => (B-1) + H m x / Real.exp B) (p m) from
        (integrable_const _).add ((hh m).div_const _)) ?_) ?_
    · intro x
      unfold H
      change g m x ≤ B - 1 + Real.exp (g m x) / Real.exp B
      rw [← Real.exp_sub]
      linarith [Real.add_one_le_exp (g m x-B)]
    · rw [integral_add (integrable_const _) ((hh m).div_const _),integral_const,integral_div,smul_eq_mul]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (hbase m) (Real.exp_pos _).le)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun m _ => hbound m)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hnorm,one_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,← mul_div_assoc]
  linarith [(div_le_one (Real.exp_pos _)).mpr hb]

private lemma deficit {v l : ℝ} (hv : 0 < v) (hl : 0 < l) :
    (Real.sqrt (v/l)-1)^2 ≤ 2*(v/(2*l) - 1/2 + Real.log (l/v)/2) := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos (div_pos hv hl))
  rw [Real.log_sqrt (by positivity)] at h
  rw [Real.log_div hv.ne' hl.ne'] at h
  rw [sub_sq,Real.sq_sqrt (by positivity),Real.log_div hl.ne' hv.ne',
    show v/(2*l) = (v/l)/2 by ring]
  linarith

private lemma tilted_variance {lam : Fin d → ℝ} (hl : ∀ i, 0 < lam i)
    (hn : 0 < n) {Q : Measure (Word d n)} [IsProbabilityMeasure Q]
    {c : ℝ} (hc : 1 ≤ c) (hm : Q ≤ ENNReal.ofReal c • law lam n)
    {p : I → Measure (Word d n)} (hp : ∑ a,p a = Q)
    {R : ℝ} (ht : AdmitsTests (law lam n) p (Real.log 2*((n:ℝ)*R)+Real.log c)) :
    let v := avgPower Q
    let w := avgError p (fun a => center (p a))
    let r := fun i => rate (v i) (w i)
    (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ (∀ i, 0 ≤ r i) ∧
    (∑ i, r i ≤ R+1/((n:ℝ)*(1/c))) ∧
    ∀ i, lam i - 2*lam i*Real.sqrt (2*Real.log c / n) ≤ v i := by
  intro v w r
  have hc0 : 0 < c := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM := squareInt_of_kl hl (show klDiv (law lam n) (law lam n) ≠ ⊤ by simp)
  have hi : SquareInt Q := fun t i =>
    ((hM t i).smul_measure ENNReal.ofReal_ne_top).mono_measure hm
  have htest := tests_of_domination (p := fun _ : Unit => Q) (by simp : ∑ _ : Unit,Q = Q)
    hc0.le (fun _ => hm) (show (Fintype.card Unit:ℝ)*c ≤ Real.exp (Real.log c) by
      simp [Real.exp_log hc0])
  have he : ∀ i, avgError (fun _ : Unit => Q) (fun _ => 0) i = v i := by
    intro i
    simp [avgError,v,avgPower,err,power]
  obtain ⟨hv,hv'⟩ := variance_of_tests hn hl hi _ (by simp : ∑ _ : Unit,Q = Q) htest
    (fun _ => 0)
  simp only [he] at hv hv'
  obtain ⟨hw,hw'⟩ := variance_of_tests hn hl hi p hp ht (fun a => center (p a))
  change ∀ i,0 < w i at hw
  have hwv : ∀ i,w i ≤ v i := fun i =>
    (le_add_of_nonneg_right (between_nonneg p i)).trans_eq (decomposition hi p hp i).symm
  let F := fun i => v i/(2*lam i)-1/2+Real.log (lam i/v i)/2
  have hF : ∀ i,0 ≤ F i := by
    intro i
    unfold F

    linarith [sq_nonneg (Real.sqrt (v i/lam i)-1),deficit (hv i) (hl i)]
  refine ⟨hv,hw,fun i => rate_nonneg (hw i) (hwv i),?_,?_⟩
  · have heq : ∀ i, Real.log 2 * r i ≤
        avgPower Q i/(2*lam i)-1/2+Real.log (lam i/w i)/2 := by
      intro i
      have ha := hl i
      have hb := hw i
      have hd := hv i
      have hh := hF i
      unfold F at hh
      rw [Real.log_div ha.ne' hd.ne'] at hh
      unfold r rate log2
      rw [Real.log_div hd.ne' hb.ne',Real.log_div ha.ne' hb.ne',
        show Real.log 2*(1/2*((Real.log (v i)-Real.log (w i))/Real.log 2)) =
          (Real.log (v i)-Real.log (w i))/2 by field_simp]
      change _ ≤ v i/(2*lam i)-1/2+_
      linarith
    apply (mul_le_mul_iff_right₀ hlog).mp
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => heq i)).trans (hw'.trans ?_)
    have hhalf : 1/2 ≤ Real.log 2 := by
      have hh := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
      rw [Real.log_inv] at hh
      linarith
    have hlog' : Real.log c ≤ c*Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < c/2 by positivity)
      rw [Real.log_div hc0.ne' (by norm_num)] at h
      nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < n),show 1/((n:ℝ)*(1/c)) = c/n by field_simp,
      mul_add (Real.log 2) R,add_mul, mul_assoc (Real.log 2) (c/n) _,
      div_mul_cancel₀ _ (by positivity)]
    linarith
  · intro i
    have hs := (Finset.single_le_sum (f := F) (fun j _ => hF j) (Finset.mem_univ i)).trans hv'
    have hli := hl i
    have hvi := hv i
    have ht : (Real.sqrt (v i/lam i)-1)^2 ≤ 2*Real.log c/n := by
      rw [mul_div_assoc]
      exact (deficit hvi hli).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
    have h := (Real.sqrt_le_sqrt ht)
    rw [Real.sqrt_sq_eq_abs] at h
    have hx := (neg_le_abs _).trans h
    have hh : 1 - 2*Real.sqrt (2*Real.log c/n) ≤ v i/lam i := by
      nlinarith [Real.sq_sqrt (div_pos hvi hli).le]
    linarith [(le_div_iff₀ hli).mp hh]

private lemma pointwise_risk {x y u w l c : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hw : 0 < w)
    (hux : u ≤ x) (hwy : w ≤ y) (hc : 0 ≤ c)
    (hx' : l-c ≤ x) (hy' : l-c ≤ y) :
    2*l*(1-Real.sqrt ((1-(2:ℝ)^(-(2*rate x u)))*(1-(2:ℝ)^(-(2*rate y w))))) -
      2*c ≤ x+y-2*(Real.sqrt (x-u)*Real.sqrt (y-w)) := by
  let a := 1-(2:ℝ)^(-(2*rate x u))
  let b := 1-(2:ℝ)^(-(2*rate y w))
  let z := Real.sqrt (a*b)
  have ha : 0 ≤ a := sub_nonneg.mpr (rpow_neg_two_le_one (rate_nonneg hu hux))
  have hb : 0 ≤ b := sub_nonneg.mpr (rpow_neg_two_le_one (rate_nonneg hw hwy))
  have ha' : a ≤ 1 := sub_le_self _ (rpow_neg_two_pos _).le
  have hb' : b ≤ 1 := sub_le_self _ (rpow_neg_two_pos _).le
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz' : z ≤ 1 := (Real.sqrt_le_sqrt
    ((mul_le_of_le_one_right ha hb').trans ha')).trans_eq Real.sqrt_one
  have he : Real.sqrt (x-u)*Real.sqrt (y-w) = Real.sqrt x * Real.sqrt y * z := by
    have he1 : x-u = x*a := by unfold a;rw [mul_sub,mul_one,rate_identity hx hu]
    have he2 : y-w = y*b := by unfold b;rw [mul_sub,mul_one,rate_identity hy hw]
    unfold z
    rw [he1,he2,Real.sqrt_mul hx.le,Real.sqrt_mul hy.le,Real.sqrt_mul ha]
    ring
  have hxy : 2*Real.sqrt x*Real.sqrt y ≤ x+y := by
    nlinarith [sq_nonneg (Real.sqrt x-Real.sqrt y),Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
  change 2*l*(1-z)-2*c ≤ _
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right hxy hz,
    mul_nonneg (show 0 ≤ x+y-2*(l-c) by linarith) (sub_nonneg.mpr hz'),mul_nonneg hc hz]

private lemma good_risk {lam : Fin d → ℝ} (hl : ∀ i, 0 < lam i)
    (hn : 0 < n) {R Rc c : ℝ} (hc : 1 ≤ c)
    {M Q : Measure (Word d n)} [IsProbabilityMeasure M] [IsProbabilityMeasure Q]
    (hM : M ≤ ENNReal.ofReal c • law lam n)
    (hQ : Q ≤ ENNReal.ofReal c • law lam n)
    {p q : I → Measure (Word d n)} (hp : ∑ a,p a = M) (hq : ∑ a,q a = Q)
    (ht : AdmitsTests (law lam n) p (Real.log 2*((n:ℝ)*R)+Real.log c))
    (hu : AdmitsTests (law lam n) q (Real.log 2*((n:ℝ)*(R+Rc))+Real.log c)) :
    gaussDPerf lam (R+1/((n:ℝ)*(1/c))) Rc -
      (4 * ∑ i, lam i)*Real.sqrt (2*Real.log c/n) ≤
      ∑ i, (avgPower M i + avgPower Q i - 2*(Real.sqrt (between p i)*Real.sqrt (between q i))) := by
  let v := avgPower M
  let w := avgPower Q
  let u := avgError p (fun a => center (p a))
  let z := avgError q (fun a => center (q a))
  let r := fun i => rate (v i) (u i)
  let s := fun i => rate (w i) (z i)
  obtain ⟨hv,hu',hr,hr',hvl⟩ := tilted_variance hl hn hc hM hp ht
  obtain ⟨hw,hz,hs,hs',hwl⟩ := tilted_variance hl hn hc hQ hq hu
  have h := squareInt_of_kl hl (show klDiv (law lam n) (law lam n) ≠ ⊤ by simp)
  have hi : SquareInt M := fun t i =>
    ((h t i).smul_measure ENNReal.ofReal_ne_top).mono_measure hM
  have hj : SquareInt Q := fun t i =>
    ((h t i).smul_measure ENNReal.ofReal_ne_top).mono_measure hQ
  have he : gaussDPerf lam (R+1/((n:ℝ)*(1/c))) Rc ≤ ∑ i,2*lam i*
      (1-Real.sqrt ((1-(2:ℝ)^(-(2*r i)))*(1-(2:ℝ)^(-(2*s i))))) := by
    refine csInf_le ⟨0,?_⟩ ⟨r,s,hr,hs,hr',by change (∑ i,s i) ≤ _ at hs';linarith,rfl⟩
    rintro _ ⟨a,b,ha,_,_,_,rfl⟩
    refine Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by norm_num) (hl i).le)
      (sub_nonneg.mpr ?_)
    exact (Real.sqrt_le_sqrt ((mul_le_of_le_one_right
      (sub_nonneg.mpr (rpow_neg_two_le_one (ha i))) (sub_le_self _ (rpow_neg_two_pos _).le)).trans
      (sub_le_self _ (rpow_neg_two_pos _).le))).trans_eq Real.sqrt_one
  refine (sub_le_sub he le_rfl).trans ?_
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hx : v i = u i + between p i := decomposition hi p hp i
  have hy : w i = z i + between q i := decomposition hj q hq i
  have hux : u i ≤ v i := (le_add_of_nonneg_right (between_nonneg p i)).trans_eq hx.symm
  have hzy : z i ≤ w i := (le_add_of_nonneg_right (between_nonneg q i)).trans_eq hy.symm
  have hli := hl i
  have hh := pointwise_risk (hv i) (hw i) (hu' i) (hz i) hux hzy
    (by positivity) (hvl i) (hwl i)
  change 2*lam i*(1-Real.sqrt ((1-(2:ℝ)^(-(2*r i)))*(1-(2:ℝ)^(-(2*s i))))) -
      2*(2*lam i*Real.sqrt (2*Real.log c/n)) ≤
      v i+w i-2*(Real.sqrt (v i-u i)*Real.sqrt (w i-z i)) at hh
  rw [show v i-u i = between p i by linarith,show w i-z i = between q i by linarith] at hh
  rw [show 4*lam i*Real.sqrt (2*Real.log c/n) = 2*(2*lam i*Real.sqrt (2*Real.log c/n)) by ring]
  exact hh

private lemma bad_risk {lam : Fin d → ℝ} (hl : ∀ i, 0 < lam i)
    (hn : 0 < n) {R c : ℝ} (hc : 1 ≤ c)
    {M : Measure (Word d n)} [IsProbabilityMeasure M]
    (hM : M ≤ ENNReal.ofReal c • law lam n)
    {p : I → Measure (Word d n)} (hp : ∑ a,p a = M)
    (ht : AdmitsTests (law lam n) p (Real.log 2*((n:ℝ)*R)+Real.log c)) :
    gaussDR lam (R+1/((n:ℝ)*(1/c))) -
      (2 * ∑ i, lam i)*Real.sqrt (2*Real.log c/n) ≤
      ∑ i, avgError p (fun a => center (p a)) i := by
  let v := avgPower M
  let u := avgError p (fun a => center (p a))
  let r := fun i => rate (v i) (u i)
  obtain ⟨hv,hu,hr,hr',hvl⟩ := tilted_variance hl hn hc hM hp ht
  have he : gaussDR lam (R+1/((n:ℝ)*(1/c))) ≤
      ∑ i,lam i*(2:ℝ)^(-(2*r i)) := by
    refine csInf_le ⟨0,?_⟩ ⟨r,hr,hr',rfl⟩
    rintro _ ⟨a,_,_,rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hl i).le (rpow_neg_two_pos _).le
  refine (sub_le_sub he le_rfl).trans ?_
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hli := hl i
  have h := mul_le_mul_of_nonneg_right (hvl i) (rpow_neg_two_pos (r i)).le
  have he' : avgPower M i * (2:ℝ)^(-(2*r i)) = u i := rate_identity (hv i) (hu i)
  rw [he'] at h
  change _ ≤ u i
  nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ 2*lam i*Real.sqrt (2*Real.log c/n))
    (rpow_neg_two_le_one (hr i))]

lemma overlap_mass (M Q : Measure X) [IsProbabilityMeasure M] [IsProbabilityMeasure Q] :
    (M ⊓ Q).real Set.univ = 1-tvMeasure M Q := by
  let H := M ⊓ Q
  have hM : H ≤ M := inf_le_left
  have hQ : H ≤ Q := inf_le_right
  have : IsFiniteMeasure H := isFiniteMeasure_of_le _ hM
  have h : ∀ A : Set X, MeasurableSet A →
      |(M A).toReal - (Q A).toReal| ≤ 1 - H.real Set.univ := by
    intro A hA
    have hh := measureReal_add_measureReal_compl (μ := H) hA
    have h1 := measureReal_add_measureReal_compl (μ := M) hA
    have h2 := measureReal_add_measureReal_compl (μ := Q) hA
    rw [probReal_univ] at h1 h2
    have h3 := ENNReal.toReal_mono (measure_ne_top M A) (hM A)
    have h4 := ENNReal.toReal_mono (measure_ne_top Q A) (hQ A)
    have h5 := ENNReal.toReal_mono (measure_ne_top M Aᶜ) (hM Aᶜ)
    have h6 := ENNReal.toReal_mono (measure_ne_top Q Aᶜ) (hQ Aᶜ)
    simp only [measureReal_def] at *
    rw [abs_le]
    constructor <;> linarith
  apply le_antisymm
  · rw [le_sub_comm]
    refine csSup_le ⟨_,⟨∅,MeasurableSet.empty,rfl⟩⟩ ?_
    rintro _ ⟨A,hA,rfl⟩
    exact h A hA
  · have hv : ENNReal.ofReal (1-tvMeasure M Q) ≤ (M ⊓ Q) Set.univ := by
      rw [Measure.inf_apply MeasurableSet.univ]
      refine le_sInf ?_
      rintro _ ⟨A,rfl⟩
      simp only [Set.inter_univ]
      let B := toMeasurable M A
      have hB : MeasurableSet B := measurableSet_toMeasurable _ _
      have hs : |(M B).toReal-(Q B).toReal| ≤ tvMeasure M Q := by
        refine le_csSup ⟨1-H.real Set.univ,?_⟩ ⟨B,hB,rfl⟩
        rintro _ ⟨C,hC,rfl⟩
        exact h C hC
      have he := measureReal_add_measureReal_compl (μ := Q) hB
      rw [probReal_univ,measureReal_def,measureReal_def] at he
      have hb : M B = M A := measure_toMeasurable A
      have hle : Bᶜ ⊆ Aᶜ := Set.compl_subset_compl.mpr (subset_toMeasurable M A)
      refine le_trans ?_ (add_le_add le_rfl (measure_mono hle : Q Bᶜ ≤ Q Aᶜ))
      rw [ENNReal.ofReal_le_iff_le_toReal (by finiteness),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      linarith [abs_le.mp hs,show (M B).toReal = (M A).toReal by rw [hb]]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top H _)).mp hv

lemma overlap_density (M Q : Measure X) [IsProbabilityMeasure M] [IsProbabilityMeasure Q] :
    ∃ f : X → ℝ≥0∞, Measurable f ∧ (∀ x,f x ≤ 1) ∧ Q.withDensity f = M ⊓ Q := by
  let H := M ⊓ Q
  have hQ : H ≤ Q := inf_le_right
  have : IsFiniteMeasure H := isFiniteMeasure_of_le _ hQ
  refine ⟨fun x => min (H.rnDeriv Q x) 1, (Measure.measurable_rnDeriv H Q).min measurable_const,
    fun _ => min_le_right _ _,?_⟩
  have he : (fun x => min (H.rnDeriv Q x) 1) =ᵐ[Q] H.rnDeriv Q := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hQ] with x hx
    exact min_eq_left hx
  rw [withDensity_congr_ae he,Measure.withDensity_rnDeriv_eq H Q (Measure.absolutelyContinuous_of_le hQ)]

private noncomputable def jointCost (p q : I → Measure (Word d n)) :=
  ∑ a,∫⁻ x,∫⁻ y,∑ t,sqEuclidDist (x t) (y t) ∂q a ∂p a

private lemma raw_code {lam : Fin d → ℝ} {R Rc D : ℝ}
    (C : GeneralCode (Fin d → ℝ) n R Rc ⊤) (hRc : 0 ≤ Rc)
    (hn : 0 < n)
    (hD : C.distortion (vecGaussMeasure lam) sqEuclidDist ≤ (D:EReal)) :
    ∃ p : Fin C.M × Fin (floorPow2 n Rc) → Measure (Word d n),
      (∑ m,p m = law lam n) ∧
      (∀ a,p a ≤ (floorPow2 n Rc : ℝ≥0∞)⁻¹ • law lam n) ∧
      (∑ a, p a Set.univ • C.dec a = C.outputMeasure (vecGaussMeasure lam)) ∧
      jointCost p C.dec ≤ (n:ℝ≥0∞) * ENNReal.ofReal D := by
  let K := floorPow2 n Rc
  let A := Fin C.M × Fin K
  let M := law lam n
  let Q := C.outputMeasure (vecGaussMeasure lam)
  have : IsProbabilityMeasure M := by unfold M; infer_instance
  have : IsProbabilityMeasure Q := C.isProbabilityMeasure_outputMeasure _ hRc
  have hK : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (floorPow2_pos n hRc).ne'
  have hKt : (K : ℝ≥0∞) ≠ ⊤ := by simp
  let w := fun (a : A) x => ENNReal.ofReal ((C.enc x a.2).pmf a.1)
  have hw : ∀ a, Measurable (w a) := fun a => (C.hEncMeas a.2 a.1).ennreal_ofReal
  let p := fun a => (K : ℝ≥0∞)⁻¹ • M.withDensity (w a)
  let q := fun a => (p a Set.univ) • C.dec a
  have hcol : ∀ k : Fin K, ∑ m,p (m,k) = (K : ℝ≥0∞)⁻¹ • M := by
    intro k
    unfold p
    rw [← Finset.smul_sum]
    congr 1
    ext S hS
    simp only [FunLike.coe_sum,Finset.sum_apply,withDensity_apply _ hS]
    rw [← lintegral_finsetSum _ (fun m _ => hw (m,k))]
    have he : ∀ x, ∑ m,w (m,k) x = 1 := by
      intro x
      unfold w
      rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => (C.enc x k).nonneg m),
        (C.enc x k).sum_one,ENNReal.ofReal_one]
    simp [he]
  have hp : ∑ a,p a = M := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [hcol,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞,smul_smul,ENNReal.mul_inv_cancel hK hKt,one_smul]
  have hq : ∑ a,q a = Q := by
    rw [Fintype.sum_prod_type]
    unfold Q GeneralCode.outputMeasure
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    unfold q p
    rw [smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rfl
  refine ⟨p,hp,?_,hq,?_⟩
  · rintro ⟨m,k⟩
    rw [← hcol k]
    exact Finset.single_le_sum (f := fun a => p (a,k)) (fun _ _ => bot_le) (Finset.mem_univ m)
  have hD0 : 0 ≤ D := EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans hD)
  unfold GeneralCode.distortion at hD
  rw [show (D:EReal) = (ENNReal.ofReal D).toEReal by rw [EReal.coe_ennreal_ofReal,max_eq_left hD0],
    EReal.coe_ennreal_le_coe_ennreal_iff,ENNReal.inv_mul_le_iff
      (by exact_mod_cast hn.ne') (by simp)] at hD
  refine le_trans (le_of_eq ?_) hD
  unfold jointCost
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  have := C.hDecProb (m,k)
  unfold p
  rw [lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _ (hw (m,k))
    (Measurable.lintegral_prod_right' (f := fun z : Word d n × Word d n =>
      ∑ t,sqEuclidDist (z.1 t) (z.2 t)) (by unfold Word sqEuclidDist; fun_prop))]
  rfl

private lemma branch_cost {p T : Measure (Word d n)} [IsFiniteMeasure p] [IsFiniteMeasure T]
    (hi : SquareInt p) (i : Fin d) :
    ENNReal.ofReal (∫ x,err i (center (T Set.univ • p)) x ∂(T Set.univ • p)) +
      (∫⁻ y,ENNReal.ofReal (err i (center (T Set.univ • p)) y) ∂(p Set.univ • T)) =
    ∫⁻ x,∫⁻ y,∑ t,ENNReal.ofReal ((x t i - y t i)^2) ∂T ∂p := by
  by_cases ht : T = 0
  · subst T
    simp
  have ht' : T Set.univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp ht
  have he : center (T Set.univ • p) = center p := by
    funext t j
    unfold center
    rw [integral_smul_measure,smul_eq_mul,measureReal_def,smul_apply,smul_eq_mul,
      ENNReal.toReal_mul,mul_div_mul_left _ _
        (ENNReal.toReal_ne_zero.mpr ⟨ht',measure_ne_top _ _⟩)]
    rfl
  rw [he]
  let a := center p
  have hein : ∀ y : Word d n, (∫⁻ x, ∑ t, ENNReal.ofReal ((x t i-y t i)^2) ∂p) =
      ENNReal.ofReal (∫ x, err i a x ∂p) +
      p Set.univ * ENNReal.ofReal (err i a y) := by
    intro y
    have hnn : ∀ x z : Word d n, 0 ≤ err i z x :=
      fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have he : ∀ x : Word d n, (∑ t,ENNReal.ofReal ((x t i-y t i)^2)) = ENNReal.ofReal (err i y x) :=
      fun _ => (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm
    simp_rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.err i y)
      (Eventually.of_forall (fun x => hnn x y)),pythagoras hi i y,
      ENNReal.ofReal_add (integral_nonneg (fun x => hnn x _))
        (mul_nonneg measureReal_nonneg (hnn _ _)),
      ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal]
    have heq : err i y (center p) = err i a y := by
      refine Finset.sum_congr rfl fun t _ => ?_
      exact sub_sq_comm _ _
    rw [heq]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
  simp_rw [hein]
  have hnn' : ∀ x : Word d n, 0 ≤ err i a x := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [integral_smul_measure,smul_eq_mul,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _),lintegral_smul_measure,
    lintegral_add_left measurable_const,lintegral_const,
    lintegral_const_mul' _ _ (measure_ne_top _ _)]
  rw [mul_comm (T Set.univ)]
  rfl

private lemma branch_bound (p T : I → Measure (Word d n))
    [∀ i,IsFiniteMeasure (p i)] [∀ i,IsFiniteMeasure (T i)]
    (h : ∀ a, SquareInt (p a))
    (hn : 0 < n) {D : ℝ} (hD : 0 ≤ D)
    (hcost : jointCost p T ≤ (n:ℝ≥0∞)*ENNReal.ofReal D) :
    let x := fun a => T a Set.univ • p a
    let y := fun a => p a Set.univ • T a
    let M := ∑ a,x a
    let Q := ∑ a,y a
    (∑ i, avgError x (fun a => center (x a)) i ≤ D) ∧
      (SquareInt Q → ∑ i, (avgPower M i + avgPower Q i -
        2*(Real.sqrt (between x i)*Real.sqrt (between y i))) ≤ D) := by
  intro x y M Q
  have : ∀ a,IsFiniteMeasure (x a) := fun a => finiteScale (T a) (p a)
  have : ∀ a,IsFiniteMeasure (y a) := fun a => finiteScale (p a) (T a)
  have : IsFiniteMeasure M := by unfold M;infer_instance
  have : IsFiniteMeasure Q := by unfold Q;infer_instance
  let X := fun a => center (x a)
  let Y := fun a => center (y a)
  let F := fun a i => ∫ u,err i (X a) u ∂x a
  let G := fun a i => ∫ u,err i (X a) u ∂y a
  have hF : ∀ a i,0 ≤ F a i := fun _ _ => integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG : ∀ a i,0 ≤ G a i := fun _ _ => integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcell : ∀ a, ENNReal.ofReal (∑ i,(F a i+G a i)) ≤
      ∫⁻ u,∫⁻ v,∑ t,sqEuclidDist (u t) (v t) ∂T a ∂p a := by
    intro a
    let g := fun i (u v : Word d n) => ∑ t,ENNReal.ofReal ((u t i-v t i)^2)
    have hg : ∀ i,Measurable (Function.uncurry (g i)) := by
      intro i;unfold g Function.uncurry;fun_prop
    have hg' : ∀ i,Measurable (fun u => ∫⁻ v,g i u v ∂T a) :=
      fun i => Measurable.lintegral_prod_right' (hg i)
    have he : ∀ u, ∫⁻ v,∑ t,sqEuclidDist (u t) (v t) ∂T a = ∑ i,∫⁻ v,g i u v ∂T a := by
      intro u
      rw [← lintegral_finsetSum _ (fun i _ => by unfold g;fun_prop)]
      refine lintegral_congr fun v => ?_
      unfold g sqEuclidDist
      rw [Finset.sum_comm (s := Finset.univ (α := Fin d))]
      exact Finset.sum_congr rfl fun t _ =>
        ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
    simp_rw [he]
    rw [lintegral_finsetSum _ (fun i _ => hg' i),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => add_nonneg (hF a i) (hG a i))]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ENNReal.ofReal_add (hF a i) (hG a i)]
    refine le_trans ?_ (branch_cost (T := T a) (h a) i).le
    refine add_le_add le_rfl ?_
    by_cases hi : Integrable (err i (X a)) (y a)
    · exact (ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).le
    · unfold G
      rw [integral_undef hi,ENNReal.ofReal_zero]
      exact bot_le
  have hsum : ∑ i, (avgError x X i + avgError y X i) ≤ D := by
    simp only [avgError,← add_div,← Finset.sum_add_distrib]
    rw [← Finset.sum_div,Finset.sum_comm,div_le_iff₀ (by positivity : (0:ℝ)<n),mul_comm D]
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg n) hD)).mp
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg fun i _ =>
        add_nonneg (hF a i) (hG a i))]
    exact (Finset.sum_le_sum (s := Finset.univ) fun a _ => hcell a).trans hcost
  refine ⟨le_trans (Finset.sum_le_sum fun i _ => le_add_of_nonneg_right
    (div_nonneg (Finset.sum_nonneg fun a _ => hG a i) (Nat.cast_nonneg n))) hsum,?_⟩
  intro hQ
  have hM : SquareInt M := fun t i => integrable_finsetSum_measure.mpr fun a _ =>
    ((h a) t i).smul_measure (measure_ne_top _ _)
  have hmass : ∀ a,(x a).real Set.univ = (y a).real Set.univ := by
    intro a
    simp [measureReal_def,x,y,mul_comm]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum
  have hX : avgPower M i = avgError x X i + between x i := decomposition hM x rfl i
  have hY : avgPower Q i = avgError y Y i + between y i := decomposition hQ y rfl i
  have hd := distance_lower x y hmass i
  rw [sub_sq,Real.sq_sqrt (between_nonneg _ _),Real.sq_sqrt (between_nonneg _ _)] at hd
  have he : avgError y X i = avgError y Y i +
      (∑ a,(y a).real Set.univ * err i (center (x a)) (center (y a)))/n := by
    unfold avgError
    rw [← add_div,← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ =>
      pythagoras (hQ.mono (cell_le (p := y) (Q := Q) rfl a)) i (X a)
  linarith

private noncomputable def marginal (p T : I → Measure (Word d n)) :=
  ∑ a,p a Set.univ • T a

private lemma event_bounds {lam : Fin d → ℝ} (hl : ∀ i,0 < lam i)
    (hn : 0 < n) {K : ℕ} (hK : 0 < K)
    {R Rc α D : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (hK' : (K:ℝ) ≤ 2^((n:ℝ)*Rc))
    (hcard : (Fintype.card I:ℝ) ≤ 2^((n:ℝ)*R)*K)
    (p T : I → Measure (Word d n)) [∀ a,IsFiniteMeasure (p a)] [∀ a,IsFiniteMeasure (T a)]
    (hp : ∑ a,p a = law lam n)
    (hp' : ∀ a,p a ≤ (K : ℝ≥0∞)⁻¹ • law lam n)
    (hT : ∀ a,T a Set.univ ≤ 1)
    (hM : (marginal p T).real Set.univ = α)
    (hD : 0 ≤ D)
    (hcost : jointCost p T ≤ ENNReal.ofReal α * ((n:ℝ≥0∞)*ENNReal.ofReal D)) :
    gaussDR lam (R+1/((n:ℝ)*α)) -
      (2*∑ i,lam i)*Real.sqrt (2*Real.log (1/α)/n) ≤ D ∧
    (marginal p T ≤ law lam n →
      gaussDPerf lam (R+1/((n:ℝ)*α)) Rc -
        (4*∑ i,lam i)*Real.sqrt (2*Real.log (1/α)/n) ≤ D) := by
  let c := 1/α
  let b := ENNReal.ofReal c
  let U := fun a => b • T a
  let x := fun a => U a Set.univ • p a
  let y := fun a => p a Set.univ • U a
  let M := ∑ a,x a
  let Q := ∑ a,y a
  have hc : 1 ≤ c := (one_le_div hα).mpr hα'
  have hc0 : 0 < c := by linarith
  have hb : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have ha : b * ENNReal.ofReal α = 1 := by
    unfold b c
    rw [← ENNReal.ofReal_mul (by positivity),one_div,inv_mul_cancel₀ hα.ne',ENNReal.ofReal_one]
  have hQ : Q = b • marginal p T := by
    unfold Q y U marginal
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _
  have : ∀ a,IsFiniteMeasure (p a Set.univ • T a) := fun a => finiteScale (p a) (T a)
  have : IsFiniteMeasure (marginal p T) := by unfold marginal;infer_instance
  have : IsProbabilityMeasure Q := by
    constructor
    rw [hQ,smul_apply,smul_eq_mul,← ENNReal.ofReal_toReal
      (measure_ne_top (marginal p T) Set.univ)]
    change b*ENNReal.ofReal ((marginal p T).real Set.univ) = 1
    rw [hM,ha]
  have : IsProbabilityMeasure M := by
    constructor
    rw [← measure_univ (μ := Q)]
    unfold M Q x y
    simp only [FunLike.coe_sum,Finset.sum_apply,smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have : ∀ a, IsFiniteMeasure (U a) := by
    intro a
    constructor
    unfold U
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top hb.lt_top (measure_lt_top _ _)
  have hx : ∀ a,x a ≤ b • p a := by
    intro a S
    simp only [x,U,smul_apply,smul_eq_mul]
    exact mul_le_mul_left (mul_le_of_le_one_right (by exact bot_le) (hT a)) _
  have hMle : M ≤ b • law lam n := by
    rw [← hp,Finset.smul_sum]
    exact Finset.sum_le_sum fun a _ => hx a
  have hM' : ∀ a,x a ≤ ENNReal.ofReal (c/K) • law lam n := by
    intro a S
    refine (hx a S).trans ?_
    rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
      ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
      div_eq_mul_inv,mul_assoc]
    exact mul_le_mul_right (hp' a S) _
  have hcard' : (Fintype.card I:ℝ)*(c/K) ≤
      Real.exp (Real.log 2*((n:ℝ)*R)+Real.log c) := by
    rw [Real.exp_add, Real.exp_log hc0,← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ c/K)).trans ?_
    field_simp; exact le_rfl
  have ht := tests_of_domination (Q := M) (p := x) rfl (by positivity) hM' hcard'
  have hbase := squareInt_of_kl hl (show klDiv (law lam n) (law lam n) ≠ ⊤ by simp)
  have hcost' : jointCost p U ≤ (n:ℝ≥0∞)*ENNReal.ofReal D := by
    have he : jointCost p U = b * jointCost p T := by
      unfold jointCost U
      simp only [lintegral_smul_measure,smul_eq_mul,lintegral_const_mul' _ _ hb,Finset.mul_sum]
    rw [he]
    exact (mul_le_mul_right hcost b).trans_eq (by rw [← mul_assoc,ha,one_mul])
  have hboth := branch_bound p U (fun a => hbase.mono (cell_le hp a)) hn hD hcost'
  have he : 1/c = α := by unfold c; field_simp
  constructor
  · have h := bad_risk hl hn hc hMle (p := x) (M := M) rfl ht
    rw [he] at h
    exact h.trans hboth.1
  intro hgood
  have hQle : Q ≤ b • law lam n := by
    rw [hQ]
    intro S
    rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_right (hgood S) _
  have hcard'' : (Fintype.card I:ℝ)*c ≤
      Real.exp (Real.log 2*((n:ℝ)*(R+Rc))+Real.log c) := by
    rw [Real.exp_add, Real.exp_log hc0,← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      mul_add,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_right (hcard.trans
      (mul_le_mul_of_nonneg_left hK' (by positivity))) hc0.le
  have hu := tests_of_domination (Q := Q) (p := y) rfl hc0.le
    (fun a => (cell_le (Q := Q) (p := y) rfl a).trans hQle) hcard''
  have h := good_risk hl hn hc hMle hQle (p := x) (q := y) rfl rfl ht hu
  rw [he] at h
  exact h.trans (hboth.2 (fun t i => ((hbase t i).smul_measure hb).mono_measure hQle))

private lemma marginal_density (p T : I → Measure (Word d n)) (f : Word d n → ℝ≥0∞) :
    marginal p (fun a => (T a).withDensity f) = (marginal p T).withDensity f := by
  have h : ∀ s : Finset I, ∑ a ∈ s, p a Set.univ • (T a).withDensity f =
      (∑ a ∈ s,p a Set.univ • T a).withDensity f := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha,withDensity_add_measure,
        withDensity_smul_measure,ih]
  exact h _

theorem tv_bridge {lam : Fin d → ℝ} (hl : ∀ i,0 < lam i)
    {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) :
    GaussTvOverlapConverseBridge lam R Rc := by
  constructor
  intro m C D τ hD hτ
  let N := m+1
  let K := floorPow2 N Rc
  let M := law lam N
  let Q := C.outputMeasure (vecGaussMeasure lam)
  let A := Fin C.M × Fin K
  have hn : 0 < N := Nat.succ_pos m
  have hK : 0 < K := floorPow2_pos N hRc
  have hn' : (0:ℝ) < N := by positivity
  have : IsProbabilityMeasure Q := C.isProbabilityMeasure_outputMeasure _ hRc
  have : IsProbabilityMeasure M := by unfold M;infer_instance
  have hα : 0 < 1-τ := by linarith
  have hd : 0 ≤ D := EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans hD)
  obtain ⟨p,hp,hp',hQ,hcost⟩ := raw_code C hRc hn hD
  obtain ⟨f,hf,hfle,he⟩ := overlap_density M Q
  let T := fun a => (C.dec a).withDensity f
  let U := fun a => (C.dec a).withDensity (1-f)
  have hdec : ∀ a,T a + U a = C.dec a := by
    intro a
    unfold T U
    rw [← withDensity_add_left hf]
    have h : f + (1-f) = 1 := by
      funext x
      exact add_tsub_cancel_of_le (hfle x)
    rw [h,withDensity_one]
  have hm : marginal p T = M ⊓ Q := by
    unfold T
    rw [marginal_density,show marginal p C.dec = Q from hQ,he]
  have hadd : marginal p T + marginal p U = Q := by
    unfold marginal
    rw [← Finset.sum_add_distrib]
    refine le_antisymm ?_ ?_ <;> apply le_of_eq
    · simpa only [← smul_add,hdec] using (show ∑ a,p a Set.univ • C.dec a = Q from hQ)
    · simp_rw [← smul_add,hdec]
      exact hQ.symm
  have hT : ∀ a,T a Set.univ ≤ 1 := by
    intro a
    have := C.hDecProb a
    have hle : T a ≤ C.dec a := (le_add_of_nonneg_right (bot_le : (0:Measure _) ≤ U a)).trans_eq (hdec a)
    exact (hle Set.univ).trans_eq measure_univ
  have hU : ∀ a,U a Set.univ ≤ 1 := by
    intro a
    have := C.hDecProb a
    have hle : U a ≤ C.dec a := (le_add_of_nonneg_left (bot_le : (0:Measure _) ≤ T a)).trans_eq (hdec a)
    exact (hle Set.univ).trans_eq measure_univ
  have : ∀ a,IsFiniteMeasure (p a) := fun a => isFiniteMeasure_of_le _ (cell_le hp a)
  have : ∀ a,IsFiniteMeasure (T a) := fun a => ⟨(hT a).trans_lt ENNReal.one_lt_top⟩
  have : ∀ a,IsFiniteMeasure (U a) := fun a => ⟨(hU a).trans_lt ENNReal.one_lt_top⟩
  have : ∀ a,IsFiniteMeasure (p a Set.univ • T a) := fun a => finiteScale (p a) (T a)
  have : ∀ a,IsFiniteMeasure (p a Set.univ • U a) := fun a => finiteScale (p a) (U a)
  have : IsFiniteMeasure (marginal p T) := by unfold marginal;infer_instance
  have : IsFiniteMeasure (marginal p U) := by unfold marginal;infer_instance
  have htm : (marginal p T).real Set.univ = 1-τ := by rw [hm,overlap_mass];rfl
  have hum : (marginal p U).real Set.univ = τ := by
    have h : ((marginal p T) + (marginal p U)).real Set.univ = 1 := by rw [hadd,probReal_univ]
    rw [measureReal_def,add_apply,ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _)] at h
    rw [measureReal_def] at htm ⊢
    linarith
  have hτ0 : 0 ≤ τ := hum ▸ measureReal_nonneg
  have heq : jointCost p T + jointCost p U = jointCost p C.dec := by
    unfold jointCost
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hdec a,← lintegral_add_left (Measurable.lintegral_prod_right'
      (f := fun b : Word d N × Word d N => ∑ t,sqEuclidDist (b.1 t) (b.2 t))
        (by unfold Word sqEuclidDist;fun_prop))]
    simp only [lintegral_add_measure]
    rfl
  have hfint : jointCost p T + jointCost p U ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (heq.le.trans hcost)
  have htfin := (ENNReal.add_ne_top.mp hfint).1
  have hufin := (ENNReal.add_ne_top.mp hfint).2
  let D0 := (jointCost p T).toReal / (N*(1-τ))
  let D1 := (jointCost p U).toReal / (N*τ)
  have hD0 : 0 ≤ D0 := by unfold D0;positivity
  have hD1 : 0 ≤ D1 := by unfold D1;positivity
  have hsum : (1-τ)*D0+τ*D1 ≤ D := by
    have h := ENNReal.toReal_mono (by finiteness) (heq.le.trans hcost)
    rw [ENNReal.toReal_add htfin hufin,ENNReal.toReal_mul,ENNReal.toReal_ofReal hd,
      ENNReal.toReal_natCast] at h
    apply (mul_le_mul_iff_right₀ hn').mp
    rw [mul_add,← mul_assoc,← mul_assoc]
    unfold D0 D1
    rw [mul_div_cancel₀ _ (by positivity)]
    by_cases hτz : τ = 0
    · rw [hτz,mul_zero,zero_mul,add_zero]
      exact (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans h
    rw [mul_div_cancel₀ _ (mul_ne_zero hn'.ne' hτz)]
    exact h
  have hcard : (Fintype.card A:ℝ) ≤ 2^((N:ℝ)*R)*K := by
    unfold A
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr C.hM_le).trans (floorPow2_le N hR))
      (Nat.cast_nonneg _)
  have hscaled : ∀ (J : ℝ≥0∞) (a : ℝ), J ≠ ⊤ → 0 < a →
      J ≤ ENNReal.ofReal a * ((N:ℝ≥0∞)*ENNReal.ofReal (J.toReal / (N*a))) := by
    intro J a hJ ha
    apply le_of_eq
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg N),
      ← ENNReal.ofReal_mul ha.le,← mul_assoc,mul_comm a,mul_div_cancel₀ _ (by positivity),
      ENNReal.ofReal_toReal hJ]
  let V := ∑ i, lam i
  have hv : 0 ≤ V := Finset.sum_nonneg fun i _ => (hl i).le
  have hL : 0 ≤ Real.log (1/(1-τ)) :=
    Real.log_nonneg ((one_le_div hα).mpr (by linarith))
  let c0 := 4*V*Real.sqrt (2*Real.log (1/(1-τ))/N)
  let c1 := 2*V*Real.sqrt (2*Real.log (1/τ)/N)
  refine ⟨D0,D1,1/(N*(1-τ)),c0,1/(N*τ),c1,hD0,hD1,by positivity,le_rfl,
    by unfold c0;positivity,?_,?_,?_,hsum⟩
  · change c0 ≤ 8*V*Real.sqrt (2*Real.log (1/(1-τ))/N) + 2*V*(Real.log (1/(1-τ))/N)
    unfold c0
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (by linarith) (Real.sqrt_nonneg _)) (by positivity)
  · exact (event_bounds hl hn hK hα (by linarith) (floorPow2_le N hRc)
      hcard p T hp hp' hT htm hD0 (hscaled _ _ htfin hα)).2 (hm.le.trans inf_le_left)
  · intro ht
    refine ⟨by positivity,le_rfl,by unfold c1;positivity,?_,?_⟩
    · have hLt : 0 ≤ Real.log (1/τ) := Real.log_nonneg ((one_le_div ht).mpr hτ.le)
      change c1 ≤ 2*Real.sqrt (2*V*Real.log (1/τ)/N)*Real.sqrt V
      unfold c1
      rw [show 2*V*Real.log (1/τ)/N = (2*Real.log (1/τ)/N)*V by ring,
        Real.sqrt_mul (by positivity),mul_assoc 2 (Real.sqrt _ * Real.sqrt V),mul_assoc _ (Real.sqrt V),
        Real.mul_self_sqrt hv]
      exact le_of_eq (by ring)
    · exact (event_bounds hl hn hK ht hτ.le (floorPow2_le N hRc) hcard
        p U hp hp' hU hum hD1 (hscaled _ _ hufin ht)).1

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.GaussianList
