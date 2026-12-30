import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianGrid

/-!
# Distortion control for finite approximations of Gaussian auxiliaries
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.TestChannel
open Classical CellLift

variable {X : Type} [MeasurableSpace X] {M : Measure X} [IsProbabilityMeasure M]
  {A B : Type} [Fintype A] [Fintype B]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]
  {d : ℕ} {v l r s : Vec d}

lemma weighted_square {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    (a+b)^2 ≤ (1+t)*a^2+(1+1/t)*b^2 := by
  apply (mul_le_mul_iff_right₀ ht).mp
  field_simp
  nlinarith [sq_nonneg (t*a-b)]

lemma power_upper {u : X → ℝ} (hu : Measurable u) (hi : Integrable (fun x => (u x)^2) M)
    {q : X → A} (hq : Measurable q) (f : A → ℝ)
    {t K : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hK : 0 ≤ K)
    (h : (∫ x,(f (q x)-u x)^2 ∂M) ≤ K*t^2) :
    expectDist (quantized M hq) (fun a => (f a)^2) ≤
      (1+t)*(∫ x,(u x)^2 ∂M) + 2*K*t := by
  have h1 : Integrable (fun x => (f (q x))^2) M := bin_integrable hq (fun a => (f a)^2)
  have h2 := sq_diff ((measurable_of_countable f).comp hq) hu h1 hi
  rw [exp_quantized]
  refine le_trans (integral_mono h1
    ((hi.const_mul (1+t)).add (h2.const_mul (1+1/t))) ?_) ?_
  · intro x
    simpa using weighted_square ht (u x) (f (q x)-u x)
  erw [integral_add (hi.const_mul _) (h2.const_mul _),integral_const_mul,integral_const_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+1/t)).trans ?_)
  rw [show (1+1/t)*(K*t^2)=(t+1)*K*t by field_simp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hK) ht.le

lemma power_lower {u : X → ℝ} (hu : Measurable u) (hi : Integrable (fun x => (u x)^2) M)
    (he : (∫ x,(u x)^2 ∂M) = 1) {q : X → A} (hq : Measurable q) (f : A → ℝ)
    {t : ℝ} (ht : 0 < t) (_ht' : t ≤ 1)
    (h : (∫ x,(f (q x)-u x)^2 ∂M) ≤ t^2) :
    1-3*t ≤ expectDist (quantized M hq) (fun a => (f a)^2) := by
  have h1 : Integrable (fun x => (f (q x))^2) M := bin_integrable hq (fun a => (f a)^2)
  have h2 := sq_diff ((measurable_of_countable f).comp hq) hu h1 hi
  have H : 1 ≤ (1+t)*(∫ x,(f (q x))^2 ∂M)+(1+1/t)*(∫ x,(f (q x)-u x)^2 ∂M) := by
    conv_lhs => rw [← he]
    erw [← integral_const_mul,← integral_const_mul,
      ← integral_add (h1.const_mul _) (h2.const_mul _)]
    refine integral_mono hi ((h1.const_mul _).add (h2.const_mul _)) fun x => ?_
    simpa [sub_sq_comm (u x) (f (q x))] using weighted_square ht (f (q x)) (u x-f (q x))
  have he' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+1/t)
  rw [show (1+1/t)*t^2=(t+1)*t by field_simp] at he'
  rw [exp_quantized]
  apply (mul_le_mul_iff_right₀ (show 0 < 1+t by positivity)).mp
  nlinarith

omit [IsProbabilityMeasure M] in
private lemma residual (h p q x z : X → ℝ) (a : ℝ)
    (h1 : Integrable (fun b => h b*(p b-a*q b)) M)
    (h2 : Integrable (fun b => h b*x b) M)
    (h3 : Integrable (fun b => h b*z b) M)
    (h4 : Integrable (fun b => (h b)^2) M)
    (h5 : Integrable (fun b => (p b-x b)^2) M)
    (h6 : Integrable (fun b => (q b-z b)^2) M)
    (he : (∫ b,h b*x b ∂M) = a*(∫ b,h b*z b ∂M))
    (hf : (∫ b,h b*(p b-a*q b) ∂M) = ∫ b,(h b)^2 ∂M) :
    (∫ b,(h b)^2 ∂M) ≤ 2*(∫ b,(p b-x b)^2 ∂M)+2*a^2*(∫ b,(q b-z b)^2 ∂M) := by
  have H := integral_mono (((h1.sub h2).add (h3.const_mul a)).const_mul 2)
    ((h4.add (h5.const_mul 2)).add (h6.const_mul (2*a^2)))
    (show ∀ b,2*(h b*(p b-a*q b)-h b*x b+a*(h b*z b)) ≤
      (h b)^2+2*(p b-x b)^2+2*a^2*(q b-z b)^2 from by
        intro b
        nlinarith only [sq_nonneg (h b - 2*(p b-x b)),sq_nonneg (h b+2*a*(q b-z b))])
  erw [integral_const_mul,integral_add (h1.sub h2) (h3.const_mul a),integral_sub h1 h2,
    integral_const_mul,integral_add (h4.add (h5.const_mul 2)) (h6.const_mul _),
    integral_add h4 (h5.const_mul _),integral_const_mul,integral_const_mul,hf,he] at H
  linarith only [H]

set_option maxHeartbeats 650000 in
lemma conditional_error (hv : ∀ i,0 < v i) (hr : ∀ i,0 ≤ r i)
    [IsProbabilityMeasure (channel v r)]
    {q : Vec d → A} {e : Vec d → B} (hq : Measurable q) (he : Measurable e)
    (f : A → ℝ) (g : B → ℝ) (i : Fin d) :
    let P := quantized (channel v r) (pair_m hq he)
    expectDist P.snd (fun k => (expectDist (condFst P k) f-gain v r i*g k)^2) ≤
      2*(∫ x,(f (q x)-x i)^2 ∂vecGaussMeasure v) +
      2*(gain v r i)^2*(∫ z,(g (e z)-z i)^2 ∂vecGaussMeasure (fun _ : Fin d => 1)) := by
  intro P
  let M := channel v r
  let N := vecGaussMeasure v
  let Z := vecGaussMeasure (fun _ : Fin d => (1 : ℝ))
  let a := gain v r i
  let h := fun k => expectDist (condFst P k) f-a*g k
  have hx : M.map Prod.snd = N := joint_snd hv (noise_pos hv r) (gain_sq hv hr)
  have hz : M.map Prod.fst = Z := joint_fst hv (noise_pos hv r) _
  have hX : Integrable (fun x => (f (q x)-x i)^2) N :=
    sq_diff ((measurable_of_countable f).comp hq) (measurable_pi_apply i)
      (bin_integrable hq (fun a => (f a)^2)) (moment hv i).1
  have hZ : Integrable (fun z => (g (e z)-z i)^2) Z :=
    sq_diff ((measurable_of_countable g).comp he) (measurable_pi_apply i)
      (bin_integrable he (fun k => (g k)^2)) (moment (fun _ : Fin d => zero_lt_one) i).1
  have hX' := hX
  have hZ' := hZ
  rw [← hx] at hX'
  rw [← hz] at hZ'
  have hxi := hX'.comp_measurable measurable_snd
  have hzi := hZ'.comp_measurable measurable_fst
  obtain ⟨h1,h2,h3⟩ := mean_test hv hr he h i
  have h4 : Integrable (fun z => h (e z)*z i) Z := h1
  rw [← hz] at h4
  have h5 := h4.comp_measurable measurable_fst
  have h6 := (bin_integrable (M := M) (pair_m hq he)
    (fun p => h p.2*(f p.1-a*g p.2)))
  have h7 := bin_integrable (M := M) (he.comp measurable_fst) (fun k => (h k)^2)
  have H6 : (∫ b,h (e b.1)*(f (q b.2)-a*g (e b.1)) ∂M) =
      expectDist P.snd (fun k => (h k)^2) := by
    erw [← exp_quantized (M := M) (pair_m hq he) (fun p => h p.2*(f p.1-a*g p.2)),
      exp_cond _ f h (fun k => a*g k)]
    simp only [sq,h,P,M]
  have H7 : (∫ b,(h (e b.1))^2 ∂M) = expectDist P.snd (fun k => (h k)^2) := by
    rw [snd_map,exp_map]
    exact (exp_quantized (pair_m hq he) (fun p => (h p.2)^2)).symm
  have h₁ := integral_map measurable_snd.aemeasurable hX'.aestronglyMeasurable
  have h₂ := integral_map measurable_fst.aemeasurable hZ'.aestronglyMeasurable
  have h₃ := integral_map measurable_fst.aemeasurable h4.aestronglyMeasurable
  rw [hx] at h₁
  rw [hz] at h₂ h₃
  change expectDist P.snd (fun k => (h k)^2) ≤ _
  change _ ≤ 2*(∫ x,(f (q x)-x i)^2 ∂N) + 2*a^2*(∫ z,(g (e z)-z i)^2 ∂Z)
  rw [← H7,h₁,h₂]
  exact residual (M := M) (fun b => h (e b.1)) (fun b => f (q b.2)) (fun b => g (e b.1))
    (fun b => b.2 i) (fun b => b.1 i) a h6 h2 h5 h7 hxi hzi
    (h3.trans (congrArg (fun u => a*u) h₃)) (H6.trans H7.symm)

lemma product_lower {t : ℝ} (ht : 0 < t) (a b x y z : ℝ) :
    2*a*b*z^2-t*(a^2+b^2)*z^2-(1+1/t)*((x-a*z)^2+(y-b*z)^2) ≤ 2*(x*y) := by
  apply (mul_le_mul_iff_right₀ ht).mp
  field_simp
  nlinarith [sq_nonneg (t*(a*z)+(y-b*z)),sq_nonneg (t*(b*z)+(x-a*z)),
    mul_nonneg ht.le (sq_nonneg ((x-a*z)+(y-b*z)))]

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
lemma cross_lower {t K a b : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (W : ProbDist B) (x y z : B → ℝ)
    (hX : expectDist W (fun k => (x k-a*z k)^2) ≤ 2*(K+a^2)*t^2)
    (hY : expectDist W (fun k => (y k-b*z k)^2) ≤ 2*(K+b^2)*t^2)
    (hZ : 1-3*t ≤ expectDist W (fun k => (z k)^2))
    (hZ' : expectDist W (fun k => (z k)^2) ≤ 4) :
    2*a*b*(1-3*t)-4*t*(a^2+b^2)-4*t*(2*K+a^2+b^2) ≤
      2*expectDist W (fun k => x k*y k) := by
  have h := exp_le W (fun k => product_lower ht a b (x k) (y k) (z k))
  rw [exp_sub,exp_sub,exp_mul,exp_mul,exp_mul,exp_add,exp_mul] at h
  have h₁ := mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ 2*a*b)
  have h₂ := mul_le_mul_of_nonneg_left hZ' (by positivity : 0 ≤ t*(a^2+b^2))
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add hX hY) (by positivity : 0 ≤ 1+1/t)
  have he : (1+1/t)*(2*(K+a^2)*t^2+2*(K+b^2)*t^2) =
      (1+t)*(2*t*(2*K+a^2+b^2)) := by field_simp;ring
  rw [he] at h₃
  have h₄ := mul_le_mul_of_nonneg_right (show 1+t ≤ 2 by linarith)
    (by positivity : 0 ≤ 2*t*(2*K+a^2+b^2))
  linarith


lemma sq_meas : Measurable (Function.uncurry (@sqEuclidDist d)) := by
  unfold Function.uncurry sqEuclidDist
  fun_prop

variable {μ : Measure (Vec d)} [IsProbabilityMeasure μ]

noncomputable def Grid.err (G : Grid μ) (i : Fin d) (a : G.A) :=
  ∫ x,(G.r a i-x i)^2 ∂G.cells.J a

lemma Grid.err_integrable (hl : ∀ i,0 < l i) (G : Grid (vecGaussMeasure l))
    (i : Fin d) (a : G.A) :
    Integrable (fun x => (G.r a i-x i)^2) (G.cells.J a) := by
  have hi : Integrable (fun x => (G.r a i-x i)^2) (vecGaussMeasure l) :=
    sq_diff measurable_const (measurable_pi_apply i) (integrable_const _) (moment hl i).1
  exact hi.restrict.smul_measure (ENNReal.inv_ne_top.mpr (G.pos a))

lemma Grid.cost_upper (hl : ∀ i,0 < l i) (G : Grid (vecGaussMeasure l))
    {D : G.A → G.A → ℝ} (_hD : ∀ a b,0 ≤ D a b)
    (hc : ∀ a b,(∫⁻ x,∫⁻ y,sqEuclidDist x y ∂G.cells.J b ∂G.cells.J a) =
      ENNReal.ofReal (D a b)) {t : ℝ} (ht : 0 < t) (a b : G.A) :
    D a b ≤ ∑ i,((1+t)*(G.r a i-G.r b i)^2 + 2*(1+1/t)*(G.err i a+G.err i b)) := by
  let N := G.cells.J a
  let M := G.cells.J b
  have : IsProbabilityMeasure N := G.cells.prob _
  have : IsProbabilityMeasure M := G.cells.prob _
  let p := fun i (x : Vec d) => (G.r a i-x i)^2
  let q := fun i (x : Vec d) => (G.r b i-x i)^2
  let f := fun i (b' : Vec d × Vec d) =>
    (1+t)*(G.r a i-G.r b i)^2+2*(1+1/t)*(p i b'.1+q i b'.2)
  have hp : ∀ i,Integrable (p i) N := fun i => G.err_integrable hl i a
  have hq : ∀ i,Integrable (q i) M := fun i => G.err_integrable hl i b
  have hf : ∀ i,Integrable (f i) (N.prod M) := fun i =>
    (integrable_const _).add ((((hp i).comp_fst M).add ((hq i).comp_snd N)).const_mul _)
  have he : (∫ z,∑ i,f i z ∂N.prod M) =
      ∑ i,((1+t)*(G.r a i-G.r b i)^2 + 2*(1+1/t)*(G.err i a+G.err i b)) := by
    rw [integral_finsetSum _ (fun i _ => hf i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    erw [integral_add (integrable_const _) ((((hp i).comp_fst M).add
      ((hq i).comp_snd N)).const_mul _),integral_const_mul (2*(1+1/t)),integral_add
      ((hp i).comp_fst M) ((hq i).comp_snd N),integral_fun_fst (p i),integral_fun_snd (q i),
      integral_const,probReal_univ,probReal_univ,probReal_univ,one_smul,one_smul,one_smul]
    rfl
  rw [← he,← ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun z => Finset.sum_nonneg fun i _ => by unfold f p q;positivity))]
  rw [← hc,ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ (fun i _ => hf i))
      (Eventually.of_forall fun z => Finset.sum_nonneg fun i _ => by unfold f p q;positivity)]
  change (∫⁻ x,∫⁻ y,sqEuclidDist x y ∂M ∂N) ≤ _
  erw [← lintegral_prod _ (sq_meas (d := d)).aemeasurable]
  refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => ?_)
  dsimp only [f,p,q,Function.uncurry]
  have H := weighted_square ht (G.r a i-G.r b i)
    ((G.r b i-z.2 i)-(G.r a i-z.1 i))
  rw [show (G.r a i-G.r b i)+((G.r b i-z.2 i)-(G.r a i-z.1 i))=z.1 i-z.2 i by ring] at H
  refine H.trans (add_le_add le_rfl ?_)
  rw [mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [sq_nonneg ((G.r a i-z.1 i)+(G.r b i-z.2 i))]

noncomputable def infl (t K l v a b : ℝ) :=
  (1+t)*((1+t)*(l+v)+4*K*t-
    (2*a*b*(1-3*t)-4*t*(a^2+b^2)-4*t*(2*K+a^2+b^2))) + 8*K*t

noncomputable def approxObj (l v r s : Vec d) (K t : ℝ) :=
  ∑ i,infl t K (l i) (v i) (gain l r i) (gain v s i)

lemma approx_limit {K : ℝ} (hl : ∀ i,0 < l i) (_hv : ∀ i,0 < v i)
    (hr : ∀ i,0 ≤ r i) (_hs : ∀ i,0 ≤ s i) :
    Tendsto (approxObj l v r s K) (𝓝[>] 0) (𝓝 (gaussRklObj l (r,s,v))) := by
  have he : gaussRklObj l (r,s,v) = approxObj l v r s K 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := mul_nonneg (hl i).le (sub_nonneg.mpr (rpow_neg_two_le_one (hr i)))
    have hh : Real.sqrt (l i*v i*(1-2^(-(2*r i)))*(1-2^(-(2*s i)))) =
        gain l r i*gain v s i := by
      unfold gain
      rw [← Real.sqrt_mul hi]
      congr 1
      ring
    dsimp only
    rw [hh]
    unfold infl
    ring
  rw [he]
  have h : Continuous (approxObj l v r s K) := by
    unfold approxObj infl
    fun_prop
  exact (h.tendsto _).mono_left nhdsWithin_le_nhds

structure Moments (P : ProbDist (A × B)) (f : A → ℝ) (g : B → ℝ)
    (v a K t : ℝ) : Prop where
  upper : expectDist P.fst (fun x => (f x)^2) ≤ (1+t)*v + 2*K*t
  regression : expectDist P.snd (fun k => (expectDist (condFst P k) f-a*g k)^2) ≤
    2*(K+a^2)*t^2

lemma moments (hv : ∀ i,0 < v i) (hr : ∀ i,0 ≤ r i)
    [IsProbabilityMeasure (channel v r)]
    {q : Vec d → A} {e : Vec d → B} (hq : Measurable q) (he : Measurable e)
    (f : A → ℝ) (g : B → ℝ) (i : Fin d)
    {t K : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hK : 0 ≤ K)
    (hf : (∫ x,(f (q x)-x i)^2 ∂vecGaussMeasure v) ≤ K*t^2)
    (hg : (∫ z,(g (e z)-z i)^2 ∂vecGaussMeasure (fun _ : Fin d => 1)) ≤ t^2) :
    Moments (quantized (channel v r) (pair_m hq he)) f g (v i) (gain v r i) K t := by
  constructor
  · rw [(bins (M := channel v r) hq he (joint_snd hv (noise_pos hv r) (gain_sq hv hr))
      (joint_fst hv (noise_pos hv r) (gain v r))).1]
    have h := power_upper (measurable_pi_apply i) (moment hv i).1 hq f ht ht' hK hf
    rw [(moment hv i).2] at h
    exact h
  refine (conditional_error hv hr hq he f g i).trans ?_
  have hh := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*(gain v r i)^2)
  linarith only [hh,hf]

omit [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B] in
lemma basic_cost {P Q : ProbDist (A × B)} (h : P.snd = Q.snd)
    (f : A → ℝ) (g : B → ℝ) (e : A → ℝ) {l v a b K t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < t) (ht' : t ≤ 1) (hK : 0 ≤ K)
    (hP : Moments P f g l a K t) (hQ : Moments Q f g v b K t)
    (hG : 1-3*t ≤ expectDist P.snd (fun k => (g k)^2))
    (hG' : expectDist P.snd (fun k => (g k)^2) ≤ 4)
    (he : expectDist P.fst e ≤ K*t^2) (he' : expectDist Q.fst e ≤ K*t^2) :
    expectDist (combine P Q) (fun x =>
      (1+t)*(f x.1-f x.2.2)^2+2*(1+1/t)*(e x.1+e x.2.2)) ≤ infl t K l v a b := by
  have hx : ∀ u : A → ℝ,expectDist (combine P Q) (fun x => u x.1) = expectDist P.fst u := by
    intro u
    conv_rhs => rw [fst_map,← combine_left P Q,map_comp_eq,exp_map]
    rfl
  have hy : ∀ u : A → ℝ,expectDist (combine P Q) (fun x => u x.2.2) = expectDist Q.fst u := by
    intro u
    have hh : (combine P Q).map (fun x => x.2.2) = Q.fst := by
      conv_rhs => rw [fst_map,← combine_right h,map_comp_eq]
      rfl
    rw [← hh,exp_map]
  have hY := hQ.regression
  rw [← h] at hY
  have hXY := cross_lower ht ht' hK ha hb P.snd
    (fun k => expectDist (condFst P k) f) (fun k => expectDist (condFst Q k) f)
    g hP.regression hY hG hG'
  have hC : expectDist (combine P Q) (fun x => f x.1*f x.2.2) =
      expectDist P.snd (fun k => expectDist (condFst P k) f * expectDist (condFst Q k) f) := by
    rw [combine_cost]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [← hC] at hXY
  have hE : 2*(1+1/t)*(expectDist P.fst e+expectDist Q.fst e) ≤ 8*K*t := by
    refine (mul_le_mul_of_nonneg_left (add_le_add he he') (by positivity : 0 ≤ 2*(1+1/t))).trans ?_
    rw [show 2*(1+1/t)*(K*t^2+K*t^2)=4*K*t*(1+t) by field_simp;ring]
    nlinarith only [mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ K*t)]
  have hF : expectDist (combine P Q) (fun x => (f x.1-f x.2.2)^2) =
      expectDist P.fst (fun x => (f x)^2)+expectDist Q.fst (fun x => (f x)^2)-
      2*expectDist (combine P Q) (fun x => f x.1*f x.2.2) := by
    rw [← hx,← hy,← exp_mul,← exp_add,← exp_sub]
    congr 1
    funext x
    ring
  rw [exp_add,exp_mul,hF,exp_mul,exp_add,hx,hy]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hP.upper,hQ.upper,hXY])
    (by positivity : 0 ≤ 1+t)) hE

lemma transfer_error (hl : ∀ i,0 < l i) (_hv : ∀ i,0 < v i)
    (G : Grid (vecGaussMeasure l)) {K : ℝ} (hK : 0 ≤ K)
    (hle : vecGaussMeasure v ≤ ENNReal.ofReal K • vecGaussMeasure l) (i : Fin d) :
    (∫ x,(G.r (G.q x) i-x i)^2 ∂vecGaussMeasure v) ≤
      K * (∫ x,(G.r (G.q x) i-x i)^2 ∂vecGaussMeasure l) := by
  have aux : ∀ u : Vec d,(∀ j,0 < u j) →
      Integrable (fun x => (G.r (G.q x) i-x i)^2) (vecGaussMeasure u) :=
    fun u hu => sq_diff ((measurable_of_countable (fun a => G.r a i)).comp G.hq)
      (measurable_pi_apply i) (bin_integrable G.hq (fun a => (G.r a i)^2)) (moment hu i).1
  have h := integral_mono_measure hle
    (Eventually.of_forall fun x => sq_nonneg (G.r (G.q x) i-x i))
    ((aux l hl).smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal hK,smul_eq_mul] at h
  exact h

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.TestChannel
