import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.FiniteRealization

/-!
# Gaussian innovation and quantized refinement

A coarse Gaussian description leaves an independent Gaussian innovation.
Quantizing both pieces gives a finite channel for the target. The common
and private layers then have separate information budgets.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.BalancedChannel
open Classical TestChannel CellLift

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {d : ℕ} {l : Vec d}

noncomputable def std (d : ℕ) := vecGaussMeasure (fun _ : Fin d => 1)
instance (d : ℕ) : IsProbabilityMeasure (std d) := by unfold std;infer_instance

noncomputable def independent (l r : Vec d) := (std d).prod (vecGaussMeasure (noise l r))
instance (l r : Vec d) : IsProbabilityMeasure (independent l r) := by unfold independent;infer_instance

noncomputable def addNoise (l r : Vec d) (p : Vec d × Vec d) : Vec d :=
  fun i => gain l r i*p.1 i+p.2 i

@[fun_prop] lemma addNoise_meas (l r : Vec d) : Measurable (addNoise l r) := by
  unfold addNoise Vec;fun_prop

lemma translate (w a : Vec d) :
    (vecGaussMeasure w).map (fun x i => a i+x i) = shift a w := by
  let μ := fun i => gaussianReal 0 (w i).toNNReal
  have hm : ∀ i,Measurable (fun x : ℝ => a i+x) := fun _ => by fun_prop
  have hi : ∀ i,IsProbabilityMeasure ((μ i).map (fun x => a i+x)) :=
    fun i => (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).mpr inferInstance
  erw [Measure.pi_map_pi (μ := μ) (f := fun i x => a i+x)
    (fun i => (hm i).aemeasurable)]
  simp only [μ,gaussianReal_map_const_add,zero_add,shift]

lemma channel_eq (hl : ∀ i,0 < l i) (r : Vec d) :
    (independent l r).map (fun p => (p.1,addNoise l r p)) = channel l r := by
  have hm : Measurable (fun p => (p.1,addNoise l r p)) := measurable_fst.prodMk (addNoise_meas _ _)
  ext S hS
  rw [Measure.map_apply hm hS,← lintegral_indicator_one (hm hS),
    ← lintegral_indicator_one hS,channel,joint_lintegral hl (noise_pos hl r) _
      _ ((measurable_one).indicator hS),independent,
    lintegral_prod _ ((measurable_one).indicator (hm hS)).aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [← translate (noise l r) (fun i => gain l r i*z i),
    lintegral_map (show Measurable (fun x => S.indicator (1 : Vec d × Vec d → ℝ≥0∞) (z,x)) from
      (measurable_one.indicator hS).comp measurable_prodMk_left) (by fun_prop)]
  rfl

lemma target_eq {r : Vec d} (hl : ∀ i,0 < l i) (hr : ∀ i,0 ≤ r i) :
    (independent l r).map (addNoise l r) = vecGaussMeasure l := by
  have he : Measurable (fun p => (p.1,addNoise l r p)) := measurable_fst.prodMk (addNoise_meas _ _)
  have hh := joint_snd hl (noise_pos hl r) (gain_sq hl hr)
  change (channel l r).map Prod.snd = _ at hh
  rw [← channel_eq hl r,Measure.map_map measurable_snd he] at hh
  exact hh

variable (G : Grid (vecGaussMeasure l)) (E : Grid (std d)) (r : Vec d)

noncomputable def coarse := quantized (independent l r)
  ((G.hq.comp (addNoise_meas l r)).prodMk (E.hq.comp measurable_fst))

noncomputable def triple (F : Grid (vecGaussMeasure (noise l r))) :=
  quantized (independent l r) ((G.hq.comp (addNoise_meas l r)).prodMk
    ((E.hq.comp measurable_fst).prodMk (F.hq.comp measurable_snd)))

lemma coarse_facts (hl : ∀ i,0 < l i) (hr : ∀ i,0 ≤ r i) :
    (coarse G E r).fst = G.law ∧ (coarse G E r).snd = E.law ∧
      mutualInfo (coarse G E r) ≤ ∑ i,r i := by
  have : IsProbabilityMeasure (channel l r) := joint_probability hl (noise_pos hl r) _
  have hx : (channel l r).map Prod.snd = vecGaussMeasure l :=
    joint_snd hl (noise_pos hl r) (gain_sq hl hr)
  have hz : (channel l r).map Prod.fst = std d := joint_fst hl (noise_pos hl r) _
  have he : coarse G E r = quantized (channel l r) (pair_m G.hq E.hq) := by
    apply (toMeasure_eq_iff _ _).mp
    unfold coarse
    rw [quantized_measure,quantized_measure,← channel_eq hl r,Measure.map_map (pair_m G.hq E.hq)
      (measurable_fst.prodMk (addNoise_meas l r))]
    rfl
  rw [he]
  exact ⟨(bins G.hq E.hq hx hz).1,(bins G.hq E.hq hx hz).2,
    bins_rate G.hq E.hq hx hz (Finset.sum_nonneg fun i _ => hr i) (channel_kl hl hr).le⟩

lemma triple_facts (F : Grid (vecGaussMeasure (noise l r))) :
    (triple G E r F).map (fun p => (p.1,p.2.1)) = coarse G E r ∧
    (triple G E r F).snd = E.law.prod F.law := by
  constructor
  · apply (toMeasure_eq_iff _ _).mp
    unfold triple coarse
    rw [toMeasure_map,quantized_measure,quantized_measure,
      Measure.map_map (measurable_of_countable _)
        ((G.hq.comp (addNoise_meas l r)).prodMk
          ((E.hq.comp measurable_fst).prodMk (F.hq.comp measurable_snd)))]
    rfl
  rw [snd_map]
  have he : (triple G E r F).map Prod.snd =
      quantized (independent l r) ((E.hq.comp measurable_fst).prodMk (F.hq.comp measurable_snd)) := by
    apply (toMeasure_eq_iff _ _).mp
    unfold triple
    rw [toMeasure_map,quantized_measure,quantized_measure,
      Measure.map_map measurable_snd
        ((G.hq.comp (addNoise_meas l r)).prodMk
          ((E.hq.comp measurable_fst).prodMk (F.hq.comp measurable_snd)))]
    rfl
  rw [he]
  apply finite_ext;rintro ⟨a,b⟩
  have hh : (fun p : Vec d × Vec d => (E.q p.1,F.q p.2)) ⁻¹' {(a,b)} =
      (E.q ⁻¹' {a}) ×ˢ (F.q ⁻¹' {b}) := by ext;simp
  simp only [Grid.law,quantized,measureReal_def,Function.comp_apply,hh,independent,
    Measure.prod_prod,ENNReal.toReal_mul,ProbDist.prod]

lemma energy_zero (l : Vec d) (i : Fin d) :
    (∫ x,x i ∂vecGaussMeasure l) = 0 := by
  unfold vecGaussMeasure
  rw [integral_eval,integral_id_gaussianReal]

lemma affine_sq (hl : ∀ i,0 < l i) (i : Fin d) (a b : ℝ) :
    Integrable (fun x => (a+b*x i)^2) (vecGaussMeasure l) ∧
    (∫ x,(a+b*x i)^2 ∂vecGaussMeasure l) = a^2+b^2*l i := by
  have h := (moment hl i).1
  have h' : Integrable (fun x => x i) (vecGaussMeasure l) :=
    ((memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr h).integrable
      (by norm_num)
  have he : (fun x : Vec d => (a+b*x i)^2) =
      fun x => a^2+(2*a*b)*x i+b^2*(x i)^2 := by funext x;ring
  rw [he]
  have ha := (integrable_const (a^2)).add (h'.const_mul (2*a*b))
  exact ⟨ha.add (h.const_mul _),by
    rw [integral_add (show Integrable (fun x => a^2+2*a*b*x i) (vecGaussMeasure l) from ha)
      (h.const_mul _),integral_add (integrable_const _) (h'.const_mul _),integral_const,
      probReal_univ,one_smul,integral_const_mul (2*a*b),energy_zero,integral_const_mul,
      (moment hl i).2]
    ring⟩

lemma noise_sq (hl : ∀ i,0 < l i) (i : Fin d) (a : ℝ) :
    Integrable (fun p => (addNoise l r p i-a*p.1 i)^2) (independent l r) ∧
    (∫ p,(addNoise l r p i-a*p.1 i)^2 ∂independent l r) =
      noise l r i+(gain l r i-a)^2 := by
  let N := vecGaussMeasure (noise l r)
  let b := gain l r i-a
  have hv := noise_pos hl r
  have hi : Integrable (fun p => (addNoise l r p i-a*p.1 i)^2) (independent l r) := by
    have h₁ := (moment (fun _ : Fin d => zero_lt_one) i).1.comp_fst N
    have h₂ := (moment hv i).1.comp_snd (std d)
    refine ((h₂.add (h₁.const_mul (b^2))).const_mul 2).mono'
      (by apply Measurable.aestronglyMeasurable;fun_prop) (Eventually.of_forall fun p => ?_)
    change ‖(gain l r i*p.1 i+p.2 i-a*p.1 i)^2‖ ≤ 2*((p.2 i)^2+b^2*(p.1 i)^2)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    unfold b
    nlinarith only [sq_nonneg ((gain l r i-a)*p.1 i-p.2 i)]
  refine ⟨hi,?_⟩
  rw [independent,integral_prod _ hi]
  have he : ∀ z : Vec d,(∫ x,(addNoise l r (z,x) i-a*z i)^2 ∂N) =
      (b*z i)^2+noise l r i := by
    intro z
    have h := (affine_sq hv i (b*z i) 1).2
    simp only [one_pow,one_mul] at h
    rw [← h]
    congr 1;funext x;unfold addNoise b;dsimp only;ring
  change (∫ z,∫ x,(addNoise l r (z,x) i-a*z i)^2 ∂N ∂std d) = _
  simp_rw [he,mul_pow]
  have h : Integrable (fun z => (z i)^2) (std d) := (moment (fun _ : Fin d => zero_lt_one) i).1
  rw [integral_add (h.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul,show (∫ z,(z i)^2 ∂std d) = 1 from
      (moment (fun _ : Fin d => zero_lt_one) i).2]
  unfold b;ring

def Fine {μ : Measure (Vec d)} (Q : Grid μ) (δ : ℝ) :=
  ∀ i,(∫ x,(Q.r (Q.q x) i-x i)^2 ∂μ) ≤ δ^2

lemma grid_sq {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
    (Q : Grid μ) (i : Fin d) (hi : Integrable (fun x => (x i)^2) μ) :
    Integrable (fun x => (Q.r (Q.q x) i-x i)^2) μ := by
  exact sq_diff ((measurable_of_countable (fun a => Q.r a i)).comp Q.hq)
    (measurable_pi_apply i) (bin_integrable Q.hq (fun a => (Q.r a i)^2)) hi

private lemma transfer3 {X : Type} [MeasurableSpace X] {M : Measure X}
    {f g h k : X → ℝ} {a b c : ℝ}
    (hf : Integrable f M) (hg : Integrable g M) (hh : Integrable h M) (hk : Integrable k M)
    (hle : ∀ x,f x ≤ a*g x+b*h x+c*k x) :
    (∫ x,f x ∂M) ≤ a*(∫ x,g x ∂M)+b*(∫ x,h x ∂M)+c*(∫ x,k x ∂M) := by
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
  erw [← integral_add (hg.const_mul a) (hh.const_mul b),
    ← integral_add ((hg.const_mul a).add (hh.const_mul b)) (hk.const_mul c)]
  exact integral_mono hf (((hg.const_mul a).add (hh.const_mul b)).add (hk.const_mul c)) hle

private lemma noise_err (hl : ∀ i,0 < l i) (hr : ∀ i,0 ≤ r i)
    {δ : ℝ} (hG : Fine G δ) (i : Fin d) :
    Integrable (fun p => (G.r (G.q (addNoise l r p)) i-addNoise l r p i)^2)
      (independent l r) ∧
    (∫ p,(G.r (G.q (addNoise l r p)) i-addNoise l r p i)^2 ∂independent l r) ≤ δ^2 := by
  have hh := grid_sq G i (moment hl i).1
  have he := target_eq hl hr
  have h := hG i
  have h1 : Integrable (fun x => (G.r (G.q x) i-x i)^2) ((independent l r).map (addNoise l r)) :=
    (by rw [he];exact hh)
  refine ⟨h1.comp_measurable (addNoise_meas _ _),?_⟩
  rw [← integral_map (addNoise_meas l r).aemeasurable h1.aestronglyMeasurable,he]
  exact h

noncomputable def pairBound (δ w b a : ℝ) :=
  (1+δ)*(w+(b-a)^2) + 2*(1+δ)*δ*(1+a^2)

noncomputable def indepBound (δ b h : ℝ) :=
  (1+δ)*(h+b^2)+(1+δ)*δ*b^2

lemma standard_bound {δ : ℝ} (hδ : 0 < δ) (hE : Fine E δ)
    (i : Fin d) (x b : ℝ) :
    expectDist E.law (fun k => (x-b*E.r k i)^2) ≤ indepBound δ b (x^2) := by
  let f := fun k => (x-b*E.r k i)^2
  have hf := bin_integrable (M := std d) E.hq f
  have hg := grid_sq E i (moment (fun _ : Fin d => zero_lt_one) i).1
  have hh := affine_sq (fun _ : Fin d => zero_lt_one) i x (-b)
  have hk : Integrable (fun z => (x + -b*z i)^2) (std d) := hh.1
  have h := transfer3 (a := 1+δ) (b := (1+1/δ)*b^2) (c := 0) hf hk hg hg (by
    intro z
    have h := weighted_square hδ (x + -b*z i) (-b*(E.r (E.q z) i-z i))
    unfold f
    rw [show x + -b*z i + -b*(E.r (E.q z) i-z i) = x-b*E.r (E.q z) i by ring] at h
    linarith only [h])
  have he : (∫ z,(x + -b*z i)^2 ∂std d) = x^2+b^2 := by simpa [std] using hh.2
  rw [he,zero_mul,add_zero] at h
  rw [Grid.law,exp_quantized]
  refine h.trans ?_
  unfold indepBound
  refine add_le_add le_rfl (le_trans (mul_le_mul_of_nonneg_left (hE i) (by positivity :
    0 ≤ (1+1/δ)*b^2)) ?_)
  apply le_of_eq;field_simp;ring

lemma pair_bound (hl : ∀ i,0 < l i) (hr : ∀ i,0 ≤ r i)
    {δ : ℝ} (hδ : 0 < δ) (hG : Fine G δ) (hE : Fine E δ) (i : Fin d) (a : ℝ) :
    expectDist (coarse G E r) (fun p => (G.r p.1 i-a*E.r p.2 i)^2) ≤
      pairBound δ (noise l r i) (gain l r i) a := by
  let N := vecGaussMeasure (noise l r)
  let f := fun p : G.A × E.A => (G.r p.1 i-a*E.r p.2 i)^2
  have hE' := grid_sq E i (moment (fun _ : Fin d => zero_lt_one) i).1
  obtain ⟨hg,he⟩ := noise_err G r hl hr hG i
  obtain ⟨hx,hx'⟩ := noise_sq r hl i a
  have h := transfer3 (a := 1+δ) (b := 2*(1+1/δ)) (c := 2*(1+1/δ)*a^2)
    (bin_integrable (M := independent l r) ((G.hq.comp (addNoise_meas l r)).prodMk
      (E.hq.comp measurable_fst)) f) hx hg (hE'.comp_fst N) (by
        intro p
        let x := addNoise l r p i
        let z := p.1 i
        let y := G.r (G.q (addNoise l r p)) i
        let u := E.r (E.q p.1) i
        change (y-a*u)^2 ≤ (1+δ)*(x-a*z)^2 + 2*(1+1/δ)*(y-x)^2 + 2*(1+1/δ)*a^2*(u-z)^2
        have h := weighted_square hδ (x-a*z) ((y-x)-a*(u-z))
        rw [show x-a*z+((y-x)-a*(u-z)) = y-a*u by ring] at h
        linarith only [h,mul_nonneg (show 0 ≤ 1+1/δ by positivity) (sq_nonneg ((y-x)+a*(u-z)))])
  erw [hx',integral_fun_fst (fun z => (E.r (E.q z) i-z i)^2),probReal_univ,one_smul] at h
  rw [coarse,exp_quantized]
  refine h.trans ?_
  unfold pairBound
  have h₁ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(1+1/δ))
  have h₂ := mul_le_mul_of_nonneg_left (hE i) (by positivity : 0 ≤ 2*(1+1/δ)*a^2)
  have e : (1+1/δ)*δ^2=(1+δ)*δ := by field_simp;ring
  linarith only [h₁,h₂,e,congrArg (fun u => u*a^2) e]

private lemma residual_point (x z w b p q : ℝ) :
    (x-b*z-w)^2 ≤ 3*(x-(b*p+q))^2+3*b^2*(z-p)^2+3*(w-q)^2 := by
  linarith only [sq_nonneg (x-(b*p+q)-b*(p-z)),sq_nonneg (x-(b*p+q)-(q-w)),
    sq_nonneg (b*(p-z)-(q-w))]

set_option maxHeartbeats 600000 in
lemma residual_bound (hl : ∀ i,0 < l i) (hr : ∀ i,0 ≤ r i)
    (F : Grid (vecGaussMeasure (noise l r)))
    {δ : ℝ} (hG : Fine G δ) (hE : Fine E δ) (hF : Fine F δ) (i : Fin d) :
    expectDist (triple G E r F) (fun p => (G.r p.1 i-gain l r i*E.r p.2.1 i-F.r p.2.2 i)^2) ≤
      3*(2+(gain l r i)^2)*δ^2 := by
  let N := vecGaussMeasure (noise l r)
  let b := gain l r i
  let f := fun p : G.A × E.A × F.A => (G.r p.1 i-b*E.r p.2.1 i-F.r p.2.2 i)^2
  have hE' := grid_sq E i (moment (fun _ : Fin d => zero_lt_one) i).1
  have hF' := grid_sq F i (moment (noise_pos hl r) i).1
  obtain ⟨hg,he⟩ := noise_err G r hl hr hG i
  have h := transfer3 (a := 3) (b := 3*b^2) (c := 3)
    (bin_integrable (M := independent l r) ((G.hq.comp (addNoise_meas l r)).prodMk
      ((E.hq.comp measurable_fst).prodMk (F.hq.comp measurable_snd))) f) hg
    (hE'.comp_fst N) (hF'.comp_snd (std d)) (by
      intro p
      let x := G.r (G.q (addNoise l r p)) i
      let z := E.r (E.q p.1) i
      let w := F.r (F.q p.2) i
      change (x-b*z-w)^2 ≤ 3*(x-(b*p.1 i+p.2 i))^2+3*b^2*(z-p.1 i)^2+3*(w-p.2 i)^2
      exact residual_point x z w b _ _)
  have he' : (∫ p,(E.r (E.q p.1) i-p.1 i)^2 ∂(std d).prod N) ≤ δ^2 := by
    rw [integral_fun_fst (fun z => (E.r (E.q z) i-z i)^2),probReal_univ,one_smul]
    exact hE i
  have hf' : (∫ p,(F.r (F.q p.2) i-p.2 i)^2 ∂(std d).prod N) ≤ δ^2 := by
    rw [integral_fun_snd (fun w => (F.r (F.q w) i-w i)^2),probReal_univ,one_smul]
    exact hF i
  rw [triple,exp_quantized]
  refine h.trans ?_
  have h1 := mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3)
  have h2 := mul_le_mul_of_nonneg_left he' (by positivity : (0:ℝ) ≤ 3*b^2)
  have h3 := mul_le_mul_of_nonneg_left hf' (by norm_num : (0:ℝ) ≤ 3)
  refine (add_le_add (add_le_add h1 h2) h3).trans_eq ?_
  unfold b
  ring

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.BalancedChannel
