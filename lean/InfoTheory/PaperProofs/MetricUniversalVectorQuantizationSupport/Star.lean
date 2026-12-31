module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Tails
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Rotation
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Dictionary

@[expose] public section
noncomputable section

/-! ## Shift -/

open MeasureTheory ProbabilityTheory Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {n : ℕ}

def density (w x : Fin n → ℝ) := ∏ i, gaussianPDFReal (w i) 1 (x i)
def translated (w : Fin n → ℝ) := Measure.pi (fun i => gaussianReal (w i) 1)
def product (n : ℕ) := Measure.pi (fun _ : Fin n => (volume : Measure ℝ))

theorem density_int (w : Fin n → ℝ) : Integrable (density w) (product n) :=
  Integrable.fintype_prod fun i => integrable_gaussianPDFReal (w i) 1

theorem density_nonneg (w x : Fin n → ℝ) : 0 ≤ density w x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem translated_density (w : Fin n → ℝ) :
    translated w = (product n).withDensity (fun x => ENNReal.ofReal (density w x)) := by
  unfold translated
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),← ofReal_integral_eq_lintegral_ofReal
    (density_int w).restrict (ae_of_all _ (density_nonneg w)),product,Measure.restrict_pi_pi]
  unfold density
  rw [integral_fintype_prod_eq_prod (fun i => gaussianPDFReal (w i) 1)]
  simp_rw [gaussianReal_apply_eq_integral _ (one_ne_zero)]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))

theorem translated_real (w : Fin n → ℝ) (S : Set (Fin n → ℝ)) (hs : MeasurableSet S) :
    (translated w).real S = ∫ x in S, density w x ∂product n := by
  rw [measureReal_def,translated_density,withDensity_apply _ hs,← ofReal_integral_eq_lintegral_ofReal
    (density_int w).restrict (ae_of_all _ (density_nonneg w)),ENNReal.toReal_ofReal
      (integral_nonneg (density_nonneg w))]

theorem translated_map (w : Fin n → ℝ) :
    (law n).map (fun x i => x i+w i) = translated w := by
  rw [law,Measure.pi_map_pi (f:=fun i x => x+w i) (fun _ => by fun_prop)]
  simp only [gaussianReal_map_add_const,zero_add,translated]

theorem density_ratio (w x : Fin n → ℝ) :
    density 0 x = Real.exp (radiusSq w/2-lin w x)*density w x := by
  unfold density radiusSq lin
  rw [Finset.sum_div,← Finset.sum_sub_distrib,Real.exp_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [gaussianPDFReal,Pi.zero_apply,sub_zero,NNReal.coe_one,mul_one]
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  ring

theorem shift_lower (u : Fin n → ℝ) (hu : radiusSq u = 1)
    {s d : ℝ} (hs : 0 < s) (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) :
    Real.exp (-(s^2/2+s*d)) *
      (law n).real {x | (fun i => x i+s*u i) ∈ S ∧ lin u x ≤ d} ≤ (law n).real S := by
  let w := fun i => s*u i
  let A := {x | x ∈ S ∧ lin u x ≤ s+d}
  have hm : MeasurableSet A := by
    change MeasurableSet (S ∩ {x | lin u x ≤ s+d})
    exact hS.inter (measurableSet_le (by unfold lin; fun_prop) measurable_const)
  have he : {x | (fun i => x i+s*u i) ∈ S ∧ lin u x ≤ d} =
      (fun x i => x i+w i) ⁻¹' A := by
    ext x
    have hi : lin u (fun i => x i + w i) = lin u x + s := by
      have hh : lin u (fun i => x i + w i) = lin u x + s*radiusSq u := by
        unfold lin w radiusSq
        rw [Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rwa [hu,mul_one] at hh
    simp only [A,mem_preimage,mem_ofPred_eq,hi]
    rw [add_comm (lin u x),add_le_add_iff_left]
  rw [he,measureReal_def,← Measure.map_apply (by fun_prop) hm,translated_map]
  have hr : (law n).real S = ∫ x in S, density 0 x ∂product n := translated_real 0 S hS
  change Real.exp _ * (translated w).real A ≤ _
  rw [translated_real w A hm,hr,← integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set (density_int 0).integrableOn
    (ae_of_all _ (density_nonneg 0)) (show A ≤ᵐ[product n] S from ae_of_all _ fun x hx => hx.1))
  apply integral_mono_ae ((density_int w).integrableOn.const_mul _) (density_int 0).integrableOn
  filter_upwards [ae_restrict_mem hm] with x hx
  have h₁ : radiusSq w = s^2 := by
    unfold w radiusSq
    simp only [mul_pow,← Finset.mul_sum]
    exact (congrArg (s^2*·) hu).trans (mul_one _)
  have h₂ : lin w x = s*lin u x := by unfold lin w; simp [Finset.mul_sum,mul_assoc]
  rw [density_ratio w x,h₁,h₂]
  apply mul_le_mul_of_nonneg_right _ (density_nonneg w x)
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hx.2 hs.le]

theorem lin_second (a : Fin n → ℝ) :
    ∫ x, (lin a x)^2 ∂law n = radiusSq a := by
  have hm : Measurable (lin a) := by unfold lin; fun_prop
  have hv := variance_fun_id_gaussianReal (μ:=0) (v:=(radiusSq a).toNNReal)
  rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at hv
  have hr : 0 ≤ radiusSq a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [← integral_map hm.aemeasurable (show AEStronglyMeasurable (fun z : ℝ => z^2)
    ((law n).map (lin a)) from by fun_prop),show (law n).map (lin a) =
      gaussianReal 0 (radiusSq a).toNNReal from projected a]
  simpa [max_eq_left hr] using hv

theorem lin_shift_second (a : Fin n → ℝ) (c : ℝ) :
    ∫ x, (lin a x+c)^2 ∂law n = radiusSq a+c^2 := by
  have hq := lin_second a
  have hm : Measurable (lin a) := by unfold lin; fun_prop
  have hl : Integrable (lin a) (law n) := by
    change Integrable (id ∘ lin a) (law n)
    rw [← integrable_map_measure (by fun_prop) hm.aemeasurable (g:=id),
      show (law n).map (lin a) = gaussianReal 0 (radiusSq a).toNNReal from projected a]
    exact (memLp_id_gaussianReal' 2 (by simp)).integrable (by norm_num)
  have hh : ∫ x, lin a x ∂law n = 0 := by
    change ∫ x, id (lin a x) ∂law n = 0
    rw [← integral_map hm.aemeasurable (f:=id) (by fun_prop),show (law n).map (lin a) =
      gaussianReal 0 (radiusSq a).toNNReal from projected a]
    simp
  have hi : Integrable (fun x => (lin a x)^2) (law n) := by
    change Integrable ((fun z : ℝ => z^2) ∘ lin a) (law n)
    rw [← integrable_map_measure (by fun_prop) hm.aemeasurable (g:=fun z : ℝ => z^2),
      show (law n).map (lin a) = gaussianReal 0 (radiusSq a).toNNReal from projected a]
    exact (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  simp_rw [show ∀ x, (lin a x+c)^2=(lin a x)^2+2*c*lin a x+c^2 by intro;ring]
  have hg : Integrable (fun x => (lin a x)^2+2*c*lin a x) (law n) := hi.add (hl.const_mul _)
  rw [integral_add hg (integrable_const _),integral_add hi
    (hl.const_mul _),integral_const_mul,hh,hq]
  simp

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Scores -/

open MeasureTheory ProbabilityTheory Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

variable {n : ℕ} {u z : Fin n → ℝ} {e b d : ℝ}

def score (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) := ∑ i, (lin (A i) x)^2
def totalSq (A : Fin n → Fin n → ℝ) := ∑ i, radiusSq (A i)
def move (s : ℝ) (u x : Fin n → ℝ) := fun i => x i+s*u i
def boost (e b : ℝ) := (1-3*e/8)*Real.sqrt (2*b)
def width (e b : ℝ) := e/16*Real.sqrt (2*b)

theorem lin_move (v u x : Fin n → ℝ) (s : ℝ) :
    lin v (move s u x) = lin v x+s*lin v u := by
  unfold lin move
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem lin_self (x : Fin n → ℝ) : lin x x = radiusSq x := by simp [lin,radiusSq,sq]

theorem second_square_integrable (v : Fin n → ℝ) (c : ℝ) :
    Integrable (fun x => (lin v x+c)^2) (law n) := by
  by_cases h : radiusSq v+c^2 = 0
  · have hv : 0 ≤ radiusSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hc : c = 0 := by nlinarith
    have hh : v = 0 := by
      ext i
      have hi : (v i)^2 ≤ radiusSq v := Finset.single_le_sum (f:=fun j => (v j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      simp only [Pi.zero_apply]
      nlinarith
    simp [hh,hc,lin]
  exact Integrable.of_integral_ne_zero ((lin_shift_second v c).trans_ne h)

theorem score_shift (A : Fin n → Fin n → ℝ) (u : Fin n → ℝ) (s : ℝ) :
    Integrable (fun x => score A (move s u x)) (law n) ∧
    (∫ x, score A (move s u x) ∂law n) = totalSq A+s^2*score A u := by
  simp only [score,lin_move]
  refine ⟨integrable_finsetSum _ (fun i _ => second_square_integrable _ _),?_⟩
  rw [integral_finsetSum _ (fun i _ => second_square_integrable _ _)]
  simp only [lin_shift_second,totalSq,mul_pow,Finset.sum_add_distrib,Finset.mul_sum]

theorem score_markov (A : Fin n → Fin n → ℝ) (u : Fin n → ℝ) (s : ℝ) (hd : 0 < d) :
    (law n).real {x | d < score A (move s u x)} ≤ (totalSq A+s^2*score A u)/d := by
  obtain ⟨hi,hh⟩ := score_shift A u s
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ =>
    Finset.sum_nonneg fun i _ => sq_nonneg _) hi d
  unfold score at hh
  rw [hh] at hm
  rw [le_div_iff₀ hd,mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono (by intro x hx; exact (show d < score A (move s u x) from hx).le)) hd.le).trans hm

theorem lin_markov (hu : radiusSq u = 1) (hd : 0 < d) :
    (law n).real {x | d < |lin u x|} ≤ 1/d^2 := by
  have hh := (lin_second u).trans hu
  have hi := Integrable.of_integral_ne_zero (hh.trans_ne one_ne_zero)
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi (d^2)
  rw [hh] at hm
  rw [le_div_iff₀ (by positivity),mul_comm]
  have ht : {x | d < |lin u x|} ⊆ {x | d^2 ≤ (lin u x)^2} := by
    intro x hx
    change d < |lin u x| at hx
    simpa using pow_le_pow_left₀ hd.le hx.le 2
  exact (mul_le_mul_of_nonneg_left (measureReal_mono ht) (sq_nonneg d)).trans hm

theorem positive_score (hu : radiusSq u = 1) :
    7/16 ≤ (law n).real {x | 1/8 ≤ lin u x} := by
  let E := {x | 1/8 ≤ lin u x}
  let F := {x | lin u x ≤ -1/8}
  have hm : Measurable (lin u) := by unfold lin; fun_prop
  have hv : (law n).map (lin u) = gaussianReal 0 1 := by
    change (iid (Fin n)).map (lin u) = _
    rw [projected,show (∑ i, u i^2) = 1 from hu,Real.toNNReal_one]
  have hh : (law n).real E = (law n).real F := by
    rw [show E = lin u ⁻¹' Ici (1/8) from rfl,
      show F = lin u ⁻¹' Iic (-1/8) from rfl,measureReal_def,measureReal_def,
      ← Measure.map_apply hm measurableSet_Ici,← Measure.map_apply hm measurableSet_Iic,hv]
    have hs : (gaussianReal 0 1).map (fun z => -z) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg,neg_zero]
    conv => lhs; rw [← hs,Measure.map_apply (by fun_prop) measurableSet_Ici]
    rw [show (fun z : ℝ => -z) ⁻¹' Ici (1/8) = Iic (-1/8) by ext x; simp only [mem_preimage,mem_Ici,mem_Iic]; constructor <;> intro h <;> linarith]
  have hw : (law n).real {x | |lin u x| ≤ 1/8} ≤ 1/8 := by
    simpa [law,iid] using window u hu.ge 0 (by norm_num : (0:ℝ) ≤ 1/8)
  have ht : (univ : Set (Fin n → ℝ)) ⊆ E ∪ F ∪ {x | |lin u x| ≤ 1/8} := by
    intro x _
    simp only [E,F,mem_union,mem_ofPred_eq,abs_le]
    grind
  have ht' := (measureReal_mono (μ:=law n) ht).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le E F) hw))
  rw [probReal_univ] at ht'
  change 7/16 ≤ (law n).real E
  linarith

theorem gain (he : 0 < e) (hu : e ≤ 1/20) (hb : 0 < b) :
    0 < boost e b ∧ 0 < width e b ∧ boost e b ^2 ≤ 2*b ∧
    boost e b ^2/2+boost e b*width e b ≤ (1-3*e/5)*b ∧
    boost e b ^2+2*boost e b*width e b + e*b ≤ 2*b ∧
    (1+7*e/2)*Real.sqrt (2*(1-8*e)*b) ≤ boost e b - width e b ∧
    boost e b + width e b ≤ 3/2*Real.sqrt (2*(1-8*e)*b) ∧
    Real.sqrt (2*(1-2*e)*b) + width e b ≤ boost e b - width e b := by
  let t := Real.sqrt (2*b)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t^2 = 2*b := Real.sq_sqrt (by positivity)
  have h₁ : 0 < 1-8*e := by linarith
  have h₂ : 0 < 1-2*e := by linarith
  have hl : 0 < 1-3*e/8 := by linarith
  unfold boost width
  refine ⟨by positivity,by positivity,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (by nlinarith)
  · rw [mul_pow,show (1-3*e/8)*Real.sqrt (2*b)*(e/16*Real.sqrt (2*b)) =
        (1-3*e/8)*(e/16)*(Real.sqrt (2*b))^2 by ring,
        Real.sq_sqrt (by positivity)]
    rw [show (1-3*e/8)^2*(2*b)/2+(1-3*e/8)*(e/16)*(2*b) =
        ((1-3*e/8)^2+2*(1-3*e/8)*(e/16))*b by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hb.le
  · rw [mul_pow,show 2*((1-3*e/8)*Real.sqrt (2*b))*(e/16*Real.sqrt (2*b)) =
        2*(1-3*e/8)*(e/16)*(Real.sqrt (2*b))^2 by ring,Real.sq_sqrt (by positivity)]
    rw [show (1-3*e/8)^2*(2*b)+2*(1-3*e/8)*(e/16)*(2*b)+e*b =
        (2*(1-3*e/8)^2+4*(1-3*e/8)*(e/16)+e)*b by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hb.le
  · rw [← sub_mul]
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith) ht.le)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    rw [show 2*(1-8*e)*b = (1-8*e)*(2*b) by ring,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_pos he 3]) (by positivity)
  · rw [← add_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    rw [show 2*(1-8*e)*b = (1-8*e)*(2*b) by ring,← mul_assoc]
    rw [mul_assoc _ 2 b, ← mul_assoc _ (1-8*e) (2*b)]
    apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ 2*b)
    nlinarith
  · rw [le_sub_iff_add_le,add_assoc,← add_mul,← le_sub_iff_add_le,← sub_mul]
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith) ht.le)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      show 2*(1-2*e)*b = (1-2*e)*(2*b) by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ 2*b)
    nlinarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Pointwise -/

open MeasureTheory Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

structure Probe (n : ℕ) where
  u : Fin n → ℝ
  P : Fin n → Fin n → ℝ
  z : Fin n → ℝ
  V : Fin n → Fin n → ℝ

structure Targets where
  low : ℝ
  high : ℝ
  test : ℝ
  side : ℝ
  top : ℝ

def rule₁ (e b : ℝ) : Targets :=
  let r := Real.sqrt (2*(1-8*e)*b)
  ⟨(1+3*e)*r,2*r,1+2*e,-1,1⟩
def rule₂ (e b : ℝ) : Targets :=
  ⟨Real.sqrt (2*(1-2*e)*b),2*Real.sqrt (2*b),4,0,2*b+1⟩

variable {n : ℕ} {e b : ℝ} {A : Probe n}

def pass (A : Probe n) (T : Targets) (d : ℝ) :=
  {x | T.low+d ≤ lin A.u x ∧ lin A.u x ≤ T.high-d ∧ score A.P x ≤ T.test-d ∧
    T.side+d ≤ lin A.z x ∧ score A.V x ≤ T.top-d}

theorem pass_measurable (A : Probe n) (T : Targets) (d : ℝ) :
    MeasurableSet (pass A T d) := by
  unfold pass score lin
  simp only [Set.ofPred_and]
  repeat' first | apply MeasurableSet.inter | exact measurableSet_le (by fun_prop) (by fun_prop)

structure Large (e b : ℝ) : Prop where
  pos : 0 < e
  small : e ≤ 1/20
  size : 0 < b
  center : 1 ≤ Real.sqrt (2*(1-8*e)*b)
  spread : 4/e ≤ width e b^2
  large : Real.exp (-(e*b/10)) ≤ e/8

def strength (e b : ℝ) := Real.exp (-(1-e/2)*b)
structure First (e b : ℝ) (A : Probe n) : Prop where
  unit : radiusSq A.u = 1
  trace : totalSq A.P = 1
  bounded : score A.P A.u ≤ e/(4*b)
  zero : A.z = 0
  empty : A.V = 0

structure Last (e b : ℝ) (A : Probe n) : Prop where
  unit : radiusSq A.u = 1
  orth : lin A.z A.u = 0
  unitSide : radiusSq A.z = 1
  trace : totalSq A.P = 1
  support : score A.P A.u = 0
  rank : totalSq A.V ≤ e*b/16
  project : ∀ x s, score A.V (move s A.u x) = score A.V x+2*s*lin A.u x+s^2

theorem shifted_hit (h : Large e b) (hu : radiusSq A.u = 1) {T : Targets}
    (hv : e/8 ≤ (law n).real {x | move (boost e b) A.u x ∈ pass A T (e/4) ∧
        lin A.u x ≤ width e b}) :
    strength e b ≤ (law n).real (pass A T (e/4)) := by
  obtain ⟨hs,_,_,hh,_⟩ := gain h.pos h.small h.size
  refine le_trans ?_ (shift_lower A.u hu hs (d:=width e b) _ (pass_measurable _ _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.large.trans hv) (Real.exp_pos _).le)
  rw [strength,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem center_error (h : Large e b) {u : Fin n → ℝ} (hu : radiusSq u = 1) :
    (law n).real {x | width e b < |lin u x|} ≤ e/4 := by
  have hw := (gain h.pos h.small h.size).2.1
  apply (lin_markov hu hw).trans
  rw [div_le_iff₀ (by positivity)]
  linarith [(div_le_iff₀ h.pos).mp h.spread]

theorem first_hit (h : Large e b) (g : First e b A) :
    strength e b ≤ (law n).real (pass A (rule₁ e b) (e/4)) := by
  apply shifted_hit h g.unit
  let s := boost e b
  let d := width e b
  let L := {x | d < |lin A.u x|}
  let H := {x | 1+3*e/2 < score A.P (move s A.u x)}
  have he := h.pos
  have hb := h.size
  have hu := h.small
  obtain ⟨hs,hd,hq,_,_,hl,hh,_⟩ := gain he hu hb
  have hH : (law n).real H ≤ 1-e/2 := by
    apply (score_markov A.P A.u s (by positivity : 0 < 1+3*e/2)).trans
    rw [g.trace,div_le_iff₀ (by positivity)]
    have hw : s^2*score A.P A.u ≤ e/2 := by
      exact (mul_le_mul_of_nonneg_left g.bounded (sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ e/(4*b))).trans_eq (by field_simp;ring))
    nlinarith
  have hL : (law n).real L ≤ e/4 := center_error h g.unit
  let E := {x | move s A.u x ∈ pass A (rule₁ e b) (e/4) ∧ lin A.u x ≤ d}
  have ht : (univ : Set (Fin n → ℝ)) ⊆ E ∪ (L ∪ H) := by
    intro x _
    by_cases h' : x ∈ L ∪ H
    · exact Or.inr h'
    have hz : |lin A.u x| ≤ d := le_of_not_gt fun hc => h' (Or.inl hc)
    have hp : score A.P (move s A.u x) ≤ 1+3*e/2 := le_of_not_gt fun hc => h' (Or.inr hc)
    have hh' := h.center
    have hx := abs_le.mp hz
    left
    refine ⟨?_,hx.2⟩
    simp only [pass,mem_ofPred_eq,rule₁,lin_move,lin_self,g.unit,mul_one,g.zero,g.empty]
    unfold s d at *
    refine ⟨by nlinarith,by nlinarith,by linarith,?_,?_⟩
    · simp [lin]; linarith
    · simp [score,lin]; linarith
  have hv := (measureReal_mono (μ:=law n) ht).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add hL hH))))
  rw [probReal_univ] at hv
  change e/8 ≤ (law n).real E
  linarith

theorem last_hit (h : Large e b) (g : Last e b A) :
    strength e b ≤ (law n).real (pass A (rule₂ e b) (e/4)) := by
  apply shifted_hit h g.unit
  let s := boost e b
  let d := width e b
  let L := {x | d < |lin A.u x|}
  let H := {x | 3 < score A.P (move s A.u x)}
  let J := {x | e*b < score A.V x}
  let F := {x | 1/8 ≤ lin A.z x}
  have he := h.pos
  have hb := h.size
  have hu := h.small
  obtain ⟨hs,hd,hq,_,hm,_,_,hh⟩ := gain he hu hb
  have hH : (law n).real H ≤ 1/3 := by
    apply (score_markov A.P A.u s (by norm_num : (0:ℝ) < 3)).trans
    rw [g.trace,g.support,mul_zero,add_zero]
  have hL : (law n).real L ≤ e/4 := center_error h g.unit
  have hJ : (law n).real J ≤ 1/16 := by
    have hv := score_markov A.V A.u 0 (mul_pos he hb)
    simp only [show ∀ x, move 0 A.u x = x by intro x; ext; simp [move],zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0)] at hv
    apply hv.trans
    rw [div_le_iff₀ (by positivity)]
    linarith [g.rank]
  let E := {x | move s A.u x ∈ pass A (rule₂ e b) (e/4) ∧ lin A.u x ≤ d}
  have ht : F ⊆ E ∪ (L ∪ (H ∪ J)) := by
    intro x hx
    by_cases h' : x ∈ L ∪ (H ∪ J)
    · exact Or.inr h'
    have hz : |lin A.u x| ≤ d := le_of_not_gt fun hc => h' (Or.inl hc)
    have hp : score A.P (move s A.u x) ≤ 3 := le_of_not_gt fun hc => h' (Or.inr (Or.inl hc))
    have hv : score A.V x ≤ e*b := le_of_not_gt fun hc => h' (Or.inr (Or.inr hc))
    have hx' := abs_le.mp hz
    change 1/8 ≤ lin A.z x at hx
    have hw : 1 ≤ Real.sqrt (2*b) := h.center.trans (Real.sqrt_le_sqrt (by nlinarith))
    have hw' : 1 ≤ d := by
      have hi := h.spread
      have hu' : 1 ≤ 4/e := (one_le_div he).mpr (by linarith)
      change 0 < d at hd
      change _ ≤ d^2 at hi
      nlinarith
    have hi : s+d ≤ Real.sqrt (2*b) := by unfold s d boost width; nlinarith
    left
    refine ⟨?_,hx'.2⟩
    simp only [pass,mem_ofPred_eq,rule₂,lin_move,lin_self,g.unit,mul_one,g.orth,mul_zero,
      add_zero,g.project]
    unfold s d at *
    exact ⟨by linarith,by linarith,by linarith,by linarith,by nlinarith⟩
  have hv := (measureReal_mono (μ:=law n) ht).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add hL
      ((measureReal_union_le _ _).trans (add_le_add hH hJ))))))
  change e/8 ≤ (law n).real E
  have hf : 7/16 ≤ (law n).real F := positive_score g.unitSide
  linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## ProbeNet -/

open MeasureTheory Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {n : ℕ} {e b d : ℝ} {A B : Probe n} {x : Fin n → ℝ}

abbrev Key (n : ℕ) := Fin n × Fin n × Fin 4
def Probe.read (A : Probe n) (k : Key n) : ℝ :=
  if k.2.2 = 0 then A.u k.1 else if k.2.2 = 1 then A.z k.1 else
  if k.2.2 = 2 then A.P k.1 k.2.1 else A.V k.1 k.2.1
def Box (A : Probe n) := ∀ k : Key n, |A.read k| ≤ n
def probeStep (n : ℕ) (e : ℝ) := e/(64*(n:ℝ)^6)
def Sizes (n : ℕ) (e : ℝ) := (binCount n (probeStep n e))^(4*n^2)

theorem abs_of_radius {x : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : radiusSq x ≤ r^2)
    (i : Fin n) : |x i| ≤ r := by
  rw [← abs_of_nonneg hr]
  exact sq_le_sq.mp ((Finset.single_le_sum (f:=fun j => x j^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h)

theorem box (hn : 1 ≤ (n:ℝ)) (h₁ : radiusSq A.u = 1) (h₂ : radiusSq A.z ≤ 1)
    (h₃ : totalSq A.P = 1) (h₄ : totalSq A.V ≤ n) : Box A := by
  have hp : 0 ≤ (n:ℝ) := by positivity
  have hv {T : Fin n → Fin n → ℝ} (ht : totalSq T ≤ n) (i : Fin n) :
      radiusSq (T i) ≤ (n:ℝ)^2 := by
    have hh (j) : 0 ≤ radiusSq (T j) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact ((Finset.single_le_sum (fun j _ => hh j) (Finset.mem_univ i)).trans ht).trans
      (by nlinarith)
  intro k
  unfold Probe.read
  split_ifs
  · exact abs_of_radius hp (by nlinarith : radiusSq A.u ≤ (n:ℝ)^2) _
  · exact abs_of_radius hp (by nlinarith : radiusSq A.z ≤ (n:ℝ)^2) _
  · exact abs_of_radius hp (hv (h₃.le.trans hn) _) _
  exact abs_of_radius hp (hv h₄ _) _

theorem probe_net (hn : 1 ≤ (n:ℝ)) (he : 0 < e) (Y : Set (Probe n)) (hy : ∀ A ∈ Y, Box A) :
    ∃ S : Finset Y, S.card ≤ Sizes n e ∧ ∀ A : Y, ∃ B ∈ S,
      ∀ k, |A.val.read k-B.val.read k| ≤ probeStep n e := by
  classical
  let d := probeStep n e
  have hn' : 0 < (n:ℝ) := by linarith
  have hd : 0 < d := by unfold d probeStep; positivity
  have hq : (n:ℝ) ≤ (n:ℝ)^3 := le_self_pow₀ hn (by decide)
  let X := Key n → Fin (binCount n d)
  let H (A : Y) (k : Key n) := (A.val.read k+(n:ℝ)^3)/d
  have hh (A : Y) (k : Key n) : ⌊H A k⌋₊ < binCount n d := by
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hy _ A.property k)).2]) hd.le
  let label (A : Y) : X := fun k => ⟨_,hh A k⟩
  let Z := Set.range label
  let choose (i : Z) := i.property.choose
  refine ⟨Finset.univ.image choose,?_,?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ]
    apply (Fintype.card_le_of_injective (fun i : Z => (i:X)) Subtype.val_injective).trans
    simp only [X,Key,Sizes,d,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    rw [show n*(n*4)=4*n^2 by ring]
  intro A
  let i : Z := ⟨label A,A,rfl⟩
  refine ⟨choose i,Finset.mem_image_of_mem choose (Finset.mem_univ i),?_⟩
  intro k
  have h0 (B : Y) : 0 ≤ H B k :=
    div_nonneg (by linarith [(abs_le.mp (hy _ B.property k)).1]) hd.le
  have heq : ⌊H (choose i) k⌋₊ = ⌊H A k⌋₊ :=
    congrArg (fun f : X => (f k).val) i.property.choose_spec
  have ha := Nat.lt_floor_add_one (H A k)
  have hb := Nat.lt_floor_add_one (H (choose i) k)
  have hc := Nat.floor_le (h0 A)
  have hf := Nat.floor_le (h0 (choose i))
  rw [heq] at hb hf
  have hg : H A k-H (choose i) k ≤ 1 ∧ H (choose i) k-H A k ≤ 1 := ⟨by linarith,by linarith⟩
  unfold H at hg
  rw [← sub_div,← sub_div,div_le_iff₀ hd,div_le_iff₀ hd] at hg
  exact abs_le.mpr ⟨by linarith [hg.2],by linarith [hg.1]⟩

theorem lin_bound {u : Fin n → ℝ} (hu : ∀ i, |u i| ≤ d) (hx : ∀ i, |x i| ≤ 2*n) :
    |lin u x| ≤ 2*(n:ℝ)^2*d := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (g:=fun _ => d*(2*n)) ?_).trans ?_
  · intro i _
    rw [abs_mul]
    exact mul_le_mul (hu i) (hx i) (abs_nonneg _) ((abs_nonneg _).trans (hu i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem lin_change {u v : Fin n → ℝ} (hu : ∀ i, |u i-v i| ≤ d) (hx : ∀ i, |x i| ≤ 2*n) :
    |lin u x-lin v x| ≤ 2*(n:ℝ)^2*d := by
  simpa [lin,sub_mul,Finset.sum_sub_distrib] using lin_bound (u:=fun i => u i-v i) hu hx

theorem score_change {P M : Fin n → Fin n → ℝ} (hp : ∀ i j, |P i j| ≤ n)
    (hm : ∀ i j, |M i j| ≤ n) (hu : ∀ i j, |P i j-M i j| ≤ d)
    (hx : ∀ i, |x i| ≤ 2*n) :
    |score P x-score M x| ≤ 8*(n:ℝ)^6*d := by
  unfold score
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (g:=fun _ => 2*(n:ℝ)^2*d*(2*(n:ℝ)^2*n+2*(n:ℝ)^2*n)) ?_).trans ?_
  · intro i _
    rw [sq_sub_sq,abs_mul,mul_comm |lin (P i) x + lin (M i) x|]
    have hh := lin_change (hu i) hx
    exact mul_le_mul hh ((abs_add_le _ _).trans (add_le_add (lin_bound (hp i) hx)
      (lin_bound (hm i) hx))) (abs_nonneg _) ((abs_nonneg _).trans hh)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem transfer_probe (hn : 1 ≤ (n:ℝ)) (he : 0 < e) (ha : Box A) (hb : Box B)
    (hu : ∀ k, |A.read k-B.read k| ≤ probeStep n e) (T : Targets)
    (hx : radiusSq x ≤ 4*n) (hp : x ∈ pass B T (e/4)) : x ∈ pass A T 0 := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hh : ∀ i, |x i| ≤ 2*n := abs_of_radius (by positivity) (by nlinarith)
  have hl : 2*(n:ℝ)^2*probeStep n e ≤ e/4 := by
    unfold probeStep; field_simp; nlinarith [one_le_pow₀ hn (n:=4)]
  have hq : 8*(n:ℝ)^6*probeStep n e ≤ e/4 := by unfold probeStep; field_simp; norm_num
  have h₁ := abs_le.mp ((lin_change (u:=A.u) (v:=B.u) (fun i => hu (i,i,0)) hh).trans hl)
  have h₂ := abs_le.mp ((lin_change (u:=A.z) (v:=B.z) (fun i => hu (i,i,1)) hh).trans hl)
  have h₃ := abs_le.mp ((score_change (P:=A.P) (M:=B.P) (fun i j => ha (i,j,2))
    (fun i j => hb (i,j,2)) (fun i j => hu (i,j,2)) hh).trans hq)
  have h₄ := abs_le.mp ((score_change (P:=A.V) (M:=B.V) (fun i j => ha (i,j,3))
    (fun i j => hb (i,j,3)) (fun i j => hu (i,j,3)) hh).trans hq)
  simp only [pass,mem_ofPred_eq] at hp ⊢
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Star -/

open MeasureTheory Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {n N : ℕ} {e b : ℝ}

def columns (n N : ℕ) := Measure.pi (fun _ : Fin N => law n)
instance : IsProbabilityMeasure (columns n N) := by unfold columns;infer_instance

theorem fail_subset (J : Finset (Fin N)) {E : Set (Fin n → ℝ)} (hm : MeasurableSet E)
    {p : ℝ} (hp : p ≤ (law n).real E) :
    (columns n N).real {Z | ∀ j ∈ J, Z j ∉ E} ≤ Real.exp (-p*J.card) := by
  have hh : {Z : Fin N → Fin n → ℝ | ∀ j ∈ J, Z j ∉ E} =
      (J : Set (Fin N)).pi (fun _ => Eᶜ) := by ext; simp [Set.mem_pi]
  rw [hh,measureReal_def,columns,Measure.pi_pi_finset,Finset.prod_const,ENNReal.toReal_pow]
  change ((law n).real Eᶜ)^J.card ≤ _
  have hb : (law n).real Eᶜ ≤ Real.exp (-p) := by
    rw [measureReal_compl hm,probReal_univ]
    linarith [Real.add_one_le_exp (-p)]
  rw [mul_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ measureReal_nonneg hb _

def short (Z : Fin N → Fin n → ℝ) := ∀ j, radiusSq (Z j) ≤ 4*n

theorem short_bound (n N : ℕ) : (columns n N).real {Z | ¬short Z} ≤
    N*Real.exp (-(n:ℝ)/2) := by
  let G := {x : Fin n → ℝ | 4*n < radiusSq x}
  have hh : (law n).real G ≤ Real.exp (-(n:ℝ)/2) := by
    have hi := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (penalty_mean n).1 (Real.exp (n/2))
    have ht : G ⊆ {x : Fin n → ℝ | Real.exp (n/2) ≤ penalty x} := by
      intro x hx
      change 4*n < radiusSq x at hx
      unfold penalty
      exact Real.exp_le_exp.mpr (by linarith)
    rw [neg_div,Real.exp_neg,← one_div,le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono ht) (Real.exp_pos _).le).trans
      (hi.trans (penalty_mean n).2)
  let F := fun j : Fin N => (fun Z : Fin N → Fin n → ℝ => Z j) ⁻¹' G
  have hf (j : Fin N) (_ : j ∈ Finset.univ) :
      (columns n N).real (F j) ≤ Real.exp (-(n:ℝ)/2) := by
    have hm : MeasurableSet G := measurableSet_lt measurable_const (by unfold radiusSq;fun_prop)
    unfold F
    rw [measureReal_def,columns,← Measure.map_apply (by fun_prop) hm,
      (measurePreserving_eval (fun _ : Fin N => law n) j).map_eq]
    exact hh
  refine le_trans (union_bound _ Finset.univ F ?_ hf) (by simp)
  intro Z hZ
  simpa [F,G,short] using hZ

def Universal (Z : Fin N → Fin n → ℝ) (Y : Set (Probe n)) (T : Targets) (J : Finset (Fin N)) :=
  ∀ A ∈ Y, ∃ j ∈ J, Z j ∈ pass A T 0

theorem cover (hn : 1 ≤ (n:ℝ)) (he : 0 < e) (J : Finset (Fin N)) (Y : Set (Probe n))
    (T : Targets) (hy : ∀ A ∈ Y, Box A) (hh : ∀ A ∈ Y,
      strength e b ≤ (law n).real (pass A T (e/4))) :
    (columns n N).real {Z | short Z ∧ ¬Universal Z Y T J} ≤
      Sizes n e*Real.exp (-strength e b*J.card) := by
  obtain ⟨S,hS,hnet⟩ := probe_net hn he Y hy
  let F (A : Y) := {Z : Fin N → Fin n → ℝ | ∀ j ∈ J, Z j ∉ pass A.val T (e/4)}
  refine le_trans (union_bound _ S F ?_ (fun A _ =>
    fail_subset J (pass_measurable _ _ _) (hh _ A.property))) ?_
  · rintro Z ⟨hz,h⟩
    by_contra! h'
    apply h
    intro A ha
    obtain ⟨B,hB,hd⟩ := hnet ⟨A,ha⟩
    have hu : ¬∀ j ∈ J, Z j ∉ pass B.val T (e/4) := h' _ hB
    push Not at hu
    obtain ⟨j,hj,hp⟩ := hu
    exact ⟨j,hj,transfer_probe hn he (hy _ ha) (hy _ B.property) hd T (hz j) hp⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)

def stars (Z : Fin N → Fin n → ℝ) (J : Finset (Fin N)) (e b c : ℝ) :=
  short Z ∧ Universal Z {A | First e b A} (rule₁ e b) J ∧
    Universal Z {A | Last e c A ∧ totalSq A.V ≤ n} (rule₂ e c) Finset.univ

theorem star_bound (hn : 1 ≤ (n:ℝ)) (J : Finset (Fin N)) (hb : Large e b) {c : ℝ}
    (hc : Large e c) :
    (columns n N).real {Z | ¬stars Z J e b c} ≤ N*Real.exp (-(n:ℝ)/2)+
      Sizes n e*(Real.exp (-strength e b*J.card)+Real.exp (-strength e c*N)) := by
  have hu := cover hn hb.pos J {A | First e b A} (rule₁ e b) (fun A h => box hn
    h.unit (by simp [h.zero,radiusSq]) h.trace (by simp [h.empty,totalSq,radiusSq]))
    (fun _ h => first_hit hb h)
  have hv := cover hn hc.pos (Finset.univ : Finset (Fin N))
    {A | Last e c A ∧ totalSq A.V ≤ n} (rule₂ e c)
    (fun A h => box hn h.1.unit h.1.unitSide.le h.1.trace h.2)
    (fun _ h => last_hit hc h.1)
  rw [Finset.card_univ,Fintype.card_fin] at hv
  rw [mul_add (Sizes n e:ℝ)]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (short_bound n N) ((measureReal_union_le _ _).trans (add_le_add hu hv))))
  intro Z hz
  simp only [stars,mem_ofPred_eq,mem_union] at *
  tauto

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Growth -/

open Filter Topology MeasureTheory
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

variable {n N : ℕ} {e b c R α : ℝ}

def polynomial (α : ℝ) (n : ℕ) := ⌈Real.exp (α*Real.log n)⌉₊
def degree₁ (e R : ℝ) := max (6/e) (4*R/e)
def degree₂ (e R : ℝ) := max 960 (640*R)/e^4

theorem poly_eq (α : ℝ) (hn : 0 < (n:ℝ)) : polynomial α n = ⌈(n:ℝ)^α⌉₊ := by
  rw [polynomial,Real.rpow_def_of_pos hn,mul_comm]

theorem poly_pos (α : ℝ) (n : ℕ) : 0 < (polynomial α n : ℝ) :=
  (Real.exp_pos _).trans_le (Nat.le_ceil _)

theorem poly_log (α : ℝ) (n : ℕ) : α*Real.log n ≤ Real.log (polynomial α n) := by
  rw [← Real.exp_le_exp,Real.exp_log (poly_pos α n)]
  exact Nat.le_ceil _

theorem poly_upper (ha : 0 < α) (hn : 1 ≤ (n:ℝ)) :
    Real.log (polynomial α n) ≤ α*Real.log n+1 := by
  rw [← Real.exp_le_exp,Real.exp_log (poly_pos _ _),Real.exp_add]
  have h1 := Real.one_le_exp_iff.mpr (mul_nonneg ha.le (Real.log_nonneg hn))
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp (α*Real.log n))).le.trans
    (by nlinarith [Real.add_one_le_exp 1])

theorem poly_large (ha : 0 < α) (he : 0 < e) (hu : e ≤ 1/20) :
    ∀ᶠ n : ℕ in atTop, Large e (Real.log (polynomial α n)) := by
  have ht : Tendsto (fun n : ℕ => Real.log (polynomial α n)) atTop atTop :=
    tendsto_atTop_mono (fun n => poly_log α n)
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha)
  have hh := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (ht.const_mul_atTop (by positivity : 0 < e/10)))
  filter_upwards [ht.eventually (eventually_ge_atTop (1/(2*(1-8*e)))),
    ht.eventually (eventually_ge_atTop (512/e^3)),ht.eventually (eventually_gt_atTop 0),
    hh.eventually (gt_mem_nhds (by positivity : 0 < e/8))] with n h₁ h₂ h₃ h₄
  let b := Real.log (polynomial α n)
  have hp : 0 < b := h₃
  have hq : 0 < 2*(1-8*e) := by linarith
  refine ⟨he,hu,h₃,?_,?_,?_⟩
  · rw [Real.one_le_sqrt]
    linarith [(div_le_iff₀ hq).mp h₁]
  · rw [width,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    linarith [(div_le_iff₀ (by positivity : 0 < e^3)).mp h₂]
  · change Real.exp (-(e/10*b)) < e/8 at h₄
    convert h₄.le using 2
    unfold b
    ring

theorem size_growth (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, (Sizes n e:ℝ) ≤ Real.exp ((n:ℝ)^3/2) := by
  filter_upwards [large 1,eventually_exp (128/e+1) 9 (by norm_num : (0:ℝ) < 1/8)] with n hn hv
  have hp : 0 < (n:ℝ) := by linarith
  have hq : 0 < probeStep n e := by unfold probeStep; positivity
  have hh : (binCount n (probeStep n e):ℝ) ≤ Real.exp (1/8*n) := by
    apply le_trans _ hv
    simp only [binCount,Nat.cast_add,Nat.cast_one]
    have hi := Nat.floor_le (by positivity : 0 ≤ 2*(n:ℝ)^3/probeStep n e)
    rw [show 2*(n:ℝ)^3/probeStep n e = 128/e*(n:ℝ)^9 by unfold probeStep; field_simp;ring] at hi ⊢
    linarith [one_le_pow₀ hn (n:=9)]
  unfold Sizes
  rw [Nat.cast_pow,show (n:ℝ)^3/2 = ((4*n^2:ℕ):ℝ)*((1:ℝ)/8*n) by push_cast;ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) hh _

theorem miss_decay (he : 0 < e) (ha : 6/e ≤ α) (hn : 1 ≤ (n:ℝ))
    (hv : (Sizes n e:ℝ) ≤ Real.exp ((n:ℝ)^3/2)) :
    Sizes n e * Real.exp (-strength e (Real.log (polynomial α n))*polynomial α n) ≤
      Real.exp (-(n:ℝ)/4) := by
  let B := (polynomial α n:ℝ)
  have hp : 0 < B := poly_pos _ _
  have hh : (n:ℝ)^3 ≤ strength e (Real.log B)*B := by
    have hn' : 0 < (n:ℝ) := by linarith
    rw [strength,← Real.exp_log hp,← Real.exp_add]
    rw [show (n:ℝ)^3 = Real.exp (↑(3:ℕ)*Real.log n) by
      rw [Real.exp_nat_mul,Real.exp_log hn']]
    rw [Real.exp_le_exp,Real.log_exp]
    norm_num
    have ha' := (div_le_iff₀ he).mp ha
    have ht : 3*Real.log n ≤ e/2*(α*Real.log n) := by
      linarith [mul_le_mul_of_nonneg_right ha' (Real.log_nonneg hn)]
    have hu := mul_le_mul_of_nonneg_left (poly_log α n) (half_pos he).le
    unfold B; linarith
  refine (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ Real.exp _)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  change (n:ℝ)^3/2 + -strength e (Real.log B)*B ≤ -(n:ℝ)/4
  linarith [le_self_pow₀ hn (by decide : 3 ≠ 0)]

theorem degree_bounds (he : 0 < e) (hu : e ≤ 1/20) (R : ℝ) :
    6/e ≤ degree₁ e R ∧ degree₁ e R ≤ degree₂ e R ∧
    160*degree₁ e R = e^3*degree₂ e R := by
  have ha : 6/e ≤ degree₁ e R := le_max_left _ _
  have hh : 160*degree₁ e R = e^3*degree₂ e R := by
    unfold degree₁ degree₂
    rcases le_total (6:ℝ) (4*R) with h|h
    · rw [max_eq_right (div_le_div_of_nonneg_right h he.le),max_eq_right (by linarith)]
      field_simp; ring
    · rw [max_eq_left (div_le_div_of_nonneg_right h he.le),max_eq_left (by linarith)]
      field_simp; ring
  have hp := (show 0 < 6/e by positivity).trans_le ha
  refine ⟨ha,?_,hh⟩
  apply le_of_mul_le_mul_left _ (pow_pos he 3)
  rw [← hh]
  exact mul_le_mul_of_nonneg_right ((pow_le_one₀ he.le (by linarith)).trans
    (by norm_num)) hp.le

theorem poly_rank (he : 0 < e) (hu : e ≤ 1/20) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      2*(4*Real.log (polynomial (degree₁ e R) n)/e)/e ≤
        e*Real.log (polynomial (degree₂ e R) n)/16 := by
  obtain ⟨ha,_,hh⟩ := degree_bounds he hu R
  have hp := (show 0 < 6/e by positivity).trans_le ha
  have ht := ((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop hp)
  filter_upwards [large 1,ht.eventually (eventually_ge_atTop 4)] with n hn hq
  have hv := mul_le_mul_of_nonneg_left (poly_log (degree₂ e R) n) (pow_pos he 3).le
  rw [← mul_assoc,← hh] at hv
  change 4 ≤ degree₁ e R*Real.log n at hq
  field_simp
  linarith [poly_upper hp hn]


/-- Interpret P as a square root of the PSD test matrix. Thus totalSq P
is its trace and score P is the quadratic form of that matrix. -/
def Star₁ (Z : Fin N → Fin n → ℝ) (J : Finset (Fin N)) (e b : ℝ) :=
  ∀ u P, radiusSq (n:=n) u = 1 → totalSq P = 1 → score P u ≤ e/(4*b) →
    ∃ j ∈ J, lin u (Z j)/Real.sqrt (2*(1-8*e)*b) ∈ Set.Icc (1+3*e) 2 ∧
      score P (Z j) ≤ 1+2*e

/-- V is the orthogonal projection, M a square root of the PSD test on the
complement. Only the action of V and M on u and their traces are needed.
Orthogonality of z to u suffices, with the sign tested against the raw column. -/
def Star₂ (Z : Fin N → Fin n → ℝ) (e b c : ℝ) :=
  ∀ (k : ℕ) (u z : Fin n → ℝ) (M V : Fin n → Fin n → ℝ),
    k ≤ n → (k:ℝ) ≤ 2*(4*b/e)/e → radiusSq u = 1 → lin z u = 0 → radiusSq z = 1 →
    totalSq M = 1 → score M u = 0 → totalSq V = k →
    (∀ x s, score V (move s u x) = score V x+2*s*lin u x+s^2) →
    ∃ j, Real.sqrt (2*(1-2*e)*c) ≤ lin u (Z j) ∧ score V (Z j) ≤ 2*c+2*k+1 ∧
      0 ≤ lin z (Z j) ∧ score M (Z j) ≤ 4

theorem stars_imply {J : Finset (Fin N)} (Z : Fin N → Fin n → ℝ) (hb : Large e b)
    (hr : 2*(4*b/e)/e ≤ e*c/16) (h : stars Z J e b c) :
    short Z ∧ Star₁ Z J e b ∧ Star₂ Z e b c := by
  refine ⟨h.1,?_,?_⟩
  · intro u P hu hp hq
    obtain ⟨j,hj,hv⟩ := h.2.1 ⟨u,P,0,0⟩ (show First _ _ _ from ⟨hu,hp,hq,rfl,rfl⟩)
    simp only [pass,rule₁,Set.mem_ofPred_eq,add_zero,sub_zero] at hv
    have hd := zero_lt_one.trans_le hb.center
    exact ⟨j,hj,⟨(le_div_iff₀ hd).mpr hv.1,(div_le_iff₀ hd).mpr hv.2.1⟩,hv.2.2.1⟩
  intro k u z M V hk hk' hu hz hz' hm hm' hv hp
  have hl : Last e c ⟨u,M,z,V⟩ :=
    ⟨hu,hz,hz',hm,hm',hv.le.trans (hk'.trans hr),hp⟩
  obtain ⟨j,_,hh⟩ := h.2.2 ⟨u,M,z,V⟩ ⟨hl,by rw [hv]; exact_mod_cast hk⟩
  simp only [pass,rule₂,Set.mem_ofPred_eq,add_zero,sub_zero] at hh
  exact ⟨j,hh.1,by linarith [hh.2.2.2.2,Nat.cast_nonneg (α:=ℝ) k],hh.2.2.2.1,hh.2.2.1⟩

theorem star_eventually (he : 0 < e) (hu : e ≤ 1/20) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let B₁ := polynomial (degree₁ e R) n
      let B₂ := polynomial (degree₂ e R) n
      B₁ ≤ B₂ ∧ ∀ J : Finset (Fin B₂), J.card = B₁ →
        (columns n B₂).real {Z | ¬(short Z ∧ Star₁ Z J e (Real.log B₁) ∧
          Star₂ Z e (Real.log B₁) (Real.log B₂))} ≤ Real.exp (-(n:ℝ)/8) := by
  obtain ⟨ha,hc,_⟩ := degree_bounds he hu R
  have hp := (show 0 < 6/e by positivity).trans_le ha
  obtain ⟨k,hk⟩ := exists_nat_ge (degree₂ e R)
  filter_upwards [large 1,poly_rank he hu R,size_growth he,
    poly_large hp he hu,poly_large (hp.trans_le hc) he hu,
    eventually_exp 2 k (by norm_num : (0:ℝ) < 1/4),
    eventually_exp 3 0 (by norm_num : (0:ℝ) < 1/8)]
    with n hn hr hv h₁ h₂ hq hx
  let B₁ := polynomial (degree₁ e R) n
  let B₂ := polynomial (degree₂ e R) n
  have hn' : 0 < (n:ℝ) := by linarith
  have hl := Real.log_nonneg hn
  refine ⟨Nat.ceil_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hl)),?_⟩
  intro J hJ
  have hh := star_bound hn J h₁ h₂
  rw [hJ,mul_add] at hh
  have hs : (B₂:ℝ) ≤ Real.exp (1/4*n) := by
    have hh' : (B₂:ℝ) < Real.exp (degree₂ e R*Real.log n)+1 :=
      Nat.ceil_lt_add_one (Real.exp_pos _).le
    have hi : Real.exp (degree₂ e R*Real.log n) ≤ (n:ℝ)^k := by
      have hj := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hl)
      rwa [Real.exp_nat_mul,Real.exp_log hn'] at hj
    linarith [one_le_pow₀ hn (n:=k)]
  have ht : (B₂:ℝ)*Real.exp (-(n:ℝ)/2) ≤ Real.exp (-(n:ℝ)/4) := by
    refine (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have hi := add_le_add ht (add_le_add (miss_decay he ha hn hv) (miss_decay he (ha.trans hc) hn hv))
  refine le_trans ?_ (hh.trans (hi.trans ?_))
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro Z h h'
    exact h (stars_imply _ h₁ hr h')
  simp only [pow_zero,mul_one] at hx
  rw [show -(n:ℝ)/8 = 1/8*n + -(n:ℝ)/4 by ring,Real.exp_add]
  linarith [mul_le_mul_of_nonneg_right hx (Real.exp_pos (-(n:ℝ)/4)).le]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
