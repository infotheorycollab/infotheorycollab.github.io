module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Sections
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

/-! ## Direct -/

/-! ## Mixture -/

open MeasureTheory ProbabilityTheory Real
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {ν : Measure Ω} {μ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A rank-one mixture with total weight at most one.
Use a supporting line to the exponential at d, whose intercept is nonpositive. -/
theorem mixture (g : X → Ω → ℝ) (s : Ω → ℝ) (f : X → Ω → ℝ)
    {c d : ℝ} (hd : 1 ≤ d)
    (hs : Integrable s ν) (hs' : (∫ w, s w ∂ν) ≤ 1)
    (hf : Measurable (Function.uncurry f)) (hp : ∀ z w, 0 ≤ f z w)
    (hi : ∀ w, Integrable (fun z => f z w) μ)
    (hm : ∀ w, (∫ z, f z w ∂μ) ≤ Real.exp c*s w)
    (ht : ∀ z w, Real.exp d*((1-d)*s w+g z w) ≤ f z w) :
    μ.real {z | d < ∫ w, g z w ∂ν} ≤ Real.exp (c-d) := by
  have hu : Integrable (Function.uncurry f) (μ.prod ν) := by
    rw [integrable_prod_iff' hf.aestronglyMeasurable]
    refine ⟨ae_of_all _ hi,(hs.const_mul (Real.exp c)).mono'
      hf.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_⟩
    apply ae_of_all
    intro w
    simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (hp _ _),
      abs_of_nonneg (show 0 ≤ ∫ z, f z w ∂μ from integral_nonneg (fun z => hp z w))]
    exact hm w
  have hv : (∫ z, ∫ w, f z w ∂ν ∂μ) ≤ Real.exp c := by
    rw [integral_integral_swap hu]
    exact (integral_mono hu.integral_prod_right (hs.const_mul _) hm).trans
      (by rw [integral_const_mul];exact mul_le_of_le_one_right (Real.exp_pos _).le hs')
  have hp' (z : X) : 0 ≤ ∫ w, f z w ∂ν := integral_nonneg fun w => hp z w
  let E := {z | Real.exp d ≤ ∫ w, f z w ∂ν}
  have hE : {z | d < ∫ w, g z w ∂ν} ≤ᵐ[μ] E := by
    filter_upwards [hu.prod_right_ae] with z hz
    intro h
    change d < ∫ w, g z w ∂ν at h
    have hg := Integrable.of_integral_ne_zero (lt_of_le_of_lt (by linarith : 0 ≤ d) h).ne'
    have hh : Integrable (fun w => Real.exp d*((1-d)*s w+g z w)) ν :=
      ((hs.const_mul _).add hg).const_mul _
    refine le_trans ?_ (integral_mono hh hz (ht z))
    rw [integral_const_mul,integral_add (hs.const_mul _) hg,integral_const_mul]
    apply le_mul_of_one_le_right (Real.exp_pos _).le
    nlinarith
  have hh : Real.exp d*μ.real E ≤ ∫ z, ∫ w, f z w ∂ν ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hp') hu.integral_prod_left _
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hE)) ?_
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hh.trans hv

variable {k l : ℕ}
theorem exp_energy (a : Fin l → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 2*a i ≤ 1/2) {x : Space k} (hx : ‖x‖ = 1) :
    Integrable (fun Z => Real.exp (energy a Z x)) (rows l k) ∧
      (∫ Z, Real.exp (energy a Z x) ∂rows l k) ≤ Real.exp (2*∑ i, a i) := by
  have hm : Measurable (imageAt (n:=l) x) := by unfold imageAt lin;fun_prop
  have hp (i : Fin l) : 0 < 1-2*1*a i := by linarith [hb i]
  have hh := quadratic_transform a hp
  rw [← rows_law hx,integral_map hm.aemeasurable
    (by apply Measurable.aestronglyMeasurable; unfold quad;fun_prop)] at hh
  simp only [one_mul,mul_one] at hh
  refine ⟨Integrable.of_integral_ne_zero (hh.trans_ne (Real.exp_pos _).ne'),hh.trans_le ?_⟩
  rw [Real.exp_le_exp,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr (hp i))
  rw [Real.log_inv] at hi
  have hh' : (1-2*1*a i)⁻¹-1 ≤ 2*(2*1*a i) := by
    rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ (hp i)]
    nlinarith [mul_nonneg (ha i) (sub_nonneg.mpr (hb i))]
  linarith

def weightMix (K : ℝ) (β : Ω → Space k) (w : Ω) := ‖β w‖^2/K
def expMix (a : Fin l → ℝ) (K : ℝ) (β : Ω → Space k) (Z : Fin l → Fin k → ℝ) (w : Ω) :=
  Real.exp (energy a Z (‖β w‖⁻¹ • β w))*weightMix K β w

theorem mixture_energy (a : Fin l → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 2*a i ≤ 1/2) (β : Ω → Space k) (hβ : Measurable β)
    {K d : ℝ} (hk : 0 < K) (hd : 1 ≤ d)
    (hi : Integrable (fun w => ‖β w‖^2) ν) (ht : (∫ w, ‖β w‖^2 ∂ν) ≤ K) :
    (rows l k).real {Z | d < ∫ w, energy a Z (β w)/K ∂ν} ≤ Real.exp (2*(∑ i, a i)-d) := by
  refine mixture _ (weightMix K β) (expMix a K β) hd (hi.div_const _) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold weightMix
    rw [integral_div,div_le_iff₀ hk,one_mul];exact ht
  · unfold Function.uncurry expMix energy imageAt lin quad weightMix
    fun_prop
  · intro z w;unfold expMix weightMix;positivity
  · intro w
    by_cases hw : β w = 0
    · simp [expMix,weightMix,hw]
    exact (exp_energy a ha hb (norm_smul_inv_norm hw)).1.mul_const _
  · intro w
    by_cases hw : β w = 0
    · simp [expMix,weightMix,hw]
    unfold expMix
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (exp_energy a ha hb (norm_smul_inv_norm hw)).2
      (by unfold weightMix;positivity)
  intro z w
  by_cases hw : β w = 0
  · simp [hw,expMix,weightMix,energy,quad,imageAt,lin]
  let u := ‖β w‖⁻¹ • β w
  have hu := Real.add_one_le_exp (energy a z u-d)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at hu
  have he : energy a z (β w) = ‖β w‖^2 * energy a z u := by
    rw [← energy_smul,show ‖β w‖ • u = β w from smul_inv_smul₀ (norm_pos_iff.mpr hw).ne' _]
  rw [he]
  unfold expMix weightMix
  convert mul_le_mul_of_nonneg_right hu (show 0 ≤ ‖β w‖^2/K by positivity) using 1
  ring

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Direct -/

open MeasureTheory ProbabilityTheory Real
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {n e D p m b : ℝ} {k l B : ℕ}

def linearForm (a : Fin l × Fin k → ℝ) (Z : Fin l → Fin k → ℝ) :=
  ∑ i, lin (fun j => a (i,j)) (Z i)

theorem linear_rows (a : Fin l × Fin k → ℝ) (t : ℝ) :
    ∫ Z, Real.exp (t*linearForm a Z) ∂rows l k = Real.exp (t^2/2*∑ i, (a i)^2) := by
  rw [Fintype.sum_prod_type,Finset.mul_sum,Real.exp_sum]
  rw [show (fun Z => Real.exp (t*linearForm a Z)) = (fun Z => ∏ i, Real.exp (t*lin (fun j => a (i,j)) (Z i))) by ext;rw [linearForm,Finset.mul_sum,Real.exp_sum]]
  rw [rows,integral_fintype_prod_eq_prod
    (fun i y => Real.exp (t*lin (fun j => a (i,j)) y))]
  exact Finset.prod_congr rfl fun _ _ => linear_transform _ _

theorem linear_hw_rows (a : Fin l × Fin k → ℝ) (he : 0 < e) (hd : 0 < D) (hb : 0 < b)
    (ha : (∑ i, (a i)^2) ≤ 40*D^2/(e*b)) :
    (rows l k).real {Z | e/2*D < linearForm a Z} ≤ Real.exp (-e^3*b/320) := by
  let t := e^2*b/(80*D)
  have ht : 0 < t := by unfold t;positivity
  refine (transform_markov (b:=t*(e/2*D)) (linear_rows a t) ?_).trans ?_
  · intro Z hZ
    exact mul_le_mul_of_nonneg_left (show e/2*D < linearForm a Z from hZ).le ht.le
  · rw [Real.exp_le_exp]
    refine (sub_le_sub (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ t^2/2)) le_rfl).trans_eq ?_
    unfold t
    field_simp
    ring


theorem energy_hw_rows (a : Fin l → ℝ)
    (hn : 0 < n) (he : 0 < e) (hp : 0 < p) (hd : 0 < D) (hb : 0 < b)
    (hm : 1 ≤ m) (hm' : 80*m ≤ b*e^2)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 6/5*p) (hs : (∑ i, a i) ≤ 2*p*m)
    (β : Ω → Space k) (hβ : Measurable β) (hi : Integrable (fun w => ‖β w‖^2) ν)
    (ht : (∫ w, ‖β w‖^2 ∂ν) ≤ 5*n^2*D/(e*p*b)) :
    (rows l k).real {Z | e/2*D < (∫ w, energy a Z (β w) ∂ν)/n^2} ≤
      Real.exp (-e^2*b/96) := by
  let d := e^2*b/48
  let K := 5*n^2*D/(e*p*b)
  let t := 5/(24*p)
  have ht' : 0 < t := by unfold t;positivity
  have hk : 0 < K := by unfold K;positivity
  have hd' : 1 ≤ d := by unfold d;linarith
  have hv (i : Fin l) : 2*(t*a i) ≤ 1/2 := by
    unfold t;field_simp;linarith [(ha i).2]
  have hh := mixture_energy (fun i => t*a i) (fun i => mul_nonneg ht'.le (ha i).1)
    hv β hβ hk hd' hi ht
  refine le_trans ?_ (hh.trans ?_)
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro Z hZ
    change e/2*D < (∫ w, energy a Z (β w) ∂ν)/n^2 at hZ
    change d < _
    have hl (w : Ω) : energy (fun i => t*a i) Z (β w) = t*energy a Z (β w) := by
      simp [energy,quad,mul_assoc,Finset.mul_sum]
    simp only [hl,integral_div,integral_const_mul]
    unfold K t d
    field_simp at hZ ⊢
    linarith
  rw [Real.exp_le_exp,← Finset.mul_sum]
  have hl := (mul_le_mul_of_nonneg_left hs ht'.le).trans_eq
    (show t*(2*p*m)=5*m/12 by unfold t;field_simp;ring)
  unfold d
  linarith

/-- The selection q is fixed by the already exposed projected blocks.
This is the pushforward of the remaining independent Gaussian coordinates.
There is no restriction on q, including how ties are handled. -/
def remaining (l k B : ℕ) :=
  Measure.pi fun _ : Fin l => Measure.pi fun _ : Fin k => iid (Fin B)

def take (q : Fin k → Fin B) (Y : Fin l → Fin k → Fin B → ℝ) (i : Fin l) (j : Fin k) :=
  Y i j (q j)

theorem take_law (q : Fin k → Fin B) : (remaining l k B).map (take q) = rows l k := by
  let f := fun j : Fin k => fun y : Fin B → ℝ => y (q j)
  let g := fun y : Fin k → Fin B → ℝ => fun j => f j (y j)
  have hg : Measurable g := Measurable.of_eval fun j =>
    (measurable_pi_apply (q j)).comp (measurable_pi_apply j)
  have hh : (Measure.pi fun _ : Fin k => iid (Fin B)).map g = iid (Fin k) := by
    rw [show g=(fun y j => f j (y j)) from rfl, Measure.pi_map_pi (f:=f)
      (fun j => (measurable_pi_apply (q j)).aemeasurable)]
    have he (j : Fin k) : (iid (Fin B)).map (f j) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ => gaussianReal 0 1) (q j)).map_eq
    simp only [he]
    rfl
  rw [remaining,show take (l:=l) q = (fun y i => g (y i)) from rfl,Measure.pi_map_pi
    (f:=fun _ => g) (fun _ => hg.aemeasurable)]
  simp only [hh]
  rfl

def coord (β : Ω → Space k) (j : Fin k) (w : Ω) := β w j

theorem conditional_hw (q : Fin k → Fin B) (r : Fin l → Ω → ℝ) (β : Ω → Space k)
    (a : Fin l → ℝ) (hn : 0 < n) (he : 0 < e) (hp : 0 < p) (hd : 0 < D) (hb : 0 < b)
    (hm : 1 ≤ m) (hm' : 80*m ≤ b*e^2)
    (hr : ∀ i, Integrable (fun w => r i w^2) ν)
    (hβ : ∀ i, Integrable (fun w => coord β i w^2) ν) (hβm : Measurable β)
    (hrβ : ∀ i j, Integrable (fun w => r i w*coord β j w) ν)
    (hr' : trace ν r ≤ 2*n*p*D) (hβ' : (∫ w, ‖β w‖^2 ∂ν) ≤ 5*n^2*D/(e*p*b))
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 6/5*p) (hs : (∑ i, a i) ≤ 2*p*m) :
    ((remaining l k B).map (take q)).real {Z |
      e/2*D < linearForm (linearCoeff ν r (coord β) n) Z} ≤ Real.exp (-e^3*b/320) ∧
    ((remaining l k B).map (take q)).real {Z |
      e/2*D < (∫ w, energy a Z (β w) ∂ν)/n^2} ≤ Real.exp (-e^2*b/96) := by
  rw [take_law]
  have hnorm (w : Ω) : ‖β w‖^2 = ∑ j, coord β j w^2 := by
    simp [coord,EuclideanSpace.norm_sq_eq]
  have hi : Integrable (fun w => ‖β w‖^2) ν := by
    simp only [hnorm]
    exact integrable_finsetSum _ fun j _ => hβ j
  refine ⟨linear_hw_rows _ he hd hb ?_,energy_hw_rows a hn he hp hd hb hm hm' ha hs β hβm hi hβ'⟩
  have hu : trace ν (coord β) = ∫ w, ‖β w‖^2 ∂ν := by
    simp only [hnorm,integral_finsetSum _ (fun j _ => hβ j)]
    rfl
  have ht : 0 ≤ trace ν (coord β) := hu.symm ▸ integral_nonneg fun _ => sq_nonneg _
  simp only [linearCoeff,mul_pow,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ((cross_bound r (coord β) hr hβ hrβ).trans
    (mul_le_mul hr' (hu.trans_le hβ') ht (by positivity))) (sq_nonneg _)).trans ?_
  rw [div_pow,mul_pow,Real.sq_sqrt hn.le]
  exact le_of_eq (by field_simp;ring)

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Conditioning -/

/-! ## Conditioning -/

open MeasureTheory ProbabilityTheory Real WithLp Set
open scoped ProbabilityTheory RealInnerProductSpace
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
namespace Test
variable {n : ℕ} {u v : Fin n → ℝ} {e b : ℝ}

theorem orthogonal (h : lin u v = 0) : IndepFun (lin u) (lin v) (law n) := by
  let U : Space n := toLp 2 u
  let V : Space n := toLp 2 v
  have he (x : Fin n → ℝ) : lin x = (innerSL ℝ (toLp 2 x)) ∘ toLp 2 := by
    ext z; simp [lin,PiLp.inner_apply,mul_comm]
  have hm : (law n).map (toLp 2) = stdGaussian (Space n) := map_pi_eq_stdGaussian
  have hg : HasGaussianLaw (toLp 2) (law n) := by
    have hh : HasLaw (toLp 2) (stdGaussian (Space n)) (law n) := ⟨by fun_prop,hm⟩
    exact hh.hasGaussianLaw
  apply HasGaussianLaw.indepFun_of_covariance_eq_zero
  · rw [he u,he v]
    exact hg.map_fun ((innerSL ℝ U).prod (innerSL ℝ V))
  have hh := covarianceBilin_apply_eq_cov
    (μ:=stdGaussian (Space n)) IsGaussian.hasGaussianLaw_id.memLp_two U V
  rw [covarianceBilin_stdGaussian,innerSL_apply_apply,← hm,
    covariance_map_fun (by fun_prop) (by fun_prop) (by fun_prop)] at hh
  rw [he u,he v]
  refine hh.symm.trans ?_
  simpa [U,V,PiLp.inner_apply,mul_comm,lin] using h

theorem centered (v : Fin n → ℝ) : ∫ z, lin v z ∂law n = 0 := by
  have hm : Measurable (lin v) := by unfold lin;fun_prop
  change ∫ z, id (lin v z) ∂law n = 0
  rw [← integral_map hm.aemeasurable (f:=id) (by fun_prop),
    show (law n).map (lin v) = gaussianReal 0 (radiusSq v).toNNReal from projected v]
  simp

theorem second_conditional (hu : radiusSq u = 1) (v : Fin n → ℝ)
    (I : Set ℝ) (hI : MeasurableSet I) (hi : ∀ x ∈ I, x^2 ≤ 2*b) :
    (∫ z in lin u ⁻¹' I, lin v z^2 ∂law n) ≤
      (radiusSq v+2*b*(lin v u)^2)*(law n).real (lin u ⁻¹' I) := by
  let c := lin v u
  let w := move (-c) u v
  let E := lin u ⁻¹' I
  have hm : Measurable (lin u) := by unfold lin;fun_prop
  have hm' : Measurable (lin w) := by unfold lin;fun_prop
  have hv : lin u v = c := dotProduct_comm _ _
  have hs : MeasurableSet E := hm hI
  have hzero : lin u w = 0 := by unfold w;rw [lin_move,hv,lin_self,hu];ring
  have h := orthogonal hzero
  have he (z : Fin n → ℝ) : lin v z^2 = lin w z^2 + 2*c*(lin u z*lin w z)+c^2*lin u z^2 := by
    have hw : lin w z = lin v z-c*lin u z := by
      rw [show lin w z=lin z (move (-c) u v) from dotProduct_comm _ _,lin_move,
        show lin z v = lin v z from dotProduct_comm _ _,show lin z u = lin u z from dotProduct_comm _ _]
      ring
    rw [hw];ring
  have h₁ : (∫ z in E, lin w z^2 ∂law n) = (law n).real E*radiusSq w := by
    have hx := h.integral_fun_comp_mul_comp (f:=I.indicator (fun _ => (1:ℝ))) (g:=fun z => z^2)
      hm.aemeasurable hm'.aemeasurable ((measurable_const.indicator hI).aestronglyMeasurable)
      (by fun_prop)
    have h₁ (z : Fin n → ℝ) : I.indicator (fun _ => (1:ℝ)) (lin u z) = E.indicator (fun _ => 1) z := rfl
    have he' (z : Fin n → ℝ) : E.indicator (fun _ => (1:ℝ)) z * lin w z ^ 2 =
        E.indicator (fun t => lin w t ^ 2) z := by by_cases hz : z ∈ E <;> simp [hz]
    simp_rw [h₁,he'] at hx
    simpa [integral_indicator hs,lin_second,setIntegral_const] using hx
  have h₂ : (∫ z in E, lin u z*lin w z ∂law n) = 0 := by
    have hx := h.integral_fun_comp_mul_comp (f:=I.indicator id) (g:=id)
      hm.aemeasurable hm'.aemeasurable ((measurable_id.indicator hI).aestronglyMeasurable)
      (by fun_prop)
    have h₂ (z : Fin n → ℝ) : I.indicator id (lin u z) = E.indicator (lin u) z := rfl
    have he' (z : Fin n → ℝ) : E.indicator (lin u) z * lin w z =
        E.indicator (fun t => lin u t * lin w t) z := by by_cases hz : z ∈ E <;> simp [hz]
    simp only [id_eq,h₂,he'] at hx
    simpa [integral_indicator hs,centered] using hx
  have h₃ : (∫ z in E, lin u z^2 ∂law n) ≤ 2*b*(law n).real E := by
    refine (setIntegral_mono_on (Spike.unit_second u).integrableOn
      (integrableOn_const (measure_ne_top _ _)) hs (fun _ hx => hi _ hx)).trans_eq ?_
    rw [setIntegral_const,smul_eq_mul,mul_comm]
  have h₄ : radiusSq w ≤ radiusSq v := by
    unfold w
    rw [Spike.move_square,hv,hu]
    nlinarith
  have h₅ : Integrable (fun z => lin u z*lin w z) (law n) := by
    refine ((Spike.unit_second u).add (Spike.unit_second w)).mono' (by unfold lin;fun_prop) ?_
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs,Pi.add_apply,abs_le]
    constructor <;> nlinarith [sq_nonneg (lin u z-lin w z),sq_nonneg (lin u z+lin w z)]
  have hx : IntegrableOn (fun z => lin w z^2+2*c*(lin u z*lin w z)) E (law n) :=
    ((Spike.unit_second w).add (h₅.const_mul _)).integrableOn
  rw [funext he]
  rw [integral_add hx ((Spike.unit_second u).const_mul _).integrableOn,
    integral_add (Spike.unit_second w).integrableOn (h₅.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,h₁,h₂]
  change _ ≤ (radiusSq v+2*b*c^2)*(law n).real E
  linarith [mul_le_mul_of_nonneg_left h₃ (sq_nonneg c),
    mul_le_mul_of_nonneg_right h₄ (measureReal_nonneg (μ:=law n) (s:=E))]

end Test
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Band -/

open MeasureTheory ProbabilityTheory Real Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Test
variable {n : ℕ} {u : Fin n → ℝ} {e b : ℝ}

def interval (e b : ℝ) := Set.Icc (Real.sqrt (2*(1-e)*b)) (Real.sqrt (2*b))
def band (e b : ℝ) (u : Fin n → ℝ) := lin u ⁻¹' interval e b

theorem band_measurable (e b : ℝ) (u : Fin n → ℝ) :
    MeasurableSet (band e b u) :=
  (show Measurable (lin u) by unfold lin;fun_prop) measurableSet_Icc

theorem band_hit (h : Large e b) (hu : radiusSq u = 1) :
    1/2*Real.exp (-(1-3*e/5)*b) ≤ (law n).real (band e b u) := by
  have he := h.pos
  have hs := h.small
  have hb := h.size
  obtain ⟨hp,hw,_,hc,_⟩ := gain he hs hb
  have hl : Real.sqrt (2*(1-e)*b) ≤ boost e b-width e b := by
    rw [boost,width,← sub_mul]
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    have hq : 0 < 1-e := by linarith
    rw [mul_pow,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    rw [show 2*(1-e)*b=(1-e)*(2*b) by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity : 0 ≤ 2*b)
  have ht : boost e b+width e b ≤ Real.sqrt (2*b) := by
    rw [boost,width,← add_mul]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith)
  let E := {x | width e b < |lin u x|}
  have hv : (1:ℝ)/2 ≤ (law n).real Eᶜ := by
    rw [measureReal_compl (show MeasurableSet E from
      measurableSet_lt measurable_const (by unfold lin;fun_prop)),probReal_univ]
    linarith [center_error h hu]
  have hh := shift_lower u hu hp _ (band_measurable e b u) (d:=width e b)
  refine le_trans ?_ hh
  rw [mul_comm]
  refine mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (hv.trans ?_) (by norm_num) (Real.exp_pos _).le
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  have hx' := abs_le.mp (le_of_not_gt (show ¬width e b < |lin u x| from hx))
  refine ⟨?_,hx'.2⟩
  change lin u (move (boost e b) u x) ∈ Set.Icc _ _
  rw [lin_move,lin_self,hu]
  constructor <;> linarith

def reject (e b : ℝ) (u : Fin n → ℝ) (P : Fin n → Fin n → ℝ) :=
  band e b u ∩ {z | 1+3*e/2 ≤ score P z}

theorem reject_measurable (e b : ℝ) (u : Fin n → ℝ) (P : Fin n → Fin n → ℝ) :
    MeasurableSet (reject e b u P) := (band_measurable _ _ _).inter
      (measurableSet_le measurable_const (by unfold score lin;fun_prop))

theorem conditional (h : Large e b) (hu : radiusSq u = 1)
    (P : Fin n → Fin n → ℝ) (ht : totalSq P = 1) (hp : score P u ≤ e/(4*b)) :
    (law n).real (reject e b u P) ≤ (1-e/3)*(law n).real (band e b u) := by
  let E := band e b u
  have hb := h.size
  have he := h.pos
  have hs := h.small
  have hi (x : ℝ) (hx : x ∈ interval e b) : x^2 ≤ 2*b := by
    have ha := (Real.sqrt_nonneg _).trans hx.1
    exact (pow_le_pow_left₀ ha hx.2 2).trans_eq (Real.sq_sqrt (by positivity))
  have hg : (∫ z in E, score P z ∂law n) ≤ (1+e/2)*(law n).real E := by
    unfold score
    rw [integral_finsetSum _ (fun i _ => (Spike.unit_second (P i)).integrableOn)]
    refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => second_conditional hu (P i)
      (interval e b) measurableSet_Icc hi).trans ?_
    rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,← totalSq,← score,ht]
    exact mul_le_mul_of_nonneg_right (by linarith [(le_div_iff₀ (by positivity)).mp hp])
      measureReal_nonneg
  have ht' : Integrable (score P) ((law n).restrict E) :=
    integrable_finsetSum _ fun i _ => (Spike.unit_second (P i)).integrableOn
  have hh := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun z => show 0 ≤ score P z from Finset.sum_nonneg fun _ _ => sq_nonneg _))
    ht' (1+3*e/2)
  rw [measureReal_restrict_apply (measurableSet_le measurable_const (by unfold score lin;fun_prop)),
    inter_comm] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+3*e/2)
  refine hh.trans (hg.trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) measureReal_nonneg

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Test

/-! ## Cap -/

open MeasureTheory ProbabilityTheory Real Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Test
variable {n B N : ℕ} {u : Fin n → ℝ} {e b : ℝ} {E D : Set (Fin n → ℝ)}

open scoped Classical in
def tally (E : Set (Fin n → ℝ)) (Z : Fin B → Fin n → ℝ) (j : Fin B) :=
  ((Finset.Iio j).filter (fun i => Z i ∈ E)).card

def found (N : ℕ) (E D : Set (Fin n → ℝ)) (Z : Fin B → Fin n → ℝ) :=
  ∃ j, Z j ∈ E \ D ∧ tally E Z j < N

def factor (e : ℝ) (E D : Set (Fin n → ℝ)) (x : Fin n → ℝ) :=
  Eᶜ.indicator (fun _ => 1) x + D.indicator (fun _ => Real.exp (e/3)) x

theorem factor_nonneg (x : Fin n → ℝ) : 0 ≤ factor e E D x :=
  add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
    (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)

theorem factor_mean (he : MeasurableSet E) (hd : MeasurableSet D)
    (hp : (law n).real D ≤ (1-e/3)*(law n).real E) :
    Integrable (factor e E D) (law n) ∧ (∫ x, factor e E D x ∂law n) ≤ 1 := by
  have hi := (integrable_const (μ:=law n) (1:ℝ)).indicator he.compl
  have hj := (integrable_const (μ:=law n) (Real.exp (e/3))).indicator hd
  refine ⟨hi.add hj,?_⟩
  unfold factor
  rw [integral_add hi hj,integral_indicator he.compl,integral_indicator hd,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,measureReal_compl he,probReal_univ]
  have hh : (law n).real D * Real.exp (e/3) ≤ (law n).real E := by
    rw [← le_div_iff₀ (Real.exp_pos _),div_eq_mul_inv,← Real.exp_neg]
    have hv : (1-e/3) ≤ Real.exp (-(e/3)) := by linarith [Real.add_one_le_exp (-(e/3))]
    exact hp.trans ((mul_le_mul_of_nonneg_right hv measureReal_nonneg).trans_eq (mul_comm _ _))
  linarith

def scanProduct (e : ℝ) (E D : Set (Fin n → ℝ)) (j : Fin B) (Z : Fin B → Fin n → ℝ) :=
  ∏ i, if i < j then factor e E D (Z i) else 1

theorem scanProduct_tail (j : Fin B) (he : MeasurableSet E) (hd : MeasurableSet D)
    (hp : (law n).real D ≤ (1-e/3)*(law n).real E) (t : ℝ) :
    (columns n B).real {Z | Real.exp t ≤ scanProduct e E D j Z} ≤ Real.exp (-t) := by
  let f (i : Fin B) (x : Fin n → ℝ) := if i < j then factor e E D x else 1
  have hi (i : Fin B) : Integrable (f i) (law n) := by
    unfold f
    by_cases h : i < j
    · simpa [h] using (factor_mean he hd hp).1
    simp [h]
  have hv (i : Fin B) : 0 ≤ ∫ x, f i x ∂law n :=
    integral_nonneg fun x => by unfold f;split;exact factor_nonneg _;exact zero_le_one
  have hu (i : Fin B) : (∫ x, f i x ∂law n) ≤ 1 := by
    unfold f
    by_cases h : i < j
    · simpa [h] using (factor_mean he hd hp).2
    simp [h]
  have hint : Integrable (scanProduct e E D j) (columns n B) := Integrable.fintype_prod hi
  have hh (Z : Fin B → Fin n → ℝ) : 0 ≤ scanProduct e E D j Z := by
    apply Finset.prod_nonneg
    intro i _
    split
    · exact factor_nonneg _
    exact zero_le_one
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hh) hint (Real.exp t)
  rw [show (∫ Z, scanProduct e E D j Z ∂columns n B) = ∏ i, ∫ x, f i x ∂law n from
    integral_fintype_prod_eq_prod f] at hm
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hm.trans (Finset.prod_le_one₀ (fun i _ => hv i) (fun i _ => hu i))

theorem failed (he : 0 < e) (hs : D ⊆ E) (Z : Fin B → Fin n → ℝ)
    (h : ¬found N E D Z) (hh : ∃ j, Z j ∈ E \ D) :
    ∃ j, Real.exp (e/3*N) ≤ scanProduct e E D j Z := by
  classical
  let S := Finset.univ.filter fun i => Z i ∈ E \ D
  obtain ⟨j,hj⟩ := hh
  have hn : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let l := S.min' hn
  have hl : Z l ∈ E \ D := (Finset.mem_filter.mp (S.min'_mem hn)).2
  have ht : N ≤ tally E Z l := le_of_not_gt fun hx => h ⟨l,hl,hx⟩
  have hv (i : Fin B) (hi : i < l) (hz : Z i ∈ E) : Z i ∈ D := by
    by_contra hx
    exact hi.not_ge (S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,hx⟩))
  refine ⟨l,(Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ht) (by positivity : 0 ≤ e/3))).trans_eq ?_⟩
  rw [mul_comm,Real.exp_nat_mul,tally,← Finset.prod_const,scanProduct,Finset.prod_filter,
    show Finset.Iio l = Finset.univ.filter (fun i => i < l) by ext; simp,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i < l
  · by_cases hz : Z i ∈ E
    · simp [hi,hz,factor,hv i hi hz]
    have hd : Z i ∉ D := fun h => hz (hs h)
    simp [hi,hz,hd,factor]
  simp [hi]

theorem scan_tail (p : ℝ) (he : 0 < e) (hs : D ⊆ E) (hm : MeasurableSet E)
    (hd : MeasurableSet D) (hp : (law n).real D ≤ (1-e/3)*(law n).real E)
    (hu : p ≤ (law n).real E) :
    (columns n B).real {Z | ¬found N E D Z} ≤
      Real.exp (-(e/3*p)*B)+B*Real.exp (-(e/3*N)) := by
  let H := {Z : Fin B → Fin n → ℝ | ∀ j ∈ Finset.univ, Z j ∉ E \ D}
  let F (j : Fin B) := {Z | Real.exp (e/3*N) ≤ scanProduct e E D j Z}
  have hh : e/3*p ≤ (law n).real (E \ D) := by
    rw [measureReal_sdiff hs hd]
    nlinarith
  have ht := fail_subset (Finset.univ : Finset (Fin B)) (hm.diff hd) hh
  rw [Finset.card_univ,Fintype.card_fin] at ht
  have hf := measureReal_biUnion_finset_le (μ:=columns n B) Finset.univ F
  have hi := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => scanProduct_tail (B:=B) i hm hd hp (e/3*N))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add ht (hf.trans hi)))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro Z hz
  by_cases h : Z ∈ H
  · exact Or.inl h
  simp [H] at h
  obtain ⟨i,hi⟩ := failed he hs Z hz (by simpa using h)
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi⟩)

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Test

/-! ## Section -/

open MeasureTheory ProbabilityTheory Real Set Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Test
open Sections
variable {n B N : ℕ} {u : Fin n → ℝ} {e b d : ℝ} {P : Fin n → Fin n → ℝ}

def capped (e : ℝ) (n : ℕ) := ⌈30*Real.log n/e⌉₊
def exactCap (e : ℝ) (n : ℕ) := ⌈(first n:ℝ)^(e/2)⌉₊

def failure (B N : ℕ) (e b : ℝ) (u : Fin n → ℝ) (P : Fin n → Fin n → ℝ) :=
  (columns n B).real {Z | ¬found N (band e b u) (reject e b u P) Z}

theorem numerical (h : Large e b) (hu : radiusSq u = 1)
    (ht : totalSq P = 1) (hp : score P u ≤ e/(4*b)) (hB : (B:ℝ) = Real.exp b)
    (hv : d+1 ≤ Real.exp (e/2*b)) (hd : d+1+b ≤ e/3*N) :
    failure B N e b u P ≤ Real.exp (-d) := by
  have hh := scan_tail (B:=B) (N:=N) _ h.pos (inter_subset_left (t:=_)) (band_measurable _ _ _)
    (reject_measurable _ _ _ _) (conditional h hu P ht hp) (band_hit h hu)
  refine hh.trans ?_
  rw [hB,← Real.exp_add]
  have hx : d+1 ≤ e/3*(1/2*Real.exp (-(1-3*e/5)*b))*Real.exp b := by
    refine hv.trans ?_
    rw [show e/3*(1/2*Real.exp (-(1-3*e/5)*b))*Real.exp b =
      e/6*(Real.exp (-(1-3*e/5)*b)*Real.exp b) by ring,← Real.exp_add,
      show -(1-3*e/5)*b+b = 3*e*b/5 by ring]
    rw [← div_le_iff₀ (Real.exp_pos _),← Real.exp_sub,
      show e/2*b-3*e*b/5 = -(e*b/10) by ring]
    linarith [h.large,h.pos]
  refine (add_le_add (Real.exp_le_exp.mpr (by linarith : -(e/3*(1/2*Real.exp
    (-(1-3*e/5)*b)))*Real.exp b ≤ -d-1))
    (Real.exp_le_exp.mpr (by linarith : b + -(e/3*N) ≤ -d-1))).trans ?_
  rw [← two_mul,Real.exp_sub]
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (by field_simp)

theorem first_limit : Tendsto (fun n => Real.log (first n)) atTop atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [large 1,root_limit.eventually (eventually_ge_atTop 2),
    root_limit.eventually (eventually_ge_atTop x)] with n hn ht hx
  nlinarith [(scales hn ht).1.1]

theorem enough (he : 0 < e) (hu : e ≤ 1/20) :
    ∀ᶠ n : ℕ in atTop, Large e (Real.log (first n)) ∧
      1000*Real.log n ≤ e*Real.exp (e/2*Real.log (first n)) := by
  let a := e/2
  have ha := half_pos he
  have ht := first_limit
  have hh := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (ht.const_mul_atTop (by positivity : 0 < e/10)))
  have hv := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (ht.const_mul_atTop ha)).const_mul (4000/a^2)
  rw [mul_zero] at hv
  filter_upwards [ht.eventually (eventually_ge_atTop (1/(2*(1-8*e)))),
    ht.eventually (eventually_ge_atTop (512/e^3)),ht.eventually (eventually_gt_atTop 0),
    hh.eventually (gt_mem_nhds (by positivity : 0 < e/8)),
    hv.eventually (gt_mem_nhds he),large 1,root_limit.eventually (eventually_ge_atTop 2)]
    with n h₁ h₂ h₃ h₄ h₅ hn ht'
  let b := Real.log (first n)
  have hp : 0 < b := h₃
  have hq : 0 < 2*(1-8*e) := by linarith
  refine ⟨⟨he,hu,h₃,?_,?_,?_⟩,?_⟩
  · rw [Real.one_le_sqrt]
    linarith [(div_le_iff₀ hq).mp h₁]
  · rw [width,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    linarith [(div_le_iff₀ (by positivity : 0 < e^3)).mp h₂]
  · change Real.exp (-(e/10*b)) < e/8 at h₄
    convert h₄.le using 2
    ring
  have ha' : 0 < a := ha
  change 4000/a^2*((a*b)^2*Real.exp (-(a*b))) < e at h₅
  rw [Real.exp_neg,mul_pow,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (by positivity),
    ← div_eq_mul_inv,div_lt_iff₀ (by positivity)] at h₅
  have hx := pow_le_pow_left₀ (by positivity : 0 ≤ root n^2/2) (scales hn ht').1.1 2
  rw [div_pow,← pow_mul,show (2:ℕ)*2=4 from rfl,(Sections.identities hn).2.2] at hx
  change 1000*Real.log n ≤ e*Real.exp (a*b)
  change Real.log n/2^2 ≤ b^2 at hx
  linarith

theorem section_failures (he : 0 < e) (hu : e ≤ 1/20) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : Fin n → ℝ) (P : Fin n → Fin n → ℝ),
      radiusSq u = 1 → totalSq P = 1 → score P u ≤ e/(4*Real.log (first n)) →
      failure (first n) (capped e n) e (Real.log (first n)) u P ≤
        Real.exp (-(19/2)*Real.log n) ∧
      failure (first n) (exactCap e n) e (Real.log (first n)) u P ≤
        Real.exp (-(e/4)*(first n:ℝ)^(e/2)) := by
  filter_upwards [enough he hu,subpower (1/4) (by norm_num),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 4)] with n h hs hv
  change 4 ≤ Real.log n at hv
  have hb : 0 < (first n:ℝ) := by unfold first;positivity
  let b := Real.log (first n)
  let T := Real.exp (e/2*b)
  have hp : 0 < T := Real.exp_pos _
  have ht : (first n:ℝ)^(e/2) = T := by rw [Real.rpow_def_of_pos hb,mul_comm]
  have hn : 1000*Real.log n ≤ e*T := h.2
  have hh : b ≤ 1/4*Real.log n := hs.1
  intro u P h₁ h₂ h₃
  constructor
  · rw [neg_mul]
    have hy : 30*Real.log n ≤ capped e n*e := (div_le_iff₀ he).mp (Nat.le_ceil _)
    apply numerical h.1 h₁ h₂ h₃ (Real.exp_log hb).symm
    · change 19/2*Real.log n+1 ≤ T
      nlinarith
    change 19/2*Real.log n+1+b ≤ _
    linarith
  rw [neg_mul,ht]
  have hy : T ≤ exactCap e n := ht.symm.trans_le (Nat.le_ceil _)
  apply numerical h.1 h₁ h₂ h₃ (Real.exp_log hb).symm
  · change e/4*T+1 ≤ T
    nlinarith
  change e/4*T+1+b ≤ _
  nlinarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Test

/-! ## Rounded -/

open MeasureTheory ProbabilityTheory Real Set Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Test
open Sections
variable {n B N : ℕ} {u : Fin n → ℝ} {e b : ℝ} {P : Fin n → Fin n → ℝ}

def flatten (n B : ℕ) : (Fin B → Fin n → ℝ) ≃ᵐ (Fin n × Fin B → ℝ) where
  toFun z ij := z ij.2 ij.1
  invFun z j i := z (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval (fun ij => (measurable_pi_apply ij.1).comp (measurable_pi_apply ij.2))
  measurable_invFun := Measurable.of_eval (fun j => Measurable.of_eval (fun i => measurable_pi_apply (i,j)))

theorem flatten_law (n B : ℕ) :
    (columns n B).map (flatten n B) = iid (Fin n × Fin B) := by
  symm
  refine Measure.pi_eq (fun s _ => ?_)
  rw [MeasurableEquiv.map_apply,show flatten n B ⁻¹' Set.univ.pi s =
    Set.univ.pi (fun j => Set.univ.pi (fun i => s (i,j))) by
      ext z; simp [Set.mem_pi,flatten];exact forall_comm,
    columns,Measure.pi_pi,Fintype.prod_prod_type]
  simp_rw [law,Measure.pi_pi]
  exact Finset.prod_comm

theorem score_bound (P : Fin n → Fin n → ℝ) (z : Fin n → ℝ) :
    score P z ≤ totalSq P * radiusSq z := by
  rw [totalSq,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (P i) z

theorem accepted (he : 0 < e) (hu : e ≤ 1/20) (hp : totalSq P = 1)
    {x y : Fin n → ℝ} (hx : score P x < 1+3*e/2) (hd : radiusSq (y-x) ≤ (e/10)^2) :
    score P y ≤ 1+2*e := by
  have hh : score P (y-x) ≤ (e/10)^2 := (score_bound _ _).trans (by simpa [hp])
  have ha : e*score P y ≤ (e+e^2/5)*score P x + (e+5)*score P (y-x) := by
    unfold score
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hl : lin (P i) (y-x) = lin (P i) y-lin (P i) x := by
      simp [lin,mul_sub,Finset.sum_sub_distrib]
    rw [hl]
    nlinarith [sq_nonneg (e*lin (P i) x - 5*(lin (P i) y-lin (P i) x))]
  apply le_of_mul_le_mul_left _ he
  nlinarith [mul_le_mul_of_nonneg_left hx.le (show 0 ≤ e+e^2/5 by positivity),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ e+5 by positivity),
    mul_le_mul_of_nonneg_right hu (sq_nonneg e)]

def scan (N : ℕ) (e b : ℝ) (u : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (Z : Fin B → Fin n → ℝ) :=
  ∃ j, Z j ∈ band e b u ∧ score P (Z j) ≤ 1+2*e ∧ tally (band e b u) Z j < N

theorem transfer (he : 0 < e) (hu : e ≤ 1/20) (hp : totalSq P = 1)
    {Z Y : Fin B → Fin n → ℝ}
    (hc : ∀ j, Z j ∈ band e b u ↔ Y j ∈ band e b u)
    (hd : ∀ j, radiusSq (Y j-Z j) ≤ (e/10)^2)
    (h : found N (band e b u) (reject e b u P) Z) :
    scan N e b u P Y := by
  obtain ⟨j,⟨hj,hk⟩,ht⟩ := h
  have hv : score P (Z j) < 1+3*e/2 := lt_of_not_ge fun hq => hk ⟨hj,hq⟩
  refine ⟨j,(hc j).mp hj,accepted he hu hp hv (hd j),?_⟩
  have ht' : tally (band e b u) Y j = tally (band e b u) Z j := by
    classical
    unfold tally; congr 1; apply Finset.filter_congr; exact fun i _ => (hc i).symm
  exact ht'.trans_lt ht

def rounded (Z : Fin B → Fin n → ℝ) :=
  (flatten n B).symm (quantize (flatten n B Z))

theorem rounded_bound (hn : 2 ≤ (n:ℝ)) (he : 0 < e) (hu : e ≤ 1/20)
    (hp : totalSq P = 1) (hv : radiusSq u = 1)
    (hd : resolution n/2 ≤ e/10) (N B : ℕ) (b : ℝ) :
    (columns n B).real {Z | ¬scan N e b u P (rounded Z)} ≤
    failure B N e b u P + B/(n:ℝ)^45 + 2*B*resolution n := by
  let S := {Z : Fin B → Fin n → ℝ | ¬found N (band e b u) (reject e b u P) Z}
  let C := {z : Fin n × Fin B → ℝ | ∃ j,
      ¬(lin (col u j) z ∈ interval e b ↔ lin (col u j) (quantize z) ∈ interval e b)}
  let F := flatten n B
  have hl (j : Fin B) (z : Fin n × Fin B → ℝ) :
      lin (col u j) z = lin u (F.symm z j) := by
    rw [lin,Fintype.sum_prod_type]
    simp [col,lin,F,flatten]
  have hh : {Z | ¬scan N e b u P (rounded Z)} ⊆
      (S ∪ F ⁻¹' (bounded n B)ᶜ) ∪ F ⁻¹' C := by
    intro Z hz
    by_contra h
    have h₁ : found N (band e b u) (reject e b u P) Z :=
      by_contra fun hx => h (.inl (.inl hx))
    have h₂ : F Z ∈ bounded n B := by_contra fun hx => h (.inl (.inr hx))
    apply hz
    refine transfer he hu hp (fun j => ?_) (fun j => ?_) h₁
    · have h₃ : lin (col u j) (F Z) ∈ interval e b ↔
          lin (col u j) (quantize (F Z)) ∈ interval e b :=
        by_contra fun hx => h (.inr ⟨j,hx⟩)
      rw [hl,hl,MeasurableEquiv.symm_apply_apply] at h₃
      exact h₃
    exact (distance (by linarith) h₂ j).trans
      (pow_le_pow_left₀ (by unfold resolution; positivity) hd _)
  refine (measureReal_mono hh).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_)) ?_))
  · rw [measureReal_def,← MeasurableEquiv.map_apply,show F = flatten n B from rfl,flatten_law]
    exact truncated hn B
  rw [measureReal_def,← MeasurableEquiv.map_apply,show F = flatten n B from rfl,flatten_law]
  exact crossing hn hv _ _ B

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Test

/-! ## StageOne -/

open MeasureTheory ProbabilityTheory Real Set Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Test
open Sections
variable {n B N : ℕ} {u : Fin n → ℝ} {e b : ℝ} {P : Fin n → Fin n → ℝ}

theorem exact_bound (he : 0 < e) (N B : ℕ) (b : ℝ) :
    (columns n B).real {Z | ¬scan N e b u P Z} ≤ failure B N e b u P := by
  refine measureReal_mono ?_
  intro Z hz
  rintro ⟨j,⟨hj,hk⟩,ht⟩
  have hh : score P (Z j) < 1+3*e/2 := lt_of_not_ge fun hq => hk ⟨hj,hq⟩
  exact hz ⟨j,hj,by linarith,ht⟩

theorem tiny (hn : 16 ≤ (n:ℝ)) :
    Real.exp (-(19/2)*Real.log n)+1/(n:ℝ)^10+1/(n:ℝ)^10 ≤
      Real.exp (-(9*Real.log n)) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hh : Real.exp (-(19/2)*Real.log n) ≤ Real.exp (-(9*Real.log n))/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← Real.exp_log (show (0:ℝ) < 2 by norm_num),
      ←Real.exp_add,Real.exp_le_exp]
    rw [Real.exp_log (by norm_num : (0:ℝ)<2)]
    have hv := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (show 2^2 ≤ (n:ℝ) by linarith)
    rw [Real.log_pow,Nat.cast_ofNat] at hv
    linarith
  have hu : 1/(n:ℝ)^10 ≤ Real.exp (-(9*Real.log n))/4 := by
    rw [Real.exp_neg,show (9:ℝ)*Real.log n = Real.log ((n:ℝ)^9) by rw [Real.log_pow];norm_num,
      Real.exp_log (by positivity)]
    field_simp;linarith
  linarith

theorem stage_one (he : 0 < e) (hu : e ≤ 1/20) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : Fin n → ℝ) (P : Fin n → Fin n → ℝ),
      radiusSq u = 1 → totalSq P = 1 → score P u ≤ e/(4*Real.log (first n)) →
      let b := Real.log (first n)
      let μ := columns n (first n)
      μ.real {Z | ¬scan (capped e n) e b u P (rounded Z)} ≤ Real.exp (-(9*Real.log n)) ∧
      μ.real {Z | ¬scan (capped e n) e b u P Z} ≤ Real.exp (-(9*Real.log n)) ∧
      μ.real {Z | ¬scan (exactCap e n) e b u P Z} ≤ Real.exp (-(e/4*(first n:ℝ)^(e/2))) := by
  filter_upwards [section_failures he hu,Sections.margin he hu,Gaussian.large 16,Gaussian.large (10/e)] with n hf hm hn he'
  intro u P hv hp hs
  obtain ⟨ha,hb⟩ := hf u P hv hp hs
  obtain ⟨ht,hc,_⟩ := hm.rounding he hu
  have hn' : 1 ≤ (n:ℝ) := by linarith
  have hpos : 0 < (n:ℝ) := by linarith
  have hd : resolution n/2 ≤ e/10 := by
    have h₁ : 1 ≤ (first n:ℝ) := by unfold first; rw [Nat.cast_pow,Nat.cast_ofNat];exact one_le_pow₀ (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ resolution n by unfold resolution; positivity)
    have h₃ := one_div_le_one_div_of_le hpos (le_self_pow₀ hn' (by decide : 10 ≠ 0))
    have h₄ : 1/(n:ℝ) ≤ e/10 := by
      field_simp at he' ⊢
      linarith
    linarith
  refine ⟨(rounded_bound hm.dim he hu hp hv hd _ _ _).trans ?_,
    (exact_bound he _ _ _).trans (ha.trans ?_), (exact_bound he _ _ _).trans ?_⟩
  · rw [div_eq_mul_inv (first n:ℝ)]
    exact (add_le_add (add_le_add ha ht) hc).trans (tiny hn)
  · linarith [tiny hn,show 0 < 1/(n:ℝ)^10 by positivity]
  simpa only [neg_mul] using hb

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Test

/-! ## Pool -/

/-! ## Pool -/

open MeasureTheory ProbabilityTheory Real Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Pool
variable {X S : Type} [MeasurableSpace X] [MeasurableSpace S]

/-- One independently sampled section updates the state. A skip contributes one
to the count. Completed encodings take dummy steps of cost zero. -/
structure Machine (S X : Type) [MeasurableSpace S] [MeasurableSpace X] where
  step : S × X → S
  skip : Set (S × X)
  update : Measurable step
  test : MeasurableSet skip

variable (m : Machine S X) (μ : Measure X) [IsProbabilityMeasure μ]

def draws (μ : Measure X) (t : ℕ) := Measure.pi (fun _ : Fin t => μ)
instance (t : ℕ) : IsProbabilityMeasure (draws μ t) := by unfold draws; infer_instance

def count : (t : ℕ) → S → (Fin t → X) → ℝ
  | 0, _, _ => 0
  | t+1, s, z => m.skip.indicator (fun _ => 1) (s,z 0) +
      count t (m.step (s,z 0)) (fun i => z i.succ)

theorem count_measurable (t : ℕ) :
    Measurable (fun p : S × (Fin t → X) => count m t p.1 p.2) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h : Measurable (fun p : S × (Fin (t+1) → X) => (p.1,p.2 0)) := by fun_prop
    apply ((measurable_const.indicator m.test).comp h).add
    exact ih.comp ((m.update.comp h).prodMk (Measurable.of_eval (fun i : Fin t =>
      (measurable_pi_apply i.succ).comp measurable_snd)))

theorem count_le (t : ℕ) (s : S) (z : Fin t → X) : count m t s z ≤ t := by
  induction t generalizing s with
  | zero => simp [count]
  | succ t ih =>
    have hu : m.skip.indicator (fun _ => (1:ℝ)) (s,z 0) ≤ 1 := by
      rw [indicator]; split <;> norm_num
    rw [count,Nat.cast_succ]
    linarith [ih (m.step (s,z 0)) (fun i => z i.succ)]

def moment (a : ℝ) (t : ℕ) (s : S) (z : Fin t → X) := Real.exp (a * count m t s z)

theorem integrable_moment {a : ℝ} (ha : 0 ≤ a) (t : ℕ) (s : S) :
    Integrable (moment m a t s) (draws μ t) := by
  have hm : Measurable (moment m a t s) :=
    (measurable_const.mul ((count_measurable m t).comp
      (measurable_const.prodMk measurable_id))).exp
  refine (integrable_const (Real.exp (a*t))).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [moment,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (count_le m t s z) ha)

theorem adaptive {a p : ℝ} (ha : 0 ≤ a)
    (h : ∀ s, μ.real {x | (s,x) ∈ m.skip} ≤ p) (t : ℕ) (s : S) :
    (∫ z, moment m a t s z ∂draws μ t) ≤ Real.exp (t * (p * Real.exp a)) := by
  induction t generalizing s with
  | zero => simp [moment,count]
  | succ t ih =>
    let E := {x | (s,x) ∈ m.skip}
    have he : MeasurableSet E := m.test.preimage (measurable_const.prodMk measurable_id)
    let C := Real.exp (t * (p * Real.exp a))
    let f := fun x : X => C + E.indicator (fun _ => C * Real.exp a) x
    have hi := integrable_const (μ:=μ) C
    have hj := (integrable_const (μ:=μ) (C * Real.exp a)).indicator he
    have hf : (∫ x, f x ∂μ) ≤ Real.exp (↑(t+1) * (p * Real.exp a)) := by
      unfold f
      rw [integral_add hi hj,integral_const,probReal_univ,one_smul,integral_indicator he,
        setIntegral_const,smul_eq_mul,Nat.cast_succ,add_mul,one_mul,Real.exp_add]
      have hc : 0 < C := Real.exp_pos _
      calc
        _ ≤ C + p*(C * Real.exp a) :=
          add_le_add_right (mul_le_mul_of_nonneg_right (h s) (by positivity)) _
        _ = C * (p * Real.exp a + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hc.le
    have hh := (measurePreserving_piFinSuccAbove
      (α:=fun _ : Fin (t+1) => X) (fun _ => μ) 0).symm
    have hi' := (hh.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
      (integrable_moment m μ ha (t+1) s)
    simp only [Function.comp_def] at hi'
    unfold draws
    rw [← hh.integral_comp',integral_prod _ hi']
    refine le_trans (integral_mono hi'.integral_prod_left (hi.add hj) (fun x => ?_)) hf
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,Fin.zero_succAbove,cast_eq,Fin.cons_zero,
      moment,count,mul_add,Real.exp_add]
    rw [integral_const_mul]
    have huv := mul_le_mul_of_nonneg_left (ih (m.step (s,x)))
      (Real.exp_pos (a * m.skip.indicator (fun _ => 1) (s,x))).le
    refine huv.trans ?_
    change _ * C ≤ f x
    by_cases hx : (s,x) ∈ m.skip
    · have hE : x ∈ E := hx
      simp only [f,indicator_of_mem hx,indicator_of_mem hE,mul_one]
      linarith [show 0 < C from Real.exp_pos _]
    have hE : x ∉ E := hx
    simp [f,hx,hE]

theorem tail {a p : ℝ} (ha : 0 ≤ a) (h : ∀ s, μ.real {x | (s,x) ∈ m.skip} ≤ p)
    (t : ℕ) (s : S) (u : ℝ) :
    (draws μ t).real {z | u ≤ count m t s z} ≤ Real.exp (t * (p*Real.exp a) - a*u) := by
  have hi := integrable_moment m μ ha t s
  have hn : ∀ᵐ z ∂draws μ t, 0 ≤ moment m a t s z :=
    ae_of_all _ fun _ => (Real.exp_pos _).le
  have ht := (mul_meas_ge_le_integral_of_nonneg hn hi (Real.exp (a*u))).trans
    (adaptive m μ ha h t s)
  rw [Real.exp_sub,le_div_iff₀' (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le) ht
  intro z hz
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ha)

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Pool

/-! ## Amplify -/

open MeasureTheory ProbabilityTheory Real Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Pool
variable {X S W I : Type} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace W]
variable (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure W) [IsProbabilityMeasure ν]

/-- The loss of source mass conditional on a realization of one dictionary. -/
def mass (ν : Measure W) (E : Set (X × W)) (x : X) := ν.real {w | (x,w) ∈ E}

theorem average {E : Set (X × W)} (he : MeasurableSet E) :
    Integrable (mass ν E) μ ∧
    (∫ x, mass ν E x ∂μ) = ∫ w, μ.real {x | (x,w) ∈ E} ∂ν := by
  have hi := (integrable_const (μ:=μ.prod ν) (1:ℝ)).indicator he
  have hm : (fun x => ∫ w, E.indicator (fun _ => (1:ℝ)) (x,w) ∂ν) = mass ν E := by
    ext x
    change (∫ w, (Prod.mk x ⁻¹' E).indicator (fun _ => (1:ℝ)) w ∂ν) = _
    rw [integral_indicator (measurable_prodMk_left he),setIntegral_const,smul_eq_mul,mul_one]
    rfl
  rw [←hm,← integral_prod _ hi,integral_prod_symm _ hi]
  refine ⟨hi.integral_prod_left,integral_congr_ae (ae_of_all _ fun w => ?_)⟩
  change (∫ x, ((fun x => (x,w)) ⁻¹' E).indicator (fun _ => (1:ℝ)) x ∂μ) = _
  rw [integral_indicator (measurable_prodMk_right he),setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem markov {E : Set (X × W)} (he : MeasurableSet E) {d c : ℝ}
    (h : ∀ w, μ.real {x | (x,w) ∈ E} ≤ Real.exp (-d)) :
    μ.real {x | Real.exp (-c) < mass ν E x} ≤ Real.exp (-(d-c)) := by
  obtain ⟨hi,hh⟩ := average μ ν he
  have ht := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun x => show 0 ≤ mass ν E x from measureReal_nonneg)) hi (Real.exp (-c))
  have hu : (∫ x, mass ν E x ∂μ) ≤ Real.exp (-d) := by
    rw [hh]
    have hm : Measurable (fun w => μ.real {x | (x,w) ∈ E}) :=
      (measurable_measure_prodMk_right (μ:=μ) he).ennreal_toReal
    have hv := (integrable_const (μ:=ν) (Real.exp (-d))).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact h w)
    simpa using integral_mono hv (integrable_const (Real.exp (-d))) h
  rw [show -(d-c) = -d - -c by ring,Real.exp_sub,le_div_iff₀' (Real.exp_pos _)]
  exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => (show Real.exp (-c) < mass ν E x from hx).le)
    (Real.exp_pos _).le) (ht.trans hu)

theorem amplify [Fintype I] (M : ℕ) (B : I → Set X) {a Y Z : ℝ}
    (hc : (Fintype.card I:ℝ) ≤ Real.exp Y) (ha : Y+Z ≤ M*a)
    (hb : ∀ i, μ.real (B i) ≤ Real.exp (-a)) :
    (draws μ M).real {z | ∃ i, ∀ j, z j ∈ B i} ≤ Real.exp (-Z) := by
  have hh (i : I) :
      (draws μ M).real {z | ∀ j, z j ∈ B i} ≤ Real.exp (-((M:ℝ)*a)) := by
    rw [show {z : Fin M → X | ∀ j, z j ∈ B i} =
      ((Finset.univ : Finset (Fin M)) : Set (Fin M)).pi (fun _ => B i) by ext;simp [Set.mem_pi],
      measureReal_def,draws,Measure.pi_pi_finset,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,ENNReal.toReal_pow,← mul_neg,Real.exp_nat_mul]
    exact pow_le_pow_left₀ measureReal_nonneg (hb i) _
  rw [show {z : Fin M → X | ∃ i, ∀ j, z j ∈ B i} =
    ⋃ i, {z | ∀ j, z j ∈ B i} by ext;simp]
  refine le_trans (measureReal_iUnion_fintype_le _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ => hh i) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_le_exp]; linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Pool

/-! ## Padded -/

open MeasureTheory ProbabilityTheory Real Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Pool
variable {X S W I : Type} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace W]
variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem padded (m : Machine S X) (t : ℕ) (s : S) {u e D A : ℝ}
    (he : 0 < e) (hp : 0 ≤ u) (ht : (t:ℝ)*e ≤ 2*u)
    (hD : 1+Real.log (2/e)+A ≤ D) (hA : 0 ≤ A)
    (h : ∀ s, μ.real {x | (s,x) ∈ m.skip} ≤ Real.exp (-D)) :
    (draws μ t).real {z | u ≤ count m t s z} ≤ Real.exp (-(u*A)) := by
  have ha : 0 ≤ D-Real.log (2/e) := by linarith
  refine (tail m μ ha h t s u).trans (Real.exp_le_exp.mpr ?_)
  rw [←Real.exp_add,show -D+(D-Real.log (2/e)) = -Real.log (2/e) by ring,Real.exp_neg,
    Real.exp_log (by positivity),inv_div]
  nlinarith [mul_le_mul_of_nonneg_left hD hp]

/-- Markov in source mass followed by independent repetitions and a union bound.
Family indices may include the source law as well as the metric. -/
theorem uniform [Fintype I] (M : ℕ) (ν : I → Measure W) [∀ i, IsProbabilityMeasure (ν i)]
    (E : I → Set (X × W)) (he : ∀ i, MeasurableSet (E i)) {D c Y Z : ℝ}
    (hc : (Fintype.card I:ℝ) ≤ Real.exp Y) (ha : Y+Z ≤ M*(D-c))
    (h : ∀ i w, μ.real {x | (x,w) ∈ E i} ≤ Real.exp (-D)) :
    (draws μ M).real {z | ¬∀ i, ∃ j, mass (ν i) (E i) (z j) ≤ Real.exp (-c)} ≤
      Real.exp (-Z) := by
  simp only [not_forall,not_exists,not_le]
  exact amplify μ M (fun i => {x | Real.exp (-c) < mass (ν i) (E i) x})
    hc ha (fun i => markov μ (ν i) (he i) (h i))

theorem pooled [Fintype I] (M t : ℕ) (ν : I → Measure W) [∀ i, IsProbabilityMeasure (ν i)]
    (m : I → Machine S X) (start : I → W → S) (ok : I → Set W)
    (hm : ∀ i, Measurable (start i)) (hok : ∀ i, MeasurableSet (ok i))
    {u e D A c Y Z : ℝ} (he : 0 < e) (hp : 0 ≤ u) (ht : (t:ℝ)*e ≤ 2*u)
    (hD : 1+Real.log (2/e)+A ≤ D) (hA : 0 ≤ A)
    (hc : (Fintype.card I:ℝ) ≤ Real.exp Y) (ha : Y+Z ≤ M*(u*A-c))
    (h : ∀ i s, μ.real {x | (s,x) ∈ (m i).skip} ≤ Real.exp (-D)) :
    (draws (draws μ t) M).real {z | ¬∀ i, ∃ j, (ν i).real
      {w | w ∈ ok i ∧ u ≤ count (m i) t (start i w) (z j)} ≤ Real.exp (-c)} ≤
      Real.exp (-Z) := by
  let E := fun i => {p : (Fin t → X) × W | p.2 ∈ ok i ∧
    u ≤ count (m i) t (start i p.2) p.1}
  have hev (i : I) : MeasurableSet (E i) := by
    refine (measurable_snd (hok i)).inter (measurableSet_le (measurable_const (a:=u)) ?_)
    exact (count_measurable (m i) t).comp (((hm i).comp measurable_snd).prodMk measurable_fst)
  refine uniform (draws μ t) M ν E hev hc ha (fun i w => ?_)
  refine le_trans (measureReal_mono ?_) (padded μ (m i) t (start i w) he hp ht hD hA (h i))
  exact fun z hz => hz.2

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Pool
