module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.RootBound

@[expose] public section
noncomputable section

/-! ## Rotation -/

/-! ## Laplace -/

open MeasureTheory ProbabilityTheory Real NNReal
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

def exponent (a b : ℝ) := -(Real.log (1+a)+a*b^2/(1+a))/2

/-- The same formula handles the translated quadratic test and the upper
and lower tails for the norm. No positivity assumption on the shift. -/
theorem tilted_density {a : ℝ} (ha : 0 < 1+a) (b x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (-a*(b-x)^2/2) =
      Real.exp (exponent a b) * gaussianPDFReal (a*b/(1+a)) (NNReal.mk (1/(1+a)) (by positivity)) x := by
  have hc : Real.exp (Real.log (1+a)/2) = Real.sqrt (1+a) := by
    symm
    rw [Real.sqrt_eq_iff_eq_sq ha.le (by positivity),sq,← Real.exp_add,add_halves,Real.exp_log ha]
  have hs : exponent a b = -(a*b^2/(1+a))/2-Real.log (1+a)/2 := by unfold exponent; ring
  simp only [gaussianPDFReal,NNReal.coe_one,NNReal.coe_mk,mul_one,sub_zero,hs,Real.exp_sub,hc]
  rw [mul_one_div,Real.sqrt_div (by positivity)]
  have he : -(x^2)/2 + -a*(b-x)^2/2 =
      -(a*b^2/(1+a))/2 + -(x-a*b/(1+a))^2/(2*(1/(1+a))) := by field_simp; ring
  rw [mul_assoc,← Real.exp_add,he,Real.exp_add]
  field_simp

theorem tilted {a : ℝ} (ha : 0 < 1+a) (b : ℝ) :
    ∫ x : ℝ, Real.exp (-a*(b-x)^2/2) ∂gaussianReal 0 1 = Real.exp (exponent a b) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul,tilted_density ha b]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (by
    exact ne_of_gt (show (0:ℝ) < 1/(1+a) by positivity)),mul_one]

def law (n : ℕ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)

theorem diagonal {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, 0 < 1+a i) :
    ∫ x : Fin n → ℝ, Real.exp (∑ i, -a i*(b i-x i)^2/2) ∂law n =
      Real.exp (∑ i, exponent (a i) (b i)) := by
  simp_rw [Real.exp_sum]
  rw [law,integral_fintype_prod_eq_prod (fun i y => Real.exp (-a i*(b i-y)^2/2))]
  exact Finset.prod_congr rfl (fun i _ => tilted (ha i) (b i))

theorem laplace {n : ℕ} (eig w : Fin n → ℝ) (heig : ∀ i, 0 ≤ eig i)
    {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    ∫ x : Fin n → ℝ, Real.exp (-(s/(2*q))*∑ i, eig i*(w i-Real.sqrt q*x i)^2) ∂law n =
      Real.exp (-(∑ i, Real.log (1+s*eig i))/2 -
        s/(2*q)*∑ i, eig i/(1+s*eig i)*(w i)^2) := by
  have hm := Real.sq_sqrt hq.le
  have hp (i : Fin n) : 0 < 1+s*eig i := by have := heig i; positivity
  convert diagonal (fun i => s*eig i) (fun i => w i/Real.sqrt q) hp using 1
  · apply integral_congr_ae
    filter_upwards with x
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show w i/Real.sqrt q-x i = (w i-Real.sqrt q*x i)/Real.sqrt q by field_simp,
      div_pow,hm]
    field_simp
  · congr 1
    rw [← Finset.sum_neg_distrib,Finset.sum_div,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := hp i
    rw [exponent,div_pow,hm]
    field_simp
    ring

instance (n : ℕ) : IsProbabilityMeasure (law n) := by unfold law; infer_instance

theorem chernoff {n : ℕ} {f : (Fin n → ℝ) → ℝ} {E : Set (Fin n → ℝ)} {a b : ℝ}
    (hi : ∫ x, Real.exp (f x) ∂law n = Real.exp a) (hh : ∀ x ∈ E, b ≤ f x) :
    (law n).real E ≤ Real.exp (a-b) := by
  have hint := Integrable.of_integral_ne_zero (hi.trans_ne (Real.exp_pos a).ne')
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => (Real.exp_pos _).le) hint (Real.exp b)
  rw [hi] at hm
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos b),mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (fun x hx => Real.exp_le_exp.mpr (hh x hx))) (Real.exp_pos b).le) hm

theorem small_ball {n : ℕ} (eig w : Fin n → ℝ) (heig : ∀ i, 0 ≤ eig i)
    {q s T : ℝ} (hq : 0 < q) (hs : 0 < s)
    (ht : T ≤ ∑ i, eig i/(1+s*eig i)*(w i)^2) :
    (law n).real {x | ∑ i, eig i*(w i-Real.sqrt q*x i)^2 ≤ T} ≤
      Real.exp (-(∑ i, Real.log (1+s*eig i))/2) := by
  apply le_trans (chernoff (b := -(s/(2*q))*T) (laplace eig w heig hq hs) (by
    intro x hx
    exact mul_le_mul_of_nonpos_left hx (by simp only [neg_nonpos]; positivity)))
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ s/(2*q))]

def radiusSq {n : ℕ} (x : Fin n → ℝ) := ∑ i, (x i)^2

theorem radial_tail {n : ℕ} {E : Set (Fin n → ℝ)} {a t d : ℝ} (ha : 0 < 1+a)
    (h : ∀ x ∈ E, a*radiusSq x ≤ a*(n*t))
    (hd : a*t+2*d ≤ a/(1+a)) :
    (law n).real E ≤ Real.exp (-(n:ℝ)*d) := by
  have hi : ∫ x : Fin n → ℝ, Real.exp (-a*radiusSq x/2) ∂law n =
      Real.exp (n*(-Real.log (1+a)/2)) := by
    have hk := diagonal (fun _ : Fin n => a) (fun _ => 0) (fun _ => ha)
    simpa only [radiusSq,exponent,Finset.mul_sum,Finset.sum_div,zero_sub,neg_sq,
      zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,add_zero,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hk
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+a)⁻¹)
  rw [Real.log_inv] at hl
  have hb : a*t+2*d ≤ Real.log (1+a) := by
    rw [show (1+a)⁻¹ = 1-a/(1+a) by field_simp; ring] at hl
    linarith
  apply le_trans (chernoff (b := -a*(n*t)/2) hi (fun x hx => by linarith [h x hx]))
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) n)]

theorem radial {n : ℕ} {e : ℝ} (he : 0 < e) (hu : e < 1) :
    (law n).real {x | |radiusSq x-n| > n*e} ≤ 2*Real.exp (-(n:ℝ)*(e^2/16)) := by
  let U := {x : Fin n → ℝ | n*(1+e) ≤ radiusSq x}
  let L := {x : Fin n → ℝ | radiusSq x ≤ n*(1-e)}
  have hh : {x : Fin n → ℝ | |radiusSq x-n| > n*e} ⊆ U ∪ L := by
    intro x hx
    change n*e < |radiusSq x-n| at hx
    rcases lt_abs.mp hx with h|h
    · exact Or.inl (by unfold U; simp only [Set.mem_ofPred_eq]; linarith)
    · exact Or.inr (by unfold L; simp only [Set.mem_ofPred_eq]; linarith)
  apply (measureReal_mono hh).trans
  apply (measureReal_union_le _ _).trans
  rw [two_mul]
  apply add_le_add
  · apply radial_tail (a := -e/4) (t := 1+e) (by linarith)
    · intro x hx
      exact mul_le_mul_of_nonpos_left hx (by linarith)
    rw [le_div_iff₀ (by linarith : 0 < 1+ -e/4)]
    nlinarith [mul_le_mul_of_nonneg_left hu.le (sq_nonneg e)]
  · apply radial_tail (a := e/4) (t := 1-e) (by positivity)
    · intro x hx
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    rw [le_div_iff₀ (by positivity : 0 < 1+e/4)]
    nlinarith [pow_pos he 3]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Rotation -/

open MeasureTheory ProbabilityTheory WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {n : ℕ}
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Rotation (n : ℕ) := Space n ≃ₗᵢ[ℝ] Space n

/-- A Haar orthogonal random map, represented on any probability space.
Invariance is needed only for a single vector at a time. -/
structure Haar {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (Q : Ω → Rotation n) : Prop where
  joint : Measurable (fun z : Ω × Space n => Q z.1 z.2)
  right : ∀ (U : Rotation n) (v : Space n) (E : Set (Space n)), MeasurableSet E →
    ν {ω | Q ω (U v) ∈ E} = ν {ω | Q ω v ∈ E}

theorem scale_square {e r : ℝ} (he : 0 < e) (hu : e ≤ 1)
    (hr : 0 ≤ r) (ht : |r-1| ≤ e) (x y : ℝ) :
    (r*x+(1-r)*y)^2 ≤ (1+5*e)*x^2+3*e*y^2 := by
  have hh : |1-r| ≤ e := by rwa [abs_sub_comm]
  have ha : |r*x+(1-r)*y| ≤ (1+e)*|x|+e*|y| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hr]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp ht).2]) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hh (abs_nonneg _))
  have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hc := mul_le_mul_of_nonneg_left (sq_nonneg (|x|-|y|))
    (by positivity : 0 ≤ e*(1+e))
  rw [sq_abs] at hb
  ring_nf at hc hb
  simp only [sq_abs] at hc hb
  nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : e^2 ≤ e) (sq_nonneg x),
    mul_le_mul_of_nonneg_right (by nlinarith : e^2 ≤ e) (sq_nonneg y)]

def loss (a w : Fin n → ℝ) (v : Space n) := ∑ i, a i*(w i-v i)^2

theorem transfer (a w : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (v : Space n)
    {e r : ℝ} (he : 0 < e) (hu : e ≤ 1) (hr : 0 ≤ r) (ht : |r-1| ≤ e) :
    loss a w (r • v) ≤ (1+5*e)*loss a w v + 3*e*∑ i, a i*(w i)^2 := by
  unfold loss
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [PiLp.smul_apply,smul_eq_mul]
  have h := scale_square he hu hr ht (w i-v i) (w i)
  rw [show r*(w i-v i)+(1-r)*w i = w i-r*v i by ring] at h
  linarith [mul_le_mul_of_nonneg_left h (ha i),mul_nonneg (mul_nonneg he.le (ha i))
    (sq_nonneg (w i-v i))]


variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {Q : Ω → Rotation n}

/-- Average over rotations before conditioning on the Gaussian radius.
No independence statement about the direction is required. -/
theorem Haar.compare (h : Haar ν Q) (v : Space n) (c : ℝ)
    (A E R : Set (Space n)) (ha : MeasurableSet A) (he : MeasurableSet E) (hr : MeasurableSet R)
    (hd : ∀ x ∈ R, ∃ r : ℝ, 0 < r ∧ ‖c • x‖ = r*‖v‖ ∧ ∀ u ∈ A, r • u ∈ E) :
    ν.real {ω | Q ω v ∈ A} * (stdGaussian (Space n)).real R ≤
      (stdGaussian (Space n)).real {x | c • x ∈ E} := by
  let μ := stdGaussian (Space n)
  let S := {z : Ω × Space n | c • (Q z.1 z.2) ∈ E}
  have hs : MeasurableSet S := ((measurable_const (a:=c)).smul h.joint) he
  have hh : (ν.prod μ) S = μ {x | c • x ∈ E} := by
    rw [Measure.prod_apply hs]
    have hp (ω : Ω) : μ (Prod.mk ω ⁻¹' S) = μ {x | c • x ∈ E} := by
      have hm : MeasurableSet {x : Space n | c • x ∈ E} :=
        ((measurable_const (a:=c)).smul measurable_id) he
      exact (Measure.map_apply (Q ω).continuous.measurable hm).symm.trans
        (by rw [show μ.map (Q ω) = μ from stdGaussian_map (Q ω)])
    simp_rw [hp]
    simp
  have hh' : ν {ω | Q ω v ∈ A} * μ R ≤ (ν.prod μ) S := by
    rw [Measure.prod_apply_symm hs,← lintegral_indicator_const hr]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ R
    · rw [Set.indicator_of_mem hx]
      obtain ⟨r,hr',hn,hA⟩ := hd x hx
      let u := r⁻¹ • (c • x)
      have hu : ‖v‖ = ‖u‖ := by
        unfold u
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr'),hn]
        field_simp
      obtain ⟨U,hU⟩ : ∃ U : Rotation n, U v = u := ⟨_,Submodule.reflection_sub hu⟩
      rw [← h.right U v A ha,hU]
      apply measure_mono
      intro ω hw
      change c • Q ω x ∈ E
      have hu' : r • Q ω u = c • Q ω x := by
        unfold u
        rw [map_smul,map_smul,smul_inv_smul₀ hr'.ne']
      rw [← hu']
      exact hA _ hw
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  rw [hh] at hh'
  simpa only [measureReal_def,ENNReal.toReal_mul] using
    ENNReal.toReal_mono (measure_ne_top μ _) hh'

def shell (n : ℕ) (e : ℝ) : Set (Space n) := {x | |‖x‖^2-n| ≤ n*e}

theorem shell_prob {e : ℝ} (he : 0 < e) (hu : e < 1) :
    1-2*Real.exp (-(n:ℝ)*(e^2/16)) ≤ (stdGaussian (Space n)).real (shell n e) := by
  have hm : MeasurableSet (shell n e) := measurableSet_le (by fun_prop) measurable_const
  have hi := radial (n := n) he hu
  have hk : (stdGaussian (Space n)).real (shell n e)ᶜ =
      (law n).real {x | |radiusSq x-n| > n*e} := by
    have hg : (law n).map (toLp 2) = stdGaussian (Space n) := map_pi_eq_stdGaussian
    rw [← hg,measureReal_def,Measure.map_apply (by fun_prop) hm.compl,measureReal_def]
    congr 2
    ext x
    simp [shell,EuclideanSpace.real_norm_sq_eq,radiusSq]
  rw [measureReal_compl hm,probReal_univ] at hk
  linarith

theorem shell_ratio {e : ℝ} (hn : 0 < (n:ℝ)) (hu : e < 1)
    {x : Space n} (hx : x ∈ shell n e) :
    0 < ‖x‖/Real.sqrt n ∧ |‖x‖/Real.sqrt n-1| ≤ e := by
  have h1 : |(‖x‖/Real.sqrt n)^2-1| ≤ e := by
    rw [div_pow,Real.sq_sqrt hn.le,div_sub_one hn.ne',abs_div,abs_of_pos hn,div_le_iff₀ hn,mul_comm]
    exact hx
  have hp : 0 ≤ ‖x‖/Real.sqrt n := by positivity
  have hh : |‖x‖/Real.sqrt n-1| ≤ e := by
    apply le_trans _ h1
    rw [show (‖x‖/Real.sqrt n)^2-1 = (‖x‖/Real.sqrt n-1)*(‖x‖/Real.sqrt n+1) by ring,
      abs_mul,abs_of_nonneg (by linarith : 0 ≤ ‖x‖/Real.sqrt n+1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  exact ⟨by linarith [(abs_le.mp hh).1],hh⟩

theorem Haar.finite_ball (h : Haar ν Q) (hn : 0 < (n:ℝ)) (v : Space n) (hv : 0 < ‖v‖)
    (a w : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) {e s T : ℝ}
    (he : 0 < e) (hu : e < 1) (hs : 0 < s)
    (ht : (1+5*e)*T+3*e*(∑ i, a i*(w i)^2) ≤ ∑ i, a i/(1+s*a i)*(w i)^2) :
    ν.real {ω | loss a w (Q ω v) ≤ T} * (1-2*Real.exp (-(n:ℝ)*(e^2/16))) ≤
      Real.exp (-(∑ i, Real.log (1+s*a i))/2) := by
  let A := {u : Space n | loss a w u ≤ T}
  let E := {u : Space n | loss a w u ≤ ∑ i, a i/(1+s*a i)*(w i)^2}
  let c := ‖v‖/Real.sqrt n
  have hc : 0 < c := by unfold c; positivity
  have hm : Measurable (loss a w) := by unfold loss; fun_prop
  have hmE : MeasurableSet E := measurableSet_le hm measurable_const
  apply le_trans (mul_le_mul_of_nonneg_left (shell_prob he hu) measureReal_nonneg)
  apply le_trans (h.compare v c A E (shell n e) (measurableSet_le hm measurable_const) hmE
    (measurableSet_le (by fun_prop) measurable_const) ?_)
  · have hg : (law n).map (toLp 2) = stdGaussian (Space n) := map_pi_eq_stdGaussian
    have hme : MeasurableSet {x : Space n | c • x ∈ E} := ((measurable_const (a:=c)).smul measurable_id) hmE
    rw [← hg,measureReal_def,Measure.map_apply (by fun_prop) hme]
    have hb := small_ball a w ha (sq_pos_of_pos hc) hs le_rfl
    rw [Real.sqrt_sq hc.le] at hb
    exact hb
  · intro x hx
    obtain ⟨hp,hh⟩ := shell_ratio hn hu hx
    refine ⟨_,hp,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]; unfold c; ring
    · intro u hu'
      exact (transfer a w ha u he hu.le hp.le hh).trans
        ((add_le_add_left (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 1+5*e)) _).trans ht)


/-- Uniform Haar tail, with the o(1) explicitly bounded by log(2)/n.
Here B is any fixed bound on the eigenvalues, including under repetition. -/
theorem Haar.converse (h : Haar ν Q) (hn : 0 < (n:ℝ)) (v : Space n)
    (a w : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) {s D δ B : ℝ}
    (hB : 0 < B) (hb : ∀ i, a i ≤ B) (hs : 0 < s) (hd : 0 < δ) (hD : δ < D)
    (hw : (∑ i, (w i)^2) ≤ 4*n)
    (ht : n*(D-δ/2) < ∑ i, a i/(1+s*a i)*(w i)^2)
    (hl : Real.log 4 ≤ n*((δ/(10*D+24*B))^2/16)) :
    ν.real {ω | loss a w (Q ω v) ≤ n*(D-δ)} ≤
      2*Real.exp (-(∑ i, Real.log (1+s*a i))/2) := by
  have hT : n*(D-δ) < ∑ i, a i/(1+s*a i)*(w i)^2 := by nlinarith
  by_cases hv : v = 0
  · have hj : (∑ i, a i/(1+s*a i)*(w i)^2) ≤ loss a w 0 := by
      simp only [loss,PiLp.zero_apply,sub_zero]
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact div_le_self (ha i) (by have := ha i; nlinarith)
    have hh : {ω | loss a w (Q ω v) ≤ n*(D-δ)} = ∅ := by
      simp [hv,(hT.trans_le hj).not_ge]
    rw [hh,measureReal_empty]
    positivity
  have hp := hd.trans hD
  let e := δ/(10*D+24*B)
  have he : 0 < e := by unfold e; positivity
  have hu : e < 1 := by unfold e; rw [div_lt_iff₀ (by positivity)]; linarith
  have heq : e*(10*D+24*B) = δ := div_mul_cancel₀ _ (by positivity)
  have hz : (∑ i, a i*(w i)^2) ≤ B*(4*n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hw hB.le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _))
  have hh : (1+5*e)*(n*(D-δ))+3*e*(∑ i, a i*(w i)^2) ≤ n*(D-δ/2) := by
    linarith [congrArg (fun z : ℝ => n*z) heq,
      mul_le_mul_of_nonneg_left hz he.le,mul_pos (mul_pos he hn) hd]
  have hk := h.finite_ball hn v (norm_pos_iff.mpr hv) a w ha he hu hs (hh.trans ht.le)
  have hj : Real.exp (-(n:ℝ)*(e^2/16)) ≤ 1/4 := by
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 1/4),Real.log_div (by norm_num)
      (by norm_num),Real.log_one,Real.exp_le_exp]
    unfold e
    linarith
  have hc : 1/2 ≤ 1-2*Real.exp (-(n:ℝ)*(e^2/16)) := by linarith
  linarith [le_trans (mul_le_mul_of_nonneg_left hc measureReal_nonneg) hk]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Converse -/

/-! ## Converse -/

open MeasureTheory ProbabilityTheory WithLp TopologicalSpace
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {n : ℕ}
abbrev Orthogonal (n : ℕ) := unitary (Space n →L[ℝ] Space n)

local instance : ContinuousStar (Space n →L[ℝ] Space n) where
  continuous_star := ContinuousLinearMap.adjoint.continuous

theorem compact_group (n : ℕ) : CompactSpace (Orthogonal n) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Space n →L[ℝ] Space n) 1).of_isClosed_subset isClosed_unitary
  intro u hu
  rw [Metric.mem_closedBall,dist_zero_right]
  exact u.opNorm_le_bound (by norm_num) (fun x => by
    rw [one_mul,u.norm_map_of_mem_unitary hu])

theorem random_rotation (n : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (Q : Ω → Rotation n),
      IsProbabilityMeasure ν ∧ Haar ν Q := by
  let : CompactSpace (Orthogonal n) := compact_group n
  let := borel (Orthogonal n)
  let : BorelSpace (Orthogonal n) := ⟨rfl⟩
  let K : PositiveCompacts (Orthogonal n) := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  let ν := Measure.haarMeasure K
  let Q := fun u : Orthogonal n => (Unitary.linearIsometryEquiv u⁻¹ : Rotation n)
  refine ⟨Orthogonal n,inferInstance,ν,Q,⟨Measure.haarMeasure_self (K₀:=K)⟩,?_,?_⟩
  · change Measurable (fun z : Orthogonal n × Space n =>
      ((z.1⁻¹ : Orthogonal n) : Space n →L[ℝ] Space n) z.2)
    exact (show Continuous (fun z : Orthogonal n × Space n =>
      ((z.1⁻¹ : Orthogonal n) : Space n →L[ℝ] Space n) z.2) by fun_prop).measurable
  · intro U v E _
    let g : Orthogonal n := Unitary.linearIsometryEquiv.symm U
    have hh (u : Orthogonal n) : Q (g⁻¹ * u) v = Q u (U v) := by
      unfold Q
      rw [mul_inv_rev,inv_inv,map_mul,show Unitary.linearIsometryEquiv g = U from
        Unitary.linearIsometryEquiv.apply_symm_apply U]
      rfl
    convert measure_preimage_mul ν g⁻¹ {u | Q u v ∈ E} using 2
    ext u
    exact (congrArg (· ∈ E) (hh u).symm).to_iff

def weighted (a w : Fin n → ℝ) (s : ℝ) := ∑ i, a i/(1+s*a i)*(w i)^2
def growth (a : Fin n → ℝ) (s : ℝ) := (∑ i, Real.log (1+s*a i))/2

theorem weighted_le {a w : Fin n → ℝ} {s B : ℝ} (hs : 0 < s)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ B) :
    weighted a w s ≤ ∑ i, a i*(w i)^2 ∧ (∑ i, a i*(w i)^2) ≤ B*radiusSq w := by
  unfold weighted radiusSq
  rw [Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (div_le_self (ha i)
      (by have := ha i; nlinarith)) (sq_nonneg _)
  · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _))

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {Q : Ω → Rotation n}

/-- A source-dependent threshold avoids a separate concentration argument
for the weighted source energy. -/
theorem Haar.pointwise (h : Haar ν Q) (hn : 0 < (n:ℝ)) (v : Space n)
    (a w : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) {s δ B : ℝ}
    (hB : 0 < B) (hb : ∀ i, a i ≤ B) (hs : 0 < s) (hd : 0 < δ) (hD : δ < B)
    (hw : radiusSq w ≤ 4*n) (hl : Real.log 4 ≤ n*((δ/(32*B))^2/16)) :
    ν.real {ω | loss a w (Q ω v) ≤ weighted a w s-n*δ} ≤
      2*Real.exp (-growth a s) := by
  obtain ⟨hu,hv⟩ := weighted_le (w := w) hs ha hb
  by_cases heq : v = 0
  · have hj : weighted a w s - n*δ < ∑ i, a i*(w i)^2 := by nlinarith
    have hh : {ω | loss a w (Q ω v) ≤ weighted a w s-n*δ} = ∅ := by
      simp [heq,loss,hj.not_ge]
    rw [hh,measureReal_empty]
    positivity
  let e := δ/(32*B)
  have he : 0 < e := by unfold e; positivity
  have heq' : e*(32*B) = δ := div_mul_cancel₀ _ (by positivity)
  have hu' : e < 1 := by unfold e; rw [div_lt_iff₀ (by positivity)]; linarith
  have hi := hv.trans (mul_le_mul_of_nonneg_left hw hB.le)
  have hh : (1+5*e)*(weighted a w s-n*δ)+3*e*(∑ i, a i*(w i)^2) ≤ weighted a w s := by
    linarith [mul_le_mul_of_nonneg_left (hu.trans hi) he.le, mul_le_mul_of_nonneg_left hi he.le,
      mul_pos (mul_pos he hn) hd,congrArg (fun t : ℝ => n*t) heq']
  have hk := h.finite_ball hn v (norm_pos_iff.mpr heq) a w ha he hu' hs hh
  have hj : Real.exp (-(n:ℝ)*(e^2/16)) ≤ 1/4 := by
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 1/4),Real.log_div (by norm_num)
      (by norm_num),Real.log_one,Real.exp_le_exp]
    unfold e; linarith
  have hc : 1/2 ≤ 1-2*Real.exp (-(n:ℝ)*(e^2/16)) := by linarith
  rw [growth,← neg_div]
  linarith [le_trans (mul_le_mul_of_nonneg_left hc measureReal_nonneg) hk]


theorem choose_section {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {E : Set (Ω × X)} (hm : MeasurableSet E) {A B : ℝ} (ha : 0 ≤ A) (hlt : A < B)
    (h : ∀ x, ν.real {ω | (ω,x) ∈ E} ≤ A) :
    ∃ ω, μ.real {x | (ω,x) ∈ E} ≤ B := by
  by_contra! hb
  have hu : (ν.prod μ) E ≤ ENNReal.ofReal A := by
    rw [Measure.prod_apply_symm hm]
    calc
      _ ≤ ∫⁻ _ : X, ENNReal.ofReal A ∂μ := by
        apply lintegral_mono
        intro x
        have hh := ENNReal.ofReal_le_ofReal (h x)
        rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
        exact hh
      _ = _ := by simp
  have hl : ENNReal.ofReal B ≤ (ν.prod μ) E := by
    rw [Measure.prod_apply hm]
    calc
      _ = ∫⁻ _ : Ω, ENNReal.ofReal B ∂ν := by simp
      _ ≤ _ := by
        apply lintegral_mono
        intro ω
        have hh := ENNReal.ofReal_le_ofReal (hb ω).le
        rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
        exact hh
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hl.trans hu)
  rw [ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal (ha.trans hlt.le)] at hh
  exact hlt.not_ge hh

def bad (a : Fin n → ℝ) (s δ : ℝ) (C : Finset (Space n)) (U : Rotation n) :
    Set (Fin n → ℝ) :=
  {w | radiusSq w ≤ 4*n ∧ ∃ v ∈ C, loss a w (U v) ≤ weighted a w s-n*δ}

theorem bad_measurable (a : Fin n → ℝ) (s δ : ℝ) (C : Finset (Space n)) (U : Rotation n) :
    MeasurableSet (bad a s δ C U) := by
  unfold bad
  rw [Set.ofPred_and]
  apply MeasurableSet.inter (measurableSet_le (by unfold radiusSq; fun_prop) measurable_const)
  have h : {w | ∃ v ∈ C, loss a w (U v) ≤ weighted a w s-n*δ} =
      ⋃ v ∈ C, {w | loss a w (U v) ≤ weighted a w s-n*δ} := by ext; simp
  rw [h]
  exact C.measurableSet_biUnion (fun v _ => measurableSet_le
    (by unfold loss; fun_prop) (by unfold weighted; fun_prop))

theorem Haar.choose (h : Haar ν Q) (hn : 0 < (n:ℝ)) (C : Finset (Space n))
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) {s δ B : ℝ}
    (hB : 0 < B) (hb : ∀ i, a i ≤ B) (hs : 0 < s) (hd : 0 < δ) (hD : δ < B)
    (hl : Real.log 4 ≤ n*((δ/(32*B))^2/16))
    (hr : C.card*(2*Real.exp (-growth a s)) < δ/(4*B)) :
    ∃ U : Rotation n, (law n).real (bad a s δ C U) ≤ δ/(4*B) := by
  let E := {z : Ω × (Fin n → ℝ) | z.2 ∈ bad a s δ C (Q z.1)}
  have hm : MeasurableSet E := by
    have he : E = {z : Ω × (Fin n → ℝ) | radiusSq z.2 ≤ 4*n} ∩
        ⋃ v ∈ C, {z | loss a z.2 (Q z.1 v) ≤ weighted a z.2 s-n*δ} := by
      ext; simp [E,bad]
    rw [he]
    apply MeasurableSet.inter (measurableSet_le (by unfold radiusSq; fun_prop) measurable_const)
    apply C.measurableSet_biUnion
    intro v _
    have hv : Measurable (fun z : Ω × (Fin n → ℝ) => Q z.1 v) :=
      h.joint.comp (measurable_fst.prodMk measurable_const)
    have hv' : Continuous (fun z : (Fin n → ℝ) × Space n => loss a z.1 z.2) := by
      unfold loss; fun_prop
    have hb' : Continuous (fun w : Fin n → ℝ => weighted a w s-n*δ) := by
      unfold weighted; fun_prop
    exact measurableSet_le (hv'.measurable.comp (measurable_snd.prodMk hv))
      (hb'.measurable.comp measurable_snd)
  have hu (w : Fin n → ℝ) : ν.real {ω | (ω,w) ∈ E} ≤ C.card*(2*Real.exp (-growth a s)) := by
    by_cases hw : radiusSq w ≤ 4*n
    · let F (v : Space n) := {ω | loss a w (Q ω v) ≤ weighted a w s-n*δ}
      have he : {ω | (ω,w) ∈ E} = ⋃ v ∈ C, F v := by ext; simp [E,bad,hw,F]
      rw [he]
      apply (measureReal_biUnion_finset_le C F).trans
      simpa only [Finset.sum_const,nsmul_eq_mul] using
        Finset.sum_le_sum (s := C) (fun v _ => h.pointwise hn v a w ha hB hb hs hd hD hw hl)
    · have he : {ω | (ω,w) ∈ E} = ∅ := by ext; simp [E,bad,hw]
      rw [he,measureReal_empty]
      positivity
  obtain ⟨ω,hω⟩ := choose_section (law n) hm (by positivity) hr hu
  exact ⟨Q ω,hω⟩

theorem second (i : Fin n) : ∫ w : Fin n → ℝ, (w i)^2 ∂law n = 1 := by
  have hh := variance_fun_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at hh
  rw [law,integral_comp_eval (X:=fun _ : Fin n => ℝ) (μ:=fun _ => gaussianReal 0 1) (i:=i) (f:=fun x : ℝ => x^2) (by fun_prop)]
  simpa using hh

theorem mean_weighted (a : Fin n → ℝ) (s : ℝ) :
    Integrable (fun w => weighted a w s) (law n) ∧
    ∫ w, weighted a w s ∂law n = ∑ i, a i/(1+s*a i) := by
  have hi (i : Fin n) : Integrable (fun w : Fin n → ℝ => a i/(1+s*a i)*(w i)^2) (law n) :=
    (Integrable.of_integral_ne_zero ((second i).trans_ne one_ne_zero)).const_mul _
  unfold weighted
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul,second,mul_one]

def penalty {n : ℕ} (w : Fin n → ℝ) := Real.exp (radiusSq w/4-n/2)

theorem penalty_mean (n : ℕ) :
    Integrable penalty (law n) ∧ ∫ w, penalty w ∂law n ≤ 1 := by
  have hh : ∫ w, penalty w ∂law n = Real.exp (n*(Real.log 2-1)/2) := by
    have hk := diagonal (fun _ : Fin n => -1/2) (fun _ => 0) (fun _ => by norm_num)
    have hc : exponent (-1/2) 0 = Real.log 2 / 2 := by
      rw [exponent,show (1:ℝ)+ -1/2 = 2⁻¹ by norm_num,Real.log_inv]
      ring
    have hp (w : Fin n → ℝ) :
        (∑ i, -(-1/2)*(0-w i)^2/2) = radiusSq w/4 := by
      rw [radiusSq,Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    simp only [hp,hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hk
    simp_rw [penalty,Real.exp_sub]
    rw [integral_div,hk,← Real.exp_sub]
    congr 1; ring
  refine ⟨Integrable.of_integral_ne_zero (hh.trans_ne (Real.exp_pos _).ne'),?_⟩
  rw [hh,Real.exp_le_one_iff]
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg _) (by linarith)) (by norm_num)


/-- Source-space operational condition. f bounds a realizable squared loss
pointwise, allowing any choice among tied nearest reproductions. The rate
comparison below also applies directly to the integrable nearest loss. -/
def Achieves (a : Fin n → ℝ) (U : Rotation n) (C : Finset (Space n)) (D : ℝ) :=
  ∃ f : (Fin n → ℝ) → ℝ, Integrable f (law n) ∧
    (∀ w, ∃ v ∈ C, loss a w (U v) ≤ f w) ∧ (∫ w, f w ∂law n) ≤ n*D

theorem expected_lower (hn : 0 < (n:ℝ)) (C : Finset (Space n))
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) {s δ B D : ℝ} (hB : 0 < B)
    (hb : ∀ i, a i ≤ B) (hs : 0 < s) (hd : 0 < δ)
    {U : Rotation n} (hu : (law n).real (bad a s δ C U) ≤ δ/(4*B))
    (hac : Achieves a U C D) :
    (∑ i, a i/(1+s*a i)) ≤ n*D+2*n*δ+8*B := by
  obtain ⟨f,hf,hv,hf'⟩ := hac
  let E := bad a s δ C U
  have he : MeasurableSet E := bad_measurable a s δ C U
  let P (w : Fin n → ℝ) := 8*B*penalty w
  let I : (Fin n → ℝ) → ℝ := E.indicator (fun _ => 4*B*n)
  have hp : Integrable P (law n) := (penalty_mean n).1.const_mul _
  have hi : Integrable I (law n) := (integrable_const _).indicator he
  have hpoint (w : Fin n → ℝ) : weighted a w s ≤ f w+n*δ+I w+P w := by
    obtain ⟨v,hvc,hl⟩ := hv w
    have hi' : 0 ≤ I w := Set.indicator_nonneg (fun _ _ => by positivity) _
    have hp' : 0 ≤ P w := by unfold P penalty; positivity
    have hfw : 0 ≤ f w :=
      (Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (sq_nonneg _))).trans hl
    have hh := weighted_le (w := w) hs ha hb
    by_cases hw : radiusSq w ≤ 4*n
    · by_cases hj : loss a w (U v) ≤ weighted a w s-n*δ
      · have hz : w ∈ E := ⟨hw,v,hvc,hj⟩
        rw [show I w = 4*B*n from Set.indicator_of_mem hz _]
        linarith [hh.1.trans (hh.2.trans (mul_le_mul_of_nonneg_left hw hB.le)),mul_pos hn hd]
      · linarith
    · have hpen : radiusSq w ≤ 8*penalty w := by
        unfold penalty
        linarith [Real.add_one_le_exp (radiusSq w/4-n/2)]
      unfold P
      linarith [hh.1.trans hh.2,mul_le_mul_of_nonneg_left hpen hB.le,mul_pos hn hd]
  have hg := integral_mono (mean_weighted a s).1
    (((hf.add (integrable_const (n*δ))).add hi).add hp) hpoint
  rw [(mean_weighted a s).2,integral_add' ((hf.add (integrable_const (n*δ))).add hi) hp,
    integral_add' (hf.add (integrable_const (n*δ))) hi,integral_add' hf (integrable_const _),
    integral_const,probReal_univ,one_smul] at hg
  have hpi : ∫ w, P w ∂law n ≤ 8*B := by
    unfold P
    rw [integral_const_mul]
    nlinarith [(penalty_mean n).2]
  have hii : ∫ w, I w ∂law n ≤ n*δ := by
    unfold I
    rw [integral_indicator_const _ he,smul_eq_mul]
    change (law n).real E ≤ _ at hu
    rw [le_div_iff₀ (by positivity)] at hu
    linarith [mul_le_mul_of_nonneg_right hu hn.le]
  linarith

theorem finite_converse (hn : 0 < (n:ℝ)) (C : Finset (Space n))
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) {s δ B D : ℝ}
    (hB : 0 < B) (hb : ∀ i, a i ≤ B) (hs : 0 < s) (hd : 0 < δ) (hD : δ < B)
    (hl : Real.log 4 ≤ n*((δ/(32*B))^2/16))
    (hr : C.card*(2*Real.exp (-growth a s)) < δ/(4*B))
    (hac : ∀ U, Achieves a U C D) :
    (∑ i, a i/(1+s*a i)) ≤ n*D+2*n*δ+8*B := by
  obtain ⟨Ω,m,ν,Q,hν,h⟩ := random_rotation n
  obtain ⟨U,hU⟩ := h.choose hn C a ha hB hb hs hd hD hl hr
  exact expected_lower hn C a ha hB hb hs hd hU (hac U)

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Operational -/

open MeasureTheory ProbabilityTheory Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {n : ℕ} {t s B : ℝ}

theorem perturb_atom (h : 0 < t) (ht : t < 1/2) (hs : 0 < s)
    {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ B) :
    Real.log (1+s*x)-Real.log (1+(1-t)*s*x) ≤ 2*t ∧
    (t*s/(1+s*B)^2)*(2*x-1) ≤ x/(1+(1-t)*s*x)-x/(1+s*x) := by
  have hp : 0 < 1-t := by linarith
  have h1 : 0 < 1+s*x := by positivity
  have h2 : 0 < 1+(1-t)*s*x := by positivity
  have hB := hx.trans hb
  have hu : 0 < 1+s*B := by positivity
  constructor
  · rw [← Real.log_div h1.ne' h2.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos h1 h2)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ h2]
    linarith [mul_nonneg (by nlinarith : 0 ≤ t-2*t^2) (mul_nonneg hs.le hx)]
  · calc
      _ ≤ (t*s/(1+s*B)^2)*x^2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x-1)]) (by positivity)
      _ = (t*s*x^2)/(1+s*B)^2 := by ring
      _ ≤ (t*s*x^2)/((1+(1-t)*s*x)*(1+s*x)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        rw [sq (1+s*B)]
        have ha : 1+s*x ≤ 1+s*B := by nlinarith
        exact mul_le_mul (by linarith [mul_nonneg (mul_nonneg h.le hs.le) hx]) ha h1.le hu.le
      _ = _ := by field_simp; ring

theorem perturb (h : 0 < t) (ht : t < 1/2) (hs : 0 < s)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hb : ∀ i, x i ≤ B) (hn : (∑ i, x i) = n) :
    growth x s-n*t ≤ growth x ((1-t)*s) ∧
    (∑ i, x i/(1+s*x i))+n*(t*s/(1+s*B)^2) ≤ ∑ i, x i/(1+(1-t)*s*x i) := by
  have hk (i : Fin n) := perturb_atom h ht hs (hx i) (hb i)
  constructor
  · have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hk i).1)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    unfold growth
    linarith
  · have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hk i).2)
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,hn,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_sub_distrib] at hh
    linarith

/-- A finite codebook with a uniform Gaussian distortion guarantee, expressed
in diagonal coordinates. U rotates the entire codebook into the eigenbasis. -/
def Good (r η : ℝ) (C : Finset (Space n)) :=
  ∀ (x : Fin n → ℝ) (a : ℝ), (∀ i, 0 ≤ x i) → (∑ i, x i) = n → 0 < a →
    (∑ i, atomRate a (x i))/n = scale*r →
    ∀ U : Rotation n, Achieves x U C ((∑ i, min (x i) a)/n+η)

def Additive (r b : ℝ) :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∃ C : Finset (Space n),
    C.card ≤ Real.exp (n*((r+b+η)*Real.log 2)) ∧ Good r η C

theorem size_small {R F d δ : ℝ} (_hd : 0 < d) (hB : 0 < B) (hδ : 0 < δ)
    (hn : 8*B/δ < n*d) (C : Finset (Space n))
    (h : C.card ≤ Real.exp (n*R)) (hg : n*R+n*d ≤ F) :
    C.card*(2*Real.exp (-F)) < δ/(4*B) := by
  calc
    _ ≤ Real.exp (n*R)*(2*Real.exp (-F)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2 / Real.exp (F-n*R) := by
      rw [Real.exp_sub,Real.exp_neg]
      field_simp
    _ < _ := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hh : 8*B/δ < Real.exp (F-n*R) := by linarith [Real.add_one_le_exp (F-n*R)]
      linarith [(div_lt_iff₀ hδ).mp hh]

theorem additive_converse {r b : ℝ} (hr : 0 < r) (hac : Additive r b) :
    price r ≤ b := by
  by_contra! h
  have hl := scale_pos
  rw [price,lt_div_iff₀ hl] at h
  obtain ⟨z,hz,hz'⟩ := exists_between h
  obtain ⟨m,s,a,B,hm,hs,ha,hB,hx⟩ := matching_spectra (mul_pos hl hr) hz'
  let t := min ((z-b*scale)/8) (1/4)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have ht' : t < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have hgap : 8*t ≤ z-b*scale := by
    have : t ≤ (z-b*scale)/8 := min_le_left _ _
    linarith
  let gain := t*s/(1+s*B)^2
  have hg : 0 < gain := by unfold gain; positivity
  let δ := min (gain/8) (B/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < B := (min_le_right _ _).trans_lt (by linarith)
  have hg' : 8*δ ≤ gain := by linarith [show δ ≤ gain/8 from min_le_left _ _]
  let η := min δ (t/scale)
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ δ := min_le_left _ _
  have he'' : η*scale ≤ t := (le_div_iff₀ hl).mp (min_le_right _ _)
  have hk := hac η he
  have hlarge : ∀ᶠ n : ℕ in atTop, m ∣ n →
      0 < (n:ℝ) ∧ Real.log 4 ≤ n*((δ/(32*B))^2/16) ∧ 8*B/δ < n*t ∧
      8*B ≤ n*δ := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (Real.log 4 / ((δ/(32*B))^2/16))),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (8*B/δ/t)),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (8*B/δ)),
      eventually_gt_atTop 0] with n h₁ h₂ h₃ h₄ _
    exact ⟨by exact_mod_cast h₄, ((div_lt_iff₀ (by positivity)).mp h₁).le,
      (div_lt_iff₀ ht).mp h₂, ((div_lt_iff₀ hd).mp h₃).le⟩
  have hnat : Tendsto (fun k : ℕ => m*k) atTop atTop := tendsto_atTop_mono
    (f := id) (fun k => Nat.le_mul_of_pos_left k hm) tendsto_id
  obtain ⟨k,⟨C,hc,hgood⟩,hbig⟩ := (hnat.eventually (hk.and hlarge)).exists
  let n := m*k
  obtain ⟨hn,hsize,hcard,hpen⟩ := hbig (dvd_mul_right _ _)
  obtain ⟨x,hxb,htrace,hrate,hbal,hval⟩ := hx n (by exact_mod_cast hn) (dvd_mul_right _ _)
  have hpos (i : Fin n) := (hxb i).1.le
  have hbounded (i : Fin n) := (hxb i).2
  obtain ⟨hgrowth,hgain⟩ := perturb ht ht' hs x hpos hbounded htrace
  let R := (r+b+η)*Real.log 2
  have hR : R + 2*t ≤ (scale*r+z)/2 := by
    change (r+b+η)*Real.log 2 + 2*t ≤ _
    unfold scale at *
    linarith
  have hF : n*R+n*t ≤ growth x ((1-t)*s) := by
    have hR' := mul_le_mul_of_nonneg_left hR hn.le
    rw [lt_sub_iff_add_lt,lt_div_iff₀ hn] at hval
    unfold growth at *
    linarith
  have hh := finite_converse hn C x hpos hB hbounded
    (mul_pos (by linarith : 0 < 1-t) hs) hd hd' hsize
    (size_small ht hB hd hcard C hc hF) (hgood x a hpos htrace ha hrate)
  rw [mul_add,mul_div_cancel₀ _ hn.ne',← hbal] at hh
  have hη := mul_le_mul_of_nonneg_left he' hn.le
  have hδ := mul_le_mul_of_nonneg_left hg' hn.le
  unfold gain at hδ
  linarith [mul_pos hn hd]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Water -/

/-! ## Tilt -/

open MeasureTheory ProbabilityTheory
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {n : ℕ} {s q h t : ℝ}

/-- Three evaluations of the ordinary exponential moment suffice for
a reverse tail inequality. -/
theorem sandwich {X : (Fin n → ℝ) → ℝ} (hm : Measurable X)
    {F A B T : ℝ} (hh : 0 < h)
    (hz : ∫ x, Real.exp (X x) ∂law n = Real.exp (-F))
    (hmn : ∫ x, Real.exp ((1-h)*X x) ∂law n = Real.exp (-F+A))
    (hpl : ∫ x, Real.exp ((1+h)*X x) ∂law n = Real.exp (-F+B)) :
    (1-Real.exp A-Real.exp (B-h*T))*Real.exp (-F-T) ≤ (law n).real {x | 0 ≤ X x} := by
  let E := {x | 0 ≤ X x}
  have he : MeasurableSet E := measurableSet_le measurable_const hm
  let I := E.indicator (fun _ => Real.exp T)
  have hi : Integrable I (law n) := (integrable_const _).indicator he
  have hint := Integrable.of_integral_ne_zero (hz.trans_ne (Real.exp_pos _).ne')
  have h1 := Integrable.of_integral_ne_zero (hmn.trans_ne (Real.exp_pos _).ne')
  have h2 := (Integrable.of_integral_ne_zero
    (hpl.trans_ne (Real.exp_pos _).ne')).const_mul (Real.exp (-(h*T)))
  have hpt (x : Fin n → ℝ) : Real.exp (X x) ≤
      Real.exp ((1-h)*X x) + Real.exp (-(h*T))*Real.exp ((1+h)*X x) + I x := by
    by_cases hu : 0 ≤ X x
    · rw [show I x = Real.exp T from Set.indicator_of_mem hu _]
      rcases le_total (X x) T with hk|hk
      · exact le_add_of_nonneg_of_le (by positivity) (Real.exp_le_exp.mpr hk)
      · rw [← Real.exp_add]
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity)
          (Real.exp_le_exp.mpr (by nlinarith))) (by positivity)
    · rw [show I x = 0 from Set.indicator_of_notMem hu _,add_zero]
      exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  have hi' : ∫ x, I x ∂law n = (law n).real E * Real.exp T :=
    integral_indicator_const _ he
  have hmain := integral_mono hint ((h1.add h2).add hi) hpt
  rw [hz,integral_add' (h1.add h2) hi,integral_add' h1 h2,hi',hmn,integral_const_mul,hpl,
    ← Real.exp_add,show -(h*T)+(-F+B) = -F+(B-h*T) by ring,
    Real.exp_add,Real.exp_add] at hmain
  rw [Real.exp_sub (-F) T,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
  change _ ≤ (law n).real E * _
  linarith

def frac (s a : ℝ) := s*a/(1+s*a)

def shift (t p w q : ℝ) :=
  -Real.log (1+t*p)+t*(1+t)*(p*w)^2/(q*(1+t*p))

def fluct (a w : Fin n → ℝ) (s q : ℝ) (x : Fin n → ℝ) :=
  s/(2*q)*(weighted a w s - ∑ i, a i*(w i-Real.sqrt q*x i)^2)

theorem frac_mem {a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    0 ≤ frac s a ∧ frac s a < 1 := by
  unfold frac
  exact ⟨by positivity,by rw [div_lt_iff₀ (by positivity)]; linarith⟩

theorem shift_eq {a : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hq : 0 < q) (ht : 0 < 1+t)
    (w : ℝ) :
    (1+t)*(s/(2*q))*(a/(1+s*a)*w^2) -
      Real.log (1+(1+t)*s*a)/2 - (1+t)*s/(2*q)*(a/(1+(1+t)*s*a)*w^2) =
      -Real.log (1+s*a)/2 + shift t (frac s a) w q / 2 := by
  have h1 : 0 < 1+s*a := by positivity
  have h2 : 0 < 1+(1+t)*s*a := by positivity
  unfold shift frac
  rw [show 1+t*(s*a/(1+s*a)) = (1+(1+t)*s*a)/(1+s*a) by field_simp; ring,
    Real.log_div h2.ne' h1.ne']
  field_simp
  ring

theorem fluct_moment (a w : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : 0 < s) (hq : 0 < q) (ht : 0 < 1+t) :
    ∫ x, Real.exp ((1+t)*fluct a w s q x) ∂law n =
      Real.exp (-growth a s+(∑ i, shift t (frac s (a i)) (w i) q)/2) := by
  have hx (x : Fin n → ℝ) : (1+t)*fluct a w s q x =
      (1+t)*(s/(2*q))*weighted a w s +
      (-((1+t)*s/(2*q))*∑ i, a i*(w i-Real.sqrt q*x i)^2) := by unfold fluct; ring
  simp_rw [hx,Real.exp_add]
  rw [integral_const_mul,laplace a w ha hq (mul_pos ht hs),← Real.exp_add,← Real.exp_add]
  congr 1
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => shift_eq (ha i) hs hq ht (w i))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,
    Finset.sum_neg_distrib] at hh
  unfold weighted growth
  linarith

theorem shift_minus {p : ℝ} (hp : 0 ≤ p) (hu : p < 1) (hh : 0 < h)
    (hs : h < 1/100) (hq : 0 < q) (w : ℝ) :
    shift (-h) p w q ≤ h*(1+2*h)*p - h*(1-h)/q*(p*w)^2 := by
  have h1 : 0 < 1+ -h*p := by nlinarith
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h2
  have ha : (1+ -h*p)⁻¹ ≤ h*(1+2*h)*p+1 := by
    rw [inv_le_iff_one_le_mul₀ h1]
    have hh' : 0 ≤ 2*h*p-h*(1+2*h)*p^2 := by
      nlinarith [mul_le_mul_of_nonneg_left (show p^2 ≤ p by nlinarith)
        (by positivity : 0 ≤ h*(1+2*h)),mul_nonneg (by linarith : 0 ≤ 1-2*h) (mul_nonneg hh.le hp)]
    linarith [mul_nonneg hh.le hh']
  have hb : h*(1-h)*(p*w)^2/q ≤ h*(1-h)*(p*w)^2/(q*(1+ -h*p)) := by
    have : 0 < 1-h := by linarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_of_le_one_right hq.le (by nlinarith))
  unfold shift
  rw [show -h*(1+ -h)*(p*w)^2/(q*(1+ -h*p)) = -(h*(1-h)*(p*w)^2/(q*(1+ -h*p))) by ring]
  rw [div_mul_eq_mul_div]
  linarith

theorem shift_plus {p : ℝ} (hp : 0 ≤ p) (hu : p < 1) (hh : 0 < h)
    (hq : 0 < q) (w : ℝ) :
    shift h p w q ≤ -h*(1-h)*p + h*(1+h)/q*(p*w)^2 := by
  have h1 : 0 < 1+h*p := by positivity
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h2
  have ha : (1+h*p)⁻¹ ≤ 1-h*(1-h)*p := by
    rw [inv_le_iff_one_le_mul₀ h1]
    linarith [mul_le_mul_of_nonneg_left (show p^2 ≤ p by nlinarith) (sq_nonneg h),
      mul_nonneg (pow_pos hh 3).le (sq_nonneg p)]
  have hb : h*(1+h)*(p*w)^2/(q*(1+h*p)) ≤ h*(1+h)*(p*w)^2/q :=
    div_le_div_of_nonneg_left (by positivity) hq (le_mul_of_one_le_right hq.le (by nlinarith))
  unfold shift
  rw [div_mul_eq_mul_div]
  linarith


def mass (a : Fin n → ℝ) (s : ℝ) := ∑ i, frac s (a i)
def signal (a w : Fin n → ℝ) (s : ℝ) := ∑ i, (frac s (a i)*w i)^2
def increments (a w : Fin n → ℝ) (s q t : ℝ) :=
  (∑ i, shift t (frac s (a i)) (w i) q)/2

theorem incr_bounds (a w : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : 0 < s) (hq : 0 < q) (hh : 0 < h) (hu : h < 1/100)
    (hl : (1-5*h)*signal a w s ≤ q*mass a s)
    (hr : q*mass a s ≤ (1-4*h)*signal a w s) :
    increments a w s q (-h) ≤ -h^2*mass a s/2 ∧
    increments a w s q h ≤ 4*h^2*n := by
  have hg (i : Fin n) := frac_mem hs (ha i)
  have hv : 0 ≤ signal a w s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hm : mass a s ≤ n := by
    simpa [mass] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hg i).2.le)
  constructor
  · have hb := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      shift_minus (hg i).1 (hg i).2 hh hu hq (w i))
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at hb
    have hp : (1+3*h)*mass a s ≤ (1-h)/q*signal a w s := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hq]
      linarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1+3*h),
        mul_nonneg (sq_nonneg h) hv]
    have hk := mul_le_mul_of_nonneg_left hp hh.le
    simp only [increments,mass,signal,div_eq_mul_inv] at *
    linarith
  · have hb := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      shift_plus (hg i).1 (hg i).2 hh hq (w i))
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hb
    have hp : (1+h)/q*signal a w s ≤ (1+7*h)*mass a s := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hq]
      linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+7*h),
        mul_nonneg (by nlinarith : 0 ≤ h-35*h^2) hv]
    have hk := mul_le_mul_of_nonneg_left hp hh.le
    have ht := mul_le_mul_of_nonneg_left hm (sq_nonneg h)
    simp only [increments,mass,signal,div_eq_mul_inv] at *
    linarith

theorem hit (a w : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : 0 < s) (hq : 0 < q) (hh : 0 < h) (hu : h < 1/100)
    (hl : (1-5*h)*signal a w s ≤ q*mass a s)
    (hr : q*mass a s ≤ (1-4*h)*signal a w s) :
    (1-Real.exp (-h^2*mass a s/2)-Real.exp (-28*h^2*n))*
      Real.exp (-growth a s-32*h*n) ≤
      (law n).real {x | (∑ i, a i*(w i-Real.sqrt q*x i)^2) ≤ weighted a w s} := by
  have hz : ∫ x, Real.exp (fluct a w s q x) ∂law n = Real.exp (-growth a s) := by
    simpa [shift] using fluct_moment a w ha hs hq (t:=0) (by norm_num)
  have hm : ∫ x, Real.exp ((1-h)*fluct a w s q x) ∂law n =
      Real.exp (-growth a s+increments a w s q (-h)) := by
    rw [sub_eq_add_neg]
    exact fluct_moment a w ha hs hq (by linarith)
  have hp := fluct_moment a w ha hs hq (t:=h) (by positivity)
  have hX : Measurable (fluct a w s q) := by unfold fluct; fun_prop
  have hk := sandwich (T:=32*h*n) hX hh hz hm hp
  have he : {x | 0 ≤ fluct a w s q x} =
      {x | (∑ i, a i*(w i-Real.sqrt q*x i)^2) ≤ weighted a w s} := by
    ext x
    simp only [Set.mem_ofPred_eq,fluct,mul_nonneg_iff_of_pos_left (by positivity : 0 < s/(2*q)),
      sub_nonneg]
  rw [he] at hk
  apply le_trans _ hk
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  obtain ⟨hm',hp'⟩ := incr_bounds a w ha hs hq hh hu hl hr
  apply sub_le_sub (sub_le_sub_left (Real.exp_le_exp.mpr hm') _)
  rw [Real.exp_le_exp]
  unfold increments at hp'
  linarith


def variance (K : ℝ) (n m : ℕ) := Real.exp (-3*K*n)*(1+1/(n:ℝ))^m

theorem variance_pos (K : ℝ) (n m : ℕ) : 0 < variance K n m := by
  unfold variance; positivity

theorem variance_index {K : ℝ} (hk : 5 ≤ K) (hn : 1 ≤ (n:ℝ)) {m : ℕ}
    (hm : variance K n m ≤ 2*n^2) : (m:ℝ) ≤ 10*K*n^2 := by
  have hp : 0 < (n:ℝ) := by linarith
  have hl : 1/(2*n) ≤ Real.log (1+1/(n:ℝ)) := by
    have hh := Real.lt_log_one_add_of_pos (by positivity : 0 < 1/(n:ℝ))
    apply le_trans _ hh.le
    field_simp
    linarith
  have he := Real.log_le_log (variance_pos K n m) hm
  rw [variance,Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow] at he
  norm_num only [Nat.cast_ofNat] at he
  have hu : (m:ℝ)*(1/(2*n)) ≤ 5*K*n := by
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) m),
      Real.log_le_sub_one_of_pos hp, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      mul_le_mul_of_nonneg_right hk hp.le]
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at hu
  linarith

theorem variance_select {K v : ℝ} (hn : 0 < (n:ℝ)) (hh : 1/n ≤ h)
    (hu : h < 1/100) (hv : 2*Real.exp (-3*K*n) ≤ v) :
    ∃ m, (1-5*h)*v ≤ variance K n m ∧ variance K n m ≤ (1-4*h)*v := by
  let x := (1-4*h)*v
  have hp : 0 < v := lt_of_lt_of_le (by positivity) hv
  have ha : 0 < 1-5*h := by linarith
  have hb : 0 < 1-4*h := by linarith
  have h0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hx : Real.exp (-3*K*n) ≤ x := by unfold x; nlinarith
  have hy : 1 < 1+1/(n:ℝ) := by linarith [show 0 < 1/(n:ℝ) by positivity]
  have ht : ∃ m, x < variance K n m := by
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (x / Real.exp (-3*K*n)) hy
    exact ⟨m,by rw [variance,mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hm⟩
  classical
  let m := Nat.find ht
  have hm : x < variance K n m := Nat.find_spec ht
  have hm0 : m ≠ 0 := by
    intro h
    rw [h,variance,pow_zero,mul_one] at hm
    linarith
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hprev : variance K n j ≤ x := le_of_not_gt (Nat.find_min ht (by change j < m; omega))
  refine ⟨j,?_,hprev⟩
  rw [hj,variance,pow_succ,← mul_assoc] at hm
  change x < variance K n j*(1+1/(n:ℝ)) at hm
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+1/(n:ℝ))
  apply le_trans _ hm.le
  change _ ≤ (1-4*h)*v
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg h0.le (show 0 ≤ 1/(n:ℝ) by positivity)]) hp.le


theorem signal_small (a w : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : 0 < s) (hw : radiusSq w ≤ (n:ℝ)^2) :
    signal a w s ≤ n^2*mass a s := by
  unfold signal mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi : (w i)^2 ≤ (n:ℝ)^2 :=
    (Finset.single_le_sum (f:=fun j => (w j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hw
  obtain ⟨hl,hu⟩ := frac_mem hs (ha i)
  rw [mul_pow,mul_comm ((n:ℝ)^2)]
  exact mul_le_mul (by nlinarith) hi (sq_nonneg _) hl

theorem origin_bound (a w : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, a i ≤ n) (hs : 0 < s) :
    (∑ i, a i*(w i)^2) ≤ weighted a w s+(n+1/s)*signal a w s := by
  unfold weighted signal
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hp := ha i
  have hi : 0 < 1+s*a i := by positivity
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_right
    (add_le_add_left (hb i) (1/s)) (sq_nonneg _)) _)
  unfold frac
  field_simp
  exact le_of_eq (by ring)

theorem atom_cover {K : ℝ} (a w : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, a i ≤ n) (hs : 0 < s) (hw : radiusSq w ≤ (n:ℝ)^2)
    (hm : 0 < mass a s) (hn : 1 ≤ (n:ℝ)) (hh : 1/n ≤ h) (hu : h < 1/100) :
    (∑ i, a i*(w i)^2) ≤ weighted a w s+(n+1/s)*(2*Real.exp (-3*K*n)*n) ∨
    ∃ m, variance K n m ≤ 2*n^2 ∧
      (1-Real.exp (-h^2*mass a s/2)-Real.exp (-28*h^2*n))*Real.exp (-growth a s-32*h*n) ≤
      (law n).real {x | (∑ i, a i*(w i-Real.sqrt (variance K n m)*x i)^2) ≤ weighted a w s} := by
  have hp : 0 < (n:ℝ) := by linarith
  have he : 0 < h := lt_of_lt_of_le (by positivity) hh
  let v := signal a w s / mass a s
  rcases le_total v (2*Real.exp (-3*K*n)) with h|h
  · left
    apply (origin_bound a w ha hb hs).trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hm' : mass a s ≤ n := by
      simpa [mass] using Finset.sum_le_sum (s:=Finset.univ)
        (fun i _ => (frac_mem hs (ha i)).2.le)
    exact ((div_le_iff₀ hm).mp h).trans (mul_le_mul_of_nonneg_left hm' (by positivity))
  · right
    obtain ⟨m,hl,hr⟩ := variance_select hp hh hu h
    have hv : v ≤ n^2 := (div_le_iff₀ hm).mpr (signal_small a w ha hs hw)
    have hv' : 0 < v := lt_of_lt_of_le (by positivity) h
    refine ⟨m,hr.trans (by nlinarith),hit a w ha hs (variance_pos K n m) he hu ?_ ?_⟩
    · unfold v at hl
      rw [← mul_div_assoc,div_le_iff₀ hm] at hl
      exact hl
    · unfold v at hr
      rw [← mul_div_assoc,le_div_iff₀ hm] at hr
      exact hr

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Water -/

open Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {n : ℕ} {x : Fin n → ℝ} {L a s : ℝ}

def water (x : Fin n → ℝ) (a : ℝ) := (∑ i, min (x i) a)/n
def distortion (x : Fin n → ℝ) (s : ℝ) := (∑ i, x i/(1+s*x i))/n

structure Oracle (x : Fin n → ℝ) (a L : ℝ) : Prop where
  dim : 0 < (n:ℝ)
  pos : 0 < a
  budget : 0 < L
  nonneg : ∀ i, 0 ≤ x i
  trace : (∑ i, x i) = n
  rate : (∑ i, atomRate a (x i))/n = L

theorem rate_nonneg (ha : 0 < a) (u : ℝ) : 0 ≤ atomRate a u := by
  unfold atomRate
  split
  · exact le_rfl
  · exact Real.log_nonneg ((one_le_div ha).mpr (by linarith))

theorem water_atom {u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hl : 0 < L) :
    min u a ≤ u*Real.exp (-L) + a*(L-atomRate a u) ∧
    min u a = u*Real.exp (-atomRate a u) := by
  rcases le_total u a with h|h
  · simp only [atomRate,h,↓reduceIte,min_eq_left,neg_zero,Real.exp_zero,mul_one,sub_zero,and_true]
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-L)) hu,
      mul_le_mul_of_nonneg_right h hl.le]
  have hp := ha.trans_le h
  have hr : atomRate a u = Real.log (u/a) := by
    unfold atomRate
    split
    · rw [le_antisymm (by assumption) h,div_self ha.ne',Real.log_one]
    · rfl
  rw [hr,min_eq_right h]
  constructor
  · have hh := Real.add_one_le_exp (Real.log (u/a)-L)
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by positivity)] at hh
    have he := mul_le_mul_of_nonneg_left hh ha.le
    rw [← mul_assoc,mul_div_cancel₀ _ ha.ne'] at he
    linarith
  · rw [Real.exp_neg,Real.exp_log (by positivity)]
    field_simp

variable (ho : Oracle x a L)
include ho

theorem Oracle.max (i : Fin n) : x i ≤ n :=
  (Finset.single_le_sum (f:=x) (fun i _ => ho.nonneg i) (Finset.mem_univ i)).trans ho.trace.le

theorem Oracle.exists_pos : ∃ i, 0 < x i := by
  by_contra! h
  have hh := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => h i)
  rw [ho.trace] at hh
  exact ho.dim.not_ge hh

theorem Oracle.bounds : Real.exp (-((n:ℝ)*L)) ≤ water x a ∧ water x a ≤ Real.exp (-L) := by
  have hn := ho.dim
  have hf (i : Fin n) := water_atom ho.pos (ho.nonneg i) ho.budget
  have hr := (div_eq_iff hn.ne').mp ho.rate
  constructor
  · rw [water,le_div_iff₀ hn,mul_comm]
    calc
      _ = ∑ i, x i * Real.exp (-(n*L)) := by rw [← Finset.sum_mul,ho.trace]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [(hf i).2]
        apply mul_le_mul_of_nonneg_left _ (ho.nonneg i)
        rw [Real.exp_le_exp,neg_le_neg_iff,mul_comm,← hr]
        exact Finset.single_le_sum (f:=fun j => atomRate a (x j))
          (fun j _ => rate_nonneg ho.pos _) (Finset.mem_univ _)
  · rw [water,div_le_iff₀ hn]
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hf i).1)
    rw [Finset.sum_add_distrib,← Finset.sum_mul,ho.trace,← Finset.mul_sum,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hr] at hh
    linarith

theorem Oracle.matching : ∃ t : ℝ, 0 < t ∧ distortion x t = water x a := by
  have hn := ho.dim
  have ht := (Real.exp_pos _).trans_le ho.bounds.1
  have hl : water x a < 1 := ho.bounds.2.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ho.budget))
  let t := 1/water x a
  have hp : 0 < t := by unfold t; positivity
  have hd {s : ℝ} (hs : 0 ≤ s) (i : Fin n) : 0 < 1+s*x i := by have := ho.nonneg i; positivity
  have hc : ContinuousOn (distortion x) (Icc 0 t) := by
    intro y hy
    exact (show ContinuousAt (distortion x) y by
      unfold distortion
      fun_prop (disch := first | exact (hd hy.1 _).ne' | exact hn.ne')).continuousWithinAt
  have hz : distortion x 0 = 1 := by simp [distortion,ho.trace,hn.ne']
  have he : distortion x t ≤ water x a := by
    rw [distortion,div_le_iff₀ hn]
    calc
      _ ≤ ∑ _ : Fin n, water x a := by
        apply Finset.sum_le_sum
        intro i _
        rw [div_le_iff₀ (hd hp.le i),mul_add,← mul_assoc,show water x a * t = 1 by unfold t; field_simp]
        linarith
      _ = _ := by simp [mul_comm]
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hp.le hc
    (show water x a ∈ Icc (distortion x t) (distortion x 0) from ⟨he,hl.le.trans hz.ge⟩)
  exact ⟨u,lt_of_le_of_ne hu.1 (by intro h; rw [← h,hz] at he; linarith),he⟩

theorem Oracle.low (hs : 0 < s) (hm : distortion x s = water x a) :
    s*a < 1 := by
  by_contra! h
  have hpt (i : Fin n) : x i/(1+s*x i) ≤ min (x i) a ∧ x i/(1+s*x i) < a := by
    have hi := ho.nonneg i
    have hp : 0 < 1+s*x i := by positivity
    have hlt : x i/(1+s*x i) < a := by
      rw [div_lt_iff₀ hp]
      linarith [ho.pos,mul_le_mul_of_nonneg_right h hi]
    exact ⟨le_min (div_le_self hi (by nlinarith)) hlt.le,hlt⟩
  obtain ⟨i,hi⟩ := ho.exists_pos
  have hk : x i/(1+s*x i) < min (x i) a :=
    lt_min (div_lt_self hi (by nlinarith)) (hpt i).2
  have hh := Finset.sum_lt_sum (s:=Finset.univ) (fun j _ => (hpt j).1)
    ⟨i,Finset.mem_univ _,hk⟩
  exact (div_lt_div_of_pos_right hh ho.dim).ne hm

theorem Oracle.variational (hs : 0 < s) (hm : distortion x s = water x a) :
    growth x s ≤ n*(L+optimum L)/2 := by
  have hn := ho.dim
  have ht := ho.pos
  have hl := ho.low hs hm
  have hv : (∑ i, Real.log (1+s*x i))/n-L ∈ values L := by
    refine ⟨n,s*a,fun _ => 1/n,fun i => s*x i,by positivity,hl,fun _ => by positivity,
      fun i => mul_nonneg hs.le (ho.nonneg i),?_,?_,?_,?_⟩
    · simp [hn.ne']
    · have he := (div_left_inj₀ hn.ne').mp hm
      have hh (i : Fin n) : slack (s*a) (s*x i) = s*(x i/(1+s*x i)-min (x i) a) := by
        rw [slack,mul_sub,mul_div_assoc,mul_min_of_nonneg _ _ hs.le]
      simp only [hh,← Finset.mul_sum,Finset.sum_sub_distrib,he,sub_self,mul_zero]
    · have hh (i : Fin n) : atomRate (s*a) (s*x i) = atomRate a (x i) := by
        simp only [atomRate,mul_le_mul_iff_right₀ hs,mul_div_mul_left _ _ hs.ne']
      simp only [hh,one_div,inv_mul_eq_div]
      rw [← Finset.sum_div,ho.rate]
    · rw [← Finset.mul_sum,one_div,inv_mul_eq_div]
  obtain ⟨e,y,_,_,_,hmax⟩ := all_rates ho.budget
  have hh : (∑ i, Real.log (1+s*x i))/n-L ≤ optimum L :=
    (hmax.2 hv).trans hmax.csSup_eq.ge
  rw [sub_le_iff_le_add,div_le_iff₀ hn] at hh
  unfold growth
  linarith


theorem Oracle.mass_bound (hs : 0 < s) (hm : distortion x s ≤ water x a) :
    1-Real.exp (-L) ≤ mass x s ∧ 1-Real.exp (-L) ≤ s*n := by
  have hn := ho.dim
  have hh := hm.trans ho.bounds.2
  rw [distortion,div_le_iff₀ hn] at hh
  have hi (i : Fin n) : x i-x i/(1+s*x i) ≤ n*frac s (x i) := by
    have hp := ho.nonneg i
    rw [show x i-x i/(1+s*x i) = x i*frac s (x i) by unfold frac; field_simp; ring]
    exact mul_le_mul_of_nonneg_right (ho.max i) (frac_mem hs hp).1
  have hk := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_sub_distrib,ho.trace,← Finset.mul_sum] at hk
  have ha : 1-Real.exp (-L) ≤ mass x s := by
    apply le_of_mul_le_mul_left _ hn
    unfold mass
    linarith
  refine ⟨ha,ha.trans ?_⟩
  unfold mass
  calc
    _ ≤ ∑ i, s*x i := by
      apply Finset.sum_le_sum
      intro i _
      have hp := mul_nonneg hs.le (ho.nonneg i)
      exact div_le_self hp (by linarith)
    _ = _ := by rw [← Finset.mul_sum,ho.trace]

theorem Oracle.inflate {e : ℝ} (he : 0 < e) (hu : e < 1)
    (hs : 0 < s) (hm : distortion x s = water x a) :
    let t := (1+e)*s
    growth x t ≤ n*(L+optimum L+e)/2 ∧
    distortion x t + e*(1-Real.exp (-L))/(2*n)*Real.exp (-2*L*n) ≤ water x a := by
  let t := (1+e)*s
  have hn := ho.dim
  have ht : 0 < t := by unfold t; positivity
  have h₁ (i : Fin n) : 0 < 1+s*x i := by have := ho.nonneg i; positivity
  have h₂ (i : Fin n) : 0 < 1+t*x i := by have := ho.nonneg i; positivity
  have h₃ (i : Fin n) : 1+t*x i ≤ (1+e)*(1+s*x i) := by unfold t; linarith
  constructor
  · have hi (i : Fin n) : Real.log (1+t*x i)-Real.log (1+s*x i) ≤ e := by
      rw [← Real.log_div (h₂ i).ne' (h₁ i).ne']
      apply (Real.log_le_sub_one_of_pos (div_pos (h₂ i) (h₁ i))).trans
      linarith [(div_le_iff₀ (h₁ i)).mpr (h₃ i)]
    have hk := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hk
    have hv := ho.variational hs hm
    change growth x t ≤ _
    unfold growth at *
    linarith
  · let D := water x a
    let p (i : Fin n) := x i/(1+s*x i)
    have hi (i : Fin n) : e*s/2*(2*D*p i-D^2) ≤ p i-x i/(1+t*x i) := by
      have ha := h₁ i
      have hb := h₂ i
      have hc : 1+t*x i ≤ 2*(1+s*x i) := by nlinarith [h₃ i]
      calc
        _ ≤ e*s/2*(p i)^2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p i-D)]) (by positivity)
        _ = (e*s*(x i)^2)/((1+s*x i)*(2*(1+s*x i))) := by unfold p; field_simp
        _ ≤ (e*s*(x i)^2)/((1+s*x i)*(1+t*x i)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hc ha.le)
        _ = _ := by
          unfold p
          rw [div_sub_div _ _ ha.ne' hb.ne']
          unfold t
          ring
    have hk := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
    have hp : (∑ i, p i) = D*n := (div_eq_iff hn.ne').mp hm
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_sub_distrib,hp] at hk
    have hb : distortion x t + e*s/2*D^2 ≤ D := by
      unfold distortion
      rw [← le_sub_iff_add_le,div_le_iff₀ hn]
      linarith
    have hd : Real.exp (-2*L*n) ≤ D^2 := by
      rw [show -2*L*n = -(n*L) + -(n*L) by ring,Real.exp_add,← sq]
      exact pow_le_pow_left₀ (Real.exp_pos _).le ho.bounds.1 _
    have hf : e*(1-Real.exp (-L))/(2*n) ≤ e*s/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (ho.mass_bound hs hm.le).2 he.le]
    exact (add_le_add_right (mul_le_mul hf hd (Real.exp_pos _).le (by positivity)) _).trans hb


def margin (L e : ℝ) (n : ℕ) :=
  e*(1-Real.exp (-L))/(2*n)*Real.exp (-2*L*n)

theorem Oracle.inflated {e : ℝ} (he : 0 < e) (hu : e < 1) :
    ∃ t, 0 < t ∧ growth x t ≤ n*(L+optimum L+e)/2 ∧
      distortion x t+margin L e n ≤ water x a ∧
      1-Real.exp (-L) ≤ mass x t ∧ 1-Real.exp (-L) ≤ t*n := by
  obtain ⟨s,hs,hmatch⟩ := ho.matching
  have hi := ho.inflate he hu hs hmatch
  have hL := ho.budget
  have hp : 0 < 1-Real.exp (-L) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hn := ho.dim
  have ht : 0 < (1+e)*s := by positivity
  exact ⟨_,ht,hi.1,hi.2,ho.mass_bound ht ((le_add_of_nonneg_right
    (by positivity : 0 ≤ e*(1-Real.exp (-L))/(2*n)*Real.exp (-2*L*n))).trans hi.2)⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
