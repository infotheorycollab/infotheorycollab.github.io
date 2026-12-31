module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Pivot
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Star
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
noncomputable section

/-! ## Spiked -/

/-! ## Spiked -/

open MeasureTheory
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike
open Stage.Pivot
variable {n B : ℕ} {a u : Vec n}

def cost (u w : Vec n) := (radiusSq w+(n-2)*(lin u w)^2)/(2*(n-1))
def denom (u a : Vec n) := 1+(n-2)*(lin u a)^2
def tilt (u a : Vec n) := move ((n-2)*lin u a) u a
def best (u a w : Vec n) := cost u w - (lin (tilt u a) w)^2/(2*(n-1)*denom u a)
def curve (n c : ℝ) := 1/2+(1-c^2)/(2*(1+(n-2)*c^2))*(1-1/(n-1))

theorem square_nonneg (x : Vec n) : 0 ≤ radiusSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem penalty_nonneg (hn : 2 ≤ (n:ℝ)) (u w : Vec n) : 0 ≤ cost u w := by
  have hh : 0 ≤ (n:ℝ)-2 := by linarith
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hu := square_nonneg w
  unfold cost;positivity

theorem denom_pos (hn : 2 ≤ (n:ℝ)) (u a : Vec n) : 0 < denom u a := by
  have hh : 0 ≤ (n:ℝ)-2 := by linarith
  unfold denom;positivity

theorem tilt_eval (u a w : Vec n) :
    lin (tilt u a) w = lin a w + ((n:ℝ)-2)*lin u a*lin u w := by
  simp [tilt,move,lin,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem move_square (a w : Vec n) (s : ℝ) :
    radiusSq (move s a w) = radiusSq w+2*s*lin a w+s^2*radiusSq a := by
  unfold radiusSq move lin
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem tilt_square (hu : radiusSq u = 1) (ha : radiusSq a = 1) :
    radiusSq (tilt u a) = 1+(n:ℝ)*(n-2)*(lin u a)^2 := by
  rw [tilt,move_square,hu,ha]
  ring

theorem complete (hn : 2 ≤ (n:ℝ)) (u : Vec n) (ha : radiusSq a = 1) (w : Vec n) (s : ℝ) :
    cost u (move (-s) a w) =
      best u a w + denom u a*(s-lin (tilt u a) w/denom u a)^2/(2*(n-1)) := by
  have hd := denom_pos hn u a
  have hp : 0 < (n:ℝ)-1 := by linarith
  rw [best,cost,cost,move_square,ha,lin_move,tilt_eval]
  field_simp
  unfold denom
  ring

theorem minimum (hn : 2 ≤ (n:ℝ)) (u : Vec n) (ha : radiusSq a = 1) (w : Vec n) :
    IsLeast (Set.range fun s => cost u (move (-s) a w)) (best u a w) := by
  have hd := denom_pos hn u a
  have hp : 0 < (n:ℝ)-1 := by linarith
  constructor
  · exact ⟨lin (tilt u a) w/denom u a,by dsimp;rw [complete hn u ha];simp⟩
  rintro _ ⟨s,rfl⟩
  dsimp
  rw [complete hn u ha]
  exact le_add_of_nonneg_right (by positivity)

theorem unit_second (a : Vec n) : Integrable (fun w => lin a w ^ 2) (law n) := by
  simpa using second_square_integrable a 0

theorem radial_second (n : ℕ) :
    Integrable radiusSq (law n) ∧ (∫ w, radiusSq w ∂law n) = n := by
  let t (i : Fin n) : Vec n := Pi.single i 1
  have hh (i : Fin n) : (fun w : Vec n => w i^2) = (fun w => lin (t i) w^2) := by
    ext w; simp [lin,t,Pi.single_apply]
  have hi (i : Fin n) : Integrable (fun w : Vec n => w i^2) (law n) := by
    rw [hh]; exact unit_second _
  have hu (i : Fin n) : (∫ w : Vec n, w i^2 ∂law n) = 1 := by
    simpa [lin,t,Pi.single_apply,radiusSq,ite_pow] using lin_second (t i)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [show (∫ w, radiusSq w ∂law n) = ∑ i, ∫ w, w i^2 ∂law n from
      integral_finsetSum _ (fun i _ => hi i)]
  simp [hu]

theorem mean_cost (hn : 2 ≤ (n:ℝ)) (hu : radiusSq u = 1) :
    Integrable (cost u) (law n) ∧ (∫ w, cost u w ∂law n) = 1 := by
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hi := (unit_second u).const_mul ((n:ℝ)-2)
  have hh := radial_second n
  refine ⟨(hh.1.add hi).div_const _,?_⟩
  unfold cost
  rw [integral_div,integral_add hh.1 hi,integral_const_mul,lin_second,hu,hh.2]
  field_simp;ring

theorem fixed (hn : 2 ≤ (n:ℝ)) (hu : radiusSq u = 1) (ha : radiusSq a = 1) :
    Integrable (best u a) (law n) ∧
      (∫ w, best u a w ∂law n) = curve n |lin u a| := by
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hd := denom_pos hn u a
  have hi := (unit_second (tilt u a)).div_const (2*(n-1)*denom u a)
  have hh := mean_cost hn hu
  refine ⟨hh.1.sub hi,?_⟩
  unfold best
  rw [integral_sub hh.1 hi,integral_div,lin_second,tilt_square hu ha,hh.2,curve,sq_abs]
  change _ = 1/2+(1-(lin u a)^2)/(2*denom u a)*(1-1/(n-1))
  field_simp
  unfold denom
  ring

theorem curve_anti {n x y : ℝ} (hn : 2 ≤ n) (hx : 0 ≤ x) (hxy : x ≤ y) :
    curve n y ≤ curve n x := by
  have hp : 0 < n-1 := by linarith
  have he : 0 ≤ n-2 := by linarith
  have ht : 0 ≤ 1-1/(n-1) := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  unfold curve
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ ht
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_nonneg hp.le (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 2))]

variable [NeZero B] {A : Fin B → Vec n}
def gamma (u : Vec n) (A : Fin B → Vec n) :=
  Finset.univ.sup' Finset.univ_nonempty fun j => |lin u (A j)|

theorem coherence (u : Vec n) (A : Fin B → Vec n) :
    (∀ j, |lin u (A j)| ≤ gamma u A) ∧ ∃ j, gamma u A = |lin u (A j)| := by
  refine ⟨fun j => Finset.le_sup' (f:=fun j => |lin u (A j)|) (Finset.mem_univ j),?_⟩
  obtain ⟨j,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j => |lin u (A j)|)
  exact ⟨j,h⟩

theorem fixed_optimum (hn : 2 ≤ (n:ℝ)) (hu : radiusSq u = 1) (ha : ∀ j, radiusSq (A j) = 1) :
    IsLeast (Set.range fun j => ∫ w, best u (A j) w ∂law n) (curve n (gamma u A)) := by
  obtain ⟨hh,j,hj⟩ := coherence u A
  constructor
  · exact ⟨j,by dsimp;rw [(fixed hn hu (ha j)).2,hj]⟩
  rintro _ ⟨i,rfl⟩
  dsimp
  rw [(fixed hn hu (ha i)).2]
  exact curve_anti hn (abs_nonneg _) (hh i)

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike

/-! ## Adaptive -/

open MeasureTheory ProbabilityTheory Real
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike
open Stage.Pivot
variable {n B : ℕ} {a u : Vec n} {t : ℝ}

theorem moment (ha : radiusSq a = 1) :
    ∫ w, Real.exp ((lin a w)^2/4) ∂law n = Real.exp (Real.log 2/2) := by
  have hh : (law n).map (lin a) = gaussianReal 0 1 := by
    change (iid (Fin n)).map (lin a) = _
    rw [projected,show (∑ i, a i^2) = 1 from ha,Real.toNNReal_one]
  have hm : Measurable (lin a) := by unfold lin;fun_prop
  rw [← integral_map hm.aemeasurable (show AEStronglyMeasurable
    (fun x : ℝ => Real.exp (x^2/4)) ((law n).map (lin a)) by fun_prop),hh]
  have h := tilted (a := -1/2) (by norm_num) 0
  rw [show exponent (-1/2) 0 = Real.log 2 / 2 by
    rw [exponent,show (1:ℝ)+ -1/2 = 2⁻¹ by norm_num,Real.log_inv];ring] at h
  simp_rw [show ∀ x : ℝ, -(-1/2)*(0-x)^2/2 = x^2/4 by intro;ring] at h
  exact h

theorem majorize (hn : 2 ≤ (n:ℝ)) (ht : 0 < t) (u a w : Vec n) :
    cost u w - best u a w ≤ (1+t)*(1-curve n |lin u a|)*(lin u w)^2+
      (1+1/t)*(lin a w)^2/(2*(n-1)) := by
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hd := denom_pos hn u a
  let c := ((n:ℝ)-2)*lin u a
  have hh : 1-curve n |lin u a| = (c^2+(2*denom u a-1))/(2*(n-1)*denom u a) := by
    rw [curve,sq_abs]
    change 1-(1/2+(1-(lin u a)^2)/(2*denom u a)*(1-1/(n-1))) = _
    field_simp
    unfold denom c
    ring
  have hd' : 1 ≤ denom u a := by
    unfold denom;linarith [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg (lin u a))]
  rw [best,sub_sub_cancel,tilt_eval,hh]
  change (lin a w+c*lin u w)^2/_ ≤ _
  have hg : (lin a w+c*lin u w)^2 ≤
      (1+t)*(c^2+(2*denom u a-1))*(lin u w)^2+(1+1/t)*(lin a w)^2*denom u a := by
    have hl : (lin a w+c*lin u w)^2 ≤
        (1+t)*c^2*(lin u w)^2+(1+1/t)*(lin a w)^2 := by
      field_simp
      linarith [sq_nonneg (lin a w-t*c*lin u w)]
    refine hl.trans (add_le_add ?_ (le_mul_of_one_le_right (by positivity) hd'))
    gcongr;linarith
  field_simp at hg ⊢
  linarith

variable [NeZero B] {A : Fin B → Vec n}

def cap (A : Fin B → Vec n) (w : Vec n) :=
  4 * (Real.log B + (∑ j, Real.exp ((lin (A j) w)^2/4))/B)

theorem cap_ge (A : Fin B → Vec n) (w : Vec n) (i : Fin B) :
    (lin (A i) w)^2 ≤ cap A w := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
  have hh := Real.add_one_le_exp ((lin (A i) w)^2/4-Real.log B)
  rw [Real.exp_sub,Real.exp_log hb] at hh
  have ht := Finset.single_le_sum (f:=fun j => Real.exp ((lin (A j) w)^2/4))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  unfold cap
  linarith [div_le_div_of_nonneg_right ht hb.le]

theorem mean_cap (ha : ∀ i, radiusSq (A i) = 1) :
    Integrable (cap A) (law n) ∧ (∫ w, cap A w ∂law n) ≤ 4*(Real.log B+2) := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
  have hi (i : Fin B) (_ : i ∈ Finset.univ) :
      Integrable (fun w => Real.exp ((lin (A i) w)^2/4)) (law n) :=
    Integrable.of_integral_ne_zero ((moment (ha i)).trans_ne (Real.exp_pos _).ne')
  have hv := (integrable_finsetSum _ hi).div_const (B:ℝ)
  refine ⟨((integrable_const _).add hv).const_mul _,?_⟩
  unfold cap
  rw [integral_const_mul,integral_add (integrable_const _) hv,integral_div,
    integral_finsetSum _ hi]
  have hh (i : Fin B) := moment (ha i)
  simp only [hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ hb.ne',integral_const,probReal_univ,one_smul]
  have hl : Real.exp (Real.log 2/2) ≤ 2 :=
    (Real.exp_le_exp.mpr (by linarith [Real.log_pos (by norm_num : (1:ℝ)<2)] : Real.log 2/2 ≤ Real.log 2)).trans_eq
      (Real.exp_log (by norm_num))
  linarith

def adaptive (u : Vec n) (A : Fin B → Vec n) (w : Vec n) :=
  Finset.univ.inf' Finset.univ_nonempty fun i => best u (A i) w

theorem attained (u : Vec n) (A : Fin B → Vec n) (w : Vec n) :
    IsLeast (Set.range fun i => best u (A i) w) (adaptive u A w) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => best u (A i) w)
  refine ⟨⟨i,hi.symm⟩,?_⟩
  rintro _ ⟨j,rfl⟩
  exact Finset.inf'_le _ (Finset.mem_univ j)

theorem nonnegative (hn : 2 ≤ (n:ℝ)) (u : Vec n) (ha : radiusSq a = 1) (w : Vec n) :
    0 ≤ best u a w := by
  obtain ⟨s,hs⟩ := (minimum hn u ha w).1
  exact (penalty_nonneg hn u _).trans_eq hs

theorem adaptive_int (hn : 2 ≤ (n:ℝ)) (hu : radiusSq u = 1)
    (ha : ∀ i, radiusSq (A i) = 1) : Integrable (adaptive u A) (law n) := by
  have hc : Continuous (adaptive u A) := by
    exact Continuous.finset_inf'_apply (f:=fun i => best u (A i)) Finset.univ_nonempty
      fun _ _ => by unfold best cost radiusSq lin; fun_prop
  refine (fixed hn hu (ha 0)).1.mono' hc.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  obtain ⟨i,hi⟩ := (attained u A w).1
  rw [Real.norm_eq_abs,abs_of_nonneg ((nonnegative hn u (ha i) w).trans_eq hi)]
  exact (attained u A w).2 ⟨0,rfl⟩

theorem adaptive_gap (hn : 2 ≤ (n:ℝ)) (hu : radiusSq u = 1)
    (ha : ∀ i, radiusSq (A i) = 1) (ht : 0 < t) :
    0 ≤ curve n (gamma u A) - (∫ w, adaptive u A w ∂law n) ∧
    curve n (gamma u A) - (∫ w, adaptive u A w ∂law n) ≤
      t+(1+1/t)*4*(Real.log B+2)/(2*(n-1)) := by
  obtain ⟨hh,j,hj⟩ := coherence u A
  have hf := (fixed hn hu (ha j)).2
  rw [← hj] at hf
  have hl : 0 ≤ curve n (gamma u A) := (integral_nonneg (nonnegative hn u (ha j))).trans_eq hf
  have hi := adaptive_int hn hu ha
  constructor
  · exact sub_nonneg.mpr ((integral_mono hi (fixed hn hu (ha j)).1
      (fun w => (attained u A w).2 ⟨j,rfl⟩)).trans_eq hf)
  have hp : 0 < (n:ℝ)-1 := by linarith
  let d := (1+t)*(1-curve n (gamma u A))
  let q := (1+1/t)/(2*(n-1))
  have hw (w : Vec n) : cost u w - adaptive u A w ≤ d*(lin u w)^2+q*cap A w := by
    obtain ⟨i,hi⟩ := (attained u A w).1
    rw [← hi]
    refine (majorize hn ht u (A i) w).trans (add_le_add ?_ ?_)
    · unfold d
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (curve_anti hn (abs_nonneg _) (hh i)) _) (by positivity)) (sq_nonneg _)
    unfold q
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (cap_ge _ _ _) (by positivity))
      (by positivity)
  have hm := mean_cost hn hu
  have hc := mean_cap ha
  have hx := integral_mono (hm.1.sub hi) (((unit_second u).const_mul d).add (hc.1.const_mul q)) hw
  simp only [Pi.sub_apply,Pi.add_apply,integral_sub hm.1 hi,integral_add
    ((unit_second u).const_mul d) (hc.1.const_mul q),integral_const_mul,hm.2,lin_second,hu] at hx
  have hq := mul_le_mul_of_nonneg_left hc.2 (show 0 ≤ q by unfold q; positivity)
  unfold d q at *
  linarith [mul_nonneg ht.le hl, show (1+1/t)/(2*(n-1))*(4*(Real.log B+2)) =
    (1+1/t)*4*(Real.log B+2)/(2*(n-1)) by ring]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike

/-! ## Barrier -/

open MeasureTheory Real
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike
open Stage.Pivot
variable {n B : ℕ} [NeZero B] {A : Fin B → Vec n} {u : Vec n}

theorem root_gap (hn : 2 ≤ (n:ℝ)) (hu : radiusSq u = 1)
    (ha : ∀ i, radiusSq (A i) = 1) :
    curve n (gamma u A) - (∫ w, adaptive u A w ∂law n) ≤ 15*Real.sqrt (Real.log B/n) := by
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hp' : 0 < (n:ℝ) := by linarith
  by_cases hb : B = 1
  · subst B
    have hh (w : Vec n) : adaptive u A w = best u (A 0) w := by
      obtain ⟨j,hj⟩ := (attained u A w).1
      rw [Subsingleton.elim j 0] at hj
      exact hj.symm
    obtain ⟨j,hj⟩ := (coherence u A).2
    rw [Subsingleton.elim j 0] at hj
    simp_rw [hh,hj,(fixed hn hu (ha 0)).2,sub_self]
    positivity
  have hb' : (2:ℝ) ≤ B := by exact_mod_cast (show 2 ≤ B by have := NeZero.ne B;omega)
  have hl : 1/2 ≤ Real.log B := (show (1:ℝ)/2 ≤ Real.log 2 by have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹); rw [Real.log_inv] at hh;linarith).trans (Real.log_le_log (by norm_num) hb')
  have hv : 0 < Real.log B := by linarith
  let t := Real.sqrt (2*(Real.log B+2)/(n-1))
  have ht : 0 < t := by unfold t;positivity
  have hh : t^2 = 2*(Real.log B+2)/(n-1) := Real.sq_sqrt (by positivity)
  have he : t ≤ 5*Real.sqrt (Real.log B/n) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hh,mul_pow,Real.sq_sqrt (by positivity),mul_div_assoc',div_le_div_iff₀ hp hp']
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hv.le]
  rcases le_or_gt t 1 with ht'|ht'
  · have hx := (adaptive_gap hn hu ha ht).2
    rw [show (1+1/t)*4*(Real.log B+2)/(2*((n:ℝ)-1)) = (1+1/t)*t^2 by rw [hh]; field_simp;ring,
      show (1+1/t)*t^2 = t^2+t by field_simp] at hx
    nlinarith
  have hx : 0 ≤ ∫ w, adaptive u A w ∂law n := by
    apply integral_nonneg
    intro w
    obtain ⟨i,hi⟩ := (attained u A w).1
    exact (nonnegative hn u (ha i) w).trans_eq hi
  have hy : curve n (gamma u A) ≤ 1 := by
    obtain ⟨i,hi⟩ := (coherence u A).2
    rw [hi,← (fixed hn hu (ha i)).2,← (mean_cost hn hu).2]
    refine integral_mono (fixed hn hu (ha i)).1 (mean_cost hn hu).1 ?_
    intro w
    have hd := denom_pos hn u (A i)
    exact sub_le_self _ (by positivity)
  linarith

omit [NeZero B] in
theorem inradius {n e c : ℝ} (he : 0 < e) (hu : e ≤ 1/8) (hn : 100/e ≤ n) (hc : 0 ≤ c)
    (hh : curve n c ≤ 1/2+1/(2*n)+e+e/25) : 1/Real.sqrt (3*e*n) ≤ c := by
  have hp : 0 < n := (by positivity : 0 < 100/e).trans_le hn
  have hx := (div_le_iff₀ he).mp hn
  have hn' : 800 ≤ n := by nlinarith
  have ht : 0 < n-1 := by linarith
  have hs : 0 ≤ n-2 := by linarith
  by_contra! h
  have hl := pow_lt_pow_left₀ h hc (by decide : (2:ℕ) ≠ 0)
  rw [div_pow,one_pow,Real.sq_sqrt (by positivity),lt_div_iff₀ (by positivity)] at hl
  have hv : c^2 ≤ 1/100 := by nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg c)]
  have hw : 99/100 ≤ 1-1/(n-1) := by
    rw [le_sub_comm,div_le_iff₀ ht]
    linarith
  have ha : 1/(2*n) ≤ e/200 := by rw [div_le_iff₀ (by positivity)];linarith
  have hb : e*2*(1+(n-2)*c^2) ≤ 11/12 := by
    linarith [mul_nonneg he.le (sq_nonneg c)]
  unfold curve at hh
  rw [div_mul_eq_mul_div] at hh
  have hy : (1-c^2)*(1-1/(n-1)) ≤ (e/200+e+e/25)*(2*(1+(n-2)*c^2)) :=
    (div_le_iff₀ (by positivity)).mp (by linarith)
  linarith [mul_le_mul (by linarith : 99/100 ≤ 1-c^2) hw (by norm_num) (by linarith)]

omit [NeZero B] in
theorem oracle_spike {x : Vec n} {a L : ℝ} (ho : Oracle x a L) (hn : 2 ≤ (n:ℝ))
    (hr : Real.log n ≤ L*n) (j : Fin n) (hj : x j = n/2) :
    water x a ≤ 1/2+1/(2*n) := by
  have hp := ho.dim
  have ht := ho.pos
  have hzero (i : Fin n) : min (x i) a ≤ x i - a*atomRate a (x i) := by
    by_cases h : x i ≤ a
    · simp [atomRate,h]
    rw [atomRate,ite_eq_right h,min_eq_right (le_of_not_ge h)]
    have hi : 0 < x i := ht.trans (lt_of_not_ge h)
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (show 0 < x i/a by positivity)) ht.le
    rw [mul_sub,mul_div_cancel₀ _ ht.ne'] at hh
    linarith
  have htop := (water_atom ht (ho.nonneg j)
    (Real.log_pos (show 1 < (n:ℝ) by linarith))).1
  rw [Real.exp_neg,Real.exp_log hp] at htop
  have hv : x j*(n:ℝ)⁻¹ = 1/2 := by rw [hj];field_simp
  rw [hv] at htop
  have hh : (∑ i, min (x i) a) ≤
      ∑ i, (x i - a*atomRate a (x i) + if i = j then 1/2+a*Real.log n-n/2 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases h : i = j
    · subst i;rw [ite_eq_left rfl];linarith
    simpa [h] using hzero i
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ho.trace,
    (div_eq_iff hp.ne').mp ho.rate,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)] at hh
  rw [water,div_le_iff₀ hp,add_mul,show 1/(2*(n:ℝ))*n = 1/2 by field_simp]
  linarith [mul_le_mul_of_nonneg_left hr ht.le]

theorem necessary (hn : 2 ≤ (n:ℝ)) (hu : radiusSq u = 1)
    (ha : ∀ i, radiusSq (A i) = 1) {x : Vec n} {a L e : ℝ}
    (ho : Oracle x a L) (hr : Real.log n ≤ L*n) (j : Fin n) (hj : x j = n/2)
    (he : 0 < e) (ht : e ≤ 1/8) (hd : 100/e ≤ n)
    (h : curve n (gamma u A) ≤ water x a + e ∨
      ((∫ w, adaptive u A w ∂law n) ≤ water x a + e ∧ 15*Real.sqrt (Real.log B/n) ≤ e/25)) :
    1/Real.sqrt (3*e*n) ≤ gamma u A := by
  obtain ⟨i,hi⟩ := (coherence u A).2
  apply inradius he ht hd (by rw [hi];exact abs_nonneg _)
  have hw := oracle_spike ho hn hr j hj
  rcases h with h|⟨h,h'⟩
  · linarith
  linarith [root_gap hn hu ha]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike

/-! ## Geometry -/

/-! ## Equator -/

open MeasureTheory Real WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike
open Stage.Pivot
variable {n B : ℕ} {u : Vec n}

def axis (i : Fin n) : Vec n := Pi.single i 1

theorem axis_unit (i : Fin n) : radiusSq (axis i) = 1 := by
  simp [axis,radiusSq,Pi.single_apply,ite_pow]

theorem axis_lin (w : Vec n) (i : Fin n) : lin (axis i) w = w i := by
  simp [axis,lin,Pi.single_apply]

theorem norm_sq (x : Space n) : radiusSq (fun i => x i) = ‖x‖^2 := by
  simpa [radiusSq] using (EuclideanSpace.norm_sq_eq x).symm

theorem cost_bound (hn : 2 ≤ (n:ℝ)) (hu : radiusSq u = 1) (w : Vec n) :
    cost u w ≤ radiusSq w/2 := by
  have hh : |lin u w| ≤ len u*len w := cauchy _ _
  have hv := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow,len_sq,len_sq] at hv
  change lin u w^2 ≤ radiusSq u * radiusSq w at hv
  rw [hu,one_mul] at hv
  rw [cost,div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hn)]

def equator (A : Fin B → Vec n) (i : Fin n) :=
  (∀ j, radiusSq (A j) = 1 ∧ A j i = 0) ∧ ∀ w : Vec n, radiusSq w = 1 → w i = 0 →
    ∃ j, radiusSq (w-A j) ≤ (1/(n:ℝ))^2

theorem equator_exists (hn : 2 ≤ (n:ℝ)) (i : Fin n) :
    ∃ B : ℕ, NeZero B ∧ ∃ A : Fin B → Vec n, equator A i ∧ (B:ℝ) ≤ (1+2*n)^n := by
  have hp : 0 < (n:ℝ) := by linarith
  let Y := {x : Space n | ‖x‖ = 1 ∧ x i = 0}
  obtain ⟨S,hS,hx,hy⟩ := net (Y:=Y) (fun x h => h.1.le) (by positivity : 0 < 1/(n:ℝ))
  have ht : 1 < n := by exact_mod_cast (by linarith : (1:ℝ)<n)
  obtain ⟨j,hj⟩ : ∃ j : Fin n, i ≠ j := by
    by_cases h : i = ⟨0,by omega⟩
    · exact ⟨⟨1,ht⟩,by rw [h];exact fun h => by have := congrArg Fin.val h; simp at this⟩
    exact ⟨⟨0,by omega⟩,h⟩
  have he (w : Vec n) (hu : radiusSq w = 1) (hi : w i = 0) : toLp 2 w ∈ Y := by
    have hv := norm_sq (toLp 2 w)
    change radiusSq w = _ at hv
    exact ⟨by nlinarith [norm_nonneg (toLp 2 w)],hi⟩
  obtain ⟨x,hx',_⟩ := hy _ (he _ (axis_unit j) (by simp [axis,hj]))
  let f := (Fintype.equivFinOfCardEq (show Fintype.card ↥S = S.card by simp)).symm
  let A := fun r => fun i => ((f r).val) i
  refine ⟨S.card,⟨(Finset.card_pos.mpr ⟨x,hx'⟩).ne'⟩,A,⟨?_,?_⟩,by simpa using hS⟩
  · intro r
    obtain ⟨h₁,h₂⟩ := hx _ (f r).property
    exact ⟨(norm_sq _).trans (by rw [h₁,one_pow]),h₂⟩
  intro w hu hi
  obtain ⟨z,hz,h⟩ := hy _ (he _ hu hi)
  obtain ⟨r,hr⟩ := f.surjective ⟨z,hz⟩
  rw [dist_eq_norm] at h
  refine ⟨r,?_⟩
  unfold A
  rw [hr]
  exact (norm_sq (toLp 2 w-z)).trans_le (pow_le_pow_left₀ (norm_nonneg _) h 2)

theorem approximate {A : Fin B → Vec n} [NeZero B] {i : Fin n}
    (h : equator A i) (w : Vec n) :
    ∃ j t, radiusSq (move (-t) (A j) w) ≤ w i^2+radiusSq w/(n:ℝ)^2 := by
  let z := move (-w i) (axis i) w
  let c := len z
  have hz : z i = 0 := by simp [z,move,axis]
  have hu : radiusSq z = radiusSq w-w i^2 := by
    unfold z
    rw [move_square,axis_lin,axis_unit]; ring
  have hc : c^2 = radiusSq z := len_sq z
  by_cases hzero : c = 0
  · refine ⟨0,0,?_⟩
    rw [move_square,neg_zero,zero_pow (by decide : 2 ≠ 0)]
    linarith [div_nonneg (square_nonneg w) (sq_nonneg (n:ℝ)),show c^2=0 by rw [hzero];norm_num]
  let y : Vec n := fun j => z j/c
  have hy : radiusSq y = 1 := by
    simp only [radiusSq,y,div_pow,← Finset.sum_div]
    rw [← show radiusSq z = c^2 from hc.symm] ;exact div_self (hc.symm.trans_ne (sq_pos_of_ne_zero hzero).ne')
  obtain ⟨j,hj⟩ := h.2 y hy (by simp [y,hz])
  let r := move (-c) (A j) z
  have hr : radiusSq r = c^2*radiusSq (y-A j) := by
    unfold radiusSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    simp only [r,move,y,Pi.sub_apply]
    field_simp
    ring
  have hh : move (-c) (A j) w = move (w i) (axis i) r := by
    ext q; simp only [r,z,move];ring
  refine ⟨j,c,?_⟩
  rw [hh,move_square,axis_unit,axis_lin,hr,show r i=0 by simp [r,move,hz,(h.1 j).2]]
  have hd := mul_le_mul_of_nonneg_left hj (sq_nonneg c)
  rw [div_pow,one_pow,← div_eq_mul_one_div] at hd
  have hv := div_le_div_of_nonneg_right (show c^2 ≤ radiusSq w by nlinarith) (sq_nonneg (n:ℝ))
  linarith

theorem adaptive_counterexample (hn : 2 ≤ (n:ℝ)) (i : Fin n) :
    ∃ B : ℕ, ∃ _ : NeZero B, ∃ A : Fin B → Vec n, (B:ℝ) ≤ (1+2*n)^n ∧
      (∀ j, radiusSq (A j) = 1) ∧ gamma (axis i) A = 0 ∧ ∀ u : Vec n, radiusSq u = 1 →
        (∫ w, adaptive u A w ∂law n) ≤ 1/2+1/(2*n) := by
  obtain ⟨B,hb,A,h,hB⟩ := equator_exists hn i
  refine ⟨B,hb,A,hB,fun j => (h.1 j).1,?_,?_⟩
  · obtain ⟨j,hj⟩ := (coherence (axis i) A).2
    rw [hj,axis_lin,(h.1 j).2,abs_zero]
  intro u hu
  have hi := unit_second (axis i)
  have hr := radial_second n
  have hp : 0 < (n:ℝ) := by linarith
  have ht : Integrable (fun w => (lin (axis i) w^2+radiusSq w/(n:ℝ)^2)/2) (law n) :=
    (hi.add (hr.1.div_const _)).div_const _
  refine (integral_mono (adaptive_int hn hu (fun j => (h.1 j).1)) ht ?_).trans ?_
  · intro w
    obtain ⟨j,t,hj⟩ := approximate h w
    refine ((attained u A w).2 ⟨j,rfl⟩).trans (((minimum hn u (h.1 j).1 w).2 ⟨t,rfl⟩).trans ?_)
    dsimp
    rw [axis_lin]
    exact (cost_bound hn hu _).trans (div_le_div_of_nonneg_right hj (by norm_num))
  rw [integral_div,integral_add hi (hr.1.div_const _),lin_second,axis_unit,integral_div,hr.2]
  field_simp
  linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike

/-! ## Maurey -/

open MeasureTheory Real Metric
open scoped RealInnerProductSpace Classical
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike
variable {n m q : ℕ} {r : ℝ} {ι : Type*} {A : ι → Space n}

def cover (A : ι → Space n) (r : ℝ) := ∀ x, ∃ i, ‖x‖*r ≤ ⟪x,A i⟫

theorem approximate_at (ha : ∀ i, ‖A i‖ ≤ 1)
    (x : Space n) (hx : ‖x‖ ≤ 1) (hc : ∀ y, ∃ i, ⟪y,x⟫ ≤ ⟪y,A i⟫) (q : ℕ) :
    ∃ s : Multiset ι, s.card = q ∧ ‖(q:ℝ) • x-(s.map A).sum‖^2 ≤ 4*q := by
  induction q with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ q ih =>
    obtain ⟨s,hs,h⟩ := ih
    let y := (q:ℝ) • x-(s.map A).sum
    obtain ⟨i,hi⟩ := hc y
    have ht : ⟪y,x-A i⟫ ≤ 0 := by
      rw [inner_sub_right,sub_nonpos]
      exact hi
    have hb : ‖x-A i‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [ha i])
    refine ⟨i ::ₘ s,by simp [hs],?_⟩
    rw [Multiset.map_cons,Multiset.sum_cons,Nat.cast_succ,add_smul,one_smul,
      show (q:ℝ) • x+x-(A i+(s.map A).sum) = y+(x-A i) by unfold y; abel,
      norm_add_sq_real]
    change ‖y‖^2 ≤ _ at h
    nlinarith [norm_nonneg (x-A i)]

theorem approximate_sum (ha : ∀ i, ‖A i‖ ≤ 1) (hc : cover A r) (hu : r ≤ 1)
    (x : Space n) (hx : ‖x‖ ≤ r) (q : ℕ) :
    ∃ s : Multiset ι, s.card = q ∧ ‖(q:ℝ) • x-(s.map A).sum‖^2 ≤ 4*q := by
  apply approximate_at ha x (hx.trans hu) _ q
  intro y
  obtain ⟨i,hi⟩ := hc y
  exact ⟨i,((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans hi)⟩

theorem volume_cover [Fintype ι] (ha : ∀ i, ‖A i‖ ≤ 1) (hc : cover A r)
    (hr : 0 < r) (hu : r ≤ 1) (hq : 0 < (q:ℝ)) :
    ((q:ℝ)*r)^n ≤ Fintype.card (Sym ι q) * (3*Real.sqrt q)^n := by
  classical
  let f := fun s : Sym ι q => ball ((s.val.map A).sum) (3*Real.sqrt q)
  have hs : ball (0:Space n) ((q:ℝ)*r) ⊆ ⋃ s, f s := by
    intro y hy
    rw [mem_ball,dist_zero_right] at hy
    have hh : ‖(q:ℝ)⁻¹ • y‖ ≤ r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hq),← div_eq_inv_mul,div_le_iff₀ hq]
      linarith
    obtain ⟨s,hs,h⟩ := approximate_sum ha hc hu _ hh q
    rw [smul_inv_smul₀ hq.ne'] at h
    refine Set.mem_iUnion.mpr ⟨⟨s,hs⟩,?_⟩
    change dist y (s.map A).sum < _
    rw [dist_eq_norm]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,Real.sq_sqrt hq.le]
    linarith
  let μ : Measure (Space n) := volume
  have ht := (measureReal_mono (μ:=μ) hs (by
    simpa using (measure_biUnion_lt_top (μ:=μ) (f:=f) (Set.finite_univ) (fun _ _ => measure_ball_lt_top)).ne)).trans
      (measureReal_iUnion_fintype_le f)
  let V := μ.real (ball 0 1)
  have hp : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos μ (0:Space n) zero_lt_one).ne' measure_ball_lt_top.ne
  have hb (x : Space n) {s : ℝ} (hs : 0 < s) : μ.real (ball x s) = s^n * V := by
    rw [measureReal_def,μ.addHaar_ball_of_pos x hs,finrank_euclideanSpace,Fintype.card_fin,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    rfl
  unfold f at ht
  simp only [hb _ (mul_pos hq hr),hb _ (show 0 < 3*Real.sqrt q by positivity),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  rw [← mul_assoc] at ht
  exact le_of_mul_le_mul_right ht hp

theorem choose_scale [Fintype ι] (h : Fintype.card ι = 2*m*n)
    (hm : 1 ≤ (m:ℝ)) (hn : 1 ≤ (n:ℝ)) (hq : 0 < (q:ℝ))
    (hl : (n:ℝ) ≤ 2*q*Real.log (2*m)) (hu : q*Real.log (2*m) ≤ n) :
    (Fintype.card (Sym ι q):ℝ) ≤ Real.exp (5*n) := by
  classical
  have hm' : (1:ℝ)/2 ≤ Real.log (2*m) := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at hh
    exact le_trans (by linarith : (1:ℝ)/2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) (by linarith))
  have hpos : 0 < (2:ℝ)*m := by linarith
  have hm'' : 1 ≤ m := by exact_mod_cast hm
  have hn' : 1 ≤ n := by exact_mod_cast hn
  let N := 2*m*n+q-1
  have hnq : q ≤ N := by
    unfold N
    have : 1 ≤ 2*m*n := by nlinarith
    omega
  rw [Sym.card_sym_eq_choose,h]
  refine le_trans (Finset.single_le_sum (f:=fun i => (N.choose i:ℝ)) (fun _ _ => by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_self q))) ((Real.sum_choose_le_exp_pow hnq).trans ?_)
  have hb : (N:ℝ) ≤ (2*m:ℝ)^3*q := by
    have hh : (N:ℝ) ≤ 2*m*n+q := by exact_mod_cast (show N ≤ 2*m*n+q from Nat.sub_le _ _)
    have hv := Real.log_le_sub_one_of_pos hpos
    have he := mul_le_mul_of_nonneg_left (hl.trans
      (mul_le_mul_of_nonneg_left hv (by positivity))) hpos.le
    have hw : (4*(m:ℝ)*(2*m-1)+1) ≤ (2*m:ℝ)^3 := by
      nlinarith [mul_nonneg (sq_nonneg (m:ℝ)) (sub_nonneg.mpr hm)]
    linarith [mul_le_mul_of_nonneg_right hw hq.le]
  have hh : Real.exp 1/q*N ≤ Real.exp (1+3*Real.log (2*m)) := by
    rw [Real.exp_add,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hpos]
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ Real.exp 1/q)).trans_eq (by field_simp)
  refine (pow_le_pow_left₀ (by positivity) hh q).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hm' hq.le]

theorem gluskin [Fintype ι] (h : Fintype.card ι = 2*m*n)
    (hm : 1 ≤ (m:ℝ)) (hn : 1 ≤ (n:ℝ)) (ha : ∀ i, ‖A i‖ ≤ 1) (hc : cover A r)
    (hu : r ≤ 1) : r ≤ 6*Real.exp 5*Real.sqrt (Real.log (2*m)/n) := by
  have hp : 0 < (n:ℝ) := by linarith
  have ht : 0 < Real.log (2*m) := Real.log_pos (by linarith)
  by_cases hr : 0 < r
  case neg => exact (le_of_not_gt hr).trans (by positivity)
  by_cases hl : Real.log (2*m) ≤ n
  case neg =>
    have hh : 1 ≤ Real.sqrt (Real.log (2*m)/n) := Real.le_sqrt_of_sq_le
      (by rw [one_pow,one_le_div hp];linarith)
    nlinarith [Real.add_one_le_exp 5]
  let q := ⌊(n:ℝ)/Real.log (2*m)⌋₊
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (Nat.le_floor (n:=1) (by simpa using (one_le_div ht).mpr hl))
  have hq' : 0 < (q:ℝ) := by linarith
  have h₁ : (q:ℝ)*Real.log (2*m) ≤ n := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have h₂ : (n:ℝ) ≤ 2*q*Real.log (2*m) := by
    have hh := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one ((n:ℝ)/Real.log (2*m)))
    change (n:ℝ) < ((q:ℝ)+1)*_ at hh
    nlinarith
  have hb := (volume_cover ha hc hr hu hq').trans
    (mul_le_mul_of_nonneg_right (choose_scale h hm hn hq' h₂ h₁) (by positivity))
  rw [mul_comm 5,Real.exp_nat_mul,← mul_pow] at hb
  have hd := le_of_pow_le_pow_left₀ (show n ≠ 0 by exact_mod_cast hp.ne')
    (show 0 ≤ Real.exp 5*(3*Real.sqrt q) by positivity) hb
  have hi : Real.sqrt q ≤ 2*q*Real.sqrt (Real.log (2*m)/n) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hq'.le,Real.sq_sqrt (by positivity),← mul_div_assoc,
      le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left h₂ hq'.le,mul_pos (sq_pos_of_pos hq') ht]
  apply le_of_mul_le_mul_left _ hq'
  linarith [mul_le_mul_of_nonneg_left hi (Real.exp_pos 5).le]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike

/-! ## Signs -/

open MeasureTheory Real WithLp
open scoped RealInnerProductSpace
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike
open Stage.Pivot
variable {n B m : ℕ} [NeZero B] {A : Fin B → Vec n} {r : ℝ}

theorem geometric_upper (hb : B = m*n) (hm : 1 ≤ (m:ℝ)) (hn : 1 ≤ (n:ℝ))
    (ha : ∀ j, radiusSq (A j) = 1)
    (hr : ∀ u, radiusSq u = 1 → r ≤ gamma u A) :
    r ≤ 6*Real.exp 5*Real.sqrt (Real.log (2*m)/n) := by
  let f := fun j : Bool × Fin B => if j.1 then toLp 2 (A j.2) else -(toLp 2 (A j.2))
  have he (j : Fin B) : ‖toLp 2 (A j)‖ = 1 := by
    have hh : radiusSq (A j) = ‖toLp 2 (A j)‖^2 := norm_sq (toLp 2 (A j))
    nlinarith [ha j,norm_nonneg (toLp 2 (A j))]
  have hc : ∀ u : Space n, ‖u‖ = 1 → ∃ j, r ≤ ⟪u,f j⟫ := by
    intro u hu
    have hv := hr (fun i => u i) ((norm_sq u).trans (by rw [hu,one_pow]))
    obtain ⟨j,hj⟩ := (coherence (fun i => u i) A).2
    have h : ⟪u,toLp 2 (A j)⟫ = lin (fun i => u i) (A j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
      simp [dotProduct,lin]
    rw [hj,← h] at hv
    rcases le_abs.mp hv with h'|h'
    · exact ⟨(true,j),h'⟩
    exact ⟨(false,j),by simpa [f] using h'⟩
  have ht (j : Bool × Fin B) : ‖f j‖ ≤ 1 := by
    unfold f;split <;> simp [he]
  apply gluskin (A:=f) (by simp [hb,mul_assoc]) hm hn ht
  · intro x
    by_cases hz : x = 0
    · exact ⟨(false,0),by simp [hz]⟩
    obtain ⟨j,hj⟩ := hc (‖x‖⁻¹ • x) (norm_smul_inv_norm hz)
    refine ⟨j,?_⟩
    rw [real_inner_smul_left,← div_eq_inv_mul,le_div_iff₀ (norm_pos_iff.mpr hz)] at hj
    rwa [mul_comm]
  obtain ⟨j,hj⟩ := hc _ (he 0)
  exact hj.trans (((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans (by simpa [he] using ht j))

theorem flat (i : Fin n) (ha : ∀ j, |A j i| = 1/Real.sqrt n) :
    gamma (axis i) A = 1/Real.sqrt n ∧
      ∀ j, (lin (axis i) (Real.sqrt n • A j))^2 = 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (fun h => by have := i.isLt;omega)
  obtain ⟨j,hj⟩ := (coherence (axis i) A).2
  constructor
  · rw [hj,axis_lin,ha]
  intro l
  rw [axis_lin,Pi.smul_apply,smul_eq_mul,← sq_abs,abs_mul,ha,
    abs_of_pos (Real.sqrt_pos.mpr hn)]
  field_simp

omit [NeZero B] in
theorem span_axis (i : Fin n) {a b : Vec n} (ha : ∀ j, j ≠ i → a j = b j)
    (hi : a i ≠ b i) : (a i-b i)⁻¹ • (a-b) = axis i := by
  ext j
  by_cases h : j = i
  · subst j; simp [axis,sub_ne_zero.mpr hi]
  simp [axis,h,ha j h]

omit [NeZero B] in
theorem basis [NeZero n] (F : Fin n → Vec n)
    (ho : ∀ i j, lin (F i) (F j) = if i = j then 1 else 0) :
    ∃ u, radiusSq u = 1 ∧ gamma u F = 1/Real.sqrt n := by
  let u : Vec n := fun k => (∑ i, F i k)/Real.sqrt n
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs (v : Vec n) : lin u v = (∑ i, lin (F i) v)/Real.sqrt n := by
    unfold u lin
    simp only [div_mul_eq_mul_div,Finset.sum_mul,← Finset.sum_div]
    rw [Finset.sum_comm]
  have hh (j : Fin n) : lin u (F j) = 1/Real.sqrt n := by simp [hs,ho]
  refine ⟨u,?_,?_⟩
  · rw [← lin_self,hs]
    have he (i : Fin n) : lin (F i) u = 1/Real.sqrt n :=
      (dotProduct_comm (F i) u).trans (hh i)
    simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hn.le]
  obtain ⟨i,hi⟩ := (coherence u F).2
  rw [hi,hh,abs_of_pos (by positivity)]

theorem failure {e : ℝ} (hn : 0 < (n:ℝ)) (he : 0 < e) (hu : e ≤ 1/8) :
    1/Real.sqrt n < 1/Real.sqrt (3*e*n) := by
  apply one_div_lt_one_div_of_lt (by positivity)
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike

/-! ## Hitting -/

/-! ## LocalBlock -/

open MeasureTheory Real WithLp
open scoped RealInnerProductSpace Classical
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike
open Stage.Pivot
variable {n b : ℕ} {J : Finset (Fin n)}

def restricted (J : Finset (Fin n)) (u : Space n) : Space n :=
  toLp 2 (fun i => if i ∈ J then u i else 0)
def Inside (J : Finset (Fin n)) (u : Space n) := ∀ i ∉ J, u i = 0

theorem restrict_norm (J : Finset (Fin n)) (u : Space n) :
    ‖restricted J u‖^2 = ∑ i ∈ J, u i^2 := by
  rw [← norm_sq]
  simp [restricted,radiusSq,ite_pow]

theorem restrict_inner {z : Space n} (hz : Inside J z) (u : Space n) :
    ⟪u,z⟫ = ⟪restricted J u,z⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ J
  · simp [restricted,h]
  simp [hz i h]

def signAxis (J : Finset (Fin n)) (p : Bool × J) : Space n :=
  if p.1 then toLp 2 (axis p.2.val) else -toLp 2 (axis p.2.val)

theorem sign_unit (J : Finset (Fin n)) (p : Bool × J) : ‖signAxis J p‖ ≤ 1 := by
  have hh : radiusSq (axis p.2.val) = ‖toLp 2 (axis p.2.val)‖^2 := norm_sq (toLp 2 _)
  rw [axis_unit] at hh
  unfold signAxis
  split <;> simp only [norm_neg] <;> nlinarith

theorem sign_support (s : Multiset (Bool × J)) : Inside J (s.map (signAxis J)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Inside]
  | cons p s ih =>
    intro i hi
    have h : i ≠ p.2.val := fun he => hi (he.symm ▸ p.2.property)
    rcases p with ⟨_|_,j⟩ <;> simp [signAxis,axis,ih i hi] at h ⊢ <;> exact h

theorem axis_hull (hb : 1 ≤ (b:ℝ)) (hj : J.card ≤ b) (hs : J.Nonempty)
    {x : Space n} (hx : Inside J x) (hh : ‖x‖ ≤ 1/Real.sqrt b) (y : Space n) :
    ∃ p, ⟪y,x⟫ ≤ ⟪y,signAxis J p⟫ := by
  have hp : 0 < (b:ℝ) := by linarith
  obtain ⟨j,hj',hm⟩ := Finset.exists_max_image J (fun j => |y j|) hs
  have ht : ‖restricted J y‖ ≤ Real.sqrt b * |y j| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [restrict_norm,mul_pow,Real.sq_sqrt hp.le,sq_abs]
    calc
      _ ≤ ∑ _ ∈ J, y j ^ 2 := Finset.sum_le_sum (fun i hi => by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hm i hi) 2)
      _ ≤ _ := by rw [Finset.sum_const,nsmul_eq_mul];gcongr
  have hi : ⟪y,x⟫ ≤ |y j| := by
    rw [restrict_inner hx]
    exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      ((mul_le_mul ht hh (norm_nonneg _) (by positivity)).trans_eq (by field_simp))
  have he : ⟪y,toLp 2 (axis j)⟫ = y j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [axis,dotProduct,Pi.single_apply]
  rw [← he] at hi
  rcases le_abs.mp hi with h|h
  · exact ⟨(true,⟨j,hj'⟩),h⟩
  exact ⟨(false,⟨j,hj'⟩),by simpa [signAxis] using h⟩

def normal (x : Space n) := ‖x‖⁻¹ • x
theorem normal_norm {x : Space n} (hx : x ≠ 0) : ‖normal x‖ = 1 := norm_smul_inv_norm hx

abbrev Words (J : Finset (Fin n)) (b : ℕ) := Sym (Bool × J) (16*b)
def raw (s : Words J b) := (s.val.map (signAxis J)).sum

theorem word_bound (hj : J.card ≤ b) :
    Fintype.card (Words J b) ≤ 2^(18*b) := by
  unfold Words
  rw [Sym.card_sym_eq_choose]
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
  exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem word_hit (hb : 1 ≤ (b:ℝ)) (hj : J.card ≤ b)
    {x : Space n} (hx : Inside J x) (hh : ‖x‖ = 1) :
    ∃ s : Words J b, raw s ≠ 0 ∧ 1/3 ≤ ⟪x,normal (raw s)⟫ := by
  have hp : 0 < (b:ℝ) := by linarith
  have hr := Real.sqrt_pos.mpr hp
  have hd := Real.sq_sqrt hp.le
  have hs : J.Nonempty := by
    by_contra! h
    have hz : x = 0 := by ext i;exact hx i (by simp [h])
    simp [hz] at hh
  let y := (1/Real.sqrt b) • x
  have hy : ‖y‖ = 1/Real.sqrt b := by
    rw [show y=(1/Real.sqrt b) • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      hh,mul_one]
  have hi : Inside J y := fun i hi => by simp [y,hx i hi]
  have hv : ‖y‖ ≤ 1 := hy.trans_le ((div_le_iff₀ hr).mpr (by nlinarith))
  obtain ⟨s,hc,he⟩ := approximate_at (sign_unit J) y hv (axis_hull hb hj hs hi hy.le) (16*b)
  let z := (s.map (signAxis J)).sum
  have ht : ‖(16*Real.sqrt b) • x-z‖ ≤ 8*Real.sqrt b := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hd]
    have hg : ((16*b:ℕ):ℝ) • y = (16*Real.sqrt b) • x := by
      unfold y
      rw [smul_smul]
      congr 1
      push_cast
      field_simp
      nlinarith
    rw [hg] at he
    push_cast at he
    unfold z;linarith
  have hu : 8*Real.sqrt b ≤ ⟪x,z⟫ := by
    have h := ((le_abs_self _).trans (abs_real_inner_le_norm x ((16*Real.sqrt b) • x-z)))
    rw [hh,one_mul,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hh] at h
    linarith
  have hz : z ≠ 0 := by intro h;rw [h,inner_zero_right] at hu;linarith
  have hw : ‖z‖ ≤ 24*Real.sqrt b := by
    have h := norm_sub_norm_le z ((16*Real.sqrt b) • x)
    rw [norm_sub_rev,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hh] at h
    linarith
  refine ⟨⟨s,hc⟩,hz,?_⟩
  change 1/3 ≤ ⟪x,normal z⟫
  rw [normal,real_inner_smul_right,← div_eq_inv_mul,le_div_iff₀ (norm_pos_iff.mpr hz)]
  linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike

/-! ## GlobalBlock -/

open MeasureTheory Real WithLp
open scoped RealInnerProductSpace Classical
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike
open Stage.Pivot
variable {n M b B : ℕ} {p : Fin n → Fin M}

def fibre (p : Fin n → Fin M) (j : Fin M) := Finset.univ.filter (fun i => p i = j)

theorem divide (hb : 0 < b) (hm : n ≤ M*b) :
    ∃ p : Fin n → Fin M, ∀ j, (fibre p j).card ≤ b := by
  let p := fun i : Fin n => (⟨i.val/b,(Nat.div_lt_iff_lt_mul hb).mpr (i.isLt.trans_le hm)⟩ : Fin M)
  refine ⟨p,fun j => ?_⟩
  let g := fun i : fibre p j => (⟨i.val.val%b,Nat.mod_lt _ hb⟩ : Fin b)
  have hi : Function.Injective g := by
    intro i l h
    have he : i.val.val%b=l.val.val%b := congrArg Fin.val h
    have hd : i.val.val/b=l.val.val/b :=
      congrArg Fin.val (((Finset.mem_filter.mp i.property).2).trans
        ((Finset.mem_filter.mp l.property).2).symm)
    apply Subtype.ext
    apply Fin.ext
    have hh := Nat.mod_add_div i.val.val b
    rw [he,hd,Nat.mod_add_div] at hh
    exact hh.symm
  simpa using Fintype.card_le_of_injective _ hi

theorem large_fibre (p : Fin n → Fin M) (hm : 0 < (M:ℝ)) {u : Space n} (hu : ‖u‖ = 1) :
    ∃ j, 1/Real.sqrt M ≤ ‖restricted (fibre p j) u‖ := by
  have hh : ∑ j, ‖restricted (fibre p j) u‖^2 = 1 := by
    simp only [restrict_norm,fibre,Finset.sum_filter]
    rw [Finset.sum_comm]
    have hi := norm_sq u
    simp only [hu,radiusSq,one_pow] at hi
    simpa using hi
  have ht : 0 < M := by exact_mod_cast hm
  let _ : NeZero M := ⟨ht.ne'⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖restricted (fibre p j) u‖^2) Finset.univ_nonempty
  refine ⟨j,le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  rw [div_pow,one_pow,Real.sq_sqrt hm.le,div_le_iff₀ hm,mul_comm]
  have h := Finset.sum_le_sum hj
  rw [hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h

abbrev Index (p : Fin n → Fin M) (b : ℕ) := Σ j, Words (fibre p j) b
abbrev Valid (p : Fin n → Fin M) (b : ℕ) := {s : Index p b // raw s.2 ≠ 0}

theorem size (hp : ∀ j, (fibre p j).card ≤ b) :
    Fintype.card (Valid p b) ≤ M*2^(18*b) := by
  refine (Fintype.card_subtype_le _).trans ?_
  unfold Index
  rw [Fintype.card_sigma]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => word_bound (hp j))

def word (i : Valid p b) := normal (raw i.val.2)

theorem raw_inside {J : Finset (Fin n)} (s : Words J b) :
    Inside J (normal (raw s)) := by
  intro i h
  have he : raw s i = 0 := sign_support s.val i h
  simp [normal,he]

theorem word_cover (hp : ∀ j, (fibre p j).card ≤ b)
    (hm : 0 < (M:ℝ)) (hb : 1 ≤ (b:ℝ)) {u : Space n} (hu : ‖u‖ = 1) :
    ∃ i : Valid p b, 1/(3*Real.sqrt M) ≤ ⟪u,word i⟫ := by
  obtain ⟨j,hj⟩ := large_fibre p hm hu
  let z := restricted (fibre p j) u
  have hz : 0 < ‖z‖ := (by positivity : 0 < 1/Real.sqrt M).trans_le hj
  have hi : Inside (fibre p j) (normal z) := fun i h => by simp [normal,z,restricted,h]
  obtain ⟨s,hs,ht⟩ := word_hit hb (hp j) hi (normal_norm (norm_pos_iff.mp hz))
  refine ⟨⟨⟨j,s⟩,hs⟩,?_⟩
  have h : Inside (fibre p j) (normal (raw s)) :=
    raw_inside s
  change _ ≤ ⟪u,normal (raw s)⟫
  rw [restrict_inner h]
  rw [normal,real_inner_smul_left,← div_eq_inv_mul,le_div_iff₀ hz] at ht
  exact le_trans (by rw [show 1/(3*Real.sqrt M) = (1:ℝ)/3*(1/Real.sqrt M) by ring]
                     exact mul_le_mul_of_nonneg_left hj (by norm_num)) ht

theorem repeated (I : Type) [Fintype I] (i : I) (h : Fintype.card I ≤ B) :
    ∃ f : Fin B → I, Function.Surjective f := by
  let e := Fintype.equivFin I
  let f := fun j : Fin B => if h : j.val < Fintype.card I then e.symm ⟨j.val,h⟩ else i
  refine ⟨f,fun x => ⟨⟨(e x).val,(e x).isLt.trans_le h⟩,?_⟩⟩
  simp [f]

theorem block_family (hp : ∀ j, (fibre p j).card ≤ b)
    (hm : 0 < (M:ℝ)) (hb : 1 ≤ (b:ℝ)) (i : Fin n) (hB : M*2^(18*b) ≤ B) :
    ∃ A : Fin B → Space n, (∀ j, ‖A j‖ = 1) ∧
      (∀ j, A j i ≠ 0 → Inside (fibre p (p i)) (A j)) ∧
      (∀ u : Space n, ‖u‖ = 1 → ∃ j, 1/(3*Real.sqrt M) ≤ ⟪u,A j⟫) := by
  have he : ‖toLp 2 (axis i)‖ = 1 := by
    have h := norm_sq (toLp 2 (axis i))
    change radiusSq (axis i) = _ at h
    rw [axis_unit] at h
    nlinarith [norm_nonneg (toLp 2 (axis i))]
  obtain ⟨t,_⟩ := word_cover hp hm hb he
  obtain ⟨f,hf⟩ := repeated _ t ((size hp).trans hB)
  refine ⟨fun j => word (f j),fun j => normal_norm (f j).property,?_,?_⟩
  · intro j hj
    have hh : Inside (fibre p (f j).val.1) (word (f j)) :=
      raw_inside _
    have ht : i ∈ fibre p (f j).val.1 := by_contra (fun h => hj (hh i h))
    rwa [(Finset.mem_filter.mp ht).2]
  intro u hu
  obtain ⟨s,hs⟩ := word_cover hp hm hb hu
  obtain ⟨j,hj⟩ := hf s
  exact ⟨j,by dsimp;rw [hj];exact hs⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike

/-! ## Obstruction -/

open MeasureTheory Real WithLp
open scoped RealInnerProductSpace Classical
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike
open Stage.Pivot
variable {n M m b B : ℕ} {e c : ℝ}

def traceOne (S : Finset (Fin n)) (i : Fin n) :=
  if i ∈ S then (Real.sqrt S.card)⁻¹ • axis i else 0

theorem scale_lin (x y : Vec n) (r : ℝ) : lin x (r • y) = r*lin x y := by
  simp [lin,Finset.mul_sum,mul_left_comm]

theorem scale_norm (x : Vec n) (r : ℝ) : radiusSq (r • x) = r^2 * radiusSq x := by
  simp [radiusSq,mul_pow,Finset.mul_sum]

theorem trace_one {S : Finset (Fin n)} (hs : 0 < (S.card:ℝ)) :
    totalSq (traceOne S) = 1 := by
  have he (i : Fin n) : radiusSq (traceOne S i) = if i ∈ S then 1/(S.card:ℝ) else 0 := by
    unfold traceOne
    split
    · rw [scale_norm,axis_unit,mul_one,inv_pow,Real.sq_sqrt hs.le,one_div]
    simp [radiusSq]
  simp [totalSq,he,hs.ne']

theorem test_score {S : Finset (Fin n)} (hs : 0 < (S.card:ℝ)) (x : Vec n)
    (hx : ∀ i ∉ S, x i = 0) : score (traceOne S) x = radiusSq x / S.card := by
  unfold score radiusSq
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · rw [traceOne,ite_eq_left hi,show lin ((Real.sqrt S.card)⁻¹ • axis i) x =
      (Real.sqrt S.card)⁻¹*lin (axis i) x by simp [lin,Finset.mul_sum,mul_assoc],
      axis_lin,mul_pow,inv_pow,Real.sq_sqrt hs.le,div_eq_inv_mul]
  simp [traceOne,hi,lin,hx i hi]

def standardize (x : Vec n) := (Real.sqrt (radiusSq x))⁻¹ • x

theorem required {Z : Fin B → Vec n} (hz : short Z)
    (he : 0 < e) (hu : e ≤ 1/20) (hc : 0 < c)
    (hn : 0 < (n:ℝ)) (ht : 4*c ≤ e*n)
    (h : Star₁ Z Finset.univ e c) {u : Vec n} (hx : radiusSq u = 1) :
    ∃ j, 0 < radiusSq (Z j) ∧ radiusSq (standardize (Z j)) = 1 ∧
      1/2*Real.sqrt (2*(1-8*e)*c/n) ≤ lin u (standardize (Z j)) := by
  have hp : 0 < ((Finset.univ : Finset (Fin n)).card:ℝ) := by simpa using hn
  have ht' : score (traceOne Finset.univ) u ≤ e/(4*c) := by
    rw [test_score hp u (by simp),hx,Finset.card_univ,Fintype.card_fin,
      div_le_div_iff₀ hn (by positivity)]
    linarith
  obtain ⟨j,_,hh,_⟩ := h u _ hx (trace_one hp) ht'
  have hr : 0 < 1-8*e := by linarith
  have hv : 0 < Real.sqrt (2*(1-8*e)*c) := by positivity
  have hi := (le_div_iff₀ hv).mp hh.1
  have hl : Real.sqrt (2*(1-8*e)*c) ≤ lin u (Z j) := by nlinarith
  have hj : 0 < radiusSq (Z j) := by
    have h₁ : |lin u (Z j)| ≤ len u*len (Z j) := cauchy _ _
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs,mul_pow,len_sq,len_sq] at h₂
    change _ ≤ radiusSq u * radiusSq (Z j) at h₂
    rw [hx,one_mul] at h₂
    exact (sq_pos_of_pos (hv.trans_le hl)).trans_le h₂
  refine ⟨j,hj,?_,?_⟩
  · rw [standardize,scale_norm,inv_pow,Real.sq_sqrt hj.le,inv_mul_cancel₀ hj.ne']
  have ht'' : Real.sqrt (radiusSq (Z j)) ≤ 2*Real.sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt hj.le]
    linarith [hz j]
  rw [standardize,scale_lin,← div_eq_inv_mul,Real.sqrt_div (by positivity)]
  rw [show 1/2*(Real.sqrt (2*(1-8*e)*c)/Real.sqrt n) = Real.sqrt (2*(1-8*e)*c)/(2*Real.sqrt n)
      by field_simp]
  exact div_le_div₀ (hv.trans_le hl).le hl (by positivity) ht''

theorem obstruction (hb : 1 ≤ (b:ℝ)) (hm : 0 < (M:ℝ)) (hpart : n ≤ M*b)
    (hm' : b ≤ m) (hm'' : m ≤ n) (he : 0 < e) (hu : e ≤ 1/20) (hc : 0 < c)
    (ht : 4*c ≤ e*m) (hn : 1+2*e < (n:ℝ)/m)
    (i : Fin n) (hB : M*2^(18*b) ≤ B) :
    ∃ A : Fin B → Vec n, (∀ j, radiusSq (A j) = 1) ∧
      (∀ u, radiusSq u = 1 → ∃ j, 1/(3*Real.sqrt M) ≤ lin u (A j)) ∧
      ¬Star₁ (fun j => Real.sqrt n • A j) Finset.univ e c := by
  have hb' : 0 < b := by exact_mod_cast (by linarith : 0 < (b:ℝ))
  obtain ⟨p,hp⟩ := divide hb' hpart
  obtain ⟨A,ha,hh,hx⟩ := block_family hp hm hb i hB
  let F : Fin B → Vec n := fun j l => A j l
  have hf (j : Fin B) : radiusSq (F j) = 1 := (norm_sq _).trans (by rw [ha,one_pow])
  refine ⟨F,hf,?_,?_⟩
  · intro u hu
    have hz : ‖toLp 2 u‖ = 1 := by
      have h := norm_sq (toLp 2 u)
      change radiusSq u = _ at h
      nlinarith [norm_nonneg (toLp 2 u)]
    obtain ⟨j,hj⟩ := hx _ hz
    refine ⟨j,?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at hj
    simpa [F,lin,dotProduct] using hj
  obtain ⟨S,hS,_,hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (fibre p (p i))) ((hp _).trans hm') (by simpa using hm'')
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast (hb'.trans_le hm')
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast ((hb'.trans_le hm').trans_le hm'')
  have hs : 0 < (S.card:ℝ) := by rwa [hcard]
  have hax : score (traceOne S) (axis i) ≤ e/(4*c) := by
    have hi : i ∈ S := hS (by simp [fibre])
    rw [test_score hs _ (by intro l hl; have h : l ≠ i := fun h => hl (h.symm ▸ hi); simp [axis,h]),
      axis_unit,hcard,div_le_div_iff₀ hm₀ (by positivity)]
    linarith
  intro h
  obtain ⟨j,_,hj,hv⟩ := h _ _ (axis_unit i) (trace_one hs) hax
  have hd : 0 < 1-8*e := by linarith
  have hr : 0 < Real.sqrt (2*(1-8*e)*c) := by positivity
  have hi := (le_div_iff₀ hr).mp hj.1
  have hj' : A j i ≠ 0 := by
    intro hz
    rw [scale_lin,axis_lin,show F j i = 0 from hz,mul_zero] at hi
    exact (by positivity : 0 < (1+3*e)*Real.sqrt (2*(1-8*e)*c)).not_ge hi
  have ho (l : Fin n) (hl : l ∉ S) : (Real.sqrt n • F j) l = 0 := by
    have hl' := hh j hj' l (fun h => hl (hS h))
    simp [F,hl']
  rw [test_score hs _ ho,scale_norm,hf,mul_one,Real.sq_sqrt hn₀.le,hcard] at hv
  exact hn.not_ge hv

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike

/-! ## AsymptoticBlock -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike
open Stage.Pivot
variable {n b M : ℕ} {e α : ℝ}

theorem fitting (hn : 1 ≤ (n:ℝ)) (hl : 1 ≤ Real.log n) (ha : 120 ≤ α)
    (hb : (b:ℝ) ≤ Real.log n+1) (hm : M ≤ n) :
    M*2^(18*b) ≤ polynomial α n := by
  have hp : 0 < (n:ℝ) := by linarith
  have hv : (M:ℝ) ≤ n := by exact_mod_cast hm
  have hh : (M:ℝ)*2^(18*b) ≤ polynomial α n := by
    refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans ?_
    rw [← Real.log_le_log_iff (by positivity) (poly_pos _ _),
      Real.log_mul hp.ne' (by positivity),Real.log_pow]
    apply le_trans _ (poly_log _ _)
    push_cast
    have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) b),
      mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ Real.log n)]
  exact_mod_cast hh

theorem log_margin (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ a*n := by
  filter_upwards [large 1,eventually_exp 1 1 ha] with n hn hh
  rw [Real.log_le_iff_le_exp (by linarith)]
  simpa using hh

theorem obstruction_eventually (he : 0 < e) (hu : e ≤ 1/20) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let B := polynomial (degree₁ e R) n
      ∃ A : Fin B → Vec n, (∀ j, radiusSq (A j) = 1) ∧
        (∀ u, radiusSq u = 1 → ∃ j, Real.sqrt (Real.log n/n)/6 ≤ lin u (A j)) ∧
        ¬Star₁ (fun j => Real.sqrt n • A j) Finset.univ e (Real.log B) := by
  let α := degree₁ e R
  have ha : 120 ≤ α := (le_div_iff₀ he).mpr (by linarith : 120*e ≤ 6) |>.trans
    (degree_bounds he hu R).1
  have hp : 0 < α := by linarith
  filter_upwards [large 1,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1),log_margin (e/(32*(α+1))) (by positivity)] with n hn hl ht
  change 1 ≤ Real.log n at hl
  have hn' : 0 < (n:ℝ) := by linarith
  have hn₀ : 0 < n := by exact_mod_cast hn'
  have hl' : 0 < Real.log n := by linarith
  let B := polynomial α n
  let c := Real.log B
  let b := ⌈Real.log n⌉₊
  let m := ⌈4*c/e⌉₊
  let M := ⌈(n:ℝ)/b⌉₊
  have hc : α*Real.log n ≤ c := poly_log _ _
  have hc' : c ≤ α*Real.log n+1 := poly_upper hp hn
  have hc₀ : 0 < c := (mul_pos hp hl').trans_le hc
  have hb : Real.log n ≤ b := Nat.le_ceil _
  have hb' : (b:ℝ) ≤ Real.log n+1 := (Nat.ceil_lt_add_one hl'.le).le
  have hb₀ : 1 ≤ (b:ℝ) := hl.trans hb
  have hb₁ : 0 < (b:ℝ) := hl'.trans_le hb
  have hm : 4*c/e ≤ m := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 4*c/e+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*c/e)).le
  have hm₀ : 0 < (m:ℝ) := (by positivity : 0 < 4*c/e).trans_le hm
  have hbm : b ≤ m := Nat.ceil_mono ((le_div_iff₀ he).mpr (by
    linarith [mul_le_mul_of_nonneg_right ha hl'.le,mul_le_mul_of_nonneg_right hu hl'.le]))
  have hmn : 2*(m:ℝ) ≤ n := by
    apply le_of_mul_le_mul_right _ he
    rw [div_mul_eq_mul_div] at ht
    have h := (le_div_iff₀ (by positivity : 0 < 32*(α+1))).mp ht
    have h' := mul_le_mul_of_nonneg_right hm' he.le
    rw [add_mul,div_mul_cancel₀ _ he.ne'] at h'
    linarith [mul_pos hp hl']
  have hmn' : m ≤ n := by exact_mod_cast (by linarith : (m:ℝ) ≤ n)
  have hb₂ : (b:ℝ) ≤ n := by exact_mod_cast hbm.trans hmn'
  have hM : (n:ℝ)/b ≤ M := Nat.le_ceil _
  have hM' : 0 < (M:ℝ) := (by positivity : 0 < (n:ℝ)/b).trans_le hM
  have hM₀ : M ≤ n := Nat.ceil_le.mpr (div_le_self hn'.le hb₀)
  have hpart : n ≤ M*b := by exact_mod_cast (div_le_iff₀ hb₁).mp hM
  have hx : 1+2*e < (n:ℝ)/m := by rw [lt_div_iff₀ hm₀];nlinarith
  obtain ⟨A,ha₁,ha₂,ha₃⟩ := obstruction hb₀ hM' hpart hbm hmn' he hu hc₀
    (by linarith [(div_le_iff₀ he).mp hm]) hx ⟨0,hn₀⟩ (fitting hn hl ha hb' hM₀)
  refine ⟨A,ha₁,fun u hu => ?_,ha₃⟩
  obtain ⟨j,hj⟩ := ha₂ u hu
  refine ⟨j,le_trans ?_ hj⟩
  have h₁ : (M:ℝ) ≤ n/(b:ℝ)+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)/b)).le
  have h₂ : (M:ℝ)*b ≤ n+b := by
    have hh := mul_le_mul_of_nonneg_right h₁ hb₁.le
    rwa [add_mul,div_mul_cancel₀ _ hb₁.ne',one_mul] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,div_pow,mul_pow,one_pow,Real.sq_sqrt hM'.le,Real.sq_sqrt (by positivity),
    show Real.log n/n/6^2 = Real.log n/(n*6^2) by field_simp,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hb hM'.le]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike
