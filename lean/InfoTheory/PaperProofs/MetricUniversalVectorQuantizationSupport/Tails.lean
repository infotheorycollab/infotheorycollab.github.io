module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Rotation
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Int.Interval
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Trajectory
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section

/-! ## Tails -/

/-! ## Tails -/

open MeasureTheory ProbabilityTheory
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

variable {ι : Type*} [Fintype ι] {t e D b : ℝ}

def iid (ι : Type*) [Fintype ι] := Measure.pi (fun _ : ι => gaussianReal 0 1)
instance : IsProbabilityMeasure (iid ι) := by unfold iid; infer_instance

def lin (a x : ι → ℝ) := ∑ i, a i*x i
def quad (a x : ι → ℝ) := ∑ i, a i*(x i)^2

theorem linear_transform (a : ι → ℝ) (t : ℝ) :
    ∫ x, Real.exp (t*lin a x) ∂iid ι = Real.exp (t^2/2*(∑ i, (a i)^2)) := by
  have hi (i : ι) : ∫ y, Real.exp (t*(a i*y)) ∂gaussianReal 0 1 =
      Real.exp (t^2/2*(a i)^2) := by
    have h := congrFun (mgf_id_gaussianReal (μ:=0) (v:=1)) (t*a i)
    rw [show t^2/2*(a i)^2 = 0*(t*a i)+(↑(1:NNReal):ℝ)*(t*a i)^2/2 by simp; ring]
    change _ = Real.exp _ at h
    simpa only [mgf,id_eq,mul_assoc] using h
  simp_rw [lin,Finset.mul_sum,Real.exp_sum]
  rw [iid,integral_fintype_prod_eq_prod (fun i y => Real.exp (t*(a i*y)))]
  exact Finset.prod_congr rfl fun i _ => hi i

theorem transform_markov {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f : Ω → ℝ} {E : Set Ω} {a b : ℝ} (hi : ∫ x, Real.exp (f x) ∂ν = Real.exp a)
    (hh : ∀ x ∈ E, b ≤ f x) : ν.real E ≤ Real.exp (a-b) := by
  have hint := Integrable.of_integral_ne_zero (hi.trans_ne (Real.exp_pos a).ne')
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => (Real.exp_pos _).le) hint (Real.exp b)
  rw [hi] at hm
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos b),mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (fun x hx => Real.exp_le_exp.mpr (hh x hx))) (Real.exp_pos b).le) hm

theorem linear_tail (a : ι → ℝ) {V d : ℝ} (hv : 0 < V) (hd : 0 ≤ d)
    (ha : (∑ i, (a i)^2) ≤ V) :
    (iid ι).real {x | d ≤ lin a x} ≤ Real.exp (-d^2/(2*V)) := by
  apply le_trans (transform_markov (b:=d/V*d) (linear_transform a (d/V))
    (fun x hx => mul_le_mul_of_nonneg_left hx (by positivity)))
  rw [Real.exp_le_exp]
  calc
    _ ≤ (d/V)^2/2*V - d/V*d := sub_le_sub (mul_le_mul_of_nonneg_left ha (by positivity)) le_rfl
    _ = _ := by field_simp; ring

theorem quadratic_transform (a : ι → ℝ) (ht : ∀ i, 0 < 1-2*t*a i) :
    ∫ x, Real.exp (t*quad a x) ∂iid ι = Real.exp (∑ i, -Real.log (1-2*t*a i)/2) := by
  have hi (i : ι) : ∫ y, Real.exp (t*(a i*y^2)) ∂gaussianReal 0 1 =
      Real.exp (-Real.log (1-2*t*a i)/2) := by
    have h := tilted (a := -(2*t*a i)) (by simpa [sub_eq_add_neg] using ht i) 0
    simp only [neg_neg,zero_sub,neg_sq,exponent,zero_pow (by decide : 2 ≠ 0),mul_zero,
      zero_div,add_zero,← sub_eq_add_neg] at h
    convert h using 1
    apply integral_congr_ae
    filter_upwards with y
    congr 1
    ring
  simp_rw [quad,Finset.mul_sum,Real.exp_sum]
  rw [iid,integral_fintype_prod_eq_prod (fun i y => Real.exp (t*(a i*y^2)))]
  exact Finset.prod_congr rfl fun i _ => hi i

theorem quadratic_tail (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ht : 0 < t)
    (hb : ∀ i, 2*t*a i ≤ 1/2) (d : ℝ) :
    (iid ι).real {x | d ≤ quad a x} ≤ Real.exp (-t*(d-2*(∑ i, a i))) := by
  have hp (i : ι) : 0 < 1-2*t*a i := by linarith [hb i]
  apply le_trans (transform_markov (b:=t*d) (quadratic_transform a hp)
    (fun x hx => mul_le_mul_of_nonneg_left hx ht.le))
  rw [Real.exp_le_exp,show -t*(d-2*∑ i, a i) = 2*t*(∑ i, a i)-t*d by ring,Finset.mul_sum]
  refine sub_le_sub ?_ le_rfl
  apply Finset.sum_le_sum
  intro i _
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr (hp i))
  rw [Real.log_inv] at hi
  have hh : (1-2*t*a i)⁻¹-1 ≤ 2*(2*t*a i) := by
    rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ (hp i)]
    nlinarith [mul_nonneg (by have := ha i; positivity : 0 ≤ 2*t*a i) (sub_nonneg.mpr (hb i))]
  linarith

theorem lin_hw (a : ι → ℝ) (he : 0 < e) (hd : 0 < D) (hb : 0 < b)
    (ha : (∑ i, (a i)^2) ≤ 40*D^2/(e*b)) :
    (iid ι).real {x | lin a x > e/2*D} ≤ Real.exp (-e^3*b/320) := by
  refine (measureReal_mono (by intro x hx; exact le_of_lt (show e/2*D < lin a x from hx))).trans
    ((linear_tail a (by positivity) (by positivity : 0 ≤ e/2*D) ha).trans ?_)
  rw [Real.exp_le_exp]
  exact le_of_eq (by field_simp; ring)

theorem quad_hw (a : ι → ℝ) (he : 0 < e) (hd : 0 < D) (hb : 0 < b)
    (ha : ∀ i, 0 ≤ a i) (hm : ∀ i, a i ≤ 6*D/(e*b)) (hs : (∑ i, a i) ≤ e/8*D) :
    (iid ι).real {x | quad a x > e/2*D} ≤ Real.exp (-e^2*b/96) := by
  let t := e*b/(24*D)
  have ht : 0 < t := by unfold t; positivity
  have hu (i : ι) : 2*t*a i ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (hm i) (by positivity : 0 ≤ 2*t)).trans
      (le_of_eq (by unfold t; field_simp; ring))
  refine (measureReal_mono (by intro x hx; exact le_of_lt (show e/2*D < quad a x from hx))).trans
    ((quadratic_tail a ha ht hu (e/2*D)).trans ?_)
  rw [Real.exp_le_exp]
  calc
    _ ≤ -t*(e/4*D) := mul_le_mul_of_nonpos_left (by linarith) (by linarith)
    _ = _ := by unfold t; field_simp; ring

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Covariance -/

open MeasureTheory ProbabilityTheory
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

variable {J K Ω : Type*} [Fintype J] [Fintype K] [MeasurableSpace Ω]
  {ν : Measure Ω} {n e b D p m : ℝ}

theorem sq_mean {f g : Ω → ℝ} (hf : Integrable (fun w => f w^2) ν)
    (hg : Integrable (fun w => g w^2) ν) (hfg : Integrable (fun w => f w*g w) ν) :
    (∫ w, f w*g w ∂ν)^2 ≤ (∫ w, f w^2 ∂ν)*(∫ w, g w^2 ∂ν) := by
  let x := ∫ w, f w^2 ∂ν
  let y := ∫ w, g w^2 ∂ν
  let z := ∫ w, f w*g w ∂ν
  have hx : 0 ≤ x := integral_nonneg fun w => sq_nonneg _
  have hy : 0 ≤ y := integral_nonneg fun w => sq_nonneg _
  have h (s : ℝ) : 0 ≤ x-2*s*z+s^2*y := by
    have hh : 0 ≤ ∫ w, (f w - s*g w)^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    simp_rw [show ∀ w, (f w-s*g w)^2 = f w^2-2*s*(f w*g w)+s^2*g w^2 by intro; ring] at hh
    have hh' : Integrable (fun w => f w^2-2*s*(f w*g w)) ν := hf.sub (hfg.const_mul _)
    rw [integral_add hh' (hg.const_mul _),integral_sub hf
      (hfg.const_mul _),integral_const_mul,integral_const_mul] at hh
    exact hh
  change z^2 ≤ x*y
  rcases hy.eq_or_lt with he|he
  · by_cases hz : z = 0
    · rw [hz,← he]; simp
    have hh := h ((x+1)/z)
    rw [← he] at hh
    rw [show 2*((x+1)/z)*z = 2*(x+1) by field_simp] at hh
    linarith
  have hh := h (z/y)
  field_simp at hh
  linarith

def cross (ν : Measure Ω) (r : J → Ω → ℝ) (β : K → Ω → ℝ) (ij : J × K) :=
   ∫ w, r ij.1 w*β ij.2 w ∂ν

def trace (ν : Measure Ω) (r : J → Ω → ℝ) := ∑ i, ∫ w, (r i w)^2 ∂ν

theorem cross_bound (r : J → Ω → ℝ) (β : K → Ω → ℝ)
    (hr : ∀ i, Integrable (fun w => r i w^2) ν)
    (hβ : ∀ i, Integrable (fun w => β i w^2) ν)
    (hrβ : ∀ i j, Integrable (fun w => r i w*β j w) ν) :
    (∑ ij, cross ν r β ij ^ 2) ≤ trace ν r * trace ν β := by
  rw [Fintype.sum_prod_type,trace,trace,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => sq_mean (hr i) (hβ j) (hrβ i j)

def linearCoeff (ν : Measure Ω) (r : J → Ω → ℝ) (β : K → Ω → ℝ) (n : ℝ)
    (ij : J × K) := -2/(n*Real.sqrt n)*cross ν r β ij
def quadraticCoeff (ν : Measure Ω) (eig : J → ℝ) (β : K → Ω → ℝ) (n : ℝ)
    (ij : J × K) := eig ij.1*(∫ w, β ij.2 w^2 ∂ν)/n^2

/-- Covariance spectral coordinates. The weighted residual r already includes
the factor λ_i. Both r and β vanish off the success event. The Gaussian rows
are expressed in an orthonormal eigenbasis of E[ββᵀ]. -/
theorem hw (r : J → Ω → ℝ) (β : K → Ω → ℝ) (eig : J → ℝ)
    (hn : 0 < n) (he : 0 < e) (hp : 0 < p) (hd : 0 < D) (hb : 0 < b)
    (hm : 0 < m) (hm' : 80*m ≤ b*e^2)
    (hr : ∀ i, Integrable (fun w => r i w^2) ν)
    (hβ : ∀ i, Integrable (fun w => β i w^2) ν)
    (hrβ : ∀ i j, Integrable (fun w => r i w*β j w) ν)
    (hr' : trace ν r ≤ 2*n*p*D) (hβ' : trace ν β ≤ 5*n^2*D/(e*p*b))
    (hEig : ∀ i, 0 ≤ eig i ∧ eig i ≤ 6/5*p) (hs : (∑ i, eig i) ≤ 2*p*m) :
    (iid (J × K)).real {x | lin (linearCoeff ν r β n) x > e/2*D} ≤
      Real.exp (-e^3*b/320) ∧
    (iid (J × K)).real {x | quad (quadraticCoeff ν eig β n) x > e/2*D} ≤
      Real.exp (-e^2*b/96) := by
  have hnn (i : K) : 0 ≤ ∫ w, β i w^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hnn' : 0 ≤ trace ν β := Finset.sum_nonneg fun i _ => hnn i
  constructor
  · apply lin_hw _ he hd hb
    simp only [linearCoeff,mul_pow,← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left ((cross_bound r β hr hβ hrβ).trans
      (mul_le_mul hr' hβ' hnn' (by positivity))) (sq_nonneg _)).trans ?_
    rw [div_pow,mul_pow,Real.sq_sqrt hn.le]
    exact le_of_eq (by field_simp; ring)
  apply quad_hw _ he hd hb
  · intro ij
    exact div_nonneg (mul_nonneg (hEig _).1 (hnn _)) (sq_nonneg n)
  · intro ij
    have hh := (Finset.single_le_sum (f := fun i => ∫ w, β i w^2 ∂ν)
      (fun i _ => hnn i) (Finset.mem_univ ij.2)).trans hβ'
    refine (div_le_div_of_nonneg_right (mul_le_mul (hEig ij.1).2 hh (hnn _) (by positivity))
      (sq_nonneg n)).trans ?_
    exact le_of_eq (by field_simp)
  rw [Fintype.sum_prod_type]
  simp only [quadraticCoeff,← Finset.sum_div,← Finset.mul_sum,← Finset.sum_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul hs hβ' hnn' (by positivity))
    (sq_nonneg n)).trans ?_
  field_simp
  linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## MetricGrid -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage

variable {n : ℕ} {e d : ℝ}
def roundTo (d x : ℝ) := d * round (x/d)

theorem mesh_error (hd : 0 < d) (x : ℝ) : |roundTo d x-x| ≤ d/2 := by
  have hh := mul_le_mul_of_nonneg_left (abs_sub_round (x/d)) hd.le
  rw [show d * |x/d - (round (x/d):ℝ)| = |d * (x/d-(round (x/d):ℝ))| by rw [abs_mul, abs_of_pos hd],mul_sub,mul_div_cancel₀ _ hd.ne',abs_sub_comm] at hh
  exact hh.trans (le_of_eq (by ring))

def form (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :=
  ∑ i, ∑ j, A i j*x i*x j

theorem perturbation (A B : Fin n → Fin n → ℝ) (hd : 0 < d) (hab : ∀ i j, |B i j-A i j| ≤ d)
    (x : Fin n → ℝ) :
    |form B x-form A x| ≤ n*d*(∑ i, (x i)^2) := by
  unfold form
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, d*((x i)^2+(x j)^2)/2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      rw [← sub_mul,← sub_mul,mul_assoc,abs_mul]
      have hh : |x i*x j| ≤ ((x i)^2+(x j)^2)/2 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg (x i+x j)],by nlinarith [sq_nonneg (x i-x j)]⟩
      exact (mul_le_mul (hab i j) hh (abs_nonneg _) hd.le).trans (le_of_eq (by ring))
    _ = _ := by
      simp only [← Finset.sum_div,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

def mesh (n : ℕ) (e : ℝ) := e/8/(4*(n:ℝ)^2)
def rounded (e : ℝ) (A : Fin n → Fin n → ℝ) (i j : Fin n) := roundTo (mesh n e) (A i j)
def Regular (e : ℝ) (A : Fin n → Fin n → ℝ) :=
  (∀ i j, A i j=A j i) ∧ (∀ i j, |A i j| ≤ n) ∧ ∀ x, e/8*(∑ i, x i^2) ≤ form A x

theorem relative_grid (hn : 1 ≤ (n:ℝ)) (he : 0 < e) (A : Fin n → Fin n → ℝ)
    (ha : Regular e A) :
    (∀ i j, rounded e A i j = rounded e A j i) ∧
    ∀ x, (1-1/(4*n))*form A x ≤ form (rounded e A) x ∧
      form (rounded e A) x ≤ (1+1/(4*n))*form A x := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hd : 0 < mesh n e := by unfold mesh; positivity
  refine ⟨fun i j => congrArg _ (ha.1 i j),fun x => ?_⟩
  have hh := perturbation A (rounded e A) hd (fun i j =>
    (mesh_error hd (A i j)).trans (by linarith)) x
  rw [show (n:ℝ)*mesh n e*(∑ i, x i^2) = (e/8*(∑ i, x i^2))/(4*n) by
    unfold mesh; field_simp] at hh
  have hv := abs_le.mp (hh.trans (div_le_div_of_nonneg_right (ha.2.2 x) (by positivity)))
  simp only [div_eq_mul_inv] at hv ⊢
  constructor <;> linarith

theorem grid (hn : 1 ≤ (n:ℝ)) (he : 0 < e) (hu : e ≤ 1) :
    ∃ S : Finset (Fin n → Fin n → ℝ), (S.card:ℝ) ≤ Real.exp (n^2*Real.log (128*n^3/e)) ∧
      ∀ A, Regular e A → rounded e A ∈ S := by
  classical
  have hn' : 0 < (n:ℝ) := by linarith
  let d := mesh n e
  have hd : 0 < d := by unfold d mesh; positivity
  let m := ⌊(n:ℝ)/d+1/2⌋
  have hm : 0 ≤ m := Int.floor_nonneg.mpr (by positivity)
  let X := Set.Icc (-m) m
  let F (u : Fin n → Fin n → X) (i j : Fin n) := d * ((u i j).1:ℝ)
  refine ⟨Finset.univ.image F,?_,?_⟩
  · have hh : (Fintype.card X:ℝ) ≤ 128*n^3/e := by
      have hc : (Fintype.card X:ℤ) = m+1-(-m) := Int.card_fintype_Icc_of_le _ _ (by omega)
      have hv : (Fintype.card X:ℝ) = (m:ℝ)+1-(-m:ℝ) := by exact_mod_cast hc
      rw [hv]
      have hf : (m:ℝ) ≤ n/d+1/2 := Int.floor_le _
      rw [show (n:ℝ)/d = 32*n^3/e by unfold d mesh; field_simp; ring] at hf
      have hq : 1 ≤ (n:ℝ)^3/e := (le_div_iff₀ he).mpr (by
        rw [one_mul]; exact hu.trans (one_le_pow₀ hn))
      simp only [div_eq_mul_inv] at hf hq ⊢
      linarith
    refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,← pow_mul,
      ← sq,Nat.cast_pow,show (n:ℝ)^2 = ↑(n^2) by push_cast; rfl,Real.exp_nat_mul,
      Real.exp_log (by positivity)]
    exact pow_le_pow_left₀ (by positivity) hh _
  intro A ha
  have hi (i j : Fin n) : round (A i j/d) ∈ X := by
    have hh := abs_sub_round (A i j/d)
    have hv := abs_le.mp (ha.2.1 i j)
    have hq : |(round (A i j/d):ℝ)| ≤ n/d+1/2 := by
      rw [abs_le]
      have ht := abs_le.mp hh
      constructor
      · have hi := div_le_div_of_nonneg_right hv.1 hd.le
        rw [neg_div] at hi
        linarith
      · linarith [div_le_div_of_nonneg_right hv.2 hd.le]
    exact abs_le.mp (Int.le_floor.mpr (by simpa using hq))
  exact Finset.mem_image.mpr ⟨fun i j => ⟨_,hi i j⟩,Finset.mem_univ _,rfl⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage

/-! ## Windows -/

open MeasureTheory ProbabilityTheory WithLp Real
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {ι : Type*} [Fintype ι]

theorem projected (a : ι → ℝ) :
    (iid ι).map (lin a) = gaussianReal 0 (∑ i, (a i)^2).toNNReal := by
  let A : EuclideanSpace ℝ ι := toLp 2 a
  have he : lin a = (innerSL ℝ A) ∘ toLp 2 := by
    ext z
    simp [lin,A,PiLp.inner_apply,mul_comm]
  rw [he,iid,← Measure.map_map (by fun_prop) (by fun_prop),map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian,
    innerSL_apply_norm,EuclideanSpace.norm_sq_eq]
  simp [A]

theorem window (a : ι → ℝ) (ha : 1 ≤ ∑ i, (a i)^2) (c : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (iid ι).real {z | |lin a z-c| ≤ d} ≤ d := by
  let v := (∑ i, (a i)^2).toNNReal
  have hv : 1 ≤ (v:ℝ) := by unfold v; exact ha.trans (Real.le_coe_toNNReal _)
  have hv' : v ≠ 0 := fun h => by norm_num [h] at hv
  have hh : {z | |lin a z-c| ≤ d} = lin a ⁻¹' Set.Icc (c-d) (c+d) := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_Icc,abs_le]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [Measure.real,hh,← Measure.map_apply (by unfold lin; fun_prop) measurableSet_Icc,
    projected,gaussianReal_apply_eq_integral _ hv',
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  have hs : 2 ≤ Real.sqrt (2*Real.pi*(v:ℝ)) := by
    have hvp : 0 < (v:ℝ) := by linarith
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    nlinarith [Real.pi_gt_three]
  have hq (w : ℝ) : gaussianPDFReal 0 v w ≤ 1/2 := by
    unfold gaussianPDFReal
    have hu : 0 < (v:ℝ) := by linarith
    calc
      _ ≤ (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹*1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
          (by positivity)
      _ ≤ _ := by rw [mul_one,← one_div]; exact one_div_le_one_div_of_le (by norm_num) hs
  refine (integral_mono (integrable_gaussianPDFReal 0 v).integrableOn
    (integrableOn_const (measure_Icc_lt_top.ne)) hq).trans ?_
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by linarith)]
  exact le_of_eq (by ring)

variable {n B : ℕ}
def col (u : Fin n → ℝ) (j : Fin B) (ij : Fin n × Fin B) :=
  if ij.2=j then u ij.1 else 0

theorem col_sq {u : Fin n → ℝ} (hu : ∑ i, (u i)^2 = 1) (j : Fin B) :
    ∑ ij, col u j ij ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  simpa [col] using hu

theorem gap_window {u : Fin n → ℝ} (hu : ∑ i, (u i)^2 = 1)
    {j k : Fin B} (hjk : j ≠ k) {d : ℝ} (hd : 0 ≤ d) :
    (iid (Fin n × Fin B)).real {z | |lin (col u j) z-lin (col u k) z| ≤ d} ≤ d := by
  let a := fun ij => col u j ij - col u k ij
  have h : (∑ ij, a ij^2) = 2 := by
    have he (ij) : a ij^2 = col u j ij^2+col u k ij^2 := by
      unfold a col
      split_ifs with h₁ h₂ <;> grind
    simp_rw [he]
    rw [Finset.sum_add_distrib,col_sq hu,col_sq hu]; norm_num
  have hv := window a (by linarith) 0 hd
  simpa [a,lin,sub_mul,Finset.sum_sub_distrib] using hv

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Rounded -/

open MeasureTheory ProbabilityTheory
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {ι : Type*} [Fintype ι] {n B : ℕ} {d : ℝ}

omit [Fintype ι] in
theorem union_bound {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {E : Set Ω} (S : Finset ι) (F : ι → Set Ω)
    (hc : ∀ x ∈ E, ∃ i ∈ S, x ∈ F i) (hh : ∀ i ∈ S, ν.real (F i) ≤ d) :
    ν.real E ≤ S.card*d := by
  have hv : E ⊆ ⋃ i ∈ S, F i := by simpa [Set.subset_def] using hc
  refine (measureReal_mono (μ:=ν) hv (measure_ne_top ν _)).trans ((measureReal_biUnion_finset_le S F).trans ?_)
  simpa using Finset.sum_le_sum hh

theorem coordinate (i : ι) (hd : 0 < d) :
    (iid ι).real {z | d < |z i|} ≤ 2*Real.exp (-d^2/2) := by
  classical
  let a (c : ℝ) (j : ι) := if j = i then c else 0
  let U := {z | d ≤ lin (a 1) z}
  let V := {z | d ≤ lin (a (-1)) z}
  have he : {z : ι → ℝ | d < |z i|} ⊆ U ∪ V := by
    intro z hz
    simpa [U,V,lin,a] using (lt_abs.mp hz).imp le_of_lt le_of_lt
  refine (measureReal_mono he).trans ((measureReal_union_le _ _).trans ?_)
  have hu := linear_tail (a 1) zero_lt_one hd.le (by simp [a])
  have hv := linear_tail (a (-1)) zero_lt_one hd.le (by simp [a])
  rw [two_mul]
  simpa [U,V] using add_le_add hu hv

def cutoff (n : ℕ) := 10*Real.sqrt (Real.log n)
def quantize (x : (Fin n × Fin B) → ℝ) (ij : Fin n × Fin B) :=
  Stage.roundTo (1/(n:ℝ)^15) (max (-cutoff n) (min (cutoff n) (x ij)))

def bounded (n B : ℕ) := {x : (Fin n × Fin B) → ℝ | ∀ ij, |x ij| ≤ cutoff n}
def resolution (n : ℕ) := Real.sqrt n/(n:ℝ)^15

theorem truncated (hn : 2 ≤ (n:ℝ)) (B : ℕ) :
    (iid (Fin n × Fin B)).real (bounded n B)ᶜ ≤ B/(n:ℝ)^45 := by
  have hp : 1 < (n:ℝ) := by linarith
  have hn' : 0 < (n:ℝ) := by linarith
  have hl := Real.log_pos hp
  have hc : 0 < cutoff n := by unfold cutoff; positivity
  refine (union_bound _ Finset.univ (fun i => {z | cutoff n < |z i|}) ?_
    (fun i _ => coordinate i hc)).trans ?_
  · intro z hz
    simpa [bounded] using hz
  · rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      cutoff,mul_pow,Real.sq_sqrt hl.le,show -(10^2*Real.log n)/2 = -(50*Real.log n) by ring,
      Real.exp_neg,show 50*Real.log n = ↑(50:ℕ)*Real.log n by norm_num,Real.exp_nat_mul,
      Real.exp_log hn']
    push_cast
    have hh : 2 ≤ (n:ℝ)^4 := hn.trans (le_self_pow₀ hp.le (by decide))
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) B)]

theorem distance (hn : 0 < (n:ℝ)) {z : Fin n × Fin B → ℝ} (hz : z ∈ bounded n B)
    (j : Fin B) : (∑ i, (quantize z (i,j)-z (i,j))^2) ≤ (resolution n/2)^2 := by
  calc
    _ ≤ ∑ _ : Fin n, (1/(n:ℝ)^15/2)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hh := abs_le.mp (hz (i,j))
      rw [quantize,min_eq_right hh.2,max_eq_right hh.1]
      exact sq_le_sq.mpr ((Stage.mesh_error (by positivity) _).trans (le_abs_self _))
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      resolution]; simp only [div_pow,Real.sq_sqrt hn.le]; ring

theorem score_error (hn : 0 < (n:ℝ)) {z : Fin n × Fin B → ℝ} (hz : z ∈ bounded n B)
    {u : Fin n → ℝ} (hu : ∑ i, (u i)^2 = 1) (j : Fin B) :
    |lin (col u j) (quantize z)-lin (col u j) z| ≤ resolution n/2 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i => quantize z (i,j)-z (i,j))
  rw [hu,one_mul] at hh
  have hd : 0 ≤ resolution n/2 := by unfold resolution; positivity
  have hv := sq_le_sq.mp (hh.trans (distance hn hz j))
  rw [abs_of_nonneg hd] at hv
  simpa [lin,col,Fintype.sum_prod_type,mul_sub,Finset.sum_sub_distrib] using hv

def best (u : Fin n → ℝ) (z : Fin n × Fin B → ℝ) (j : Fin B) :=
  ∀ i, lin (col u i) z ≤ lin (col u j) z

theorem argmax (hn : 2 ≤ (n:ℝ)) {u : Fin n → ℝ} (hu : ∑ i, (u i)^2 = 1) :
    (iid (Fin n × Fin B)).real {z | ∃ j k, best u z j ∧ best u (quantize z) k ∧ j ≠ k} ≤
      (B:ℝ)^2*resolution n := by
  let S := Finset.univ.offDiag (α := Fin B)
  let F (jk : Fin B × Fin B) := {z | |lin (col u jk.1) z-lin (col u jk.2) z| ≤ resolution n}
  have hn' : 0 < (n:ℝ) := by linarith
  have hd : 0 ≤ resolution n := by unfold resolution; positivity
  have he : {z : Fin n × Fin B → ℝ | ∃ j k, best u z j ∧ best u (quantize z) k ∧ j ≠ k}
      ⊆ (bounded n B)ᶜ ∪ ⋃ jk ∈ S, F jk := by
    rintro z ⟨j,k,hj,hk,hjk⟩
    by_cases hz : z ∈ bounded n B
    · right
      apply Set.mem_biUnion (by simp [S,hjk] : (j,k) ∈ S)
      change |lin (col u j) z - lin (col u k) z| ≤ resolution n
      exact abs_le.mpr ⟨by linarith [hj k],by
        linarith [hk j,(abs_le.mp (score_error hn' hz hu j)).1,
          (abs_le.mp (score_error hn' hz hu k)).2]⟩
    exact Or.inl hz
  refine (measureReal_mono he).trans ((measureReal_union_le _ _).trans ?_)
  have hS : (iid (Fin n × Fin B)).real (⋃ jk ∈ S, F jk) ≤ (S.card:ℝ)*resolution n := by
    apply union_bound _ S F
    · simp
    intro jk hjk
    exact gap_window hu (Finset.mem_offDiag.mp hjk).2.2 hd
  have hs : (S.card:ℝ)+(B:ℝ) = (B:ℝ)^2 := by
    have h : S.card+B=B^2 := by
      rw [show S = (Finset.univ : Finset (Fin B)).offDiag from rfl,Finset.offDiag_card,
        Finset.card_univ,Fintype.card_fin,sq]
      exact Nat.sub_add_cancel (Nat.le_mul_self _)
    exact_mod_cast h
  refine (add_le_add (truncated hn B) hS).trans ?_
  have hh : (B:ℝ)/n^45 ≤ B*resolution n := by
    have hh : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
    rw [resolution,div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div₀ (by positivity) hh (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
  rw [← hs,add_mul]
  linarith


theorem crossing (hn : 2 ≤ (n:ℝ)) {u : Fin n → ℝ} (hu : ∑ i, (u i)^2 = 1)
    (a b : ℝ) (B : ℕ) :
    (iid (Fin n × Fin B)).real {z | ∃ j,
      ¬(lin (col u j) z ∈ Set.Icc a b ↔ lin (col u j) (quantize z) ∈ Set.Icc a b)} ≤
      2*B*resolution n := by
  let E (c : ℝ) (j : Fin B) := {z | |lin (col u j) z-c| ≤ resolution n/2}
  have hn' : 0 < (n:ℝ) := by linarith
  have hd : 0 ≤ resolution n := by unfold resolution; positivity
  have he : {z : Fin n × Fin B → ℝ | ∃ j,
      ¬(lin (col u j) z ∈ Set.Icc a b ↔ lin (col u j) (quantize z) ∈ Set.Icc a b)}
      ⊆ (bounded n B)ᶜ ∪ ⋃ j ∈ (Finset.univ : Finset (Fin B)), E a j ∪ E b j := by
    rintro z ⟨j,hj⟩
    by_cases hz : z ∈ bounded n B
    · right
      apply Set.mem_biUnion (Finset.mem_univ j)
      have h := abs_le.mp (score_error hn' hz hu j)
      simp only [Set.mem_Icc] at hj
      simp only [E,Set.mem_union,Set.mem_ofPred_eq,abs_le]
      grind
    exact Or.inl hz
  refine (measureReal_mono he).trans ((measureReal_union_le _ _).trans ?_)
  have hS : (iid (Fin n × Fin B)).real
      (⋃ j ∈ (Finset.univ : Finset (Fin B)), E a j ∪ E b j) ≤ (B:ℝ)*resolution n := by
    rw [show (B:ℝ) = ((Finset.univ : Finset (Fin B)).card:ℝ) by simp]
    apply union_bound _ _ (fun j => E a j ∪ E b j)
    · simp
    intro j _
    apply (measureReal_union_le _ _).trans
    exact (add_le_add (window _ (col_sq hu j).ge _ (div_nonneg hd (by norm_num)))
      (window _ (col_sq hu j).ge _ (div_nonneg hd (by norm_num)))).trans (add_halves _).le
  refine (add_le_add (truncated hn B) hS).trans ?_
  have hh : (B:ℝ)/n^45 ≤ B*resolution n := by
    have hh : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
    rw [resolution,div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div₀ (by positivity) hh (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
  linarith

theorem quadratic_displacement (hn : 2 ≤ (n:ℝ)) {z : Fin n × Fin B → ℝ}
    (hz : z ∈ bounded n B) (j : Fin B) {K : ℝ} (hk : Real.sqrt (Real.log n) ≤ K)
    (P : Space n →L[ℝ] Space n) (hp : ‖P‖ ≤ 1/K) :
    let x : Space n := WithLp.toLp 2 (fun i => z (i,j))
    let y : Space n := WithLp.toLp 2 (fun i => quantize z (i,j))
    |inner ℝ y (P y)-inner ℝ x (P x)| ≤ 11/(n:ℝ)^14 := by
  intro x y
  have hn' : 0 < (n:ℝ) := by linarith
  have hl := Real.log_pos (by linarith : 1 < (n:ℝ))
  have hk' := (Real.sqrt_pos.mpr hl).trans_le hk
  have hq : ‖x‖ ≤ 10*Real.sqrt n*K := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin n, (10*K)^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs,sq_abs]
        exact sq_le_sq.mpr (((hz (i,j)).trans (mul_le_mul_of_nonneg_left hk
          (by norm_num : (0:ℝ) ≤ 10))).trans (le_abs_self _))
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_pow]; simp only [mul_pow,Real.sq_sqrt hn'.le]; ring
  have hd : ‖y-x‖ ≤ resolution n/2 := by
    apply le_of_sq_le_sq _ (by unfold resolution; positivity)
    rw [EuclideanSpace.norm_sq_eq]
    simpa [x,y] using distance hn' hz j
  have hK : (1:ℝ)/2 ≤ K := by
    have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at hu
    have hv := Real.log_le_log (by norm_num) hn
    apply le_trans _ hk
    rw [Real.le_sqrt (by norm_num) hl.le]
    linarith
  have hs : resolution n/2 ≤ Real.sqrt n*K := by
    rw [resolution,div_eq_mul_one_div (Real.sqrt n),mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hu : 1 ≤ (n:ℝ)^15 := one_le_pow₀ (by linarith)
    exact (show 1/(n:ℝ)^15/2 ≤ 1/2 from div_le_div_of_nonneg_right
      ((div_le_one (by positivity)).mpr hu) (by norm_num)).trans hK
  have hy : ‖y‖ ≤ 11*Real.sqrt n*K := by linarith [norm_sub_norm_le y x]
  rw [show inner ℝ y (P y)-inner ℝ x (P x) =
    inner ℝ (y-x) (P y)+inner ℝ x (P (y-x)) by
      rw [map_sub,inner_sub_left,inner_sub_right]; ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _)).trans ?_)
  have hm {x y : Space n} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
      ‖x‖*‖P y‖ ≤ a*(1/K*b) :=
    mul_le_mul hx ((P.le_opNorm y).trans (mul_le_mul hp hy (norm_nonneg _) (by positivity)))
      (norm_nonneg _) ((norm_nonneg _).trans hx)
  refine (add_le_add (hm hd hy) (hm hq hd)).trans ?_
  unfold resolution
  field_simp
  rw [Real.sq_sqrt hn'.le]
  linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Uniform -/

/-! ## SphereNet -/

open MeasureTheory ProbabilityTheory Metric Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {k n : ℕ} {d : ℝ}

def Pack (Y : Set (Space k)) (d : ℝ) (S : Finset (Space k)) :=
  (∀ x ∈ S, x ∈ Y) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d < dist x y

theorem packing {S : Finset (Space k)} {Y : Set (Space k)}
    (hy : ∀ x ∈ Y, ‖x‖ ≤ 1) (hd : 0 < d) (hs : Pack Y d S) :
    (S.card : ℝ) ≤ (1+2/d)^k := by
  let r := d/2
  let μ : Measure (Space k) := volume
  have hr : 0 < r := half_pos hd
  have hdis : PairwiseDisjoint (↑S : Set (Space k)) (fun x => ball x r) := by
    intro x hx y hy hxy
    exact ball_disjoint_ball (by rw [show r+r=d from add_halves _]; exact (hs.2 x hx y hy hxy).le)
  have hv : (⋃ x ∈ S, ball x r) ⊆ ball 0 (1+r) := by
    intro y h
    obtain ⟨x,hx,hyx⟩ := mem_iUnion₂.mp h
    rw [mem_ball,dist_zero_right]
    have hh := hy x (hs.1 x hx)
    have ht := norm_sub_norm_le y x
    rw [mem_ball,dist_eq_norm] at hyx
    linarith
  have hh := measureReal_mono (μ:=μ) hv measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hdis (fun x _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at hh
  let V := μ.real (ball 0 1)
  have hp : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos μ (0 : Space k) zero_lt_one).ne' measure_ball_lt_top.ne
  have hb (x : Space k) {s : ℝ} (hs : 0 < s) : μ.real (ball x s) = s^k * V := by
    rw [measureReal_def,μ.addHaar_ball_of_pos x hs,finrank_euclideanSpace,Fintype.card_fin,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    rfl
  simp only [hb _ hr,hb _ (by positivity : 0 < 1+r),Finset.sum_const,nsmul_eq_mul] at hh
  have hu : 1+r = (1+2/d)*r := by unfold r; field_simp; ring
  rw [hu,mul_pow,mul_assoc] at hh
  exact le_of_mul_le_mul_right hh (by positivity)

theorem net {Y : Set (Space k)} (hy : ∀ x ∈ Y, ‖x‖ ≤ 1) (hd : 0 < d) :
    ∃ S : Finset (Space k), (S.card:ℝ) ≤ (1+2/d)^k ∧ (∀ x ∈ S, x ∈ Y) ∧
      ∀ x ∈ Y, ∃ y ∈ S, dist x y ≤ d := by
  classical
  let P (m : ℕ) := ∃ S, Pack Y d S ∧ S.card = m
  let M := ⌊(1+2/d)^k⌋₊
  have h0 : P 0 := ⟨∅,by simp [Pack],by simp⟩
  obtain ⟨S,hs,hc⟩ := Nat.findGreatest_spec (Nat.zero_le M) h0
  refine ⟨S,packing hy hd hs,hs.1,?_⟩
  intro x hx
  by_contra! hn
  have hn' : x ∉ S := fun h => by exact (hn x h).not_ge (by simpa using hd.le)
  have hh : Pack Y d (insert x S) := by
    constructor
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hx
      exact hs.1 _ hz
    intro y hy z hz hne
    rcases Finset.mem_insert.mp hy with rfl|hy' <;> rcases Finset.mem_insert.mp hz with rfl|hz'
    · contradiction
    · exact hn _ hz'
    · rw [dist_comm]; exact hn _ hy'
    exact hs.2 y hy' z hz' hne
  have hu := Nat.le_findGreatest (P:=P) (n:=M) (Nat.le_floor (packing hy hd hh)) ⟨_,hh,rfl⟩
  rw [Finset.card_insert_of_notMem hn',hc] at hu
  exact (Nat.not_succ_le_self _ hu)

theorem sphere_net (k : ℕ) :
    ∃ S : Finset (Space k), (S.card:ℝ) ≤ 9^k ∧ (∀ x ∈ S, ‖x‖ = 1) ∧
      ∀ x : Space k, ‖x‖ = 1 → ∃ y ∈ S, ‖x-y‖ ≤ 1/4 := by
  simpa [dist_eq_norm, show (1:ℝ)+2*4=9 by norm_num] using net (Y:={x : Space k | ‖x‖ = 1})
    (fun _ hx => le_of_eq hx) (by norm_num : (0:ℝ) < 1/4)

/-- Independent rows of standard Gaussians. -/
def rows (n k : ℕ) := Measure.pi (fun _ : Fin n => iid (Fin k))
instance : IsProbabilityMeasure (rows n k) := by unfold rows; infer_instance

def imageAt (x : Space k) (Z : Fin n → Fin k → ℝ) (i : Fin n) := lin (fun j => x j) (Z i)
def energy (a : Fin n → ℝ) (Z : Fin n → Fin k → ℝ) (x : Space k) := quad a (imageAt x Z)

theorem rows_law {x : Space k} (hx : ‖x‖ = 1) :
    (rows n k).map (imageAt x) = iid (Fin n) := by
  have hu := EuclideanSpace.norm_sq_eq x
  simp only [hx,one_pow,Real.norm_eq_abs,sq_abs] at hu
  have h : Measurable (lin (fun j => x j)) := by unfold lin; fun_prop
  rw [rows,show imageAt (n:=n) x = (fun Z i => lin (fun j => x j) (Z i)) from rfl,
    Measure.pi_map_pi (f:=fun _ => lin (fun j => x j)) (fun _ => h.aemeasurable)]
  simp only [projected,← hu,Real.toNNReal_one]
  rfl

theorem energy_smul (a : Fin n → ℝ) (Z : Fin n → Fin k → ℝ) (x : Space k) (c : ℝ) :
    energy a Z (c • x) = c^2*energy a Z x := by
  have hh (i : Fin n) : imageAt (c • x) Z i = c*imageAt x Z i := by
    unfold imageAt lin
    simp [Finset.mul_sum,mul_assoc]
  simp only [energy,quad,hh,mul_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem normalize_bound (a : Fin n → ℝ) (Z : Fin n → Fin k → ℝ)
    {M : ℝ} (hm : ∀ x : Space k, ‖x‖ = 1 → energy a Z x ≤ M) (x : Space k) :
    energy a Z x ≤ M*‖x‖^2 := by
  by_cases hx : x = 0
  · simp [hx,energy,quad,imageAt,lin]
  have hp := norm_pos_iff.mpr hx
  have hh := hm (‖x‖⁻¹ • x) (norm_smul_inv_norm hx)
  calc
    _ = energy a Z (‖x‖ • ‖x‖⁻¹ • x) := by rw [smul_inv_smul₀ hp.ne']
    _ = _ := energy_smul _ _ _ _
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

theorem net_bound {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (Z : Fin n → Fin k → ℝ)
    {S : Finset (Space k)} (hs : ∀ x : Space k, ‖x‖ = 1 → ∃ y ∈ S, ‖x-y‖ ≤ 1/4)
    {M : ℝ} (hm : 0 < M) (hb : ∀ y ∈ S, energy a Z y ≤ M/2) :
    ∀ x, energy a Z x ≤ M*‖x‖^2 := by
  apply normalize_bound
  intro w hw
  have he : w ∈ sphere (0:Space k) 1 := by simpa
  have hc : Continuous (energy a Z) := by unfold energy quad imageAt lin; fun_prop
  obtain ⟨x,hx,h⟩ := (isCompact_sphere (0:Space k) 1).exists_isMaxOn ⟨w,he⟩ hc.continuousOn
  have hx' : ‖x‖ = 1 := by simpa using hx
  have hp : 0 ≤ energy a Z x := by unfold energy quad; exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)
  obtain ⟨y,hy,hxy⟩ := hs x hx'
  have hu := normalize_bound a Z (M:=energy a Z x) (fun z hz => h (by simpa using hz)) (x-y)
  have hv : energy a Z (x-y) ≤ energy a Z x*(1/4)^2 :=
    hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxy 2) hp)
  have ht : energy a Z x ≤ 4/3*energy a Z y+4*energy a Z (x-y) := by
    unfold energy quad
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hh : imageAt (x-y) Z i = imageAt x Z i-imageAt y Z i := by
      simp [imageAt,lin,sub_mul,Finset.sum_sub_distrib]
    rw [hh]
    have hh' := mul_nonneg (ha i) (sq_nonneg (3*imageAt x Z i-4*imageAt y Z i))
    linarith
  exact (h he).trans (by linarith [hb y hy])

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Uniform -/

open MeasureTheory ProbabilityTheory
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {k l : ℕ} {n m p D b e : ℝ} {a : Fin l → ℝ}

/-- Squared norm bound for the weighted linear map in complementary coordinates. -/
def Uniform (a : Fin l → ℝ) (Z : Fin l → Fin k → ℝ) (M : ℝ) :=
  ∀ x : Space k, energy a Z x ≤ M*‖x‖^2

theorem uniform_tail (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 2*p)
    (hp : 0 < p) (he : 0 < e) (hb : 0 < b)
    (ht : (∑ i, a i) ≤ 2*p*m) (hM : 4000*m ≤ b*e^3)
    (hk : (k:ℝ)*Real.log 9 ≤ e^3*b/10000) :
    (rows l k).real {Z | ¬ Uniform a Z (e^3*b/100*p)} ≤ Real.exp (-e^3*b/2500) := by
  obtain ⟨S,hcard,hs,hn⟩ := sphere_net k
  let T := e^3*b/100*p
  let F (x : Space k) := {Z : Fin l → Fin k → ℝ | T/2 ≤ energy a Z x}
  have hu : 0 < T := by unfold T; positivity
  have hc : ∀ Z ∈ {Z : Fin l → Fin k → ℝ | ¬Uniform a Z T}, ∃ x ∈ S, Z ∈ F x := by
    intro Z hz
    by_contra! h
    exact hz (net_bound (fun i => (ha i).1) Z hn hu (fun y hy => (lt_of_not_ge (h y hy)).le))
  have hd (x : Space k) (hx : x ∈ S) : (rows l k).real (F x) ≤ Real.exp (-e^3*b/2000) := by
    have hm : Measurable (imageAt x (n:=l)) := by unfold imageAt lin; fun_prop
    have hs' : MeasurableSet {w : Fin l → ℝ | T/2 ≤ quad a w} :=
      measurableSet_le measurable_const (by unfold quad; fun_prop)
    rw [show F x = (imageAt x (n:=l)) ⁻¹' {w | T/2 ≤ quad a w} from rfl,measureReal_def,
      ← Measure.map_apply hm hs',rows_law (hs x hx)]
    have hq (i : Fin l) : 2*(1/(8*p))*a i ≤ 1/2 := by
      field_simp; linarith [(ha i).2]
    apply (quadratic_tail a (fun i => (ha i).1) (by positivity) hq (T/2)).trans
    rw [Real.exp_le_exp]
    unfold T
    field_simp
    linarith [mul_le_mul_of_nonneg_left hM hp.le]
  refine (union_bound (rows l k) S F hc hd).trans ?_
  calc
    _ ≤ 9^k*Real.exp (-e^3*b/2000) := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = Real.exp ((k:ℝ)*Real.log 9-e^3*b/2000) := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num),← neg_div,neg_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

def leak (a r : Fin l → ℝ) (Z : Fin l → Fin k → ℝ) (x : Space k) :=
  ∑ i, a i*r i*imageAt x Z i

theorem leakage {Z : Fin l → Fin k → ℝ} {M : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hu : Uniform a Z M) (r : Fin l → ℝ) (x : Space k)
    {t : ℝ} (ht : 0 < t) :
    |-2*leak a r Z x| ≤ t*quad a r + M/t * ‖x‖^2 := by
  have hh : ∀ u v : ℝ, |-2*u*v| ≤ t*u^2+v^2/t := by
    intro u v
    rw [abs_le]
    constructor
    · field_simp; nlinarith [sq_nonneg (t*u-v)]
    · field_simp; nlinarith [sq_nonneg (t*u+v)]
  calc
    _ ≤ t*quad a r + energy a Z x / t := by
      unfold leak energy quad
      rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [show -2*(a i*r i*imageAt x Z i) = a i*(-2*r i*imageAt x Z i) by ring,
        abs_mul,abs_of_nonneg (ha i)]
      exact (mul_le_mul_of_nonneg_left (hh _ _) (ha i)).trans (le_of_eq (by ring))
    _ ≤ _ := add_le_add le_rfl ((div_le_div_of_nonneg_right (hu x) ht.le).trans_eq (by ring))

theorem simultaneous {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {Z : Fin l → Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (hn : 0 < n) (hp : 0 < p)
    (he : 0 < e) (hd : 0 < D) (hb : 0 < b) (hu : Uniform a Z (e^3*b/100*p))
    (r : Ω → Fin l → ℝ) (β : Ω → Space k)
    (hr : Integrable (fun w => quad a (r w)) ν)
    (hβ : Integrable (fun w => ‖β w‖^2) ν)
    (hr' : (∫ w, quad a (r w) ∂ν) ≤ 2*n*D)
    (hβ' : (∫ w, ‖β w‖^2 ∂ν) ≤ 5*n^2*D/(e*p*b)) :
    (∫ w, energy a Z (β w) ∂ν)/n^2 ≤ e^2/20*D ∧
    |-2/(n*Real.sqrt n)*(∫ w, leak a (r w) Z (β w) ∂ν)| ≤ 0.64*e*D := by
  let t := e*Real.sqrt n/6
  let M := e^3*b/100*p
  have ht : 0 < t := by unfold t; positivity
  have hm : 0 < M := by unfold M; positivity
  have hq : (∫ w, M*‖β w‖^2 ∂ν) ≤ n^2*(e^2/20*D) := by
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hβ' hm.le).trans ?_
    exact le_of_eq (by unfold M; field_simp; ring)
  constructor
  · rw [div_le_iff₀ (by positivity),mul_comm _ (n^2)]
    exact (integral_mono_of_nonneg (f:=fun w => energy a Z (β w)) (ae_of_all ν fun w => by
      unfold energy quad; exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)) (hβ.const_mul M)
        (ae_of_all ν fun w => hu (β w))).trans hq
  have hl := norm_integral_le_of_norm_le ((hr.const_mul t).add (hβ.const_mul (M/t)))
    (f:=fun w => -2*leak a (r w) Z (β w)) (ae_of_all ν fun w => by
      rw [Real.norm_eq_abs]; exact leakage ha hu _ _ ht)
  simp only [Real.norm_eq_abs,Pi.add_apply,integral_add (hr.const_mul t)
    (hβ.const_mul (M/t)),integral_const_mul] at hl
  rw [div_mul_eq_mul_div,abs_div,abs_of_pos (by positivity : 0 < n*Real.sqrt n),
    div_le_iff₀ (by positivity)]
  refine hl.trans ((add_le_add (mul_le_mul_of_nonneg_left hr' ht.le)
    (mul_le_mul_of_nonneg_left hβ' (by positivity : 0 ≤ M/t))).trans ?_)
  unfold M t
  field_simp
  rw [Real.sq_sqrt hn.le]
  linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
