module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Tails
public import Mathlib.LinearAlgebra.Matrix.Block
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Star

@[expose] public section
noncomputable section

/-! ## Pivot -/

/-! ## Pivot -/

open Matrix
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage
namespace Pivot
variable {k : ℕ}
abbrev Vec (k : ℕ) := Fin k → ℝ
abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

def len (x : Vec k) := Real.sqrt (∑ i, x i^2)

theorem len_nonneg (x : Vec k) : 0 ≤ len x := Real.sqrt_nonneg _
theorem len_sq (x : Vec k) : len x^2 = ∑ i, x i^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem len_bound (x : Vec k) (i : Fin k) : |x i| ≤ len x := by
  apply le_of_sq_le_sq _ (len_nonneg _)
  rw [sq_abs,len_sq]
  exact Finset.single_le_sum (f:=fun j => x j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem cauchy (x y : Vec k) : |x ⬝ᵥ y| ≤ len x * len y := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [len,abs_mul] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => |x i|) (fun i => |y i|)

def small (E : Mat k) (t : ℝ) := ∀ x, len (E *ᵥ x) ≤ t/8*len x

structure Good (H : Mat k) (t : ℝ) : Prop where
  pos : 0 < t
  diag : ∀ i, 6/5*t ≤ H i i ∧ H i i ≤ 7/4*t
  op : small (H - diagonal (fun i => H i i)) t

variable {H : Mat k} {t : ℝ}

theorem diag_apply (d x : Vec k) (i : Fin k) : (diagonal d *ᵥ x) i = d i*x i := by
  simp [mulVec,dotProduct,diagonal_apply]

theorem coercive (h : Good H t) (x : Vec k) : t*len x^2 ≤ x ⬝ᵥ H *ᵥ x := by
  let d := fun i => H i i
  let E := H-diagonal d
  have he := (abs_le.mp ((cauchy x (E *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left (h.op x) (len_nonneg x)))).1
  have hd : 6/5*t*len x^2 ≤ x ⬝ᵥ diagonal d *ᵥ x := by
    rw [len_sq,Finset.mul_sum,dotProduct]
    apply Finset.sum_le_sum
    intro i _
    rw [diag_apply,mul_left_comm,← sq]
    exact mul_le_mul_of_nonneg_right (h.diag i).1 (sq_nonneg _)
  unfold E at he
  rw [sub_mulVec,dotProduct_sub] at he
  linarith [mul_nonneg h.pos.le (sq_nonneg (len x))]

theorem inverse_bound (h : Good H t) (x : Vec k) : t*len x ≤ len (H *ᵥ x) := by
  rcases (len_nonneg x).eq_or_lt with hx|hx
  · rw [← hx,mul_zero]; exact len_nonneg _
  apply le_of_mul_le_mul_left _ hx
  rw [← mul_assoc,mul_comm (len x),mul_assoc,← sq]
  exact (coercive h x).trans ((le_abs_self _).trans (cauchy _ _))

def constrained (H : Mat k) (j : Fin k) : Vec k →ₗ[ℝ] Vec k where
  toFun x i := if i < j then (H *ᵥ x) i else x i
  map_add' x y := by ext i; simp [mulVec_add]; split <;> rfl
  map_smul' c x := by ext i; simp [mulVec_smul]

theorem solve (h : Good H t) (j : Fin k) :
    ∃ x : Vec k, (∀ i, j ≤ i → x i = (1:Mat k) i j) ∧ ∀ i, i < j → (H *ᵥ x) i = 0 := by
  have hi : Function.Injective (constrained H j) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hz : x ⬝ᵥ H *ᵥ x = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hu := congrFun hx i
      by_cases h' : i < j
      · simp [constrained,h'] at hu
        simp [hu]
      simp [constrained,h'] at hu
      simp [hu]
    have hu := nonpos_of_mul_nonpos_right ((coercive h x).trans_eq hz) h.pos
    ext i
    have ht := len_bound x i
    change x i = 0
    nlinarith [sq_nonneg (len x),abs_nonneg (x i),sq_abs (x i)]
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp hi) ((1:Mat k).col j)
  refine ⟨x,fun i hi => ?_,fun i hi => ?_⟩
  · simpa [constrained,hi.not_gt] using congrFun hx i
  simpa [constrained,hi,Matrix.one_apply,hi.ne] using congrFun hx i

theorem residual (h : Good H t) {j : Fin k} (x : Vec k)
    (hx : ∀ i, j ≤ i → x i = (1:Mat k) i j) (hy : ∀ i, i < j → (H *ᵥ x) i = 0)
    (i : Fin k) (hi : j ≤ i) : |(H *ᵥ x) i - H i j| ≤ t/64 := by
  let v : Vec k := Pi.single j 1
  let z := x-v
  let d := fun i => H i i
  let E := H-diagonal d
  have hv : len v = 1 := by simp [len,v,Pi.single_apply,ite_pow]
  have hz (a : Fin k) (ha : j ≤ a) : z a = 0 := by
    simp [z,hx a ha,v,Matrix.one_apply,Pi.single_apply]
  have hzero : z ⬝ᵥ H *ᵥ x = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    rcases lt_or_ge a j with ha|ha
    · simp [hy a ha]
    simp [hz a ha]
  have hdiag : z ⬝ᵥ diagonal d *ᵥ v = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    rw [diag_apply]
    by_cases ha : a = j
    · subst a; simp [hz j le_rfl]
    simp [v,ha]
  have hu : len z ≤ 1/8 := by
    have hh := coercive h z
    have he := (abs_le.mp ((cauchy z (E *ᵥ v)).trans
      (mul_le_mul_of_nonneg_left (h.op v) (len_nonneg z)))).1
    unfold E at he
    rw [sub_mulVec,dotProduct_sub,hdiag,hv] at he
    rw [show H *ᵥ z = H *ᵥ x-H *ᵥ v by rw [show z=x-v from rfl,mulVec_sub],
      dotProduct_sub,hzero] at hh
    apply le_of_mul_le_mul_left _ h.pos
    nlinarith [h.pos,mul_nonneg h.pos.le (sq_nonneg (len z-1/8))]
  have hb := (len_bound (E *ᵥ z) i).trans ((h.op z).trans
    (mul_le_mul_of_nonneg_left hu (by linarith [h.pos] : 0 ≤ t/8)))
  unfold E at hb
  rw [sub_mulVec,Pi.sub_apply,diag_apply,hz i hi,mul_zero,sub_zero] at hb
  unfold z v at hb
  rw [mulVec_sub,mulVec_single_one,Pi.sub_apply,col_apply] at hb
  linarith

end Pivot
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage

/-! ## LU -/

open Matrix
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot
variable {k : ℕ} {H L U A B : Mat k} {t : ℝ}

structure LU (H L U : Mat k) : Prop where
  lower : L.IsLowerTriangular
  unit : ∀ i, L i i = 1
  upper : U.IsUpperTriangular
  eq : L * U = H

@[instance_reducible] def unit_lower (hl : L.IsLowerTriangular) (hu : ∀ i, L i i = 1) : Invertible L :=
  invertibleOfIsUnitDet L (isUnit_iff_ne_zero.mpr
    (hl.det_ne_zero_iff.mpr (fun i => by simp [hu])))

@[instance_reducible] def unit_upper (hl : U.IsUpperTriangular) (hu : ∀ i, U i i = 1) : Invertible U :=
  invertibleOfIsUnitDet U (isUnit_iff_ne_zero.mpr
    (hl.det_ne_zero_iff.mpr (fun i => by simp [hu])))

theorem diag_upper (ha : A.IsUpperTriangular) (hb : B.IsUpperTriangular) (i : Fin k) :
    (A*B) i i = A i i * B i i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · intro j _ hj
    rcases hj.lt_or_gt with h|h
    · rw [ha h,zero_mul]
    rw [hb h,mul_zero]
  simp

theorem diag_lower (ha : A.IsLowerTriangular) (hb : B.IsLowerTriangular) (i : Fin k) :
    (A*B) i i = A i i * B i i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · intro j _ hj
    rcases hj.lt_or_gt with h|h
    · rw [hb h,mul_zero]
    rw [ha h,zero_mul]
  simp

theorem unique (ha : A.IsUpperTriangular) (hu : ∀ i, A i i = 1)
    (hb : (H*A).IsLowerTriangular) (hp : ∀ i, (H*A) i i ≠ 0)
    (h : LU H L U) :
    L = H*A*diagonal (fun i => ((H*A) i i)⁻¹) ∧
      U = diagonal (fun i => (H*A) i i) * A⁻¹ := by
  let _ := unit_lower h.lower h.unit
  let _ := unit_upper ha hu
  have he : U*A = L⁻¹*(H*A) := by
    rw [← h.eq,mul_assoc,inv_mul_cancel_left_of_invertible]
  have ht : (U*A).IsLowerTriangular := he.symm ▸
    (blockTriangular_inv_of_blockTriangular h.lower).mul hb
  have hd : ∀ i, (U*A) i i = (H*A) i i := by
    intro i
    calc
      _ = (L*(U*A)) i i := by rw [diag_lower h.lower ht,h.unit,one_mul]
      _ = _ := by rw [← mul_assoc,h.eq]
  have hh : U*A = diagonal (fun i => (H*A) i i) := by
    ext i j
    rcases lt_trichotomy i j with h'|rfl|h'
    · rw [ht h',diagonal_apply_ne _ h'.ne]
    · rw [hd,diagonal_apply_eq]
    rw [(h.upper.mul ha) h',diagonal_apply_ne _ h'.ne']
  constructor
  · calc
      L = L * (diagonal (fun i => (H*A) i i) * diagonal (fun i => ((H*A) i i)⁻¹)) := by
        rw [diagonal_mul_diagonal,show (fun i => (H*A) i i * ((H*A) i i)⁻¹) =
          fun _ => (1:ℝ) from funext fun i => mul_inv_cancel₀ (hp i),diagonal_one,mul_one]
      _ = _ := by rw [← hh,← mul_assoc,← mul_assoc,h.eq]
  rw [← hh,mul_assoc,mul_inv_of_invertible,mul_one]

theorem off_diag (h : Good H t) (i j : Fin k) (hne : i ≠ j) : |H i j| ≤ t/8 := by
  let E := H-diagonal (fun i => H i i)
  have hh := (len_bound (E *ᵥ Pi.single j 1) i).trans (h.op _)
  unfold E at hh
  simpa [mulVec_single_one,hne,len,Pi.single_apply,ite_pow] using hh

theorem factor (h : Good H t) :
    ∃ L U, LU H L U ∧ (∀ L' U', LU H L' U' → L' = L ∧ U' = U) ∧
      (∀ i, |U i i-H i i| ≤ t/64 ∧ U i i ∈ Set.Icc t (2*t)) ∧
      (∀ i j, j < i → |L i j| ≤ 17/64) := by
  choose x hx hy using solve h
  let A : Mat k := Matrix.of fun i j => x j i
  let B := H*A
  let d := fun i => B i i
  have ha : A.IsUpperTriangular := by
    intro i j hij
    have ht : j < i := hij
    change x j i = 0
    rw [hx j i ht.le,Matrix.one_apply,ite_eq_right ht.ne']
  have hu : ∀ i, A i i = 1 := fun i => (hx i i le_rfl).trans (Matrix.one_apply_eq _)
  have hb : B.IsLowerTriangular := by
    intro i j hij
    exact hy j i hij
  have hd (i j : Fin k) (hj : j ≤ i) : |B i j - H i j| ≤ t/64 :=
    residual h (x j) (hx j) (hy j) i hj
  have hr (i : Fin k) : d i ∈ Set.Icc t (2*t) := by
    have h₁ := abs_le.mp (hd i i le_rfl)
    unfold d
    constructor <;> linarith [(h.diag i).1,(h.diag i).2,h.pos]
  have hp (i : Fin k) : 0 < d i := h.pos.trans_le (hr i).1
  let L := B * diagonal (fun i => (d i)⁻¹)
  let U := diagonal d * A⁻¹
  let _ := unit_upper ha hu
  have hi : (A⁻¹).IsUpperTriangular := blockTriangular_inv_of_blockTriangular ha
  have he (i : Fin k) : U i i = d i := by
    have hh := diag_upper ha hi i
    rw [mul_inv_of_invertible,Matrix.one_apply_eq,hu,one_mul] at hh
    rw [show U=diagonal d*A⁻¹ from rfl,diagonal_mul,← hh,mul_one]
  refine ⟨L,U,⟨?_,?_,?_,?_⟩,fun L' U' h' => unique ha hu hb (fun i => (hp i).ne') h',?_,?_⟩
  · intro i j hij
    unfold L
    rw [mul_diagonal,hb hij,zero_mul]
  · intro i
    unfold L
    rw [mul_diagonal]
    exact mul_inv_cancel₀ (hp i).ne'
  · intro i j hij
    unfold U
    rw [diagonal_mul,hi hij,mul_zero]
  · unfold L U B
    rw [mul_assoc,← mul_assoc (diagonal _) (diagonal _),diagonal_mul_diagonal,
      show (fun i => (d i)⁻¹*d i) = fun _ => (1:ℝ) from
        funext fun i => inv_mul_cancel₀ (hp i).ne',diagonal_one,one_mul,
        mul_assoc,mul_inv_of_invertible,mul_one]
  · intro i
    rw [he]
    exact ⟨hd i i le_rfl,hr i⟩
  intro i j hij
  unfold L
  rw [mul_diagonal,← div_eq_mul_inv,abs_div,abs_of_pos (hp j),div_le_iff₀ (hp j)]
  have ht := abs_le.mp (off_diag h i j hij.ne')
  have hh := abs_le.mp (hd i j hij.le)
  rw [abs_le]
  constructor <;> linarith [h.pos,(hr j).1]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot

/-! ## Rounded -/

open Matrix
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot
variable {k : ℕ} {G L U : Mat k} {τ δ : Vec k}

theorem dyadic (hu : ∀ i, 0 < U i i) (ht : ∀ i, 0 < τ i) :
    ∃ a : Fin k → ℤ, ∀ i, (2:ℝ)^(a i) ∈ Set.Ioc (τ i/(4*U i i)) (τ i/(2*U i i)) := by
  refine Classical.axiomOfChoice (r:=fun i (a : ℤ) => (2:ℝ)^a ∈ Set.Ioc (τ i/(4*U i i)) (τ i/(2*U i i))) ?_
  intro i
  have hp := hu i
  obtain ⟨a,ha,hb⟩ := exists_mem_Ico_zpow (show 0 < τ i/(2*U i i) from
    div_pos (ht i) (by positivity)) (by norm_num : (1:ℝ) < 2)
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at hb
  refine ⟨a,?_,ha⟩
  field_simp at hb ⊢
  linarith

def back (U : Mat k) (w δ : Vec k) (i : Fin k) : ℤ :=
  round ((w i - ∑ j, if i < j then U i j * ((back U w δ j:ℝ)*δ j) else 0)/(U i i*δ i))
termination_by k-i.val
decreasing_by omega

def quant (U : Mat k) (w δ : Vec k) (i : Fin k) := (back U w δ i:ℝ)*δ i

theorem local_error (w : Vec k) (h : U.IsUpperTriangular)
    (hu : ∀ i, 0 < U i i) (hd : ∀ i, 0 < δ i)
    (ht : ∀ i, δ i ≤ τ i/(2*U i i)) (i : Fin k) :
    |(U *ᵥ quant U w δ) i - w i| ≤ τ i/4 := by
  let s := ∑ j, if i < j then U i j*quant U w δ j else 0
  let q := (w i-s)/(U i i*δ i)
  have hb : back U w δ i = round q := by rw [back]; rfl
  have he : (U *ᵥ quant U w δ) i = s + U i i * quant U w δ i := by
    apply sub_eq_iff_eq_add'.mp
    unfold s
    rw [mulVec,dotProduct,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rcases hji.lt_or_gt with hl|hl
      · simp [h hl]
      simp [hl]
    simp
  have hp := hu i
  have hr := hd i
  have he' : (U *ᵥ quant U w δ) i - w i = -((q-round q)*(U i i*δ i)) := by
    rw [he,quant,hb,sub_mul,show q*(U i i*δ i)=w i-s by unfold q; field_simp]
    ring
  rw [he',abs_neg,abs_mul,abs_of_pos (mul_pos hp hr)]
  refine (mul_le_mul_of_nonneg_right (abs_sub_round q) (mul_pos hp hr).le).trans ?_
  linarith [(le_div_iff₀ (by positivity : 0 < 2*U i i)).mp (ht i)]

theorem component (h : LU G L U) (hl : ∀ i j, j < i → |L i j| ≤ 1)
    (ht : Monotone τ) {β y : Vec k}
    (hb : ∀ i, |(U *ᵥ β) i - (L⁻¹ *ᵥ y) i| ≤ τ i/4) (i : Fin k) :
    |(G *ᵥ β) i-y i| ≤ k * τ i/4 := by
  let _ := unit_lower h.lower h.unit
  have he : G *ᵥ β - y = L *ᵥ (U *ᵥ β - L⁻¹ *ᵥ y) := by
    rw [mulVec_sub,mulVec_mulVec,mulVec_mulVec,h.eq,mul_inv_of_invertible,one_mulVec]
  rw [← Pi.sub_apply,he,mulVec,dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ht' : 0 ≤ τ i/4 := (abs_nonneg _).trans (hb i)
  calc
    _ ≤ ∑ _ : Fin k, τ i/4 := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,Pi.sub_apply]
      rcases lt_trichotomy j i with hj|rfl|hj
      · exact (mul_le_mul (hl i j hj) ((hb j).trans
          (div_le_div_of_nonneg_right (ht hj.le) (by norm_num))) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      · simpa [h.unit] using hb j
      rw [h.lower hj,abs_zero,zero_mul]
      exact ht'
    _ = _ := by simp [mul_div_assoc]

variable {n e D p b : ℝ} {a : Vec k}

def tolerance (n e D : ℝ) (a : Vec k) (i : Fin k) :=
  Real.sqrt (e*n*D/(4*(k:ℝ)^3*a i))

theorem distortion (hk : 0 < (k:ℝ)) (hn : 0 < n) (he : 0 < e) (hd : 0 < D)
    (ha : ∀ i, 0 < a i) {x : Vec k}
    (hr : ∀ i, |x i| ≤ k*tolerance n e D a i/4) :
    (∑ i, a i*x i^2)/n ≤ e/64*D := by
  rw [div_le_iff₀ hn]
  calc
    _ ≤ ∑ _ : Fin k, e*n*D/(64*k) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := ha i
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hr i) 2
      rw [sq_abs,div_pow,mul_pow,tolerance,Real.sq_sqrt (by positivity)] at hh
      exact (mul_le_mul_of_nonneg_left hh hi.le).trans_eq (by field_simp;ring)
    _ = _ := by simp;field_simp

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot

/-! ## Covariance -/

open Matrix MeasureTheory
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot
variable {k : ℕ} {G L U : Mat k} {a : Vec k} {n e D b p : ℝ}

structure Params (n e D b p : ℝ) (a : Vec k) : Prop where
  size : 0 < (k:ℝ)
  dim : 0 < n
  eps : 0 < e
  tiny : e ≤ 1/20
  target : 0 < D
  cost : 0 < p
  budget : 0 < b
  sorted : Antitone a
  floor : ∀ i, e/2*p ≤ a i

theorem Params.positive (h : Params n e D b p a) (i : Fin k) : 0 < a i :=
  (mul_pos (half_pos h.eps) h.cost).trans_le (h.floor i)

theorem Params.tau (h : Params n e D b p a) :
    (∀ i, 0 < tolerance n e D a i) ∧ Monotone (tolerance n e D a) := by
  have hn := h.dim
  have hk := h.size
  have he := h.eps
  have hd := h.target
  constructor
  · intro i
    have hi := h.positive i
    unfold tolerance; positivity
  intro i j hij
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_left (by positivity)
    (mul_pos (by positivity) (h.positive j))
    (mul_le_mul_of_nonneg_left (h.sorted hij) (by positivity))

def Stable (G : Mat k) (n b : ℝ) :=
  ∀ x, b*len x^2 ≤ n*len (G *ᵥ x)^2

theorem stable {H : Mat k} (hn : 0 < n) (hb : 0 < b) (h : Good H (Real.sqrt b))
    (hs : H = Real.sqrt n • G) : Stable G n b := by
  intro x
  have hh := pow_le_pow_left₀ (mul_nonneg h.pos.le (len_nonneg _)) (inverse_bound h x) 2
  rw [mul_pow,Real.sq_sqrt hb.le,hs,smul_mulVec,len_sq (Real.sqrt n • _)] at hh
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Real.sq_sqrt hn.le,← Finset.mul_sum,← len_sq] at hh
  exact hh

def Loss (a x : Vec k) (n : ℝ) := (∑ i, a i*x i^2)/n

theorem Params.residual (h : Params n e D b p a) {x : Vec k} (hx : Loss a x n ≤ e/64*D) :
    len x^2 ≤ n*D/(32*p) := by
  have he := h.eps
  have hp := h.cost
  have ht : e/2*p*len x^2 ≤ ∑ i, a i*x i^2 := by
    rw [len_sq,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.floor i) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < e/2*p by positivity)
  exact ht.trans (((div_le_iff₀ h.dim).mp hx).trans_eq (by field_simp;ring))

theorem beta_bound (h : Params n e D b p a) (hs : Stable G n b) {β y : Vec k}
    (hx : Loss a (G *ᵥ β-y) n ≤ e/64*D) :
    len β^2 ≤ n/b * (2*len y^2+n*D/(16*p)) := by
  have hh : len (G *ᵥ β)^2 ≤ 2*len y^2+2*len (G *ᵥ β-y)^2 := by
    simp only [len_sq,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Pi.sub_apply]
    nlinarith [sq_nonneg ((G *ᵥ β) i-2*y i)]
  apply le_of_mul_le_mul_left _ h.budget
  refine (hs β).trans ((mul_le_mul_of_nonneg_left hh h.dim.le).trans ?_)
  have hb := h.budget
  have hp := h.cost
  rw [← mul_assoc,mul_div_cancel₀ _ hb.ne']
  exact mul_le_mul_of_nonneg_left (by rw [show n*D/(16*p)=2*(n*D/(32*p)) by ring];linarith [h.residual hx]) h.dim.le

theorem covariance {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (h : Params n e D b p a) (hs : Stable G n b) {β y : Ω → Vec k}
    (hx : ∀ w, Loss a (G *ᵥ β w-y w) n ≤ e/64*D)
    (hi : Integrable (fun w => len (y w)^2) ν)
    (hy : (∫ w, len (y w)^2 ∂ν) ≤ 2.1*n*D/(e*p)) :
    (∫ w, len (β w)^2 ∂ν) ≤ 5*n^2*D/(e*p*b) := by
  have hb := h.budget
  have hp := h.cost
  have he := h.eps
  have hn := h.dim
  have hd := h.target
  have hu : Integrable (fun w => n/b * (2*len (y w)^2+n*D/(16*p))) ν :=
    ((hi.const_mul 2).add (integrable_const _)).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all ν fun w => sq_nonneg (len (β w))) hu
    (ae_of_all ν fun w => beta_bound h hs (hx w))).trans ?_
  rw [integral_const_mul,integral_add (hi.const_mul 2) (integrable_const _),integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul]
  refine (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hy
    (by norm_num : (0:ℝ) ≤ 2)) _) (by positivity : 0 ≤ n/b)).trans ?_
  field_simp
  linarith [h.tiny]

theorem back_substitution (h : Params n e D b p a)
    (hg : Good (Real.sqrt n • G) (Real.sqrt b)) :
    ∃ L U, ∃ r : Fin k → ℤ, LU G L U ∧ (∀ i, 0 < U i i ∧ U i i ≤ 2*Real.sqrt b/Real.sqrt n) ∧
      (∀ i, (2:ℝ)^(r i:ℤ) ∈ Set.Ioc (tolerance n e D a i/(4*U i i))
        (tolerance n e D a i/(2*U i i))) ∧
      ∀ y : Vec k, Loss a (G *ᵥ quant U (L⁻¹ *ᵥ y) (fun i => (2:ℝ)^(r i:ℤ))-y) n ≤ e/64*D := by
  obtain ⟨L,V,hv,_,hu,hl⟩ := factor hg
  let c := Real.sqrt n
  let U := c⁻¹ • V
  have hc : 0 < c := Real.sqrt_pos.mpr h.dim
  have he : LU G L U := by
    refine ⟨hv.lower,hv.unit,?_,?_⟩
    · intro i j hij
      simp [U,hv.upper hij]
    unfold U
    rw [Matrix.mul_smul,hv.eq,inv_smul_smul₀ hc.ne']
  have ht (i : Fin k) : 0 < U i i ∧ U i i ≤ 2*Real.sqrt b/Real.sqrt n := by
    change 0 < c⁻¹ * V i i ∧ c⁻¹ * V i i ≤ 2*Real.sqrt b/c
    rw [← div_eq_inv_mul]
    exact ⟨div_pos (hg.pos.trans_le (hu i).2.1) hc,
      div_le_div_of_nonneg_right (hu i).2.2 hc.le⟩
  obtain ⟨r,hr⟩ := dyadic (fun i => (ht i).1) h.tau.1
  refine ⟨L,U,r,he,ht,hr,fun y => distortion h.size h.dim h.eps h.target h.positive ?_⟩
  exact component he (fun i j hij => (hl i j hij).trans (by norm_num)) h.tau.2
    (local_error _ he.upper (fun i => (ht i).1) (fun i => by positivity) (fun i => (hr i).2))

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot

/-! ## Selected -/

/-! ## OffDiagonal -/

open MeasureTheory Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
namespace Block
open Stage.Pivot
variable {k : ℕ} {M t b : ℝ}

def v (x : Space k) : Vec k := fun i => x i

theorem len_v (x : Space k) : len (v x) = ‖x‖ := by
  have h := EuclideanSpace.norm_sq_eq x
  simp only [Real.norm_eq_abs,sq_abs] at h
  unfold len v
  rw [← h,Real.sqrt_sq (norm_nonneg _)]

def Covers (S : Finset (Space k)) := ∀ x : Space k, ‖x‖ = 1 → ∃ y ∈ S, ‖x-y‖ ≤ 1/32

theorem extend {S : Finset (Space k)} (hs : Covers S) (hm : 0 < M)
    (a : Vec k) (ha : ∀ x ∈ S, v x ⬝ᵥ a ≤ (31/32)*M) : len a ≤ M := by
  let w : Space k := toLp 2 a
  have hw : len a = ‖w‖ := len_v w
  by_cases hz : w = 0
  · rw [hw,hz,norm_zero];exact hm.le
  have hp : 0 < len a := by rw [hw];exact norm_pos_iff.mpr hz
  let x := ‖w‖⁻¹ • w
  obtain ⟨y,hy,hxy⟩ := hs x (norm_smul_inv_norm hz)
  have hv : v x = ‖w‖⁻¹ • a := rfl
  have hh : v x ⬝ᵥ a = len a := by
    rw [hv,smul_dotProduct,smul_eq_mul,← hw,
      show a ⬝ᵥ a = len a^2 by rw [len_sq];simp [dotProduct,sq]]
    field_simp
  have hu := (le_abs_self _).trans ((cauchy (v (x-y)) a).trans
    (mul_le_mul_of_nonneg_right ((len_v _).trans_le hxy) hp.le))
  rw [show v (x-y) = v x-v y from rfl,sub_dotProduct,hh] at hu
  linarith [ha y hy]

theorem transfer {S : Finset (Space k)} (hs : Covers S) (ht : 0 < t) (E : Mat k) (hsu : ∀ x ∈ S, ‖x‖ = 1)
    (he : ∀ x ∈ S, ∀ y ∈ S, v y ⬝ᵥ E *ᵥ v x ≤ 225/2048*t) : small E t := by
  have hu (x : Space k) (hx : x ∈ S) : len (E *ᵥ v x) ≤ 31/32*(31/32*(t/8)) :=
    extend hs (by positivity) _ fun y hy => (he x hx y hy).trans (by linarith)
  intro z
  have hh (y : Space k) (hy : y ∈ S) (hn : ‖y‖ = 1) : len (v y ᵥ* E) ≤ 31/32*(t/8) := by
    apply extend hs (by positivity)
    intro x hx
    rw [dotProduct_comm,← dotProduct_mulVec]
    refine (le_abs_self _).trans ((cauchy _ _).trans ?_)
    rw [len_v,hn,one_mul]
    exact hu x hx
  by_cases hz : len z = 0
  · have hi : z = 0 := by
      ext i; exact abs_nonpos_iff.mp ((len_bound z i).trans_eq hz)
    simp [hi,len]
  have hp := (len_nonneg z).lt_of_ne (Ne.symm hz)
  apply extend hs (by positivity)
  intro y hy
  rw [dotProduct_mulVec]
  refine (le_abs_self _).trans ((cauchy _ _).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh y hy (hsu _ hy)) hp.le

abbrev Raw (k : ℕ) := Fin k × Fin k → ℝ
def masked (z : Raw k) : Mat k := Matrix.of fun i j => if i = j then 0 else z (i,j)
def weights (x y : Space k) : Raw k := fun ij =>
  if ij.1 = ij.2 then 0 else y ij.1 * x ij.2

theorem test_identity (x y : Space k) (z : Raw k) :
    v y ⬝ᵥ masked z *ᵥ v x = lin (weights x y) z := by
  rw [lin,Fintype.sum_prod_type,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i=j <;> simp [weights,masked,v,h]; ring

theorem weight_norm {x y : Space k} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (∑ ij, weights x y ij ^ 2) ≤ 1 := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, (v y i)^2*(v x j)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : i=j
      · simp only [weights,h,ite_true,zero_pow (by decide : 2 ≠ 0)]
        positivity
      simp [weights,v,h,mul_pow]
    _ = 1 := by simp only [← Finset.mul_sum,← Finset.sum_mul,← len_sq,len_v,hx,hy,one_pow,one_mul]

def miss (S : Finset (Space k)) (b : ℝ) := {z : Raw k |
  ∃ x ∈ S, ∃ y ∈ S, 225/2048*Real.sqrt b ≤ lin (weights x y) z}

theorem miss_measurable (S : Finset (Space k)) (b : ℝ) : MeasurableSet (miss S b) := by
  have he : miss S b = ⋃ x ∈ S, ⋃ y ∈ S, {z | 225/2048*Real.sqrt b ≤ lin (weights x y) z} := by
    ext; simp [miss]
  rw [he]
  exact MeasurableSet.biUnion (Finset.countable_toSet S) fun _ _ =>
    MeasurableSet.biUnion (Finset.countable_toSet S) fun _ _ =>
      measurableSet_le measurable_const (by unfold lin;fun_prop)

theorem net_miss (hb : 0 < b) (hk : (k:ℝ)*Real.log 65 ≤ b/2000) :
    ∃ S : Finset (Space k), (iid (Fin k × Fin k)).real (miss S b) ≤ Real.exp (-b/200) ∧
      ∀ z ∉ miss S b, small (masked z) (Real.sqrt b) := by
  obtain ⟨S,hc,hs,hn⟩ := net (Y:={x : Space k | ‖x‖=1}) (fun _ hx => le_of_eq hx)
    (by norm_num : (0:ℝ) < 1/32)
  have hc' : (S.card:ℝ) ≤ 65^k := by norm_num at hc;exact hc
  have hn' : Covers S := by simpa [Covers,dist_eq_norm] using hn
  let F := fun p : Space k × Space k => {z | 225/2048*Real.sqrt b ≤ lin (weights p.1 p.2) z}
  have hu : ∀ z ∈ miss S b, ∃ p ∈ S ×ˢ S, z ∈ F p := by
    rintro z ⟨x,hx,y,hy,h⟩
    exact ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,h⟩
  have he : ∀ p ∈ S ×ˢ S, (iid (Fin k × Fin k)).real (F p) ≤ Real.exp (-(225/2048*Real.sqrt b)^2/2) := by
    intro p hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    simpa only [mul_one] using linear_tail (weights p.1 p.2) zero_lt_one
      (by positivity : 0 ≤ 225/2048*Real.sqrt b) (weight_norm (hs _ hx) (hs _ hy))
  refine ⟨S,(union_bound _ _ _ hu he).trans ?_,?_⟩
  · rw [Finset.card_product,Nat.cast_mul,mul_pow,Real.sq_sqrt hb.le]
    refine (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hc')
      (Real.exp_pos _).le).trans ?_
    rw [show (65:ℝ)^k = Real.exp (↑k*Real.log 65) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],
      ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith
  intro z hz
  apply transfer hn' (Real.sqrt_pos.mpr hb) (masked z) hs
  intro x hx y hy
  rw [test_identity]
  exact le_of_not_ge (fun h => hz ⟨x,hx,y,hy,h⟩)

end Block
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Diagonal -/

open MeasureTheory Matrix Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block
open Stage.Pivot
variable {k B : ℕ} {b : ℝ}

def lo (b : ℝ) := Real.sqrt (1.5*b)
def hi (b : ℝ) := Real.sqrt (3*b)

theorem diagonal_hit (hb : 10000 ≤ b) :
    Real.exp (-9*b/10) ≤ (law 1).real {x | lo b ≤ x 0} := by
  have hp : 0 < b := by linarith
  let u : Fin 1 → ℝ := fun _ => 1
  have hu : radiusSq u = 1 := by simp [radiusSq,u]
  let s := 5/4 * Real.sqrt b
  have hs : lo b ≤ s := by
    unfold s lo
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt (by positivity)]
    linarith
  have hh := shift_lower u hu (show 0 < s by unfold s; positivity) {x | lo b ≤ x 0}
    (measurableSet_le measurable_const (by fun_prop)) (d:=2)
  let E := {x : Fin 1 → ℝ | lo b ≤ x 0+s ∧ x 0 ≤ 2}
  have ht : {x | 1/8 ≤ lin u x} ⊆ E ∪ {x | 2 < |lin u x|} := by
    intro x hx
    simp [u,lin] at hx
    by_cases h : x 0 ≤ 2
    · exact Or.inl ⟨by linarith,h⟩
    exact Or.inr (by simp [lin,u];exact (lt_of_not_ge h).trans_le (le_abs_self _))
  have hx := (positive_score hu).trans ((measureReal_mono ht).trans (measureReal_union_le _ _))
  have he : 1/8 ≤ (law 1).real E := by
    linarith [lin_markov hu (by norm_num : (0:ℝ) < 2)]
  simp only [lin,u,Fin.sum_univ_one,mul_one,one_mul,mem_ofPred_eq] at hh
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le) hh)
  rw [← div_eq_mul_one_div,le_div_iff₀ (by norm_num)]
  refine le_trans (mul_le_mul_of_nonneg_left (show (8:ℝ) ≤ Real.exp 7 by
    linarith [Real.add_one_le_exp 7]) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hr : Real.sqrt b ≤ b/100 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hp.le]
    nlinarith
  unfold s
  rw [mul_pow,Real.sq_sqrt hp.le]
  linarith

abbrev Row (B : ℕ) := Fin B → Fin 1 → ℝ
def Bad (b : ℝ) := {x : Row B | (∀ j, x j 0 < lo b) ∨ (∃ j, hi b < x j 0)}

theorem bad_measurable (B : ℕ) (b : ℝ) : MeasurableSet (Bad (B:=B) b) := by
  simp only [Bad,Set.ofPred_or,Set.ofPred_exists,Set.ofPred_forall]
  exact (MeasurableSet.iInter (fun _ => measurableSet_lt (by fun_prop) measurable_const)).union
    (MeasurableSet.iUnion (fun _ => measurableSet_lt measurable_const (by fun_prop)))

theorem row_tail (hb : 10000 ≤ b) (hB : (B:ℝ) = Real.exp b) :
    (columns 1 B).real (Bad b) ≤ 2*Real.exp (-b/2) := by
  have hp : 0 < b := by linarith
  have hm : MeasurableSet {x : Fin 1 → ℝ | lo b ≤ x 0} :=
    measurableSet_le measurable_const (by fun_prop)
  have hl := fail_subset (Finset.univ : Finset (Fin B)) hm (diagonal_hit hb)
  simp only [mem_ofPred_eq,not_le,Finset.mem_univ,forall_const,Finset.card_univ,
    Fintype.card_fin,hB,neg_mul,← Real.exp_add] at hl
  have ha : Real.exp (-Real.exp (-9*b/10+b)) ≤ Real.exp (-b/2) := by
    rw [Real.exp_le_exp]
    have hx := Real.add_one_le_exp ((-9*b/10+b)/2)
    rw [show -9*b/10+b = (-9*b/10+b)/2+(-9*b/10+b)/2 by ring,Real.exp_add]
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ (-9*b/10+b)/2+1) hx]
  let F (j : Fin B) := {x : Row B | hi b < x j 0}
  have hf (j : Fin B) (_ : j ∈ Finset.univ) : (columns 1 B).real (F j) ≤
      Real.exp (-(hi b)^2/2) := by
    have hm' : MeasurableSet {x : Fin 1 → ℝ | hi b < x 0} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [show F j = (fun x : Row B => x j) ⁻¹' {x | hi b < x 0} from rfl,
      measureReal_def,columns,← Measure.map_apply (by fun_prop) hm',
      (measurePreserving_eval _ j).map_eq]
    have hh := linear_tail (fun _ : Fin 1 => (1:ℝ)) zero_lt_one
      (Real.sqrt_nonneg (3*b)) (by simp)
    simp only [lin,Fin.sum_univ_one,one_mul,mul_one] at hh
    exact le_trans (measureReal_mono (μ:=iid (Fin 1))
      (show {x : Fin 1 → ℝ | hi b < x 0} ⊆ {x | hi b ≤ x 0} from fun x h => (show hi b < x 0 from h).le)) hh
  have hu := union_bound (columns 1 B) Finset.univ F
    (E:={x : Row B | ∃ j, hi b < x j 0}) (by rintro x ⟨j,hj⟩; exact ⟨j,Finset.mem_univ _,hj⟩) hf
  rw [Finset.card_univ,Fintype.card_fin,hB,hi,Real.sq_sqrt (by positivity),← Real.exp_add,
    show b + -(3*b)/2 = -b/2 by ring] at hu
  rw [two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add (hl.trans (by simpa only [neg_mul] using ha)) hu)

abbrev Diag (k B : ℕ) := Fin k → Row B
def diagonalLaw (k B : ℕ) := Measure.pi fun _ : Fin k => columns 1 B
instance : IsProbabilityMeasure (diagonalLaw k B) := by unfold diagonalLaw; infer_instance

theorem diagonal_tail (hb : 10000 ≤ b) (hB : (B:ℝ) = Real.exp b) (hk : (k:ℝ) ≤ b/10) :
    (diagonalLaw k B).real {x | ∃ i, x i ∈ Bad b} ≤ Real.exp (-b/200) := by
  let F := fun i : Fin k => (fun x : Diag k B => x i) ⁻¹' Bad b
  have hf (i : Fin k) (_ : i ∈ Finset.univ) : (diagonalLaw k B).real (F i) ≤ 2*Real.exp (-b/2) := by
    unfold F
    rw [measureReal_def,diagonalLaw,← Measure.map_apply (by fun_prop) (bad_measurable _ _),
      (measurePreserving_eval _ i).map_eq]
    exact row_tail hb hB
  refine (union_bound _ Finset.univ F (by rintro x ⟨i,h⟩;exact ⟨i,Finset.mem_univ _,h⟩) hf).trans ?_
  rw [Finset.card_univ,Fintype.card_fin,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show (k:ℝ)*2 ≤ Real.exp (b/4) by
    linarith [Real.add_one_le_exp (b/4)]) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block

/-! ## Selected -/

open MeasureTheory Matrix Set ProbabilityTheory
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block
open Stage.Pivot
variable {k B : ℕ} {b : ℝ}
def Best (x : Row B) (j : Fin B) :=
  (∀ p, x p 0 ≤ x j 0) ∧ (∀ p, p < j → x p 0 < x j 0)

theorem first_max [NeZero B] (x : Row B) : ∃ j, Best x j := by
  classical
  let S := Finset.univ.filter fun j => ∀ p, x p 0 ≤ x j 0
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => x j 0) Finset.univ_nonempty
  have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun p =>
    hi p (Finset.mem_univ _)⟩⟩
  have ht := (Finset.mem_filter.mp (S.min'_mem hs)).2
  refine ⟨_,ht,fun p hp => lt_of_not_ge ?_⟩
  intro h
  exact hp.not_ge (S.min'_le p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun j => (ht j).trans h⟩))

def pick [NeZero B] (x : Row B) := (first_max x).choose

theorem pick_measurable [NeZero B] : Measurable (pick (B:=B)) := by
  apply measurable_to_countable'
  intro j
  have hh : pick ⁻¹' {j} = {x | Best x j} := by
    ext x
    change pick x = j ↔ Best x j
    have hx : Best x (pick x) := (first_max x).choose_spec
    constructor
    · rintro rfl; exact hx
    intro h
    rcases lt_trichotomy (pick x) j with h'|h'|h'
    · exact ((h.2 _ h').not_ge (hx.1 j)).elim
    · exact h'
    exact ((hx.2 _ h').not_ge (h.1 _)).elim
  rw [hh]
  simp only [Best,Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)).inter
    (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (by fun_prop) (by fun_prop))

abbrev Array (k B : ℕ) := Fin k × Fin k → Fin B → ℝ
def offLaw (k B : ℕ) := Measure.pi fun _ : Fin k × Fin k => iid (Fin B)
instance : IsProbabilityMeasure (offLaw k B) := by unfold offLaw;infer_instance

def select (q : Fin k → Fin B) (a : Array k B) : Raw k := fun ij => a ij (q ij.2)

theorem select_law (q : Fin k → Fin B) :
    (offLaw k B).map (select q) = iid (Fin k × Fin k) := by
  let f := fun ij : Fin k × Fin k => fun y : Fin B → ℝ => y (q ij.2)
  rw [offLaw,show select q = (fun a ij => f ij (a ij)) from rfl,
    Measure.pi_map_pi (f:=f) (fun ij => (measurable_pi_apply (q ij.2)).aemeasurable)]
  have he (ij : Fin k × Fin k) : (iid (Fin B)).map (f ij) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ => gaussianReal 0 1) (q ij.2)).map_eq
  simp only [he]
  rfl

abbrev Input (k B : ℕ) := Diag k B × Array k B
def copies (k B : ℕ) := (diagonalLaw k B).prod (offLaw k B)
instance : IsProbabilityMeasure (copies k B) := by unfold copies; infer_instance

theorem conditional (q : Diag k B → Fin k → Fin B) (hq : Measurable q)
    {E : Set (Raw k)} (hm : MeasurableSet E) :
    (copies k B).real {w | select (q w.1) w.2 ∈ E} = (iid (Fin k × Fin k)).real E := by
  have ht : Measurable (fun p : (Fin k → Fin B) × Array k B => select p.1 p.2) :=
    measurable_from_prod_countable_right fun q => Measurable.of_eval fun ij =>
      (measurable_pi_apply (q ij.2)).comp (measurable_pi_apply ij)
  have hs : MeasurableSet {w : Input k B | select (q w.1) w.2 ∈ E} :=
    (ht.comp ((hq.comp measurable_fst).prodMk measurable_snd)) hm
  rw [measureReal_def,copies,Measure.prod_apply hs,measureReal_def]
  have hp (x : Diag k B) :
      (offLaw k B) (Prod.mk x ⁻¹' {w : Input k B | select (q w.1) w.2 ∈ E}) =
      iid (Fin k × Fin k) E := by
    change (offLaw k B) (select (q x) ⁻¹' E) = _
    rw [← Measure.map_apply (by unfold select;fun_prop) hm,select_law]
  simp_rw [hp]
  simp

variable [NeZero B]
def selected (w : Input k B) := select (fun j => pick (w.1 j)) w.2
def diagVal (x : Diag k B) (i : Fin k) := x i (pick (x i)) 0
def projectedMatrix (w : Input k B) : Mat k := Matrix.diagonal (diagVal w.1) + masked (selected w)

def Verified (b : ℝ) (w : Input k B) :=
  (∀ i, diagVal w.1 i ∈ Icc (lo b) (hi b)) ∧
  small (masked (selected w)) (Real.sqrt b) ∧
  (∀ i j, i ≠ j → |masked (selected w) i j| ≤ Real.sqrt b/4) ∧
  Stage.Pivot.Good (projectedMatrix w) (Real.sqrt b)

theorem certified (w : Input k B) (hb : 0 < b)
    (hx : ∀ i, w.1 i ∉ Bad b)
    (hz : small (masked (selected w)) (Real.sqrt b)) : Verified b w := by
  have hs := Real.sqrt_pos.mpr hb
  have hd (i : Fin k) : diagVal w.1 i ∈ Icc (lo b) (hi b) := by
    have hh := hx i
    rw [Bad,mem_ofPred_eq,not_or] at hh
    have ht : Best (w.1 i) (pick (w.1 i)) := (first_max _).choose_spec
    refine ⟨le_of_not_gt (fun h => hh.1 fun j => lt_of_le_of_lt (ht.1 j) h),
      le_of_not_gt (fun h => hh.2 ⟨_,h⟩)⟩
  have he (i : Fin k) : projectedMatrix w i i = diagVal w.1 i := by
    simp [projectedMatrix,masked]
  have hg : Stage.Pivot.Good (projectedMatrix w) (Real.sqrt b) := by
    refine ⟨hs,?_,?_⟩
    · intro i
      rw [he]
      refine ⟨le_trans ?_ (hd i).1, le_trans (hd i).2 ?_⟩
      · unfold lo
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,Real.sq_sqrt hb.le,Real.sq_sqrt (by positivity)]
        linarith
      unfold hi
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hb.le,Real.sq_sqrt (by positivity)]
      linarith
    simp only [he]
    rw [projectedMatrix,add_sub_cancel_left]
    exact hz
  refine ⟨hd,hz,fun i j hij => ?_,hg⟩
  have hh := off_diag hg i j hij
  simp [projectedMatrix,hij] at hh
  linarith

theorem projected_tail (hb : 10000 ≤ b) (hB : (B:ℝ) = Real.exp b)
    (hk : (k:ℝ)*Real.log 65 ≤ b/2000) (hk' : (k:ℝ) ≤ b/10) :
    (copies k B).real {w | ¬ Verified b w} ≤ 2*Real.exp (-b/200) := by
  have hp : 0 < b := by linarith
  obtain ⟨S,hs,hn⟩ := net_miss hp hk
  let A := {x : Diag k B | ∃ i, x i ∈ Bad b}
  have ha : MeasurableSet A := by
    simp only [A,ofPred_exists]
    exact MeasurableSet.iUnion fun i => (measurable_pi_apply i) (bad_measurable B b)
  have hl : (copies k B).real {w | w.1 ∈ A} ≤ Real.exp (-b/200) := by
    rw [show {w : Input k B | w.1 ∈ A} = Prod.fst ⁻¹' A from rfl,
      measureReal_def,copies,← Measure.map_apply measurable_fst ha,Measure.map_fst_prod]
    simpa [measureReal_def,A] using diagonal_tail hb hB hk'
  have hh := conditional (fun x : Diag k B => fun i => pick (x i))
    (Measurable.of_eval fun i => pick_measurable.comp (measurable_pi_apply i))
    (miss_measurable S b)
  rw [two_mul]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hl (hh.trans_le hs)))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw
  by_contra hu
  rw [mem_union,not_or] at hu
  exact hw (certified w hp (fun i hi => hu.1 ⟨i,hi⟩) (hn _ hu.2))

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block

/-! ## PriceBits -/

open Matrix Real
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot
variable {k : ℕ} {G L U : Mat k} {a : Vec k} {n e D b p s C W : ℝ}

/-- The source truncation parameter C may depend on D. -/
theorem size_control (h : Params n e D b p a) (hn : 1 ≤ n) (hc : 1 ≤ C)
    (hs : Stable G n b) {β y : Vec k}
    (hx : Loss a (G *ᵥ β-y) n ≤ e/64*D) (hy : len y^2 ≤ n^2*C*D/(e*p)) :
    len β^2 ≤ 3*n^3*C*D/(e*p*b) := by
  have hb := h.budget
  have hp := h.cost
  have he := h.eps
  have hn' := h.dim
  have hd := h.target
  refine (beta_bound h hs hx).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2)) _) (by positivity : 0 ≤ n/b)).trans ?_
  field_simp
  nlinarith [h.tiny]

theorem diag_control (hn : 0 < n)
    (hg : Good (Real.sqrt n • G) (Real.sqrt b)) (hu : LU G L U) (i : Fin k) :
    Real.sqrt b/Real.sqrt n ≤ U i i ∧ U i i ≤ 2*Real.sqrt b/Real.sqrt n := by
  obtain ⟨L',V,_,hh,hv,_⟩ := factor hg
  have hl : LU (Real.sqrt n • G) L (Real.sqrt n • U) := by
    refine ⟨hu.lower,hu.unit,?_,?_⟩
    · intro i j hij
      simp [hu.upper hij]
    rw [Matrix.mul_smul,hu.eq]
  have hi := (hv i).2
  rw [← (hh _ _ hl).2,Matrix.smul_apply,smul_eq_mul] at hi
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hn),le_div_iff₀ (Real.sqrt_pos.mpr hn),mul_comm]
  exact hi

def A (n k C e : ℝ) := 768*n*k^3*C/e^2

theorem range_sq (h : Params n e D b p a) (i : Fin k)
    (hu : 0 < U i i) (hl : Real.sqrt b/Real.sqrt n ≤ U i i)
    (hr : U i i ≤ 2*Real.sqrt b/Real.sqrt n) {r : ℤ}
    (hd : (2:ℝ)^r ∈ Set.Ioc (tolerance n e D a i/(4*U i i)) (tolerance n e D a i/(2*U i i))) :
    e*n^2*D/(256*(k:ℝ)^3*a i*b) ≤ ((2:ℝ)^r)^2 ∧
      ((2:ℝ)^r)^2 ≤ e*n^2*D/(16*(k:ℝ)^3*a i*b) := by
  have hb := h.budget
  have hn := h.dim
  have he := h.eps
  have hk := h.size
  have ht := h.target
  have ha := h.positive i
  have ht' := h.tau.1 i
  constructor
  · have h₁ := div_le_div_of_nonneg_left ht'.le (show 0 < 4*U i i by positivity)
      (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 4))
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (h₁.trans hd.1.le) 2)
    rw [div_pow,tolerance,Real.sq_sqrt (by positivity),mul_pow,div_pow,mul_pow,
      Real.sq_sqrt hn.le,Real.sq_sqrt hb.le]
    field_simp
    norm_num
  have h₂ := div_le_div_of_nonneg_left ht'.le (by positivity : 0 < 2*(Real.sqrt b/Real.sqrt n))
    (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
  refine (pow_le_pow_left₀ (by positivity) (hd.2.trans h₂) 2).trans ?_
  rw [div_pow,tolerance,Real.sq_sqrt (by positivity),mul_pow,div_pow,
    Real.sq_sqrt hn.le,Real.sq_sqrt hb.le]
  field_simp
  norm_num

theorem magnitude (h : Params n e D b p a) (hc : 1 ≤ C)
    {β : Vec k} (hβ : len β^2 ≤ 3*n^3*C*D/(e*p*b))
    (i : Fin k) (ha : a i/p ≤ 1+s*a i)
    {r m : ℤ} (hm : β i = (m:ℝ)*2^r)
    (hd : e*n^2*D/(256*(k:ℝ)^3*a i*b) ≤ ((2:ℝ)^r)^2) :
    (m:ℝ)^2 ≤ A n k C e * (1+s*a i) := by
  have hb := h.budget
  have hn := h.dim
  have he := h.eps
  have hk := h.size
  have ht := h.target
  have hp := h.cost
  have hi := h.positive i
  have hc' : 0 < C := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by unfold A; positivity))
  have hh := (pow_le_pow_left₀ (abs_nonneg _) (len_bound β i) 2).trans hβ
  rw [sq_abs,hm,mul_pow] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < e*n^2*D/(256*(k:ℝ)^3*a i*b))
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans
    (hh.trans_eq (by unfold A;field_simp;ring))

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot

/-! ## Length -/

open Real
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot
variable {k : ℕ} {n e D b p s C W : ℝ}

def width (x : ℝ) := ⌈Real.log (x+1)/Real.log 2⌉₊
def payload (m : ℤ) := width |(m:ℝ)|

theorem logtwo : (1:ℝ)/2 ≤ Real.log 2 := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at hh
  linarith

theorem width_bound {x : ℝ} (hx : 0 ≤ x) :
    x+1 ≤ (2:ℝ)^width x ∧ (width x:ℝ) ≤ Real.log (x+1)/Real.log 2 + 1 := by
  have hp : 0 < Real.log 2 := by linarith [logtwo]
  constructor
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
    exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
  exact (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith)) hp.le)).le

theorem payload_bound {m : ℤ} {A T : ℝ} (ha : 1 ≤ A) (ht : 1 ≤ T)
    (hm : (m:ℝ)^2 ≤ A*T) :
    (payload m:ℝ) ≤ Real.log T/(2*Real.log 2) + Real.log A/(2*Real.log 2) + 2 := by
  have hp : 0 < Real.log 2 := by linarith [logtwo]
  have ha' : 0 < A := by linarith
  have ht' : 0 < T := by linarith
  have hh : |(m:ℝ)|+1 ≤ 2*Real.sqrt (A*T) := by
    have hu := Real.le_sqrt_of_sq_le (show |(m:ℝ)|^2 ≤ A*T by simpa)
    have hv := Real.le_sqrt_of_sq_le (show (1:ℝ)^2 ≤ A*T from by nlinarith)
    linarith
  have hv := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_sqrt (by positivity),
    Real.log_mul ha'.ne' ht'.ne'] at hv
  refine (width_bound (abs_nonneg (m:ℝ))).2.trans ?_
  field_simp
  linarith

theorem exponent_cost {r : ℤ} {X Y : ℝ} (hw : 1 ≤ W)
    (hx : 0 < X) (hl : -W ≤ Real.log X) (hu : Real.log Y ≤ W)
    (hr : X ≤ ((2:ℝ)^r)^2 ∧ ((2:ℝ)^r)^2 ≤ Y) : |(r:ℝ)| ≤ W := by
  have hh := Real.log_le_log hx hr.1
  have hi := Real.log_le_log (by positivity) hr.2
  rw [Real.log_pow,Real.log_zpow] at hh hi
  norm_num at hh hi
  rw [abs_le]
  constructor
  · by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : (r:ℝ) ≤ 0)
      (sub_nonneg.mpr logtwo)]
  by_contra! h
  nlinarith [mul_nonneg (by linarith : 0 ≤ (r:ℝ)) (sub_nonneg.mpr logtwo)]

/-- Two fixed-width fields for the exponent magnitude and payload length,
one sign bit each for coefficient and exponent, followed by payload bits. -/
def bitCost (W : ℝ) (m : Fin k → ℤ) := ∑ i, (2*width (4*W)+2+payload (m i))

theorem bit_cost {A R : ℝ} {T : Vec k} {m r : Fin k → ℤ} (hw : 1 ≤ W)
    (ha : 1 ≤ A) (ht : ∀ i, 1 ≤ T i)
    (ha' : Real.log A ≤ W) (ht' : ∀ i, Real.log (T i) ≤ W)
    (hr : ∀ i, |(r i:ℝ)| ≤ W) (hm : ∀ i, (m i:ℝ)^2 ≤ A*T i)
    (hR : (∑ i, Real.log (T i)) ≤ R) :
    (∀ i, |(r i:ℝ)| < 2^width (4*W) ∧ (payload (m i):ℝ) < 2^width (4*W) ∧
      |(m i:ℝ)| < 2^payload (m i)) ∧
    (bitCost W m:ℝ) ≤ R/(2*Real.log 2) + k*(4*Real.log (4*W+1)+Real.log A+6) := by
  have hp : 0 < Real.log 2 := by linarith [logtwo]
  have hl := width_bound (show 0 ≤ 4*W by linarith)
  have hi (z : ℝ) (hz : 0 ≤ z) : z/(2*Real.log 2) ≤ z := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [logtwo]
  have hh (i : Fin k) := payload_bound ha (ht i) (hm i)
  have hx := hi (Real.log A) (Real.log_nonneg ha)
  constructor
  · intro i
    have hu := hi (Real.log (T i)) (Real.log_nonneg (ht i))
    exact ⟨by linarith [hr i,hl.1],by linarith [hl.1,hh i,ht' i],
      by unfold payload;linarith [(width_bound (abs_nonneg (m i:ℝ))).1]⟩
  have hd : (width (4*W):ℝ) ≤ 2*Real.log (4*W+1)+1 := by
    refine hl.2.trans (add_le_add_left ?_ _)
    rw [div_le_iff₀ hp]
    nlinarith [Real.log_nonneg (by linarith : 1 ≤ 4*W+1),logtwo]
  unfold bitCost
  push_cast
  calc
    _ ≤ ∑ i, (Real.log (T i)/(2*Real.log 2)+(4*Real.log (4*W+1)+Real.log A+6)) := by
      exact Finset.sum_le_sum fun i _ => by linarith [hh i]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      exact add_le_add_left (div_le_div_of_nonneg_right hR (by positivity)) _

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot
