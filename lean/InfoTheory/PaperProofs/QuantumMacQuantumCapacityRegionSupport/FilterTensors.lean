import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MatrixSectors
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.FilterBlocks

/-! # The exact perturbation coefficient via local tensor products

The scalar filter keeps the one-zero outputs in both matrices. They
cancel in the difference of leading energies, with no separate
eigenvalue matching. Here X corresponds to the second sender's W vector.
-/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Spectral

abbrev Tri := Fin 3
abbrev Bit := Fin 2
abbrev Words (n : ℕ) := Fin n → Tri

def letter (p : Bit × Bit) : Sq Tri := Matrix.of (fun b e => V_M0 p (b,e))

def U := letter (0,0)
def V := letter (0,1)
def W := letter (1,0)
def Z := letter (1,1)

def cross (A B : Sq Tri) := (2:ℂ) • (A * Uᴴ * B)

def T : Sq Tri := Matrix.single 2 1 (2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)

lemma square : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1/2:ℂ) := by
  rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma local_multiplication :
    cross U U = U ∧ cross U V = V ∧ cross U W = W ∧ cross V U = V ∧
    cross U Z = 0 ∧ cross V W = T ∧ Z * Tᴴ = 0 ∧ Z * Uᴴ = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [cross,U,V,W,Z,T,letter,V_M0,Matrix.mul_apply,Fin.sum_univ_three,square] <;>
    ring_nf

lemma local_trace :
    (U*Uᴴ).trace = 1 ∧ (T*Tᴴ).trace = 2 ∧ (U*Tᴴ).trace = 1 ∧ (T*Uᴴ).trace = 1 := by
  have hh : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)^2 = (1/2:ℂ) := by rw [sq,square]
  refine ⟨?_,?_,?_,?_⟩ <;>
    norm_num [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,U,T,letter,V_M0,square] <;>
    ring_nf <;> norm_num [hh]

variable {n : ℕ}

def baseline (n : ℕ) : Sq (Words n) := tensor fun _ => U

def oneSite (i : Fin n) (A : Sq Tri) (t : Fin n) := if t = i then A else U

def pulse (i : Fin n) (A : Sq Tri) := tensor (oneSite i A)

def double (i j : Fin n) (t : Fin n) :=
  if t = i then (if t = j then Z else V) else if t = j then W else U

def twoSite (i j : Fin n) := tensor (double i j)

def avg (A : Sq Tri) (n : ℕ) := ((n:ℂ)⁻¹) • ∑ i : Fin n, pulse i A

def super (A : Sq Tri) (n : ℕ) :=
  (((Real.sqrt n : ℝ) : ℂ)⁻¹) • ∑ i : Fin n, pulse i A

def pair (n : ℕ) := ((n:ℂ)⁻¹) • ∑ i : Fin n, ∑ j : Fin n, twoSite i j

def applyCross (A B : Sq (Words n)) :=
  ((2:ℂ)^n) • (A * (baseline n)ᴴ * B)

lemma tensor_cross (A B : Fin n → Sq Tri) :
    applyCross (tensor A) (tensor B) = tensor (fun i => cross (A i) (B i)) := by
  unfold applyCross baseline
  rw [tensor_adjoint,← tensor_mul,← tensor_mul]
  ext a b
  simp only [Matrix.smul_apply,tensor_apply,cross,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma cross_equal (i : Fin n) : applyCross (pulse i V) (pulse i W) = pulse i T := by
  unfold pulse
  rw [tensor_cross]
  exact congrArg tensor (funext fun t => by
    by_cases h : t = i <;> simp [oneSite,h,local_multiplication.1,local_multiplication.2.2.2.2.2.1])

lemma cross_different (i j : Fin n) (hne : i ≠ j) :
    applyCross (pulse i V) (pulse j W) = twoSite i j := by
  obtain ⟨hu,_,hw,hv,_⟩ := local_multiplication
  unfold pulse twoSite
  rw [tensor_cross]
  refine congrArg tensor (funext fun t => ?_)
  by_cases h : t = i
  · simp [oneSite,double,h,hne,hv]
  · by_cases h' : t = j <;> simp [oneSite,double,h,h',hu,hw,hne.symm]

lemma project_equal (i : Fin n) : applyCross (baseline n) (twoSite i i) = 0 := by
  unfold baseline twoSite
  rw [tensor_cross]
  ext a b
  rw [tensor_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    simp [double,local_multiplication.2.2.2.2.1])

lemma project_different (i j : Fin n) (hne : i ≠ j) :
    applyCross (baseline n) (twoSite i j) = twoSite i j := by
  obtain ⟨hu,hv,hw,_⟩ := local_multiplication
  unfold baseline twoSite
  rw [tensor_cross]
  refine congrArg tensor (funext fun t => ?_)
  by_cases h : t = i
  · simp [double,h,hne,hv]
  · by_cases h' : t = j <;> simp [double,h,h',hu,hw,hne.symm]

lemma diagonal_site (i : Fin n) : twoSite i i = pulse i Z := by
  unfold twoSite pulse
  exact congrArg tensor (funext fun t => by by_cases h : t = i <;> simp [oneSite,double,h])

lemma projected_pair (n : ℕ) :
    applyCross (baseline n) (pair n) = pair n - avg Z n := by
  have hh (i j : Fin n) :
      applyCross (baseline n) (twoSite i j) = twoSite i j - if i = j then pulse i Z else 0 := by
    by_cases he : i = j
    · subst j
      rw [project_equal,diagonal_site]
      simp
    · simp [project_different i j he,he]
  have hs : applyCross (baseline n) (pair n) =
      (n:ℂ)⁻¹ • ∑ i : Fin n, ∑ j, applyCross (baseline n) (twoSite i j) := by
    simp only [applyCross,pair,Matrix.mul_smul,Matrix.mul_sum,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [hs]
  simp only [hh,Finset.sum_sub_distrib,Finset.sum_ite_eq, Finset.mem_univ,ite_true,
    smul_sub,pair,avg]

lemma cross_super (n : ℕ) :
    applyCross (super V n) (super W n) = pair n - avg Z n + avg T n := by
  have hh (i j : Fin n) :
      applyCross (pulse i V) (pulse j W) =
      applyCross (baseline n) (twoSite i j) + if i = j then pulse i T else 0 := by
    by_cases he : i = j
    · subst j; simp [cross_equal,project_equal]
    · simp [he,cross_different i j he,project_different i j he]
  have hr : ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ((Real.sqrt n : ℝ) : ℂ)⁻¹ = (n:ℂ)⁻¹ := by
    rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]
  have hs : applyCross (super V n) (super W n) =
      (n:ℂ)⁻¹ • ∑ i : Fin n, ∑ j, applyCross (pulse i V) (pulse j W) := by
    simp only [super, applyCross, Matrix.smul_mul, Matrix.mul_smul, smul_smul,hr]
    simp only [Matrix.sum_mul,Matrix.mul_sum,Finset.smul_sum]
    rw [Finset.sum_comm]
    simp [smul_smul,mul_comm]
  rw [hs,← projected_pair]
  simp_rw [hh]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq, Finset.mem_univ,ite_true,
    smul_add,applyCross,avg,pair,Matrix.mul_smul,Matrix.mul_sum,Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma orth_pulses (i j : Fin n) : pulse i Z * (pulse j T)ᴴ = 0 := by
  unfold pulse
  rw [tensor_adjoint,← tensor_mul]
  ext a b
  rw [tensor_apply]
  obtain ⟨_,_,_,_,_,_,ht,hu⟩ := local_multiplication
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    by_cases h : i = j <;> simp [oneSite,h,ht,hu])

lemma pulse_trace (i j : Fin n) :
    (pulse i T * (pulse j T)ᴴ).trace = if i = j then 2 else 1 := by
  unfold pulse
  rw [tensor_adjoint,← tensor_mul,trace_tensor]
  obtain ⟨hu,ht,hut,htu⟩ := local_trace
  by_cases h : i = j
  · subst j
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [oneSite,ht]
    · intro k _ hk
      simp [oneSite,hk,hu]
  · rw [ite_eq_right h]
    apply Finset.prod_eq_one
    intro k _
    by_cases he : k = i
    · simp [oneSite,he,h,htu]
    · by_cases hf : k = j <;> simp [oneSite,he,hf,Ne.symm h,hu,hut]

theorem coefficient (hn : 0 < n) : energy (avg T n) = 1 + 1/(n:ℝ) := by
  have hi (i : Fin n) : ∑ j : Fin n, (if i = j then (2:ℂ) else 1) = (n:ℂ) + 1 := by
    have he (j : Fin n) : (if i = j then (2:ℂ) else 1) = 1 + (if i = j then 1 else 0) := by
      split <;> norm_num
    simp [he,Finset.sum_add_distrib]
  simp only [energy,avg,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.trace_smul,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,pulse_trace,
    smul_eq_mul]
  have hh : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [star_inv₀,star_natCast]
  simp only [← Finset.mul_sum,show ∀ i : Fin n, ∑ j, (if j = i then (2:ℂ) else 1) = (n:ℂ)+1 from fun i => by simpa [eq_comm] using hi i,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (n:ℂ)⁻¹ * ((n:ℂ)⁻¹ * ((n:ℂ)*(n+1))) = ↑(1 + 1/(n:ℝ)) by push_cast; field_simp]
  exact Complex.ofReal_re _

lemma baseline_cross (n : ℕ) :
    applyCross (baseline n) (baseline n) = baseline n := by
  unfold baseline
  rw [tensor_cross]
  simp_rw [local_multiplication.1]

lemma project_left {A : Sq Tri} (ha : cross U A = A) (n : ℕ) :
    applyCross (baseline n) (super A n) = super A n := by
  have hh (i : Fin n) : applyCross (baseline n) (pulse i A) = pulse i A := by
    unfold baseline pulse
    rw [tensor_cross]
    exact congrArg tensor (funext fun t => by
      by_cases h : t = i <;> simp [oneSite,h,ha,local_multiplication.1])
  unfold super
  have he : ∀ i : Fin n, (2:ℂ)^n • (baseline n * (baseline n)ᴴ * pulse i A) =
      pulse i A := hh
  rw [applyCross,Matrix.mul_smul,smul_comm]
  simp only [Matrix.mul_sum,Finset.smul_sum,he]

lemma project_right {A : Sq Tri} (ha : cross A U = A) (n : ℕ) :
    applyCross (super A n) (baseline n) = super A n := by
  have hh (i : Fin n) : applyCross (pulse i A) (baseline n) = pulse i A := by
    unfold baseline pulse
    rw [tensor_cross]
    exact congrArg tensor (funext fun t => by
      by_cases h : t = i <;> simp [oneSite,h,ha,local_multiplication.1])
  unfold super
  have he : ∀ i : Fin n, (2:ℂ)^n • (pulse i A * (baseline n)ᴴ * baseline n) =
      pulse i A := hh
  rw [applyCross,Matrix.smul_mul,Matrix.smul_mul,smul_comm]
  simp only [Matrix.sum_mul,Finset.smul_sum,he]

theorem w_blocks (n : ℕ) : Blocks ((2:ℝ)^n)⁻¹ (baseline n) (super V n) (super W n)
    (pair n) (avg Z n) (avg T n) := by
  obtain ⟨_,hv,hw,hx,_⟩ := local_multiplication
  constructor
  · rw [Complex.ofReal_inv,inv_inv,Complex.ofReal_pow,Complex.ofReal_ofNat]
    exact baseline_cross n
  · rw [Complex.ofReal_inv,inv_inv,Complex.ofReal_pow,Complex.ofReal_ofNat]
    exact project_left hv n
  · rw [Complex.ofReal_inv,inv_inv,Complex.ofReal_pow,Complex.ofReal_ofNat]
    exact project_left hw n
  · rw [Complex.ofReal_inv,inv_inv,Complex.ofReal_pow,Complex.ofReal_ofNat]
    exact project_right hx n
  · rw [Complex.ofReal_inv,inv_inv,Complex.ofReal_pow,Complex.ofReal_ofNat]
    exact projected_pair n
  · rw [Complex.ofReal_inv,inv_inv,Complex.ofReal_pow,Complex.ofReal_ofNat]
    exact cross_super n
  · simp [avg, Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,orth_pulses]

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Spectral
