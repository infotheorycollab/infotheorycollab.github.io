import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Interpolation
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Padding
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Allocation

/-! Theorem 2(b). Realizing rank-preserving mixture nodes in both access models. -/
noncomputable section
open Matrix Finset Real InfoTheory
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Mixture
abbrev Op (D : Type) := Matrix D D ℂ
variable {d : ℕ}

lemma dominated_kernel (A B : DensityMatrix d) {κ : ℝ} (h : A.mat ≤ (κ:ℂ) • B.mat)
    (x : Fin d → ℂ) (hx : B.mat *ᵥ x = 0) : A.mat *ᵥ x = 0 := by
  have hh := (sub_nonneg.mpr h).posSemidef.dotProduct_mulVec_nonneg x
  rw [sub_mulVec,smul_mulVec,hx,smul_zero,zero_sub,dotProduct_neg] at hh
  exact A.posSemidef.dotProduct_mulVec_zero_iff.mp
    (le_antisymm (neg_nonneg.mp hh) (A.posSemidef.dotProduct_mulVec_nonneg x))

lemma path_rank (A B : DensityMatrix d) {κ : ℝ} (h : A.mat ≤ (κ:ℂ) • B.mat)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : (path A B t).mat.rank ≤ B.mat.rank := by
  have hh : LinearMap.ker B.mat.mulVecLin ≤ LinearMap.ker (path A B t).mat.mulVecLin := by
    intro x hx
    change B.mat *ᵥ x = 0 at hx
    change (path A B t).mat *ᵥ x = 0
    rw [path_mat A B ht,add_mulVec,smul_mulVec,smul_mulVec,hx,dominated_kernel A B h x hx,
      smul_zero,smul_zero,add_zero]
  have hn := Submodule.finrank_mono hh
  have h₁ := B.mat.mulVecLin.finrank_range_add_finrank_ker
  have h₂ := (path A B t).mat.mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega

variable {H E : Type} [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E]
def select (U V : Op H) : Op (Bool × H) :=
  Matrix.of fun i j => if i.1=j.1 then (if i.1 then U else V) i.2 j.2 else 0

lemma select_mul (U V S T : Op H) :
    select U V * select S T = select (U*S) (V*T) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  cases a <;> cases b <;> simp [Matrix.mul_apply,select,Fintype.sum_prod_type]

lemma select_unitary {U V : Op H} (hu : U ∈ unitary _) (hv : V ∈ unitary _) :
    select U V ∈ unitary _ := by
  have ha : star (select U V)=select (star U) (star V) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    cases a <;> cases b <;> simp [select]
  have ho : select (1:Op H) 1 = 1 := by
    ext ⟨a,i⟩ ⟨b,j⟩
    cases a <;> cases b <;> simp [select,Matrix.one_apply]
  constructor <;> rw [ha,select_mul] <;> simp only [hu.1,hu.2,hv.1,hv.2,ho]

def coin (t : ℝ) : Op Bool :=
  Matrix.of fun i j => if i=j then (√(1-t):ℂ) else if i then (√t:ℂ) else -(√t:ℂ)

lemma coin_unitary {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : coin t ∈ unitary _ := by
  have h₁ : (√t:ℂ)*(√t:ℂ)=t := by rw [← Complex.ofReal_mul,mul_self_sqrt ht.1]
  have h₂ : (√(1-t):ℂ)*(√(1-t):ℂ)=1-t := by
    rw [← Complex.ofReal_mul,mul_self_sqrt (sub_nonneg.mpr ht.2),Complex.ofReal_sub,Complex.ofReal_one]
  constructor <;> ext a b <;> cases a <;> cases b <;>
    simp [coin,Matrix.mul_apply,Matrix.one_apply,h₁,h₂] <;> ring

/-- The two controlled calls retain the coin as part of the environment. -/
def oracle (t : ℝ) (U V : Op H) :=
  select U 1 * select 1 V * (coin t ⊗ₖ (1:Op H))

lemma oracle_unitary {U V : Op H} (hu : U ∈ unitary _) (hv : V ∈ unitary _)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : oracle t U V ∈ unitary _ := by
  have ho := (unitary (Op H)).one_mem
  apply (unitary _).mul_mem ((unitary _).mul_mem (select_unitary hu ho) (select_unitary ho hv))
  have hc := coin_unitary ht
  have hs : star (coin t ⊗ₖ (1:Op H)) = star (coin t) ⊗ₖ (1:Op H) := by
    rw [star_eq_conjTranspose,conjTranspose_kronecker,conjTranspose_one,star_eq_conjTranspose]
  constructor <;> rw [hs,← mul_kronecker_mul] <;>
    simp only [hc.1,hc.2,one_mul,one_kronecker_one]

lemma first (t : ℝ) (U V : Op H) (i j : H) (a : Bool) :
    oracle t U V (a,i) (false,j) =
      if a then (√t:ℂ)*U i j else (√(1-t):ℂ)*V i j := by
  rw [oracle,select_mul,mul_one,one_mul]
  cases a <;> simp [Matrix.mul_apply,Fintype.sum_prod_type,select,
    Matrix.one_apply,coin,mul_comm]

def represents (U : Op (Fin d × E)) (j : Fin d × E) (A : DensityMatrix d) :=
  Padding.marginal (U.col j) = A.mat

def output (t : ℝ) (U V : Op (Fin d × E)) (j : Fin d × E) :
    Fin d × (Bool × E) → ℂ :=
  fun z => oracle t U V (z.2.1,z.1,z.2.2) (false,j)

lemma prepares {U V : Op (Fin d × E)} {j : Fin d × E} {A B : DensityMatrix d}
    (hu : represents U j A) (hv : represents V j B)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Padding.marginal (output t U V j) = (path A B t).mat := by
  have hs (a : ℝ) (h : 0 ≤ a) (x y : ℂ) :
      (√a:ℂ)*x*star ((√a:ℂ)*y) = (a:ℂ)*(x*star y) := by
    rw [star_mul,show star (√a:ℂ)=(√a:ℂ) by simp]
    have h' : (√a:ℂ)*(√a:ℂ)=a := by rw [← Complex.ofReal_mul,mul_self_sqrt h]
    linear_combination (x*star y)*h'
  rw [path_mat A B ht,← hu,← hv]
  ext k l
  simp only [Padding.marginal,output,Matrix.of_apply,Fintype.sum_prod_type,Fintype.sum_bool,
    first,ite_true,Bool.false_eq_true,ite_false,hs _ ht.1,hs _ (sub_nonneg.mpr ht.2),
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum,Matrix.col_apply]
  rw [add_comm]

/-- An explicit one-pair channel. In the true branch keep the first
register and discard the second; do the reverse in the false branch. -/
def choose (d : ℕ) (t : ℝ) (b : Bool × Fin d) :
    Matrix (Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun i j =>
    if b.1 then if j=(i,b.2) then (√t:ℂ) else 0
    else if j=(b.2,i) then (√(1-t):ℂ) else 0

lemma choose_iso {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∑ b, (choose d t b)ᴴ * choose d t b = 1 := by
  have h₁ : (√t:ℂ)*(√t:ℂ)=t := by rw [← Complex.ofReal_mul,mul_self_sqrt ht.1]
  have h₂ : (√(1-t):ℂ)*(√(1-t):ℂ)=1-t := by
    rw [← Complex.ofReal_mul,mul_self_sqrt (sub_nonneg.mpr ht.2),Complex.ofReal_sub,Complex.ofReal_one]
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  by_cases a : i=k <;> by_cases b : j=l <;>
    simp [Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply,choose,ite_and,apply_ite,
      h₁,h₂,a,b]

lemma choose_true (t : ℝ) (A B : DensityMatrix d) (i j k : Fin d) (h : 0 ≤ t) :
    (choose d t (true,k)*(A.mat ⊗ₖ B.mat)*(choose d t (true,k))ᴴ) i j =
      (t:ℂ)*A.mat i j*B.mat k k := by
  simp [Matrix.mul_apply,choose,apply_ite]
  have h' : (√t:ℂ)*(√t:ℂ)=t := by rw [← Complex.ofReal_mul,mul_self_sqrt h]
  linear_combination A.mat i j*B.mat k k*h'

lemma choose_false (t : ℝ) (A B : DensityMatrix d) (i j k : Fin d) (h : t ≤ 1) :
    (choose d t (false,k)*(A.mat ⊗ₖ B.mat)*(choose d t (false,k))ᴴ) i j =
      ((1-t:ℝ):ℂ)*B.mat i j*A.mat k k := by
  simp [Matrix.mul_apply,choose,apply_ite]
  have h' : (√(1-t):ℂ)*(√(1-t):ℂ)=1-t := by
    rw [← Complex.ofReal_mul,mul_self_sqrt (sub_nonneg.mpr h),Complex.ofReal_sub,Complex.ofReal_one]
  linear_combination B.mat i j*A.mat k k*h'

theorem choose_state (A B : DensityMatrix d) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∑ b, choose d t b * (A.mat ⊗ₖ B.mat) * (choose d t b)ᴴ = (path A B t).mat := by
  ext i j
  rw [Fintype.sum_prod_type,Fintype.sum_bool,path_mat A B ht]
  have h (k : Fin d) := choose_true t A B i j k ht.1
  have h' (k : Fin d) := choose_false t A B i j k ht.2
  have ha : ∑ k, A.mat k k = 1 := A.trace_one
  have hb : ∑ k, B.mat k k = 1 := B.trace_one
  simp only [Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    h,h',← Finset.mul_sum,ha,hb,mul_one]
  rw [add_comm]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Mixture
end
