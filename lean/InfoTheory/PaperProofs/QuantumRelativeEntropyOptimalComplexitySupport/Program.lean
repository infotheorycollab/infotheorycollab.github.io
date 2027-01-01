import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Observation

/-! Preparing the common random padded reflection program with at
most m input copies. Sector j uses j copies, shared over all m tensor slots. -/
noncomputable section
open Matrix Finset MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Program
open Padding Recovery
variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] {m j : ℕ}

def flat (X : Matrix D E ℂ) (s : D × E) := X s.1 s.2

def split (j : ℕ) (D E : Type) : Input j D E ≃ (Hist j E × Hist j D) where
  toFun t := (fun k => (t k).2,fun k => (t k).1)
  invFun t := fun k => (t.2 k,t.1 k)
  left_inv _ := rfl
  right_inv _ := rfl

def image (m j : ℕ) (d : D) (e : E) : Matrix (Target m D E) (Hist j E × Hist j D) ℂ :=
  (W m j d e).submatrix id (split j D E).symm

lemma image_norm (m j : ℕ) (d : D) (e : E) :
    (image m j d e)ᴴ*image m j d e = (m.choose j:ℂ) • 1 := by
  rw [image,conjTranspose_submatrix,← Matrix.submatrix_mul, W_norm]
  · simp [submatrix_smul,submatrix_one_equiv]
  exact Function.bijective_id

lemma image_vec (m j : ℕ) (d : D) (e : E) (X : Matrix D E ℂ) :
    W m j d e *ᵥ wave j (flat X) =
      ((-1:ℂ)^j) • (image m j d e *ᵥ (power j X).vec) := by
  funext s
  have h := Equiv.sum_comp (split j D E) (fun t =>
    image m j d e s t * (power j X).vec t)
  simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,← h,Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  have he (t) : image m j d e s (split j D E t)=W m j d e s t := by simp [image]
  rw [he]
  simp [wave,flat,power,vec,split,Finset.prod_neg, mul_left_comm]

lemma image_pure (m j : ℕ) (d : D) (e : E) (X : Matrix D E ℂ) :
    image m j d e * Recovery.pure (power j X) * (image m j d e)ᴴ =
    Observation.pure (W m j d e *ᵥ wave j (flat X)) := by
  rw [image_vec,Recovery.pure,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← star_mulVec]
  unfold Observation.pure
  ext a b
  have h : (-1:ℂ)^j * (-1:ℂ)^j=1 := by rw [← mul_pow];simp
  simp only [vecMulVec_apply,Pi.smul_apply,Pi.star_apply,smul_eq_mul,star_mul,star_pow,
    star_neg,star_one]
  linear_combination ((image m j d e *ᵥ (power j X).vec) a *
    star ((image m j d e *ᵥ (power j X).vec) b)) * -h


def delta (d : D) (e : E) (X : Matrix D E ℂ) (z : ℂ) :=
  Pi.single (d,e,false) (1:ℂ) - pad (flat X) z

def vector (d : D) (e : E) (X : Matrix D E ℂ) (z : ℂ) :=
  (Real.sqrt (1/2):ℂ) • delta d e X z

lemma half : (Real.sqrt (1/2):ℂ)*(Real.sqrt (1/2):ℂ)=1/2 := by
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma flat_marginal (X : Matrix D E ℂ) : marginal (flat X)=X*Xᴴ := by
  ext a b
  simp [marginal,Matrix.mul_apply,flat]

lemma flat_norm {X : Matrix D E ℂ} (ht : (X*Xᴴ).trace=1) :
    star (flat X) ⬝ᵥ flat X = 1 := by
  rw [← ht]
  simp [flat,dotProduct,Fintype.sum_prod_type,trace,Matrix.mul_apply,mul_comm]

lemma vector_norm (d : D) (e : E) {X : Matrix D E ℂ} (ht : (X*Xᴴ).trace=1)
    {z : ℂ} (hz : star z * z = 1) : star (vector d e X z) ⬝ᵥ vector d e X z=1 := by
  have h : star (delta d e X z) ⬝ᵥ delta d e X z=2 :=
    delta_norm _ _ (pad_norm _ (flat_norm ht) hz) (by simp [pad])
  have hs : star (vector d e X z) = (Real.sqrt (1/2):ℂ) • star (delta d e X z) := by
    ext; simp [vector]
  rw [hs,vector,smul_dotProduct,dotProduct_smul,h,smul_eq_mul,smul_eq_mul,← mul_assoc,half]
  norm_num

lemma vector_pure (d : D) (e : E) (X : Matrix D E ℂ) (z : ℂ) :
    Observation.pure (vector d e X z) = (1/2:ℂ) • Observation.pure (delta d e X z) := by
  ext i j
  simp only [Observation.pure,vector,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
    Pi.star_apply,star_mul,show star (Real.sqrt (1/2):ℂ)=(Real.sqrt (1/2):ℂ) by simp,
    Matrix.smul_apply]
  linear_combination (delta d e X z i * star (delta d e X z j))*half

theorem valid (d : D) (e : E) {X : Matrix D E ℂ} (ht : (X*Xᴴ).trace=1)
    {z : ℂ} (hz : star z * z = 1) :
    let P := Observation.pure (vector d e X z)
    let G := 1-2*P
    G ∈ unitary _ ∧ star G=G ∧ marginal (G.col (d,e,false))=X*Xᴴ := by
  intro P G
  have he : G=reflector (delta d e X z) := by
    unfold G P
    rw [vector_pure,two_mul]
    unfold reflector Observation.pure
    module
  obtain ⟨h₁,h₂,_,h₃⟩ := padded_oracle _ (flat_norm ht) d e hz
  rw [he,← flat_marginal]
  refine ⟨⟨?_,?_⟩,h₁,?_⟩
  · rw [star_eq_conjTranspose,show (reflector (delta d e X z))ᴴ=_ from h₁]
    exact h₂
  · rw [star_eq_conjTranspose,show (reflector (delta d e X z))ᴴ=_ from h₁]
    exact h₂
  simp only [mulVec_single_one] at h₃
  exact h₃

def block (m j : ℕ) (d : D) (e : E) (A : Space j D E) :=
  image m j d e*A*(image m j d e)ᴴ

theorem phase (m : ℕ) (d : D) (e : E) (X : Matrix D E ℂ)
    {z : ℂ} (hz : IsPrimitiveRoot z (m+1)) :
    (∑ k ∈ range (m+1), power m (Observation.pure (vector d e X (z^k)))) =
      ((1/2:ℂ)^m * ((m+1:ℕ):ℂ)) • ∑ j ∈ range (m+1), block m j d e (Recovery.pure (power j X)) := by
  ext s t
  have h (u : ℂ) : power m (Observation.pure (vector d e X u)) s t =
      (1/2:ℂ)^m * (coeff (delta d e X u) s * star (coeff (delta d e X u) t)) := by
    rw [vector_pure]
    simp [power,coeff,Observation.pure,vecMulVec_apply,prod_mul_distrib,star_prod]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,h,block,image_pure,← Finset.mul_sum]
  rw [mul_assoc]
  exact congrArg ((1/2:ℂ)^m * ·) (program (flat X) d e hz s t)


attribute [local instance] Recovery.compact_unitaries Recovery.group_measurable Recovery.group_borel
variable [Nonempty E]

def sectorMap (m j : ℕ) (d : D) (e : E) : Space j D E →ₗ[ℝ] Op (Target m D E) where
  toFun := block m j d e
  map_add' A B := by simp [block,Matrix.mul_add,Matrix.add_mul]
  map_smul' r A := by
    rw [RingHom.id_apply,block,block,Matrix.mul_smul,Matrix.smul_mul]

lemma sector_average (m j : ℕ) (d : D) (e : E) (X : Matrix D E ℂ) :
    Integrable (fun g => block m j d e (sample j X g)) (uniform E) ∧
    (∫ g, block m j d e (sample j X g) ∂uniform E) = block m j d e (twirl j X) := by
  let f := (sectorMap m j d e).toContinuousLinearMap
  exact ⟨f.integrable_comp (sample_int j X), f.integral_comp_comm (sample_int j X)⟩

def averaged (m : ℕ) (d : D) (e : E) (z : ℂ) (X : Matrix D E ℂ) :=
  (((m+1:ℕ):ℂ)⁻¹) •
    ∑ k ∈ range (m+1), power m (Observation.pure (vector d e X (z^k)))

lemma average_eq (m : ℕ) (d : D) (e : E) {z : ℂ} (hz : IsPrimitiveRoot z (m+1))
    (X : Matrix D E ℂ) :
    averaged m d e z X = ((1/2:ℂ)^m) • ∑ j ∈ range (m+1), block m j d e (Recovery.pure (power j X)) := by
  rw [averaged,phase _ _ _ _ hz,smul_smul]
  congr 1
  field_simp

def rotate (X : Matrix D E ℂ) (g : GroupE E) := X*(g⁻¹).val

lemma rotation (X : Matrix D E ℂ) (g : GroupE E) :
    rotate X g*(rotate X g)ᴴ=X*Xᴴ := by
  rw [rotate,conjTranspose_mul,← star_eq_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc (g⁻¹).val,(g⁻¹).property.2,Matrix.one_mul]

lemma common_phase (m : ℕ) (d : D) (e : E) {z : ℂ} (hz : IsPrimitiveRoot z (m+1))
    (X : Matrix D E ℂ) :
    Integrable (fun g => averaged m d e z (rotate X g)) (uniform E) ∧
    (∫ g, averaged m d e z (rotate X g) ∂uniform E) =
      ((1/2:ℂ)^m) • ∑ j ∈ range (m+1), block m j d e (twirl j X) := by
  simp_rw [average_eq m d e hz]
  have h := fun j => (sector_average m j d e X).1
  change Integrable (fun g => ((1/2:ℂ)^m) •
      ∑ j ∈ range (m+1), block m j d e (sample j X g)) (uniform E) ∧
      (∫ g, ((1/2:ℂ)^m) • ∑ j ∈ range (m+1), block m j d e (sample j X g) ∂uniform E) = _
  constructor
  · exact (integrable_finsetSum (range (m+1)) (f:=fun j g => block m j d e (sample j X g)) (fun j _ => h j)).smul ((1/2:ℂ)^m)
  rw [integral_smul,integral_finsetSum _ (fun j _ => h j)]
  simp_rw [fun j => (sector_average m j d e X).2]


abbrev Operators (m j : ℕ) (D E : Type) :=
  Option (Hist j E) → Matrix (Target m D E) (Hist j D) ℂ

def prob (m j : ℕ) : ℝ := (1/2:ℝ)^m * m.choose j

lemma prob_nonneg (m j : ℕ) : 0 ≤ prob m j := by unfold prob; positivity

lemma prob_sum (m : ℕ) : ∑ j ∈ range (m+1), prob m j = 1 := by
  simp only [prob,← Finset.mul_sum,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,
    Nat.cast_ofNat,← mul_pow]
  norm_num

def output (K : ∀ j, Operators m j D E) (A : Op D) :=
  ∑ j ∈ range (m+1), ∑ i, K j i * power j A * (K j i)ᴴ

lemma branch_operators (m j : ℕ) (d : D) (e : E) :
    ∃ L : Operators m j D E, (∑ i, (L i)ᴴ*L i) = (prob m j:ℂ) • 1 ∧
      ∀ X : Matrix D E ℂ, (∑ i, L i * power j (X*Xᴴ) * (L i)ᴴ) =
        ((1/2:ℂ)^m) • block m j d e (twirl j X) := by
  obtain ⟨K,hk,h⟩ := universal_purification j D E
  let c := (Real.sqrt (1/2):ℂ)^m
  have hs : star c=c := by simp [c]
  have hc : c*c=(1/2:ℂ)^m := by rw [show c=(Real.sqrt (1/2):ℂ)^m by rfl,← mul_pow,half]
  let W := image m j d e
  have hw : Wᴴ*W=(m.choose j:ℂ) • 1 := image_norm m j d e
  refine ⟨fun i => c • (W*K i),?_,?_⟩
  · have he (i) : (c • (W*K i))ᴴ*(c • (W*K i)) =
        (prob m j:ℂ) • ((K i)ᴴ*K i) := by
      rw [conjTranspose_smul,hs,conjTranspose_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hc,
        Matrix.mul_assoc,← Matrix.mul_assoc Wᴴ,hw,Matrix.smul_mul,Matrix.one_mul,
        Matrix.mul_smul,smul_smul,prob]
      push_cast
      rfl
    simp_rw [he,← Finset.smul_sum,hk]
  intro X
  have he (i) : (c • (W*K i)) * power j (X*Xᴴ) * (c • (W*K i))ᴴ =
      ((1/2:ℂ)^m) • (W*(K i*power j (X*Xᴴ)*(K i)ᴴ)*Wᴴ) := by
    rw [conjTranspose_smul,hs,conjTranspose_mul,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,hc]
    simp only [Matrix.mul_assoc]
  simp_rw [he,← Finset.smul_sum,← Matrix.sum_mul,← Matrix.mul_sum,h X]
  rfl

theorem prepare (m : ℕ) (d : D) (e : E) :
    ∃ K : ∀ j, Operators m j D E,
      (∀ j, (∑ i, (K j i)ᴴ*K j i) = (prob m j:ℂ) • 1) ∧
      ∀ (X : Matrix D E ℂ) {z : ℂ}, IsPrimitiveRoot z (m+1) →
        output K (X*Xᴴ) = ∫ g, averaged m d e z (rotate X g) ∂uniform E := by
  choose K hK h using fun j => branch_operators m j d e
  refine ⟨K,hK,?_⟩
  intro X z hz
  rw [(common_phase m d e hz X).2,output,Finset.smul_sum]
  exact sum_congr rfl fun j _ => h j X

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Program
