import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MultiSender
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MixedReferences

/-! # Entropy of a coherent amplitude with copied flags
Each flag may carry different pure auxiliary states on the two sides
of the cut. Both probabilities and Schmidt coefficients may vanish. -/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Multi

variable {I P Q R S : Type} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]

lemma block_entropy (p : ProbDist I) (M : I → Matrix P P ℂ)
    (hm : ∀ i, M i ∈ densities P)
    (hh : (Matrix.blockDiagonal (fun i => (p.pmf i:ℂ) • M i)).IsHermitian) :
    entropy (Matrix.blockDiagonal (fun i => (p.pmf i:ℂ) • M i)) =
      ∑ i, (negPLogP (p.pmf i) + p.pmf i * entropy (M i)) := by
  let h := fun i => (hm i).1.isHermitian
  let U : I → Matrix P P ℂ := fun i => (h i).eigenvectorUnitary
  let ev := fun i => (h i).eigenvalues
  let d := fun i a => ((p.pmf i * ev i a:ℝ):ℂ)
  have he (i : I) : (p.pmf i:ℂ) • M i = U i * Matrix.diagonal (d i) * (U i)ᴴ := by
    have hs : M i = U i * Matrix.diagonal (fun a => (ev i a:ℂ)) * (U i)ᴴ := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def,
        Matrix.star_eq_conjTranspose] using (h i).spectral_theorem
    have hd : Matrix.diagonal (d i) =
        (p.pmf i:ℂ) • Matrix.diagonal (fun a => (ev i a:ℂ)) := by
      rw [← Matrix.diagonal_smul]
      congr 1
      ext a
      simp [d]
    rw [hs,hd,Matrix.mul_smul,Matrix.smul_mul]
  have hu (i : I) : (U i)ᴴ * U i = 1 := (h i).eigenvectorUnitary.property.1
  have hc : (Matrix.blockDiagonal (fun i => (p.pmf i:ℂ) • M i)).charpoly =
      ∏ x : P × I, (Polynomial.X - Polynomial.C ((p.pmf x.2 * ev x.2 x.1:ℝ):ℂ)) := by
    rw [funext he,Matrix.blockDiagonal_mul,Matrix.blockDiagonal_mul,Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc,← Matrix.blockDiagonal_mul,funext hu,show Matrix.blockDiagonal (fun _ : I => (1:Matrix P P ℂ)) = 1 from Matrix.blockDiagonal_one,
      Matrix.one_mul,Matrix.blockDiagonal_diagonal,Matrix.charpoly_diagonal]
  have hs (i : I) : ∑ a, ev i a = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one,← (hm i).2]
    exact (h i).trace_eq_sum_eigenvalues.symm
  have hn (i : I) (a : P) : negPLogP (p.pmf i * ev i a) =
      ev i a * negPLogP (p.pmf i) + p.pmf i * negPLogP (ev i a) := by
    rcases (p.nonneg i).eq_or_lt with hp|hp
    · simp [← hp,negPLogP]
    have hz : 0 ≤ ev i a := (hm i).1.eigenvalues_nonneg _
    rcases hz.eq_or_lt with hx|hx
    · simp [← hx,negPLogP]
    simp [negPLogP,not_le.mpr hp,not_le.mpr hx,not_le.mpr (mul_pos hp hx),
      log2,Real.log_mul hp.ne' hx.ne']
    ring
  rw [entropy_spectrum _ hh (fun x => p.pmf x.2 * ev x.2 x.1) hc,
    Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [hn,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hs,one_mul,
    entropy_spectrum _ (h i) (ev i) (h i).charpoly_eq]

def UnitVector (x : R → ℂ) := ∑ r, x r * star (x r) = 1

def addRef (M : Matrix P Q ℂ) (u : R → ℂ) : Matrix (P × R) Q ℂ :=
  Matrix.of fun x j => M x.1 j * u x.2

omit [DecidableEq P] [DecidableEq R] [Fintype Q] [DecidableEq Q] in
lemma ref_marginal (M : Matrix P Q ℂ) {u : R → ℂ} (hu : UnitVector u) :
    (addRef M u)ᵀ * ((addRef M u)ᵀ)ᴴ = Mᵀ * (Mᵀ)ᴴ := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_one (Mᵀ i p * (Mᵀ)ᴴ p j),← show ∑ r,u r * star (u r) = 1 from hu,Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by simp [addRef]; ring

def expandRef (M : Matrix P Q ℂ) (u : R → ℂ) (v : S → ℂ) : Matrix (P × R) (Q × S) ℂ :=
  Matrix.of fun x y => M x.1 y.1 * u x.2 * v y.2

omit [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R] [DecidableEq S] [DecidableEq Q] in
lemma ref_gram (M : Matrix P Q ℂ) (u : R → ℂ) {v : S → ℂ} (hv : UnitVector v) :
    expandRef M u v * (expandRef M u v)ᴴ = addRef M u * (addRef M u)ᴴ := by
  have hh := ref_marginal (addRef M u)ᵀ hv
  rw [Matrix.transpose_transpose] at hh
  exact hh

omit [DecidableEq S] in
lemma ref_entropy (M : Matrix P Q ℂ) {u : R → ℂ} {v : S → ℂ} (hu : UnitVector u)
    (hv : UnitVector v) :
    entropy (expandRef M u v * (expandRef M u v)ᴴ) = entropy (M*Mᴴ) := by
  rw [ref_gram _ _ hv,pureEntropy _ _ (addRef M u),ref_marginal _ hu,← pureEntropy]

omit [DecidableEq P] [DecidableEq R] [DecidableEq S] [DecidableEq Q] in
lemma ref_trace (M : Matrix P Q ℂ) {u : R → ℂ} {v : S → ℂ} (hu : UnitVector u)
    (hv : UnitVector v) :
    (expandRef M u v * (expandRef M u v)ᴴ).trace = (M*Mᴴ).trace := by
  rw [ref_gram _ _ hv,← reduced_trace,← reduced_trace M]
  exact congrArg Matrix.trace (ref_marginal M hu)

def copied (p : ProbDist I) (M : I → Matrix P Q ℂ) (u : I → R → ℂ) (v : I → S → ℂ) :=
  Matrix.blockDiagonal (fun i => (Real.sqrt (p.pmf i):ℂ) • expandRef (M i) (u i) (v i))

omit [DecidableEq S] in
theorem copied_entropy (p : ProbDist I) (M : I → Matrix P Q ℂ) (u : I → R → ℂ) (v : I → S → ℂ)
    (hm : ∀ i, (M i * (M i)ᴴ).trace = 1) (hu : ∀ i, UnitVector (u i))
    (hv : ∀ i, UnitVector (v i)) :
    entropy (copied p M u v * (copied p M u v)ᴴ) =
      ∑ i, (negPLogP (p.pmf i) + p.pmf i * entropy (M i * (M i)ᴴ)) := by
  let T := fun i => expandRef (M i) (u i) (v i)
  have he : copied p M u v * (copied p M u v)ᴴ =
      Matrix.blockDiagonal (fun i => (p.pmf i:ℂ) • (T i * (T i)ᴴ)) := by
    rw [copied,Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
    congr 1
    funext i
    simp only [T,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,
      Real.mul_self_sqrt (p.nonneg i)]
  have hh := isHermitian_mul_conjTranspose_self (copied p M u v)
  rw [he] at hh ⊢
  rw [block_entropy p (fun i => T i * (T i)ᴴ)
    (fun i => ⟨posSemidef_self_mul_conjTranspose _,(ref_trace _ (hu i) (hv i)).trans (hm i)⟩) hh]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun x => negPLogP (p.pmf i) + p.pmf i*x) (ref_entropy _ (hu i) (hv i))

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Multi

end

/-! # Upper bound of one bit on a qubit conditional entropy -/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Multi

variable {E : Type} [Fintype E] [DecidableEq E]

def qSlice (M : Matrix (Bit × E) (Bit × E) ℂ) (a b : E) :=
  Matrix.of fun i j => M (i,a) (j,b)

lemma qSlice_rotate (M : Matrix (Bit × E) (Bit × E) ℂ) (a b : E)
    (U : Matrix Bit Bit ℂ) :
    qSlice (rotate (U ⊗ₖ (1:Matrix E E ℂ)) M) a b = rotate U (qSlice M a b) := by
  ext i j
  simp [qSlice,rotate,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,
    apply_ite (starRingEnd ℂ)]

lemma qubit_apply (i j : Bit) : qubit i j = if i = j then (1:ℂ)/2 else 0 := by
  have h : ((Real.sqrt 2:ℝ):ℂ)⁻¹ * ((Real.sqrt 2:ℝ):ℂ)⁻¹ = 1/2 := by
    rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
    norm_num
  fin_cases i <;> fin_cases j <;> norm_num [qubit,reduced,qubitAmp,Matrix.mul_apply,
    Matrix.diagonal_apply,Fin.sum_univ_two,h]

lemma qubit_twirl (h : Data) (M : Matrix Bit Bit ℂ) :
    twirl h.p h.U M = M.trace • qubit := by
  rw [twirl_expand]
  simp [h.left.design,Matrix.trace,smul_ite,add_smul]

theorem qubit_ceiling (conc : ConditionalConcavity) (h : Data)
    (M : Matrix (Bit × E) (Bit × E) ℂ) (hp : M ∈ densities (Bit × E)) :
    cond M ≤ 1 := by
  let L := fun i => h.U i ⊗ₖ (1:Matrix E E ℂ)
  let W := fun i => rotate (L i) M
  let X := average h.p.pmf W
  let N := forgetR M
  let p : ProbDist Bit := ProbDist.uniform
  have hu (i) : (L i)ᴴ * L i = 1 := by
    unfold L
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h.left.unitary,
      Matrix.conjTranspose_one,Matrix.one_mul,Matrix.one_kronecker_one]
  have hw (i) : W i ∈ densities (Bit × E) := rotate_density _ (hu i) _ hp
  have hx := average_density h.p W hw
  have hn : N ∈ densities E := by
    have he : N = ∑ i, slice M i i := by ext a b; simp [N,forgetR,slice,Matrix.sum_apply]
    refine ⟨by rw [he]; exact posSemidef_sum _ (fun i _ => hp.1.submatrix (fun a => (i,a))),?_⟩
    rw [← hp.2]
    simp only [N,forgetR,Matrix.trace,Matrix.diag_apply,Matrix.of_apply,Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hf (i) : forgetR (W i) = N := by
    ext a b
    change (qSlice (W i) a b).trace = (qSlice M a b).trace
    rw [show qSlice (W i) a b = rotate (h.U i) (qSlice M a b) from qSlice_rotate _ _ _ _,
      rotate,Matrix.trace_mul_comm,← Matrix.mul_assoc,h.left.unitary,Matrix.one_mul]
  have hcond (i) : cond (W i) = cond M := by
    rw [cond,hf,show entropy (W i) = entropy M from rotate_entropy _ (hu i) _ hp.1]
    rfl
  have hh := neg_cond_average conc h.p W hw
  simp_rw [hcond,← Finset.sum_mul,h.p.sum_one,one_mul] at hh
  have hle : cond M ≤ cond X := neg_le_neg_iff.mp hh
  have hs (a b : E) : qSlice X a b = (qSlice M a b).trace • qubit := by
    rw [← qubit_twirl h]
    have he : qSlice X a b = average h.p.pmf (fun i => qSlice (W i) a b) := by
      ext i j
      simp [qSlice,X,average,Matrix.sum_apply]
    rw [he]
    simp_rw [W,L,qSlice_rotate]
    rfl
  let e := Equiv.prodComm Bit E
  have hd : Matrix.reindex e e X =
      Matrix.blockDiagonal (fun i => (p.pmf i:ℂ) • N) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    change qSlice X a b i j = _
    rw [hs,Matrix.smul_apply,smul_eq_mul,qubit_apply]
    change N a b * _ = _
    by_cases hij : i = j <;> simp [p,hij,Matrix.blockDiagonal_apply,ProbDist.uniform,mul_comm]
  have hg : forgetR X = N := by
    unfold X
    rw [forget_avg]
    simp_rw [hf]
    unfold average
    rw [← Finset.sum_smul,← Complex.ofReal_sum,h.p.sum_one,Complex.ofReal_one,one_smul]
  have hi := hx.1.submatrix e.symm
  change (Matrix.reindex e e X).PosSemidef at hi
  rw [hd] at hi
  refine hle.trans (le_of_eq ?_)
  rw [cond,hg,← entropy_reindex e X hx.1,hd,block_entropy p (fun _ => N)
    (fun _ => hn) hi.isHermitian]
  have he : negPLogP (1/2) = 1/2 := by
    norm_num [negPLogP,log2,Real.log_div,(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have hp' (i : Bit) : p.pmf i = 1/2 := by simp [p,ProbDist.uniform,Bit]
  simp_rw [hp',he]
  simp [Bit]


end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Multi

end

/-! # Four receiver marginals of the same pure output vector -/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Multi

variable {A D B E R S P Q : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

abbrev Indices (R S B E : Type) := R × S × B × E
abbrev Layout (P Q R S B E : Type) := P → Q → Indices R S B E

def both : Layout B ((R × S) × E) R S B E := fun b x => (x.1.1,x.1.2,b,x.2)
def neither : Layout ((R × S) × B) E R S B E := fun x e => (x.1.1,x.1.2,x.2,e)
def one : Layout (S × B) (R × E) R S B E := fun x y => (y.1,x.1,x.2,y.2)
def two : Layout (R × B) (S × E) R S B E := fun x y => (x.1,y.1,x.2,y.2)

def vector (V : A × D → Matrix B E ℂ) (φ : Matrix R A ℂ) (ψ : Matrix S D ℂ)
    (x : Indices R S B E) :=
  ∑ a, ∑ d, φ x.1 a * ψ x.2.1 d * V (a,d) x.2.2.1 x.2.2.2

def reshape (H : Layout P Q R S B E) (v : Indices R S B E → ℂ) := Matrix.of fun i j => v (H i j)

def Hgram (M : Matrix P Q ℂ) := entropy (M*Mᴴ)
def Normed (M : Matrix P Q ℂ) := (M*Mᴴ).trace = 1

omit [DecidableEq R] [DecidableEq B] [DecidableEq E] in
lemma normed_dilate (V : A → Matrix B E ℂ) (hv : Isometry V) (φ : Matrix R A ℂ)
    (hφ : Normed φ) : Normed (dilate V φ) := by
  rw [Normed,dilate_receiver,through_trace _ hv,reduced_trace]
  exact hφ

omit [DecidableEq P] [DecidableEq Q] in
lemma Normed.transpose {M : Matrix P Q ℂ} (hm : Normed M) : Normed Mᵀ :=
  (reduced_trace _).trans hm

omit [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [DecidableEq R] [DecidableEq S] in
lemma reduced_kron (φ : Matrix R A ℂ) (ψ : Matrix S D ℂ) :
    reduced (φ ⊗ₖ ψ) = reduced φ ⊗ₖ reduced ψ := by
  rw [reduced,show (φ ⊗ₖ ψ)ᵀ = φᵀ ⊗ₖ ψᵀ from rfl,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
  rfl

omit [DecidableEq A] [DecidableEq D] [DecidableEq R] [DecidableEq S] in
lemma Normed.kron {φ : Matrix R A ℂ} {ψ : Matrix S D ℂ}
    (hφ : Normed φ) (hψ : Normed ψ) : Normed (φ ⊗ₖ ψ) := by
  rw [Normed,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,
    show (φ*φᴴ).trace = 1 from hφ,one_mul]
  exact hψ

variable (V : A × D → Matrix B E ℂ) (φ : Matrix R A ℂ) (ψ : Matrix S D ℂ)

omit [DecidableEq
  A] [DecidableEq
  D] [Fintype
  R] [DecidableEq R] [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma reshape_both : reshape both (vector V φ ψ) = dilate V (φ ⊗ₖ ψ) := by
  ext i j
  simp [reshape,both,vector,dilate,Fintype.sum_prod_type]

omit [DecidableEq
  A] [DecidableEq
  D] [Fintype
  R] [DecidableEq R] [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma reshape_neither :
    reshape neither (vector V φ ψ) = (dilate (fun x => (V x)ᵀ) (φ ⊗ₖ ψ))ᵀ := by
  ext i j
  simp [reshape,neither,vector,dilate,Fintype.sum_prod_type]

omit [DecidableEq
  A] [DecidableEq
  D] [Fintype
  R] [DecidableEq R] [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma reshape_one : reshape one (vector V φ ψ) = dilate (fixSender (reversed V) ψ) φ := by
  ext i j
  simp only [reshape,one,vector,dilate,fixSender,reversed,Matrix.of_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

omit [DecidableEq
  A] [DecidableEq
  D] [Fintype
  R] [DecidableEq R] [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma reshape_two : reshape two (vector V φ ψ) = dilate (fixSender V φ) ψ := by
  ext i j
  simp only [reshape,two,vector,dilate,fixSender,Matrix.of_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq A] [DecidableEq D] in
lemma h_neither : Hgram (reshape neither (vector V φ ψ)) =
    entropy (env V (reduced φ) (reduced ψ)) := by
  rw [reshape_neither,Hgram,← pureEntropy,dilate_receiver,reduced_kron,env,flip_image]

lemma h_both : Hgram (reshape both (vector V φ ψ)) =
    Hgram (reshape neither (vector V φ ψ)) + (matrixTriple V (reduced φ) (reduced ψ)).2.2 := by
  rw [reshape_both,Hgram,dilate_receiver,reduced_kron,h_neither,matrixTriple,
    sumCut_eq_ci V (reduced φ) (reduced ψ) (posSemidef_self_mul_conjTranspose _),ci,env]
  ring

lemma h_two : Hgram (reshape two (vector V φ ψ)) =
    Hgram (reshape neither (vector V φ ψ)) + (matrixTriple V (reduced φ) (reduced ψ)).2.1 := by
  have he : env V (reduced φ) (reduced ψ) = through (compUnits (fixSender V φ)) (reduced ψ) := by
    unfold env
    rw [through_product]
    have hh := funext fun x => funext fun y => fixed_environment_units V φ x y
    rw [hh]
  rw [reshape_two,Hgram,dilate_receiver,h_neither,he,matrixTriple,
    individual_eq V φ (reduced φ) (reduced ψ) rfl (posSemidef_self_mul_conjTranspose _),ci]
  ring

lemma h_one : Hgram (reshape one (vector V φ ψ)) =
    Hgram (reshape neither (vector V φ ψ)) + (matrixTriple V (reduced φ) (reduced ψ)).1 := by
  have hh := h_two (reversed V) ψ φ
  rw [reshape_two,h_neither,env_swap] at hh
  rw [reshape_one,h_neither]
  exact hh

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Multi

end

/-! # Arbitrary pure local inputs in the computational switch basis

Factor a normalized amplitude into its switch law and its normalized
conditional amplitude at each switch string. Zero branches can be
filled by any normalized vector. -/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Multi

variable {I R D : Type} [Fintype I] [Fintype R] [Fintype D] [DecidableEq I]
  [DecidableEq R] [DecidableEq D]

def Superposition (w : I → Matrix R D ℂ) :=
  ∑ i, (reduced (w i)).trace = 1

def coefficients (p : ProbDist I) (φ : I → Matrix R D ℂ) :=
  fun i => (Real.sqrt (p.pmf i):ℂ) • φ i

omit [Fintype D] [DecidableEq R] [DecidableEq D] in
lemma branch_scale (a : ℝ) (ha : 0 ≤ a) (φ : Matrix R D ℂ) :
    reduced ((Real.sqrt a:ℂ) • φ) = a • reduced φ := by
  rw [real_smul_matrix,reduced,reduced,Matrix.transpose_smul,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← Complex.ofReal_mul,Real.mul_self_sqrt ha]

omit [DecidableEq I] in
omit [DecidableEq R] [DecidableEq D] in
lemma superposition (p : ProbDist I) (φ : I → Matrix R D ℂ) (h : ∀ i, Normed (φ i)) :
    Superposition (coefficients p φ) := by
  have he (i) : reduced (coefficients p φ i) = (p.pmf i:ℝ) • reduced (φ i) :=
    branch_scale _ (p.nonneg i) (φ i)
  unfold Superposition
  have hh (i) : (reduced (φ i)).trace = 1 := (reduced_trace _).trans (h i)
  simp_rw [he,Matrix.trace_smul,hh,Complex.real_smul,mul_one,← Complex.ofReal_sum,p.sum_one,
    Complex.ofReal_one]

omit [DecidableEq I] in
theorem factor [Nonempty R] [Nonempty D] (w : I → Matrix R D ℂ) (h : Superposition w) :
    ∃ (p : ProbDist I) (φ : I → Matrix R D ℂ),
      (∀ i, Normed (φ i)) ∧ w = coefficients p φ := by
  let X := fun i => reduced (w i)
  have hp (i) : (X i).PosSemidef := posSemidef_self_mul_conjTranspose _
  let a := fun i => (X i).trace.re
  have ha (i) : 0 ≤ a i := (RCLike.nonneg_iff.mp (hp i).trace_nonneg).1
  have ht (i) : (a i:ℂ) = (X i).trace := by
    apply Complex.ext
    · rfl
    · exact (RCLike.nonneg_iff.mp (hp i).trace_nonneg).2.symm
  let p : ProbDist I := ⟨a,ha,by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    simp_rw [ht]
    exact h⟩
  let r₀ := Classical.arbitrary R
  let d₀ := Classical.arbitrary D
  let φ := fun i => if a i = 0 then Matrix.single r₀ d₀ (1:ℂ)
    else (Real.sqrt (a i)⁻¹:ℂ) • w i
  refine ⟨p,φ,?_,?_⟩
  · intro i
    by_cases hi : a i = 0
    · simp [φ,hi,Normed]
    · have he : reduced (φ i) = (a i)⁻¹ • X i := by
        rw [show φ i = (Real.sqrt (a i)⁻¹:ℂ) • w i from ite_eq_right hi]
        exact branch_scale _ (inv_nonneg.mpr (ha i)) (w i)
      rw [Normed,← reduced_trace,he,Matrix.trace_smul,← ht,Complex.real_smul,
        Complex.ofReal_inv,inv_mul_cancel₀]
      exact_mod_cast hi
  · funext i
    change w i = (Real.sqrt (a i):ℂ) • φ i
    by_cases hi : a i = 0
    · have hx : X i = 0 := (hp i).trace_eq_zero_iff.mp (by rw [← ht,hi,Complex.ofReal_zero])
      have hh : w i = 0 := by
        have hh' := Matrix.self_mul_conjTranspose_eq_zero.mp
          (show (w i)ᵀ * ((w i)ᵀ)ᴴ = 0 from hx)
        simpa using congrArg Matrix.transpose hh'
      simp [hh,hi]
    · have hn := (Real.sqrt_pos.mpr (lt_of_le_of_ne (ha i) (Ne.symm hi))).ne'
      simp only [φ,ite_eq_right hi,Real.sqrt_inv,Complex.ofReal_inv]
      rw [smul_inv_smul₀ (show (Real.sqrt (a i):ℂ) ≠ 0 by exact_mod_cast hn)]

variable {m n : ℕ} {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
abbrev Str (n : ℕ) := Fin n → Bit
abbrev Out (n : ℕ) := Fin n → Flag

/-- Coordinates of a product of local pure states. Each active data
amplitude depends only on the sender's own switch string. -/
structure Pure (m n : ℕ) (P Q : Type) [Fintype P] [Fintype Q] where
  law : Laws m n
  φ : Str n → Matrix P (Str n) ℂ
  ψ : Str n → Matrix Q (Str n) ℂ
  hφ : ∀ s, Normed (φ s)
  hψ : ∀ s, Normed (ψ s)

def Pure.input (z : Pure m n P Q) : Input m n where
  law := z.law
  first := fun s => ⟨reduced (z.φ s),posSemidef_self_mul_conjTranspose _,
    (reduced_trace _).trans (z.hφ s)⟩
  second := fun s => ⟨reduced (z.ψ s),posSemidef_self_mul_conjTranspose _,
    (reduced_trace _).trans (z.hψ s)⟩

lemma realize (x : Input m n) : ∃ z : Pure m n (Str n) (Str n), z.input = x := by
  let φ := fun i => purification (x.first i).val
  let ψ := fun i => purification (x.second i).val
  have hφ (i) : reduced (φ i) = (x.first i).val :=
    reduced_purification _ (x.first i).property.1
  have hψ (i) : reduced (ψ i) = (x.second i).val :=
    reduced_purification _ (x.second i).property.1
  have nφ (i) : Normed (φ i) := by rw [Normed,← reduced_trace,hφ,(x.first i).property.2]
  have nψ (i) : Normed (ψ i) := by rw [Normed,← reduced_trace,hψ,(x.second i).property.2]
  refine ⟨⟨x.law,φ,ψ,nφ,nψ⟩,?_⟩
  unfold Pure.input
  congr 1
  · exact funext fun i => Subtype.ext (hφ i)
  · exact funext fun i => Subtype.ext (hψ i)

structure Passive (R : Fin m → Type) [∀ i, Fintype (R i)] (n : ℕ) where
  amp : ∀ i, Str n → R i → ℂ
  norm : ∀ i s, UnitVector (amp i s)

variable {T : Fin m → Type} [∀ i, Fintype (T i)]

lemma sqrt_independent (p : Laws m n) (s : Strings m n) :
    Real.sqrt ((independent p).pmf s) = ∏ j, Real.sqrt ((p j).pmf (s j)) :=
  Real.sqrt_prod Finset.univ (x:=fun i => (p i).pmf (s i)) fun i _ => (p i).nonneg _

lemma passive_norm {R : Type} [Fintype R] (v : Matrix R Unit ℂ) :
    Normed v ↔ UnitVector (fun r => v r ()) := by
  simp [Normed,UnitVector,Matrix.trace,Matrix.mul_apply]

/-- Independent local pure amplitudes always admit the coordinates used
below. The passive family at the two active indices consists of unused
placeholders, for which one may take a fixed unit vector. -/
theorem encode [Nonempty P] [Nonempty Q] [∀ j, DecidableEq (T j)] [∀ j, Nonempty (T j)]
    (a b : Fin m) (hab : a ≠ b) (x : Str n → Matrix P (Str n) ℂ)
    (y : Str n → Matrix Q (Str n) ℂ) (u : ∀ j, Str n → Matrix (T j) Unit ℂ)
    (hx : Superposition x) (hy : Superposition y) (hu : ∀ j, Superposition (u j)) :
    ∃ (z : Pure m n P Q) (w : Passive T n),
      x = coefficients (z.law a) z.φ ∧ y = coefficients (z.law b) z.ψ ∧
      ∀ j, j ≠ a → j ≠ b → ∀ s r,
        u j s r () = (Real.sqrt ((z.law j).pmf s):ℂ) * w.amp j s r := by
  obtain ⟨p,φ,hφ,he⟩ := factor x hx
  obtain ⟨q,ψ,hψ,hf⟩ := factor y hy
  choose r v hv hw using fun j => factor (u j) (hu j)
  let l : Laws m n := fun j => if j = a then p else if j = b then q else r j
  let w : Passive T n := ⟨fun j s i => v j s i (),fun j s => (passive_norm _).mp (hv j s)⟩
  refine ⟨⟨l,φ,ψ,hφ,hψ⟩,w,?_,?_,?_⟩
  · simpa [l] using he
  · simpa [l,hab.symm] using hf
  · intro j ha hb s i
    rw [hw j]
    simp [coefficients,l,ha,hb,w]

abbrev Tail (T : Fin m → Type) (J : Finset (Fin m)) := (i : J) → T i

def tailVector (z : Passive T n) (J : Finset (Fin m)) (s : Strings m n) (r : Tail T J) :=
  ∏ i : J, z.amp i (s i) (r i)

lemma tail_norm (z : Passive T n) (J : Finset (Fin m)) (s : Strings m n) :
    UnitVector (tailVector z J s) := by
  unfold UnitVector tailVector
  simp only [star_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i : J => fun x : T i => z.amp i (s i) x * star (z.amp i (s i) x))]
  exact Finset.prod_eq_one fun i _ => z.norm i _

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Multi

end

/-! # The unconditioned switch output

Apply the actual tensor product of switch isometries to the local inputs.
The matrix indices separate the receiver side of a subset cut from its
complement. The traced Gram matrix then gives the receiver entropy. -/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Multi

variable {m n : ℕ} {R S P Q : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

def blockChannel (s : Strings m n) (x y : Str n) (t u : Strings m n) (b e : Out n) :=
  ∏ i, channel m (fun j => s j i,(x i,y i)) (fun j => t j i,b i) (fun j => u j i,e i)

def dataChannel (s : Strings m n) := Family.joint (fun i => branch (modes s i))

lemma block_channel (s : Strings m n) (x y : Str n) (t u : Strings m n) (b e : Out n) :
    blockChannel s x y t u b e =
      if s = t ∧ s = u then dataChannel s (x,y) b e else 0 := by
  by_cases h : s = t ∧ s = u
  · rw [ite_eq_left h]
    rw [← h.1,← h.2]
    unfold blockChannel
    simp only [channel,flagged,Matrix.kroneckerMap_apply,Matrix.single_apply,and_self,
      ↓reduceIte,one_mul]
    rfl
  rw [ite_eq_right h]
  have hh : ∃ i, ¬ ((fun j => s j i) = (fun j => t j i) ∧
      (fun j => s j i) = (fun j => u j i)) := by
    by_contra! he
    exact h ⟨funext fun j => funext fun i => congrFun (he i).1 j,
      funext fun j => funext fun i => congrFun (he i).2 j⟩
  obtain ⟨i,hi⟩ := hh
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [channel,flagged,hi])

variable {T : Fin m → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (a b : Fin m) (z : Pure m n R S) (w : Passive T n)
    (J K : Finset (Fin m))

def branchVector (s : Strings m n) :=
  vector (dataChannel s) (z.φ (s a)) (z.ψ (s b))

def wave (r : Tail T J) (l : Tail T K) (t u : Strings m n) (x : Indices R S (Out n) (Out n)) :=
  ∑ s : Strings m n, (Real.sqrt ((independent z.law).pmf s):ℂ) *
    tailVector w J s r * tailVector w K s l *
    ∑ i, ∑ j, z.φ (s a) x.1 i * z.ψ (s b) x.2.1 j *
      blockChannel s i j t u x.2.2.1 x.2.2.2

def raw (H : Layout P Q R S (Out n) (Out n)) :
    Matrix ((P × Tail T J) × Strings m n) ((Q × Tail T K) × Strings m n) ℂ :=
  Matrix.of fun p q => wave a b z w J K p.1.2 q.1.2 p.2 q.2 (H p.1.1 q.1.1)

omit [DecidableEq
  R] [DecidableEq
  S] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [(i : Fin m) → DecidableEq (T i)] in
lemma raw_copied (H : Layout P Q R S (Out n) (Out n)) :
    raw a b z w J K H =
      copied (independent z.law) (fun s => reshape H (branchVector a b z s))
        (tailVector w J) (tailVector w K) := by
  ext ⟨⟨p,r⟩,t⟩ ⟨⟨q,l⟩,u⟩
  simp only [raw,Matrix.of_apply,wave,block_channel,copied,Matrix.blockDiagonal_apply,
    Matrix.smul_apply,smul_eq_mul,expandRef,reshape,branchVector,vector]
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ t) (fun s _ h => by simp [h])]
  by_cases he : t = u
  · simp [he]
    ring
  · simp [he]

def receiverH (H : Layout P Q R S (Out n) (Out n)) :=
  Hgram (raw a b z w J K H)

omit [DecidableEq R] [DecidableEq S] in
lemma receiverH_eq (H : Layout P Q R S (Out n) (Out n))
    (hn : ∀ s, Normed (reshape H (branchVector a b z s))) :
    receiverH a b z w J K H =
      ∑ s, (negPLogP ((independent z.law).pmf s) +
        (independent z.law).pmf s * Hgram (reshape H (branchVector a b z s))) := by
  rw [receiverH,raw_copied]
  exact copied_entropy _ _ _ _ hn (tail_norm w J) (tail_norm w K)

def passiveSet (a b : Fin m) := (Finset.univ : Finset (Fin m)).erase a |>.erase b

/-- Coherent information H(B R_complement) - H(B R_all) for an
arbitrary subset. A reference is retained on the receiver side exactly
when its sender is outside the subset. -/
def rawCut (A : Finset (Fin m)) :=
  let U := passiveSet a b
  (if a ∈ A then
    (if b ∈ A then receiverH a b z w (U \ A) (U ∩ A) both
      else receiverH a b z w (U \ A) (U ∩ A) one)
   else
    (if b ∈ A then receiverH a b z w (U \ A) (U ∩ A) two
      else receiverH a b z w (U \ A) (U ∩ A) neither)) -
  receiverH a b z w U ∅ neither

set_option maxHeartbeats 1000000 in
lemma rawCut_eq (h : Data) (A : Finset (Fin m)) :
    rawCut a b z w A = cut a b (triple a b z.input) A := by
  have hv (s : Strings m n) : Isometry (dataChannel s) :=
    Family.joint_isometry _ fun i => h.hv _
  have n0 (s : Strings m n) : Normed (reshape neither (branchVector a b z s)) := by
    rw [branchVector,reshape_neither]
    exact (normed_dilate _ (complementary_iso _ (hv s)) _
      ((z.hφ _).kron (z.hψ _))).transpose
  have n1 (s : Strings m n) : Normed (reshape one (branchVector a b z s)) := by
    rw [branchVector,reshape_one]
    exact normed_dilate _ (fixSender_isometry _ (reversed_isometry _ (hv s)) _ (z.hψ _))
      _ (z.hφ _)
  have n2 (s : Strings m n) : Normed (reshape two (branchVector a b z s)) := by
    rw [branchVector,reshape_two]
    exact normed_dilate _ (fixSender_isometry _ (hv s) _ (z.hφ _)) _ (z.hψ _)
  have n12 (s : Strings m n) : Normed (reshape both (branchVector a b z s)) := by
    rw [branchVector,reshape_both]
    exact normed_dilate _ (hv s) _ ((z.hφ _).kron (z.hψ _))
  unfold rawCut cut triple
  dsimp only
  simp only [receiverH_eq a b z w _ _ neither n0,receiverH_eq a b z w _ _ one n1,
    receiverH_eq a b z w _ _ two n2,receiverH_eq a b z w _ _ both n12,
    Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp only [ha,hb,↓reduceIte]
  all_goals try exact sub_self _
  all_goals
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [branchVector,h_one,h_two,h_both,conditional,Pure.input,dataChannel]
    ring

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Multi

end

/-! # Copied-switch subset profiles coincide with the conditioned ones -/
noncomputable section
open Matrix Finset Set
open scoped Matrix ComplexOrder MatrixOrder
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Multi

variable {m n : ℕ}

def profiles (a b : Fin m) (n : ℕ) : Set (Finset (Fin m) → ℝ) :=
  {f | ∃ (R S : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Fintype S)
      (_ : DecidableEq S) (T : Fin m → Type) (_ : ∀ i, Fintype (T i))
      (_ : ∀ i, DecidableEq (T i)) (z : Pure m n R S) (w : Passive T n),
    f = rawCut a b z w}

def trivialPassive (m n : ℕ) : Passive (fun _ : Fin m => Unit) n where
  amp := fun _ _ _ => 1
  norm := by simp [UnitVector]

theorem profiles_eq (h : Data) (a b : Fin m) (n : ℕ) :
    profiles a b n = cut a b '' setOfTriples a b n := by
  ext f
  constructor
  · rintro ⟨R,S,fr,dr,fs,ds,T,ft,dt,z,w,rfl⟩
    exact ⟨_,⟨z.input,rfl⟩,(funext (rawCut_eq a b z w h)).symm⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    obtain ⟨z,rfl⟩ := realize x
    exact ⟨Str n,Str n,inferInstance,inferInstance,inferInstance,inferInstance,
      fun _ => Unit,fun _ => inferInstance,fun _ => inferInstance,z,trivialPassive m n,
      (funext (rawCut_eq a b z _ h)).symm⟩

def profileRegion (F : Set (Finset (Fin m) → ℝ)) :=
  ⋃ f ∈ F, {q : Fin m → ℝ | (∀ j, 0 ≤ q j) ∧ ∀ S, ∑ i ∈ S, q i ≤ f S}

lemma profile_union (a b : Fin m) (T : Set RateTriple) :
    profileRegion (cut a b '' T) = ⋃ τ ∈ T, weak a b τ := by
  ext q
  simp [profileRegion,weak]

theorem finite_profiles (h : Data) (a b : Fin m) (n : ℕ) :
    closure (convexHull ℝ (profileRegion (profiles a b n))) = finite a b n := by
  rw [profiles_eq h,profile_union]
  rfl

theorem time_profiles (h : Data) (a b : Fin m) :
    profileRegion (convexHull ℝ (profiles a b 1)) = timeshared a b := by
  let L : RateTriple →ₗ[ℝ] (Finset (Fin m) → ℝ) := {
    toFun := cut a b
    map_add' := by
      intro x y
      ext i
      by_cases ha : a ∈ i <;> by_cases hb : b ∈ i <;> simp [cut,ha,hb]
    map_smul' := by
      intro c x
      ext i
      by_cases ha : a ∈ i <;> by_cases hb : b ∈ i <;> simp [cut,ha,hb] }
  rw [profiles_eq h]
  have he : convexHull ℝ (cut a b '' setOfTriples a b 1) =
      cut a b '' convexHull ℝ (setOfTriples a b 1) := by
    exact (L.image_convexHull _).symm
  rw [he,profile_union]
  rfl

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Multi

end
