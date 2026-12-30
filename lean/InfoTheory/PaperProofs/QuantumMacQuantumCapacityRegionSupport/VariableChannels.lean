import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MatrixSectors

/-! # Tensor families with a different channel in every slot

Generalizations of the homogeneous tensor identities in ConcreteCuts,
MatrixRegion and MatrixSectors. A fixed switch realization can select
different data channels at different times. Covariance for each branch
then bounds all input densities by the product of maximally mixed states.
-/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Family

variable {I A D B E G R S J K : Type}
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def bundle (V : I → D → Matrix B E ℂ) :
    (I → D) → Matrix (I → B) (I → E) ℂ :=
  fun x => Matrix.of fun i j => ∏ t, V t (x t) (i t) (j t)

omit [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [DecidableEq E] in
lemma bundle_image (V : I → D → Matrix B E ℂ) (x y : I → D) :
    imageUnits (bundle V) x y = tensor (fun i => imageUnits (V i) (x i) (y i)) :=
  (tensor_imageUnits (fun i => V i) x y).symm

omit [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [DecidableEq B] in
lemma bundle_comp (V : I → D → Matrix B E ℂ) (x y : I → D) :
    compUnits (bundle V) x y = tensor (fun i => compUnits (V i) (x i) (y i)) := by
  ext a b
  simp only [compUnits, Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    bundle, Matrix.of_apply, tensor_apply, star_prod, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => star (V i (y i) z (b i)) * V i (x i) z (a i))).symm

omit [Fintype D] [DecidableEq E] [DecidableEq B] in
lemma bundle_isometry (V : I → D → Matrix B E ℂ) (h : ∀ i, Isometry (V i)) :
    Isometry (bundle V) := by
  intro x y
  change (imageUnits (bundle V) x y).trace = _
  rw [bundle_image, trace_tensor]
  have hu : ∀ i, (imageUnits (V i) (x i) (y i)).trace = if x i = y i then 1 else 0 :=
    fun i => h i _ _
  simp_rw [hu, Fintype.prod_boole, ← funext_iff]

omit [DecidableEq B] [DecidableEq E] [Fintype E] [DecidableEq G] in
lemma on_tensor (L : I → B → Matrix E G ℂ) (A : I → Matrix B B ℂ) :
    through (imageUnits (bundle L)) (tensor A) =
    tensor (fun i => through (imageUnits (L i)) (A i)) := by
  ext a b
  simp only [through_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    bundle_image, tensor_apply, ← prod_mul_distrib]
  let f := fun i x y => A i x y * imageUnits (L i) x y (a i) (b i)
  rw [Fintype.prod_sum (fun i x => ∑ y, f i x y)]
  exact Finset.sum_congr rfl fun x _ =>
    (Fintype.prod_sum (fun i y => f i (x i) y)).symm

omit [Fintype D] [DecidableEq D] [DecidableEq E] [DecidableEq B] [DecidableEq G] in
lemma bundle_degrades (V : I → D → Matrix B E ℂ) (L : I → B → Matrix E G ℂ)
    (h : ∀ i, Degrades (V i) (L i)) : Degrades (bundle V) (bundle L) := by
  intro x y
  rw [bundle_image, on_tensor, bundle_comp]
  exact congrArg tensor (funext fun i => h i (x i) (y i))

def joint (V : I → A × D → Matrix B E ℂ) :
    (I → A) × (I → D) → Matrix (I → B) (I → E) ℂ :=
  fun p => bundle V (fun i => (p.1 i, p.2 i))

omit [Fintype A] [Fintype D] [DecidableEq B] [DecidableEq E] in
lemma joint_isometry (V : I → A × D → Matrix B E ℂ) (h : ∀ i, Isometry (V i)) :
    Isometry (joint V) := by
  intro x y
  let e := (pairAxes I A D).symm
  have he := bundle_isometry (I := I) V h (e x) (e y)
  simp only [e.injective.eq_iff] at he
  exact he

omit [Fintype A]
  [DecidableEq A] [Fintype D] [DecidableEq D] [DecidableEq B] [DecidableEq E] [DecidableEq G] in
lemma joint_degrades (V : I → A × D → Matrix B E ℂ) (L : I → B → Matrix E G ℂ)
    (h : ∀ i, Degrades (V i) (L i)) :
    Degrades (joint V) (bundle L) := by
  intro x y
  exact bundle_degrades (I := I) V L h ((pairAxes I A D).symm x) ((pairAxes I A D).symm y)

omit [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype B]
  [DecidableEq B] [Fintype E] [DecidableEq E] [DecidableEq I] in
lemma joint_exchange (V : I → A × D → Matrix B E ℂ) :
    exchange (joint V) = joint (fun i => exchange (V i)) := by
  funext p
  ext e b
  rfl

omit [Fintype A] [DecidableEq A] [DecidableEq D] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S] in
/-- Contraction of independent local purifications commutes with the
memoryless dilation, up to the canonical grouping of reference systems. -/
lemma fixProduct_apply (V : I → D × A → Matrix E B ℂ) (φ : I → Matrix S D ℂ)
    (x : I → A) (u : (I → S) × (I → E)) (z : I → B) :
    fixSender (joint V) (productAmplitude φ) x u z =
      ∏ i, fixSender (V i) (φ i) (x i) (u.1 i,u.2 i) (z i) := by
  simp only [fixSender, joint, bundle, productAmplitude, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i d => φ i (u.1 i) d * V i (d,x i) (u.2 i) (z i))).symm

omit [DecidableEq A]
  [DecidableEq D] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S] in
lemma fixProduct_output (V : I → D × A → Matrix E B ℂ) (φ : I → Matrix S D ℂ)
    (ρ : Matrix (I → A) (I → A) ℂ) :
    through (imageUnits (fixSender (joint V) (productAmplitude φ))) ρ =
      Matrix.reindex (pairAxes I S E) (pairAxes I S E)
        (parallel (fun i => imageUnits (fixSender (V i) (φ i))) ρ) := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, parallel, through_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensor_apply, imageUnits, Matrix.mul_apply,
    Matrix.conjTranspose_apply, ↓fixProduct_apply, star_prod, ← Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  exact (Fintype.prod_sum (fun i b => fixSender (V i) (φ i) (x i) (u.1 i,u.2 i) b *
    star (fixSender (V i) (φ i) (y i) (v.1 i,v.2 i) b))).symm

omit [DecidableEq A] [DecidableEq D] in
theorem ci_product_eq (V : I → A × D → Matrix B E ℂ)
    (ψ : Matrix R (I → A) ℂ) (φ : I → Matrix S D ℂ) :
    ci (fixSender (joint V) ψ) (reduced (productAmplitude φ)) =
    blockCond (parallel (fun i => imageUnits (fixSender (exchange (V i)) (φ i))) (reduced ψ)) := by
  rw [ci_eq_cond, joint_exchange, fixProduct_output]
  apply blockCond_eq
  exact parallel_psd _ _ (posSemidef_self_mul_conjTranspose _)

lemma individual_add (V : I → A × D → Matrix B E ℂ) (hv : ∀ i, Isometry (V i))
    (ρ : I → Matrix A A ℂ) (σ : I → Matrix D D ℂ)
    (hρ : ∀ i, ρ i ∈ densities A) (hσ : ∀ i, σ i ∈ densities D) :
    individual (joint V) (tensor ρ) (tensor σ) = ∑ i, individual (V i) (ρ i) (σ i) := by
  let φ := fun i => purification (σ i)
  have he (i : I) : reduced (φ i) = σ i := reduced_purification _ (hσ i).1
  have hf (i : I) : (φ i * (φ i)ᴴ).trace = 1 := by rw [← reduced_trace, he, (hσ i).2]
  have ht : reduced (productAmplitude φ) = tensor σ := by
    rw [reduced_product, funext he]
  unfold individual
  rw [← ht, ci_product_eq, reduced_purification _ (tensor_psd _ fun i => (hρ i).1),
    blockCond_tensor _ (fun i => fixSender_isometry _ (exchange_isometry (V i) (hv i)) _ (hf i)) _ hρ]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => arg 2; rw [← he i]
  rw [ci_eq_cond, reduced_purification _ (hρ i).1]

lemma ci_tensor (V : I → D → Matrix B E ℂ) (hv : ∀ i, Isometry (V i)) (ρ : I → Matrix D D ℂ)
    (hρ : ∀ i, ρ i ∈ densities D) :
    ci (bundle V) (tensor ρ) = ∑ i, ci (V i) (ρ i) := by
  let W := fun i x => (V i x)ᵀ
  have he (i) : compUnits (V i) = imageUnits (W i) := by
    funext x y
    simp [compUnits, imageUnits, W, Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose]
  have hw (i) : Isometry (W i) := by
    intro x y
    change (imageUnits (W i) x y).trace = _
    rw [← he]
    unfold compUnits
    rw [Matrix.trace_transpose, Matrix.trace_mul_comm]
    exact hv i x y
  have hwp : compUnits (bundle V) = imageUnits (bundle W) := by
    funext x y
    simp_rw [bundle_comp, bundle_image, he]
  unfold ci
  simp_rw [hwp, on_tensor, he]
  rw [entropy_tensor _ (fun i => output_density _ (hv i) _ (hρ i)),
    entropy_tensor _ (fun i => output_density _ (hw i) _ (hρ i)), Finset.sum_sub_distrib]

lemma sumCut_add (V : I → A × D → Matrix B E ℂ) (hv : ∀ i, Isometry (V i))
    (ρ : I → Matrix A A ℂ) (σ : I → Matrix D D ℂ)
    (hρ : ∀ i, ρ i ∈ densities A) (hσ : ∀ i, σ i ∈ densities D) :
    sumCut (joint V) (tensor ρ) (tensor σ) = ∑ i, sumCut (V i) (ρ i) (σ i) := by
  have hh := ci_tensor V hv _ (fun i => product_density _ _ (hρ i) (hσ i))
  have he : tensor (fun i => ρ i ⊗ₖ σ i) = pairState (tensor ρ) (tensor σ) := by
    ext i j
    simp only [tensor_apply, pairState, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Finset.prod_mul_distrib]
    rfl
  rw [sumCut_eq_ci _ _ _ (tensor_psd _ fun i => (hρ i).1)]
  simp_rw [fun i => sumCut_eq_ci (V i) _ (σ i) (hρ i).1]
  rw [he] at hh
  unfold ci at hh
  rw [through_pairState, through_pairState] at hh
  exact hh

theorem matrixTriple_add (V : I → A × D → Matrix B E ℂ) (hv : ∀ i, Isometry (V i))
    (ρ : I → Matrix A A ℂ) (σ : I → Matrix D D ℂ)
    (hρ : ∀ i, ρ i ∈ densities A) (hσ : ∀ i, σ i ∈ densities D) :
    matrixTriple (joint V) (tensor ρ) (tensor σ) =
      ∑ i, matrixTriple (V i) (ρ i) (σ i) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact individual_add _ (fun i => reversed_isometry (V i) (hv i)) σ ρ hσ hρ
  rw [Prod.snd_sum]
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact individual_add V hv ρ σ hρ hσ
  rw [Prod.snd_sum]
  exact sumCut_add V hv ρ σ hρ hσ

omit [DecidableEq A] [DecidableEq D] [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma env_tensor (V : I → A × D → Matrix B E ℂ)
    (ρ : I → Matrix A A ℂ) (σ : I → Matrix D D ℂ) :
    env (joint V) (tensor ρ) (tensor σ) = tensor (fun i => env (V i) (ρ i) (σ i)) := by
  have h := parallel_tensor (fun i : I => compUnits (V i)) (fun i => ρ i ⊗ₖ σ i)
  have he : tensor (fun i => ρ i ⊗ₖ σ i) = pairState (tensor ρ) (tensor σ) := by
    ext i j
    simp only [tensor_apply, pairState, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Finset.prod_mul_distrib]
    rfl
  rw [he, parallel, through_pairState] at h
  have hc : compUnits (joint V) =
      fun x y => tensor (fun i => compUnits (V i) (x.1 i,x.2 i) (y.1 i,y.2 i)) := by
    funext x y
    exact bundle_comp V (fun i => (x.1 i,x.2 i)) (fun i => (y.1 i,y.2 i))
  unfold env
  rw [hc]
  exact h

omit [DecidableEq B] [DecidableEq E] in
lemma cov_lift (V : I → A × D → Matrix B E ℂ) (U : I → Matrix A A ℂ) (W : I → Matrix E E ℂ)
    (h : ∀ i, Cov (V i) (U i) (W i)) : Cov (joint V) (tensor U) (tensor W) := by
  have hs (x y : I → A) (u v : I → D) :
      env (joint V) (rotate (tensor U) (Matrix.single x y 1)) (Matrix.single u v 1) =
        rotate (tensor W) (env (joint V) (Matrix.single x y 1) (Matrix.single u v 1)) := by
    rw [single_tensor x y, single_tensor u v, tensor_rotate, env_tensor, env_tensor, tensor_rotate]
    exact congrArg tensor (funext fun i => h i _ _)
  intro ρ σ
  rw [expand ρ, expand σ]
  unfold env rotate at hs ⊢
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, sum_kron,
    kron_sum, Matrix.smul_kronecker, Matrix.kronecker_smul, map_sum, map_smul, hs]

/-- A unitary design with a common output state, expressed on matrix
units. Its environment rotation can vary with the branch. -/
structure Twirl (V : I → A × D → Matrix B E ℂ) (τ : Matrix A A ℂ)
    (p : ProbDist J) (U : J → Matrix A A ℂ) (W : I → J → Matrix E E ℂ) : Prop where
  state : τ ∈ densities A
  unitary : ∀ j, (U j)ᴴ * U j = 1
  env_unitary : ∀ i j, (W i j)ᴴ * W i j = 1
  covariance : ∀ i j, Cov (V i) (U j) (W i j)
  design : ∀ a b, twirl p U (Matrix.single a b 1) = if a = b then τ else 0

variable {V : I → A × D → Matrix B E ℂ} {τ : Matrix A A ℂ} {σ : Matrix D D ℂ}
  {p : ProbDist J} {U : J → Matrix A A ℂ} {W : I → J → Matrix E E ℂ}
  {q : ProbDist K} {T : K → Matrix D D ℂ} {Z : I → K → Matrix E E ℂ}

omit [DecidableEq D] [DecidableEq B] [DecidableEq J] in
lemma Twirl.applied (h : Twirl V τ p U W)
    (ρ : Matrix (I → A) (I → A) ℂ) (hp : ρ ∈ densities (I → A)) :
    twirl (letters p I) (fun u => tensor (fun i => U (u i))) ρ = tensor (fun _ => τ) := by
  have H (x y : I → A) :
      twirl (letters p I) (fun u => tensor (fun i => U (u i))) (Matrix.single x y 1) =
      if x = y then tensor (fun _ : I => τ) else 0 := by
    rw [single_tensor, twirl_tensor]
    simp_rw [h.design]
    by_cases he : x = y
    · simp [he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    rw [ite_eq_right he]
    ext a b
    rw [tensor_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [twirl_expand]
  simp only [H, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.sum_smul]
  rw [show ∑ i, ρ i i = 1 from hp.2,one_smul]

omit [DecidableEq J] in
lemma Twirl.left (h : Twirl V τ p U W)
    (conc : ConditionalConcavity) (L : I → B → Matrix E G ℂ)
    (hv : ∀ i, Isometry (V i)) (hl : ∀ i, Isometry (L i)) (hd : ∀ i, Degrades (V i) (L i))
    (ρ : Matrix (I → A) (I → A) ℂ) (η : Matrix (I → D) (I → D) ℂ)
    (hp : ρ ∈ densities (I → A)) (hq : η ∈ densities (I → D)) :
    matrixTriple (joint V) ρ η ≤ matrixTriple (joint V) (tensor (fun _ => τ)) η := by
  rw [← h.applied ρ hp]
  refine jensen_twirl (letters p I) (fun j => tensor (fun i => U (j i)))
    (fun j => tensor_unitary (fun i => U (j i)) (fun i => h.unitary (j i))) ρ hp
    (fun u => matrixTriple (joint V) u η)
    (matrix_concave_left conc _ _ (joint_isometry V hv) (bundle_isometry L hl)
      (joint_degrades V L hd) _ hq) ?_
  intro j
  exact Cov.invariant (joint V) (tensor fun i => U (j i)) (tensor fun i => W i (j i))
    (tensor_unitary (fun i => W i (j i)) (fun i => h.env_unitary i (j i)))
    (cov_lift V (fun i => U (j i)) (fun i => W i (j i)) fun i => h.covariance i (j i)) _ _ hp.1 hq.1

omit [DecidableEq J] [DecidableEq K] in
theorem optimal (h : Twirl V τ p U W) (k : Twirl (fun i => reversed (V i)) σ q T Z)
    (conc : ConditionalConcavity) (L : I → B → Matrix E G ℂ)
    (hv : ∀ i, Isometry (V i)) (hl : ∀ i, Isometry (L i)) (hd : ∀ i, Degrades (V i) (L i))
    (ρ : Matrix (I → A) (I → A) ℂ) (η : Matrix (I → D) (I → D) ℂ)
    (hp : ρ ∈ densities (I → A)) (hq : η ∈ densities (I → D)) :
    matrixTriple (joint V) ρ η ≤ ∑ i, matrixTriple (V i) τ σ := by
  refine (h.left conc L hv hl hd ρ η hp hq).trans ?_
  have ht := tensor_density (fun _ : I => τ) (fun _ => h.state)
  have hs := tensor_density (fun _ : I => σ) (fun _ => k.state)
  have hc : ∀ i, Degrades (reversed (V i)) (L i) :=
    fun i a b => hd i (a.2,a.1) (b.2,b.1)
  have hh := k.left conc L (fun i => reversed_isometry _ (hv i)) hl hc _ _ hq ht
  rw [← matrixTriple_add V hv (fun _ => τ) (fun _ => σ) (fun _ => h.state) (fun _ => k.state),
    ← matrixTriple_reversed _ _ _ ht.1 hq.1,← matrixTriple_reversed _ _ _ ht.1 hs.1]
  exact transposeTriple_mono hh

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Family
