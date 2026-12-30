import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MatrixRegion
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Theorem2SectorCov

noncomputable section
/-! # Local covariance of complementary channels

The channel identities are tested on independent matrix inputs, including
non-Hermitian inputs. Tensorization uses products of matrix units. -/

open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel

variable {I A D B E R S : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

def rotate (U : Matrix A A ℂ) (ρ : Matrix A A ℂ) := U * ρ * Uᴴ

def rotatedAmp (U : Matrix A A ℂ) (ψ : Matrix R A ℂ) := ψ * Uᵀ

omit [DecidableEq A] [DecidableEq R] in
lemma reduced_rotate (U : Matrix A A ℂ) (ψ : Matrix R A ℂ) :
    reduced (rotatedAmp U ψ) = rotate U (reduced ψ) := by
  simp [reduced, rotatedAmp, rotate, Matrix.mul_assoc]

lemma rotate_density (U : Matrix A A ℂ) (hu : Uᴴ * U = 1)
    (ρ : Matrix A A ℂ) (hp : ρ ∈ densities A) : rotate U ρ ∈ densities A := by
  exact ⟨hp.1.mul_mul_conjTranspose_same U, by
    rw [rotate, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul, hp.2]⟩

lemma rotate_entropy (U : Matrix A A ℂ) (hu : Uᴴ * U = 1)
    (ρ : Matrix A A ℂ) (hp : ρ.PosSemidef) : entropy (rotate U ρ) = entropy ρ := by
  apply (entropy_spectrum (rotate U ρ) (hp.mul_mul_conjTranspose_same U).isHermitian
    hp.isHermitian.eigenvalues ?_).trans (entropy_spectrum ρ hp.isHermitian _
      hp.isHermitian.charpoly_eq).symm
  rw [rotate, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  exact hp.isHermitian.charpoly_eq

omit [DecidableEq I] [Fintype A] [DecidableEq A] in
lemma tensor_adjoint (U : I → Matrix A A ℂ) :
    (tensor U)ᴴ = tensor (fun i => (U i)ᴴ) := by
  ext x y
  simp [tensor_apply]

omit [DecidableEq A] in
lemma tensor_rotate (U ρ : I → Matrix A A ℂ) :
    rotate (tensor U) (tensor ρ) = tensor (fun i => rotate (U i) (ρ i)) := by
  simp only [rotate, tensor_adjoint, ← tensor_mul]

lemma tensor_unitary (U : I → Matrix A A ℂ) (hu : ∀ i, (U i)ᴴ * U i = 1) :
    (tensor U)ᴴ * tensor U = 1 := by
  rw [← tensor_gram, funext hu]
  simpa [Matrix.diagonal_one] using tensor_diagonal (I := I) (A := A) (fun _ _ => 1)

def slice (T : Matrix (R × E) (R × E) ℂ) (r s : R) : Matrix E E ℂ :=
  Matrix.of fun a b => T (r,a) (s,b)

lemma rotate_cond (W : Matrix E E ℂ) (hw : Wᴴ * W = 1)
    (T S : Matrix (R × E) (R × E) ℂ) (hp : T.PosSemidef)
    (he : ∀ r s, slice S r s = rotate W (slice T r s)) :
    cond S = cond T := by
  let U := (1 : Matrix R R ℂ) ⊗ₖ W
  have hu : Uᴴ * U = 1 := by
    unfold U
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.one_mul, hw, Matrix.one_kronecker_one]
  have hs : S = rotate U T := by
    ext ⟨r,i⟩ ⟨s,j⟩
    change slice S r s i j = _
    rw [he]
    simp [U, rotate, slice, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
      ite_mul, mul_ite, apply_ite (starRingEnd ℂ), Finset.sum_ite_irrel]
  have hf : forgetR S = rotate W (forgetR T) := by
    have hh (M : Matrix (R × E) (R × E) ℂ) : forgetR M = ∑ i, slice M i i := by
      ext a b
      simp [Matrix.sum_apply, forgetR, slice]
    simp_rw [hh, he, rotate, Matrix.mul_sum, Matrix.sum_mul]
  have hd : (forgetR T).PosSemidef := by
    have hh : forgetR T = ∑ i, slice T i i := by
      ext a b
      simp [Matrix.sum_apply, forgetR, slice]
    rw [hh]
    exact posSemidef_sum _ fun i _ => hp.submatrix (fun j => (i,j))
  unfold cond
  rw [hf, hs, rotate_entropy _ hu _ hp, rotate_entropy _ hw _ hd]

def env (V : A × D → Matrix B E ℂ) (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) :=
  through (compUnits V) (ρ ⊗ₖ σ)

def Cov (V : A × D → Matrix B E ℂ) (U : Matrix A A ℂ) (W : Matrix E E ℂ) : Prop :=
  ∀ ρ σ, env V (rotate U ρ) σ = rotate W (env V ρ σ)

omit [DecidableEq A] [DecidableEq D] [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma env_swap (V : A × D → Matrix B E ℂ) (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) :
    env (reversed V) σ ρ = env V ρ σ := by
  unfold env
  rw [through_apply, through_apply]
  apply Fintype.sum_equiv (Equiv.prodComm D A)
  intro x
  apply Fintype.sum_equiv (Equiv.prodComm D A)
  intro y
  simp only [Matrix.kroneckerMap_apply, Equiv.prodComm_apply]
  rw [mul_comm]
  rfl

omit [DecidableEq A] [DecidableEq D] [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma env_tensor (V : A × D → Matrix B E ℂ)
    (ρ : I → Matrix A A ℂ) (σ : I → Matrix D D ℂ) :
    env (jointPowers I V) (tensor ρ) (tensor σ) = tensor (fun i => env V (ρ i) (σ i)) := by
  have h := parallel_tensor (fun _ : I => compUnits V) (fun i => ρ i ⊗ₖ σ i)
  have he : tensor (fun i => ρ i ⊗ₖ σ i) = pairState (tensor ρ) (tensor σ) := by
    ext i j
    simp only [tensor_apply, pairState, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Finset.prod_mul_distrib]
    rfl
  rw [he, parallel, through_pairState] at h
  have hc : compUnits (jointPowers I V) =
      fun x y => tensor (fun i => compUnits V (x.1 i,x.2 i) (y.1 i,y.2 i)) := by
    funext x y
    exact powers_comp V (fun i => (x.1 i,x.2 i)) (fun i => (y.1 i,y.2 i))
  unfold env
  rw [hc]
  exact h

omit [DecidableEq I] [Fintype A] in
lemma single_tensor (x y : I → A) :
    Matrix.single x y (1 : ℂ) = tensor (fun i => Matrix.single (x i) (y i) 1) := by
  ext u v
  by_cases h : x = u ∧ y = v
  · simp [h.1, h.2, tensor_apply]
  have hn : ∃ i, ¬ (x i = u i ∧ y i = v i) := by
    by_contra! hh
    exact h ⟨funext fun i => (hh i).1, funext fun i => (hh i).2⟩
  obtain ⟨i,hi⟩ := hn
  rw [tensor_apply, Finset.prod_eq_zero (Finset.mem_univ i) (by
    simp [hi])]
  simp [h]

lemma expand (ρ : Matrix A A ℂ) :
    ρ = ∑ x, ∑ y, ρ x y • Matrix.single x y (1 : ℂ) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

omit [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] in
lemma sum_kron {X : Type} (f : X → Matrix A A ℂ) [Fintype X] (y : Matrix D D ℂ) :
    (∑ i, f i) ⊗ₖ y = ∑ i, (f i ⊗ₖ y) := by
  ext i j
  simp [Matrix.sum_apply, Finset.sum_mul]

omit [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] in
lemma kron_sum {X : Type} (y : Matrix D D ℂ) (f : X → Matrix A A ℂ) [Fintype X] :
    y ⊗ₖ (∑ i, f i) = ∑ i, (y ⊗ₖ f i) := by
  ext i j
  simp [Matrix.sum_apply, Finset.mul_sum]

omit [DecidableEq B] [DecidableEq E] in
lemma Cov.lift (V : A × D → Matrix B E ℂ) (U : I → Matrix A A ℂ) (W : I → Matrix E E ℂ)
    (h : ∀ i, Cov V (U i) (W i)) : Cov (jointPowers I V) (tensor U) (tensor W) := by
  have hs (x y : I → A) (u v : I → D) :
      env (jointPowers I V) (rotate (tensor U) (Matrix.single x y 1)) (Matrix.single u v 1) =
        rotate (tensor W) (env (jointPowers I V) (Matrix.single x y 1) (Matrix.single u v 1)) := by
    rw [single_tensor x y, single_tensor u v, tensor_rotate, env_tensor, env_tensor, tensor_rotate]
    exact congrArg tensor (funext fun i => h i _ _)
  intro ρ σ
  rw [expand ρ, expand σ]
  unfold env rotate at hs ⊢
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, sum_kron,
    kron_sum, Matrix.smul_kronecker, Matrix.kronecker_smul, map_sum, map_smul, hs]

def crossRow (ψ : Matrix R A ℂ) (r s : R) :=
  Matrix.of fun a b => ψ r a * star (ψ s b)

omit [DecidableEq A] [Fintype R] [DecidableEq R] in
lemma crossRow_rotate (U : Matrix A A ℂ) (ψ : Matrix R A ℂ) (r s : R) :
    crossRow (rotatedAmp U ψ) r s = rotate U (crossRow ψ r s) := by
  ext i j
  simp only [rotate, rotatedAmp, crossRow, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.transpose_apply, star_sum, star_mul,
    Finset.mul_sum, Finset.sum_mul]

  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype R]
  [DecidableEq R] [DecidableEq A] [DecidableEq D] [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma reference_slice (V : A × D → Matrix B E ℂ) (ρ : Matrix A A ℂ) (φ : Matrix R D ℂ)
    (r s : R) :
    slice (through (imageUnits (fixSender (exchange V) φ)) ρ) r s =
      env V ρ (crossRow φ r s) := by
  rw [← env_swap V]
  unfold env
  rw [through_product]
  ext i j
  simp only [through_apply, slice, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    compUnits, imageUnits, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    fixSender, exchange, reversed, crossRow, star_sum, star_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq D] in
lemma individual_as_cond (V : A × D → Matrix B E ℂ) (φ : Matrix R D ℂ)
    (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) (hp : ρ.PosSemidef) (he : reduced φ = σ) :
    individual V ρ σ = cond (through (imageUnits (fixSender (exchange V) φ)) ρ) := by
  unfold individual
  rw [← he, ci_eq_cond, reduced_purification _ hp]

def complementaryState (V : D → Matrix B E ℂ) (φ : Matrix R D ℂ) :=
  (dilate V φ)ᵀ * ((dilate V φ)ᵀ)ᴴ

omit [DecidableEq D] [Fintype R] [DecidableEq R] [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma complementary_slice (V : D → Matrix B E ℂ) (φ : Matrix R D ℂ) (r s : R) :
    slice (complementaryState V φ) r s = through (compUnits V) (crossRow φ r s) := by
  ext i j
  simp only [slice, complementaryState, dilate, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, through_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, compUnits, crossRow, star_sum, star_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq D] in
lemma complementary_cond (V : D → Matrix B E ℂ) (φ : Matrix R D ℂ) :
    cond (complementaryState V φ) = ci V (reduced φ) := by
  unfold complementaryState ci cond
  rw [← pureEntropy _ _ (dilate V φ), dilate_receiver, dilate_environment]

omit [DecidableEq A] [DecidableEq D] [Fintype R] [DecidableEq R] [Fintype S]
  [DecidableEq S] [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma joint_slice (V : A × D → Matrix B E ℂ) (ψ : Matrix R A ℂ) (φ : Matrix S D ℂ)
    (r s : R × S) :
    slice (complementaryState V (ψ ⊗ₖ φ)) r s =
      env V (crossRow ψ r.1 s.1) (crossRow φ r.2 s.2) := by
  rw [complementary_slice]
  apply congrArg (through (compUnits V))
  ext i j
  simp [crossRow, star_mul]
  ring

omit [DecidableEq D] in
lemma joint_cond (V : A × D → Matrix B E ℂ) (ψ : Matrix R A ℂ) (φ : Matrix S D ℂ) :
    cond (complementaryState V (ψ ⊗ₖ φ)) = sumCut V (reduced ψ) (reduced φ) := by
  rw [complementary_cond, sumCut_eq_ci _ _ _ (show (reduced ψ).PosSemidef from posSemidef_self_mul_conjTranspose _)]
  apply congrArg (ci V)
  have h : (ψ ⊗ₖ φ)ᵀ = ψᵀ ⊗ₖ φᵀ := rfl
  rw [reduced, h, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rfl

theorem Cov.invariant (V : A × D → Matrix B E ℂ)
    (U : Matrix A A ℂ) (W : Matrix E E ℂ) (hw : Wᴴ * W = 1) (h : Cov V U W)
    (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) (hp : ρ.PosSemidef) (hq : σ.PosSemidef) :
    matrixTriple V (rotate U ρ) σ = matrixTriple V ρ σ := by
  obtain ⟨ψ,rfl⟩ := hasPurification ρ hp
  obtain ⟨φ,rfl⟩ := hasPurification σ hq
  unfold matrixTriple
  apply Prod.ext
  · dsimp only
    rw [individual_as_cond _ _ _ _ hq (reduced_rotate U ψ), individual_as_cond _ ψ _ _ hq rfl]
    refine rotate_cond W hw _ _ (through_psd _ _ hq) ?_
    intro r s
    rw [reference_slice, reference_slice, env_swap, env_swap, crossRow_rotate, h]
  apply Prod.ext
  · dsimp only
    have hr : (rotate U (reduced ψ)).PosSemidef := hp.mul_mul_conjTranspose_same U
    rw [individual_as_cond _ φ _ _ hr rfl,
      individual_as_cond _ φ _ _ hp rfl]
    refine rotate_cond W hw _ _ (through_psd _ _ hp) ?_
    intro r s
    rw [reference_slice, reference_slice, h]
  · dsimp only
    rw [← reduced_rotate, ← joint_cond, ← joint_cond]
    refine rotate_cond W hw _ _ (posSemidef_self_mul_conjTranspose _) ?_
    intro r s
    rw [joint_slice, joint_slice, crossRow_rotate, h]

lemma matrixTriple_reversed (V : A × D → Matrix B E ℂ) (ρ : Matrix A A ℂ)
    (σ : Matrix D D ℂ) (hp : ρ.PosSemidef) (hq : σ.PosSemidef) :
    transposeTriple (matrixTriple (reversed V) σ ρ) = matrixTriple V ρ σ := by
  exact Prod.ext rfl (Prod.ext rfl (sumCut_reversed V _ _ hp hq))

theorem Cov.invariant_right (V : A × D → Matrix B E ℂ)
    (U : Matrix D D ℂ) (W : Matrix E E ℂ) (hw : Wᴴ * W = 1) (h : Cov (reversed V) U W)
    (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) (hp : ρ.PosSemidef) (hq : σ.PosSemidef) :
    matrixTriple V ρ (rotate U σ) = matrixTriple V ρ σ := by
  rw [← matrixTriple_reversed V ρ σ hp hq,
    ← matrixTriple_reversed V ρ (rotate U σ) hp (hq.mul_mul_conjTranspose_same U),
    Cov.invariant _ _ _ hw h σ ρ hq hp]

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel

/-! # Sector ensembles on concrete matrix channels

The local amplitudes carry orthogonal references. The environment kills cross
terms between different sector labels in a single slot. No independence among
the labels of the same sender at different times is imposed.
-/

open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel

variable {I A D B E R X Y G : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def average (p : X → ℝ) (F : X → Matrix A A ℂ) := ∑ x, (p x : ℂ) • F x

def sectorSequence (F : X → Matrix A A ℂ) (x : I → X) := tensor (fun i => F (x i))

omit [DecidableEq A] [DecidableEq X] in
lemma average_density (p : ProbDist X) (F : X → Matrix A A ℂ) (h : ∀ x, F x ∈ densities A) :
    average p.pmf F ∈ densities A := by
  refine ⟨posSemidef_sum _ (fun i _ => (h i).1.smul (Complex.zero_le_real.mpr (p.nonneg i))), ?_⟩
  simp only [average, Matrix.trace_sum, Matrix.trace_smul, fun i => (h i).2,
    smul_eq_mul, mul_one, ← Complex.ofReal_sum, p.sum_one, Complex.ofReal_one]

omit [Fintype X] [DecidableEq X] in
lemma sequence_density (F : X → Matrix A A ℂ) (h : ∀ x, F x ∈ densities A) (x : I → X) :
    sectorSequence F x ∈ densities (I → A) := tensor_density _ (fun i => h (x i))

lemma slot_average (p : (I → X) → ℝ) (F : X → Matrix A A ℂ)
    (h : ∀ x, F x ∈ densities A) (t : I) :
    slot t (average p (sectorSequence F)) = average (marginal p t) F := by
  unfold average sectorSequence
  rw [marginal_avg]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun x _ =>
    congrArg ((p x : ℂ) • ·) (slot_tensor_density t _ fun i => h (x i))

def OrthogonalRefs (φ : X → Matrix R A ℂ) : Prop :=
  ∀ x y, x ≠ y → (φ x)ᵀ * ((φ y)ᵀ)ᴴ = 0

def Kills (V : A × D → Matrix E B ℂ) (φ : X → Matrix R A ℂ) : Prop :=
  ∀ x y, x ≠ y → ∀ a b, fixSender V (φ x) a * (fixSender V (φ y) b)ᴴ = 0

def ampFamily (φ : X → Matrix R A ℂ) (x : I → X) := productAmplitude (fun i => φ (x i))

def superpose (p : X → ℝ) (φ : X → Matrix R A ℂ) :=
  ∑ x, (Real.sqrt (p x) : ℂ) • φ x

omit [Fintype A] [DecidableEq A] [DecidableEq R] [Fintype X] [DecidableEq X] in
lemma OrthogonalRefs.lift {φ : X → Matrix R A ℂ} (h : OrthogonalRefs φ) :
    OrthogonalRefs (ampFamily (I := I) φ) := by
  intro x y hxy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  ext a b
  have hz : ∏ j, ((φ (x j))ᵀ * ((φ (y j))ᵀ)ᴴ) (a j) (b j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h _ _ hi]; rfl)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Fintype.prod_sum] at hz
  simpa only [ampFamily, productAmplitude, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.transpose_apply, star_prod, ← Finset.prod_mul_distrib,
    Matrix.zero_apply] using hz

omit [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] in
lemma Kills.lift {V : A × D → Matrix E B ℂ} {φ : X → Matrix R A ℂ} (h : Kills V φ) :
    Kills (jointPowers I V) (ampFamily φ) := by
  intro x y hxy a b
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  ext u v
  have hz : ∏ j, (fixSender V (φ (x j)) (a j) * (fixSender V (φ (y j)) (b j))ᴴ)
      (u.1 j,u.2 j) (v.1 j,v.2 j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h _ _ hi]; rfl)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.prod_sum] at hz
  simpa only [ampFamily, Matrix.mul_apply, Matrix.conjTranspose_apply, ↓fixProduct_apply,
    star_prod, ← Finset.prod_mul_distrib, Matrix.zero_apply] using hz

omit [Fintype A] [DecidableEq A] [DecidableEq D] [DecidableEq X] in
lemma weighted_cross (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (U W : X → Matrix A D ℂ) (h : ∀ x y, x ≠ y → U x * (W y)ᴴ = 0) :
    superpose p U * (superpose p W)ᴴ = average p (fun x => U x * (W x)ᴴ) := by
  unfold superpose average
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single x]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, ← mul_smul]
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hp x)]
  · intro y _ hy
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h x y hy.symm, smul_zero,
      smul_zero]
  · simp

omit [Fintype A] [DecidableEq A] [DecidableEq R] [DecidableEq X] in
lemma reduced_superpose (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (φ : X → Matrix R A ℂ) (h : OrthogonalRefs φ) :
    reduced (superpose p φ) = average p (fun x => reduced (φ x)) := by
  have ht : (superpose p φ)ᵀ = superpose p (fun x => (φ x)ᵀ) := by
    simp [superpose, Matrix.transpose_sum, Matrix.transpose_smul]
  unfold reduced
  rw [ht]
  exact weighted_cross p hp _ _ h

omit [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [DecidableEq X] in
lemma fix_superpose (V : A × D → Matrix E B ℂ) (p : X → ℝ) (φ : X → Matrix R A ℂ)
    (a : D) :
    fixSender V (superpose p φ) a = superpose p (fun x => fixSender V (φ x) a) := by
  ext i j
  simp only [fixSender, superpose, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

omit [DecidableEq Y] [DecidableEq A] [DecidableEq D] [Fintype R] [DecidableEq R]
  [DecidableEq B] [Fintype E] [DecidableEq E] [DecidableEq X] in
lemma output_superpose (V : A × D → Matrix E B ℂ) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (φ : X → Matrix R A ℂ) (h : Kills V φ) (q : Y → ℝ) (F : Y → Matrix D D ℂ) :
    through (imageUnits (fixSender V (superpose p φ))) (average q F) =
      mixSite p q (fun x y => through (imageUnits (fixSender V (φ x))) (F y)) := by
  have hk (a b : D) : imageUnits (fixSender V (superpose p φ)) a b =
      average p (fun x => imageUnits (fixSender V (φ x)) a b) := by
    unfold imageUnits
    rw [fix_superpose, fix_superpose]
    exact weighted_cross p hp _ _ (fun x y hxy => h x y hxy a b)
  have hh (ρ : Matrix D D ℂ) :
      through (imageUnits (fixSender V (superpose p φ))) ρ =
      average p (fun x => through (imageUnits (fixSender V (φ x))) ρ) := by
    simp only [through_apply, hk, average, Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [hh, mixSite_as_avg]
  simp only [average, map_sum, map_smul]

def siteState (V : A × D → Matrix E B ℂ) (φ : X → Matrix R A ℂ) (F : Y → Matrix D D ℂ)
    (x : X) (y : Y) := through (imageUnits (fixSender V (φ x))) (F y)

omit [DecidableEq Y] [DecidableEq A] [DecidableEq D] [Fintype R] [DecidableEq R]
  [DecidableEq B] [Fintype E] [DecidableEq E] [DecidableEq X] in
lemma block_superpose (V : A × D → Matrix E B ℂ) (p : (I → X) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (φ : X → Matrix R A ℂ) (h : Kills V φ)
    (q : (I → Y) → ℝ) (F : Y → Matrix D D ℂ) :
    through (imageUnits (fixSender (jointPowers I V) (superpose p (ampFamily φ))))
        (average q (sectorSequence F)) =
      Matrix.reindex (pairAxes I R E) (pairAxes I R E)
        (mixBlock p q (siteState V φ F)) := by
  rw [output_superpose _ _ hp _ h.lift]
  ext u v
  simp only [mixSite, mixBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.sum_apply, Matrix.smul_apply, ampFamily, sectorSequence, fixProduct_output,
    parallel_tensor, siteState]


omit [Fintype A] [DecidableEq A] [DecidableEq R] [Fintype X] [DecidableEq X] in
lemma reduced_ampFamily (φ : X → Matrix R A ℂ) (x : I → X) :
    reduced (ampFamily φ x) = sectorSequence (fun a => reduced (φ a)) x := reduced_product _

theorem sector_individual (ssa : StrongSubadditivity)
    (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (φ : Y → Matrix R D ℂ) (ho : OrthogonalRefs φ) (hk : Kills (exchange V) φ)
    (ht : ∀ y, (φ y * (φ y)ᴴ).trace = 1)
    (F : X → Matrix A A ℂ) (hf : ∀ x, F x ∈ densities A)
    {n : ℕ} (p : ProbDist (Fin n → X)) (q : ProbDist (Fin n → Y)) :
    individual (jointPowers (Fin n) V) (average p.pmf (sectorSequence F))
        (average q.pmf (sectorSequence (fun y => reduced (φ y)))) ≤
      ∑ t, individual V (average (marginalLaw p t).pmf F)
        (average (marginalLaw q t).pmf (fun y => reduced (φ y))) := by
  let W := siteState (exchange V) φ F
  have hw (y : Y) (x : X) : W y x ∈ densities (R × E) :=
    output_density _ (fixSender_isometry _ (exchange_isometry V hv) _ (ht y)) _ (hf x)
  have hs := mixBlock_psd q.pmf p.pmf q.nonneg p.nonneg W (fun y x => (hw y x).1)
  have hm := mixBlock_trace q.pmf p.pmf q.sum_one p.sum_one W (fun y x => (hw y x).2)
  have he : reduced (superpose q.pmf (ampFamily φ)) =
      average q.pmf (sectorSequence (fun y => reduced (φ y))) := by
    rw [reduced_superpose _ q.nonneg _ ho.lift]
    simp only [reduced_ampFamily]
  rw [individual_as_cond _ _ _ _ (average_density p _ (sequence_density F hf)).1 he,
    jointPowers_exchange, block_superpose _ _ q.nonneg _ hk, blockCond_eq _ hs]
  apply (blockCond_le_sum ssa _ hs hm).trans
  refine Finset.sum_le_sum fun t _ => le_of_eq ?_
  rw [slot_mixBlock _ _ _ _ (fun y x => (hw y x).2),
    individual_as_cond _ _ _ _ (average_density (marginalLaw p t) F hf).1
      (reduced_superpose _ (marginalLaw q t).nonneg _ ho),
    output_superpose _ _ (marginalLaw q t).nonneg _ hk]
  rfl


end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel

/-! # Twirling on arbitrary independent block states

The design identity is required only on single-use matrix units. Its
tensor powers preserve arbitrary correlations among the symbols of
one sender's string.
-/

open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel

variable {I A D B E R S X Y G J K : Type}
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def letters (p : ProbDist J) (I : Type) [Fintype I] [DecidableEq I] : ProbDist (I → J) where
  pmf x := ∏ i, p.pmf (x i)
  nonneg x := Finset.prod_nonneg (fun _ _ => p.nonneg _)
  sum_one := by rw [← Fintype.prod_sum (fun _ : I => p.pmf)]; simp [p.sum_one]

def readDiagonal (ρ : Matrix A A ℂ) (h : ρ ∈ densities A) : ProbDist A where
  pmf x := (ρ x x).re
  nonneg _ := (RCLike.nonneg_iff.mp h.1.diag_nonneg).1
  sum_one := by
    have hh := congrArg Complex.re h.2
    simpa [Matrix.trace] using hh

def imageLaw (p : ProbDist A) (f : A → X) : ProbDist X where
  pmf x := ∑ a, if f a = x then p.pmf a else 0
  nonneg _ := Finset.sum_nonneg fun a _ => by split <;> simp [p.nonneg]
  sum_one := by rw [Finset.sum_comm]; simp [p.sum_one]

omit [DecidableEq A] [Fintype D] [DecidableEq D] in
lemma image_avg (p : ProbDist A) (f : A → X) (F : X → Matrix D D ℂ) :
    average (imageLaw p f).pmf F = average p.pmf (fun x => F (f x)) := by
  simp only [average, imageLaw, Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

def twirl (p : ProbDist J) (U : J → Matrix A A ℂ) (ρ : Matrix A A ℂ) :=
  average p.pmf (fun j => rotate (U j) ρ)

/-- Single-use design, specified on the matrix units of a sector-adapted
basis. The replacement density is allowed to depend on the sector. -/
structure Design (V : A × D → Matrix B E ℂ) (l : A → X) (φ : X → Matrix R A ℂ)
    (p : ProbDist J) (U : J → Matrix A A ℂ) (W : J → Matrix E E ℂ) : Prop where
  normalized : ∀ x, (φ x * (φ x)ᴴ).trace = 1
  orthogonal : OrthogonalRefs φ
  kills : Kills (exchange (reversed V)) φ
  unitary : ∀ j, (U j)ᴴ * U j = 1
  env_unitary : ∀ j, (W j)ᴴ * W j = 1
  covariance : ∀ j, Cov V (U j) (W j)
  design : ∀ a b, twirl p U (Matrix.single a b 1) =
    if a = b then reduced (φ (l a)) else 0

omit [DecidableEq J] [DecidableEq A] in
lemma twirl_tensor (p : ProbDist J) (U : J → Matrix A A ℂ) (ρ : I → Matrix A A ℂ) :
    twirl (letters p I) (fun x => tensor (fun i => U (x i))) (tensor ρ) =
      tensor (fun i => twirl p U (ρ i)) := by
  ext a b
  simp only [twirl, average, letters, tensor_rotate, tensor_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => (p.pmf j : ℂ) * rotate (U j) (ρ i) (a i) (b i))).symm

omit [DecidableEq J] in
lemma twirl_expand (p : ProbDist J) (U : J → Matrix A A ℂ) (ρ : Matrix A A ℂ) :
    twirl p U ρ = ∑ a, ∑ b, ρ a b • twirl p U (Matrix.single a b 1) := by
  conv_lhs => rw [expand ρ]
  simp only [twirl, rotate, average, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

variable {V : A × D → Matrix B E ℂ} {l : A → X} {φ : X → Matrix R A ℂ}
  {p : ProbDist J} {U : J → Matrix A A ℂ} {W : J → Matrix E E ℂ}

omit [DecidableEq D] [DecidableEq R] [DecidableEq B] [Fintype X] [DecidableEq X] [DecidableEq J] in
lemma Design.lift (h : Design V l φ p U W) (x y : I → A) :
    twirl (letters p I) (fun u => tensor (fun i => U (u i))) (Matrix.single x y 1) =
    if x = y then sectorSequence (fun z => reduced (φ z)) (fun i => l (x i)) else 0 := by
  rw [single_tensor, twirl_tensor]
  simp_rw [h.design]
  by_cases he : x = y
  · simp [he, sectorSequence]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  rw [ite_eq_right he]
  ext a b
  rw [tensor_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [DecidableEq D] [DecidableEq R] [DecidableEq B] [DecidableEq J] in
lemma Design.block (h : Design V l φ p U W)
    (ρ : Matrix (I → A) (I → A) ℂ) (hp : ρ ∈ densities (I → A)) :
    ∃ q : ProbDist (I → X), twirl (letters p I) (fun u => tensor (fun i => U (u i))) ρ =
      average q.pmf (sectorSequence (fun z => reduced (φ z))) := by
  refine ⟨imageLaw (readDiagonal ρ hp) (fun x i => l (x i)), ?_⟩
  rw [image_avg, twirl_expand]
  simp_rw [h.lift]
  unfold average
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · have he : ((readDiagonal ρ hp).pmf x : ℂ) = ρ x x := by
      apply Complex.ext
      · rfl
      · exact (RCLike.nonneg_iff.mp (hp.1.diag_nonneg (i := x))).2.symm
    simp [he]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

omit [DecidableEq J] in
lemma jensen_twirl (p : ProbDist J) (U : J → Matrix A A ℂ)
    (hu : ∀ j, (U j)ᴴ * U j = 1) (ρ : Matrix A A ℂ) (hp : ρ ∈ densities A)
    (f : Matrix A A ℂ → RateTriple) (hc : ConcaveOn ℝ (densities A) f)
    (he : ∀ j, f (rotate (U j) ρ) = f ρ) :
    f ρ ≤ f (twirl p U ρ) := by
  have hh := hc.le_map_sum (t := Finset.univ) (fun j _ => p.nonneg j) p.sum_one
    (fun j _ => rotate_density (U j) (hu j) ρ hp)
  simp_rw [he, real_smul_matrix] at hh
  rw [← Finset.sum_smul, p.sum_one, one_smul] at hh
  exact hh

lemma Design.dom (h : Design V l φ p U W) (conc : ConditionalConcavity)
    (L : B → Matrix E G ℂ) (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (ρ : Matrix (I → A) (I → A) ℂ) (σ : Matrix (I → D) (I → D) ℂ)
    (hp : ρ ∈ densities (I → A)) (hq : σ ∈ densities (I → D)) :
    ∃ r : ProbDist (I → X), matrixTriple (jointPowers I V) ρ σ ≤
      matrixTriple (jointPowers I V) (average r.pmf (sectorSequence (fun z => reduced (φ z)))) σ := by
  obtain ⟨r,hr⟩ := h.block ρ hp
  refine ⟨r, ?_⟩
  rw [← hr]
  refine jensen_twirl (letters p I) (fun j => tensor (fun i => U (j i)))
    (fun j => tensor_unitary (fun i => U (j i)) (fun i => h.unitary (j i))) ρ hp
    (fun u => matrixTriple (jointPowers I V) u σ)
    (matrix_concave_left conc _ _ (jointPowers_isometry V hv) (powers_isometry L hl)
      (jointPowers_degrades V L hd) _ hq) ?_
  intro j
  exact Cov.invariant (jointPowers I V) (tensor fun i => U (j i)) (tensor fun i => W (j i))
    (tensor_unitary (fun i => W (j i)) (fun i => h.env_unitary (j i)))
    (Cov.lift V (fun i => U (j i)) (fun i => W (j i)) fun i => h.covariance (j i)) _ _ hp.1 hq.1

variable {m : D → Y} {ψ : Y → Matrix S D ℂ}
  {q : ProbDist K} {T : K → Matrix D D ℂ} {Z' : K → Matrix E E ℂ}

def lettersState (φ : X → Matrix R A ℂ) (x : X) := reduced (φ x)

def prepared (φ : X → Matrix R A ℂ) (p : ProbDist X) :=
  average p.pmf (lettersState φ)

def preparedBlock (φ : X → Matrix R A ℂ) (p : ProbDist (I → X)) :=
  average p.pmf (sectorSequence (lettersState φ))

omit [DecidableEq D] [DecidableEq R] [DecidableEq B] [Fintype X] [DecidableEq X] [DecidableEq J] in
lemma Design.letter_density (h : Design V l φ p U W) (x : X) :
    lettersState φ x ∈ densities A :=
  ⟨posSemidef_self_mul_conjTranspose _, (reduced_trace _).trans (h.normalized x)⟩

omit [DecidableEq D] [DecidableEq R] [DecidableEq B] [DecidableEq X] [DecidableEq J] in
lemma Design.block_density (h : Design V l φ p U W) (x : ProbDist (I → X)) :
    preparedBlock φ x ∈ densities (I → A) :=
  average_density _ _ (sequence_density _ h.letter_density)

lemma transposeTriple_mono {a b : RateTriple} (h : a ≤ b) :
    transposeTriple a ≤ transposeTriple b := ⟨h.2.1,h.1,h.2.2⟩

lemma designs_dom (h : Design V l φ p U W) (k : Design (reversed V) m ψ q T Z')
    (conc : ConditionalConcavity)
    (L : B → Matrix E G ℂ) (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (ρ : Matrix (I → A) (I → A) ℂ) (σ : Matrix (I → D) (I → D) ℂ)
    (hp : ρ ∈ densities (I → A)) (hq : σ ∈ densities (I → D)) :
    ∃ (x : ProbDist (I → X)) (y : ProbDist (I → Y)),
      matrixTriple (jointPowers I V) ρ σ ≤
      matrixTriple (jointPowers I V) (preparedBlock φ x) (preparedBlock ψ y) := by
  obtain ⟨x,hx⟩ := h.dom conc L hv hl hd _ _ hp hq
  have hr : Degrades (reversed V) L := fun a b => hd (a.2,a.1) (b.2,b.1)
  have hX := h.block_density x
  obtain ⟨y,hy⟩ := k.dom conc L (reversed_isometry V hv) hl hr _ _ hq hX
  refine ⟨x,y,hx.trans ?_⟩
  change matrixTriple (jointPowers I V) (preparedBlock φ x) σ ≤ _
  rw [← matrixTriple_reversed _ _ _ hX.1 hq.1,
    ← matrixTriple_reversed _ _ _ hX.1 (k.block_density y).1]
  exact transposeTriple_mono hy

omit [DecidableEq J] [DecidableEq K] in
lemma sector_slot [Nonempty A] [Nonempty D] [Nonempty B] (ssa : StrongSubadditivity)
    (h : Design V l φ p U W) (k : Design (reversed V) m ψ q T Z')
    (L : B → Matrix E G ℂ) (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    {n : ℕ} (x : ProbDist (Fin n → X)) (y : ProbDist (Fin n → Y)) :
    matrixTriple (jointPowers (Fin n) V) (preparedBlock φ x) (preparedBlock ψ y) ≤
      ∑ t, matrixTriple V (prepared φ (marginalLaw x t)) (prepared ψ (marginalLaw y t)) := by
  refine ⟨?_,?_,?_⟩
  · rw [Prod.fst_sum]
    exact sector_individual ssa _ (reversed_isometry V hv) φ h.orthogonal h.kills
      h.normalized _ k.letter_density y x
  · rw [Prod.snd_sum, Prod.fst_sum]
    exact sector_individual ssa V hv ψ k.orthogonal k.kills k.normalized _ h.letter_density x y
  rw [Prod.snd_sum, Prod.snd_sum]
  have hh := sumCut_subadditive ssa V L hv hl hd _ _ (h.block_density x) (k.block_density y)
  unfold preparedBlock at hh
  simp_rw [slot_average _ _ h.letter_density, slot_average _ _ k.letter_density] at hh
  exact hh

def sectorSet (V : A × D → Matrix B E ℂ) (φ : X → Matrix R A ℂ) (ψ : Y → Matrix S D ℂ) :=
  {t : RateTriple | ∃ (x : ProbDist X) (y : ProbDist Y),
    t = matrixTriple V (prepared φ x) (prepared ψ y)}

def simplexSet (X : Type) [Fintype X] : Set (X → ℝ) :=
  {a | (∀ x, 0 ≤ a x) ∧ ∑ x, a x = 1}

omit [DecidableEq X] in
lemma compact_simplex : IsCompact (simplexSet X) := by
  have hclosed : IsClosed (simplexSet X) := by
    have he : simplexSet X = (⋂ x, {a : X → ℝ | 0 ≤ a x}) ∩ {a | ∑ x, a x = 1} := by
      ext a
      simp [simplexSet]
    rw [he]
    exact (isClosed_iInter (fun x => isClosed_le continuous_const (continuous_apply x))).inter
      (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
  refine (isCompact_Icc (a := (0 : X → ℝ)) (b := 1)).of_isClosed_subset hclosed ?_
  intro a ha
  exact ⟨ha.1, fun x => (Finset.single_le_sum (fun i _ => ha.1 i)
    (Finset.mem_univ x)).trans_eq ha.2⟩

def sectorAmps (φ : X → Matrix R A ℂ) :=
  (fun p => superpose p φ) '' simplexSet X

omit [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R] [DecidableEq X] in
lemma compact_sectorAmps (φ : X → Matrix R A ℂ) : IsCompact (sectorAmps φ) := by
  apply compact_simplex.image
  unfold superpose
  fun_prop

omit [DecidableEq D] [DecidableEq B] [DecidableEq J] [DecidableEq R] [DecidableEq X] in
lemma Design.amplitude (h : Design V l φ p U W) (x : ProbDist X) :
    reduced (superpose x.pmf φ) = prepared φ x :=
  reduced_superpose _ x.nonneg _ h.orthogonal

omit [DecidableEq D] [DecidableEq B] [DecidableEq J] in
lemma Design.norm (h : Design V l φ p U W) (x : ProbDist X) :
    (superpose x.pmf φ * (superpose x.pmf φ)ᴴ).trace = 1 := by
  rw [← reduced_trace, h.amplitude]
  exact (average_density _ _ h.letter_density).2

variable {φ' : X → Matrix A A ℂ} {ψ' : Y → Matrix D D ℂ}

omit [DecidableEq J] [DecidableEq K] in
lemma compact_sectorSet (h : Design V l φ' p U W) (k : Design (reversed V) m ψ' q T Z')
    (hv : Isometry V) : IsCompact (sectorSet V φ' ψ') := by
  let F := fun z : Matrix A A ℂ × Matrix D D ℂ =>
    (amplitudeCI (reversed V) z.swap, amplitudeCI V z,
      ci V (reduced z.1 ⊗ₖ reduced z.2))
  have he (a : Matrix A A ℂ) (b : Matrix D D ℂ) :
      F (a,b) = matrixTriple V (reduced a) (reduced b) := by
    have h1 : (reduced a).PosSemidef := posSemidef_self_mul_conjTranspose _
    have h2 : (reduced b).PosSemidef := posSemidef_self_mul_conjTranspose _
    unfold matrixTriple
    rw [individual_eq _ b _ _ rfl h1, individual_eq _ a _ _ rfl h2, sumCut_eq_ci _ _ _ h1]
    rfl
  have hset : sectorSet V φ' ψ' = F '' (sectorAmps φ' ×ˢ sectorAmps ψ') := by
    ext t
    constructor
    · rintro ⟨x,y,rfl⟩
      refine ⟨(superpose x.pmf φ', superpose y.pmf ψ'),
        ⟨⟨x.pmf,⟨x.nonneg,x.sum_one⟩,rfl⟩,⟨y.pmf,⟨y.nonneg,y.sum_one⟩,rfl⟩⟩, ?_⟩
      rw [he,h.amplitude,k.amplitude]
    · rintro ⟨⟨a,b⟩, ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩, rfl⟩
      change superpose x φ' = a at ex
      change superpose y ψ' = b at ey
      subst a b
      refine ⟨⟨x,hx.1,hx.2⟩,⟨y,hy.1,hy.2⟩, ?_⟩
      rw [he, ← h.amplitude, ← k.amplitude]
  rw [hset]
  refine ((compact_sectorAmps φ').prod (compact_sectorAmps ψ')).image_of_continuousOn ?_
  have hc : ContinuousOn F (unitAmplitude A ×ˢ unitAmplitude D) :=
    ((continuous_amplitudeCI entropy_continuity _ (reversed_isometry V hv)).comp
      (continuous_swap.continuousOn (s := unitAmplitude A ×ˢ unitAmplitude D))
      (fun _ g => ⟨g.2,g.1⟩)).prodMk
        ((continuous_amplitudeCI entropy_continuity V hv).prodMk
          (continuous_sum_amplitude entropy_continuity V hv))
  refine hc.mono ?_
  rintro ⟨a,b⟩ ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
  change superpose x φ' = a at ex
  change superpose y ψ' = b at ey
  subst a b
  exact ⟨h.norm ⟨x,hx.1,hx.2⟩, k.norm ⟨y,hy.1,hy.2⟩⟩

variable [Nonempty A] [Nonempty D] [Nonempty B]

theorem design_region (ssa : StrongSubadditivity) (pure : PureSSA) (conc : ConditionalConcavity)
    (h : Design V l φ' p U W) (k : Design (reversed V) m ψ' q T Z')
    (L : B → Matrix E G ℂ) (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L) :
    (system V hv).CQ = (system V hv).QTS ∧
    (system V hv).QTS = QTSRegion (sectorSet V φ' ψ') := by
  apply region_of_domination _ (system_degradable V hv L hl hd)
    (matrix_inputs ssa pure conc V hv) _ (compact_sectorSet h k hv)
  · rintro _ ⟨x,y,rfl⟩
    have hx := average_density x _ h.letter_density
    have hy := average_density y _ k.letter_density
    refine ⟨oneUseState _ hx,oneUseState _ hy,?_⟩
    change _ = blockTriple V 1 (oneUseState _ hx) (oneUseState _ hy)
    rw [block_one V hv]
    unfold oneUseState
    dsimp only
    rw [slot_tensor_density _ _ (fun _ => hx), slot_tensor_density _ _ (fun _ => hy)]
    rfl
  · intro n x y
    change Block A n at x
    change Block D n at y
    obtain ⟨r,s,hw⟩ := designs_dom h k conc L hv hl hd _ _ x.property y.property
    exact ⟨_,fun t => ⟨marginalLaw r t,marginalLaw s t,rfl⟩,
      hw.trans (sector_slot ssa h k L hv hl hd r s)⟩

def fiberDim (l : A → X) (x : X) := (Finset.univ.filter fun a => l a = x).card

def coeff (l : A → X) (x : X) (a : A) : ℂ :=
  if l a = x then (Real.sqrt ((fiberDim l x : ℝ)⁻¹) : ℂ) else 0

def sectorAmp (l : A → X) (x : X) := Matrix.diagonal (coeff l x)

omit [DecidableEq A] [Fintype X] [Nonempty A] in
lemma coeff_conj (l : A → X) (x : X) (a : A) :
    coeff l x a * star (coeff l x a) = if l a = x then (fiberDim l x : ℂ)⁻¹ else 0 := by
  by_cases h : l a = x
  · unfold coeff
    rw [ite_eq_left h, ite_eq_left h]
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (show 0 ≤ (fiberDim l x : ℝ)⁻¹ by positivity), Complex.ofReal_inv, Complex.ofReal_natCast]
  · simp [coeff,h]

omit [Fintype X] [Nonempty A] in
lemma sector_normalized (l : A → X) (hl : Function.Surjective l) (x : X) :
    (sectorAmp l x * (sectorAmp l x)ᴴ).trace = 1 := by
  obtain ⟨a,ha⟩ := hl x
  have hdim : 0 < fiberDim l x := Finset.card_pos.mpr
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  simp only [sectorAmp, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, apply_ite Star.star, star_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, coeff_conj]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hdim.ne')

omit [Fintype X] [Nonempty A] in
lemma sector_reduced (l : A → X) (x : X) :
    reduced (sectorAmp l x) = Matrix.diagonal (fun a =>
      if l a = x then (fiberDim l x : ℂ)⁻¹ else 0) := by
  rw [reduced, sectorAmp, Matrix.diagonal_transpose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext (coeff_conj l x))

omit [Fintype X] [Nonempty A] in
lemma sector_orthogonal (l : A → X) : OrthogonalRefs (sectorAmp l) := by
  intro x y hxy
  rw [sectorAmp, sectorAmp, Matrix.diagonal_transpose, Matrix.diagonal_transpose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have he : (fun i => coeff l x i * star (coeff l y i)) = 0 := by
    funext i
    by_cases h : l i = x
    · simp [coeff,h,hxy]
    · simp [coeff,h]
  simp only [Pi.star_apply]
  rw [he]
  simp

omit [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [Fintype X] [Nonempty A] [Nonempty D] [Nonempty B] in
lemma fix_sector (V : A × D → Matrix B E ℂ) (l : A → X) (x : X) (d : D) (a : A) (i : E)
    (b : B) :
    fixSender (exchange (reversed V)) (sectorAmp l x) d (a,i) b =
      coeff l x a * V (a,d) b i := by
  simp [fixSender, sectorAmp, Matrix.diagonal_apply, exchange, reversed, Matrix.sum_apply,
    apply_ite (fun M : Matrix E B ℂ => M i b)]

def OffSector (V : A × D → Matrix B E ℂ) (l : A → X) : Prop :=
  ∀ a a' d d', l a ≠ l a' → compUnits V (a,d) (a',d') = 0

omit [Fintype D] [DecidableEq D] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype X] [Nonempty A] [Nonempty D] [Nonempty B] in
lemma killed_sectors (ho : OffSector V l) : Kills (exchange (reversed V)) (sectorAmp l) := by
  intro x y hxy d d'
  ext ⟨a,i⟩ ⟨a',j⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fix_sector, star_mul, Matrix.zero_apply]
  by_cases ha : l a = x
  · by_cases hb : l a' = y
    · have hz : compUnits V (a,d) (a',d') i j = 0 := by rw [ho a a' d d' (by rwa [ha,hb])]; rfl
      simp only [compUnits, Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at hz
      calc
        _ = coeff l x a * star (coeff l y a') *
            ∑ b, star (V (a',d') b j) * V (a,d) b i := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hz,mul_zero]
    · simp [coeff,hb]
  · simp [coeff,ha]

/-- Single-use local design and complementary covariance in a basis
adapted to the sector labels. No block assumptions occur. -/
structure LocalDesign (V : A × D → Matrix B E ℂ) (l : A → X) (p : ProbDist J)
    (U : J → Matrix A A ℂ) (W : J → Matrix E E ℂ) : Prop where
  used : Function.Surjective l
  unitary : ∀ j, (U j)ᴴ * U j = 1
  env_unitary : ∀ j, (W j)ᴴ * W j = 1
  covariance : ∀ j, Cov V (U j) (W j)
  twirling : ∀ a b, twirl p U (Matrix.single a b 1) = if a = b then
    Matrix.diagonal (fun i => if l i = l a then (fiberDim l (l a) : ℂ)⁻¹ else 0) else 0

omit [DecidableEq J]
  [DecidableEq D] [DecidableEq B] [Fintype X] [Nonempty A] [Nonempty D] [Nonempty B] in
lemma LocalDesign.asDesign (h : LocalDesign V l p U W) (ho : OffSector V l) :
    Design V l (sectorAmp l) p U W := by
  refine ⟨sector_normalized _ h.used, sector_orthogonal l, killed_sectors ho, h.unitary,
    h.env_unitary,h.covariance,?_⟩
  intro a b
  rw [h.twirling, sector_reduced]

theorem matrix_sector_region (ssa : StrongSubadditivity) (pure : PureSSA) (conc : ConditionalConcavity)
    (h : LocalDesign V l p U W) (k : LocalDesign (reversed V) m q T Z')
    (h1 : OffSector V l) (h2 : OffSector (reversed V) m)
    (L : B → Matrix E G ℂ) (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L) :
    (system V hv).CQ = (system V hv).QTS ∧
    (system V hv).QTS = QTSRegion (sectorSet V (sectorAmp l) (sectorAmp m)) :=
  design_region ssa pure conc (h.asDesign h1) (k.asDesign h2) L hv hl hd

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel

/-! # A diagonal complementary channel in product coordinates

The receiver's Kraus recovery gives an explicit degrading isometry. Independent
random signs implement the design, with the identity action on the environment.
-/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel

variable {A D B E J : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype J]

def krausColumns (K : J → Matrix E B ℂ) (b : B) := Matrix.of fun e j => K j e b

omit [Fintype B] [DecidableEq E] in
lemma kraus_iso (K : J → Matrix E B ℂ) (hk : (∑ i, (K i)ᴴ * K i) = 1) :
    Isometry (krausColumns K) := by
  intro b c
  have h := congrArg (fun M : Matrix B B ℂ => M c b) hk
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
  simp only [krausColumns, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  simpa only [mul_comm, eq_comm] using h

lemma recovery_isometry [Nonempty A] (V : A → Matrix B E ℂ) (hv : Isometry V)
    (σ : A → Matrix E E ℂ) (hc : ClassicalComplement V σ) :
    ∃ L : B → Matrix E (Option A × B × B) ℂ, Isometry L ∧ Degrades V L := by
  have hn : ∀ x, ((V x)ᴴ * V x).trace = 1 := by
    intro x
    rw [Matrix.trace_mul_comm, hv x x, ite_eq_left rfl]
  obtain ⟨K,hk,hr⟩ := hadamard_degrading hc hn
  refine ⟨krausColumns K, kraus_iso K hk, ?_⟩
  intro x y
  have h := hr (Matrix.single x y 1)
  change (∑ i, K i * through (imageUnits V) (Matrix.single x y 1) * (K i)ᴴ) =
    through (compUnits V) (Matrix.single x y 1) at h
  simp only [through_single] at h
  rw [through_kraus]
  exact h

omit [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma classical_unit (V : A → Matrix B E ℂ) (σ : A → Matrix E E ℂ)
    (hc : ClassicalComplement V σ) (x y : A) :
    compUnits V x y = if x = y then σ x else 0 := by
  rw [← through_single (compUnits V)]
  change environment V _ = _
  rw [hc]
  by_cases h : x = y
  · simp [h, Matrix.single_apply, ite_smul]
  rw [ite_eq_right h]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : ¬ (x = i ∧ y = i) := by rintro ⟨rfl,rfl⟩; contradiction
  simp [hi]

omit [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma classical_reverse (V : A × D → Matrix B E ℂ) (σ : A × D → Matrix E E ℂ)
    (hc : ClassicalComplement V σ) :
    ClassicalComplement (reversed V) (fun x => σ x.swap) := by
  intro ρ
  unfold environment
  change (∑ x, ∑ y, ρ x y • compUnits (reversed V) x y) = _
  have he (x y : D × A) : compUnits (reversed V) x y =
      if x = y then σ x.swap else 0 := by
    change compUnits V x.swap y.swap = _
    simp [classical_unit V σ hc, Prod.swap_inj]
  simp [he, smul_ite]

omit [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma classical_off (V : A × D → Matrix B E ℂ) (σ : A × D → Matrix E E ℂ)
    (hc : ClassicalComplement V σ) : OffSector V id := by
  intro a a' d d' h
  change a ≠ a' at h
  simp [classical_unit V σ hc,h]

def signs (u : A → Bool) (a : A) : ℂ := if u a then -1 else 1

def signUnitary (u : A → Bool) := Matrix.diagonal (signs u)

def signLaw (A : Type) [Fintype A] [DecidableEq A] : ProbDist (A → Bool) where
  pmf _ := (Fintype.card (A → Bool) : ℝ)⁻¹
  nonneg _ := by positivity
  sum_one := by simp [nsmul_eq_mul]

omit [Fintype A] [DecidableEq A] in
lemma signs_norm (u : A → Bool) (a : A) : signs u a * star (signs u a) = 1 := by
  simp [signs]; split <;> simp

lemma sign_iso (u : A → Bool) : (signUnitary u)ᴴ * signUnitary u = 1 := by
  rw [signUnitary, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have he : (fun i => star (signs u i) * signs u i) = fun _ => (1 : ℂ) :=
    funext fun i => (mul_comm _ _).trans (signs_norm u i)
  simp only [Pi.star_apply]
  rw [he, Matrix.diagonal_one]

lemma flip_sum (a b : A) (h : a ≠ b) :
    ∑ u : A → Bool, signs u a * star (signs u b) = 0 := by
  let f := fun u : A → Bool => Function.update u a (!(u a))
  have hf : Function.Involutive f := by
    intro u
    ext i
    by_cases hi : i = a <;> simp [f,hi]
  let e := hf.toPerm
  let t := fun u => signs u a * star (signs u b)
  have hh (u) : t (e u) = -t u := by
    change t (f u) = _
    simp [t,f,signs, Ne.symm h]
    split <;> simp_all
  have hs := Equiv.sum_comp e t
  simp_rw [hh, Finset.sum_neg_distrib] at hs
  change (∑ u, t u) = 0
  linear_combination -(1 / 2 : ℂ) * hs

lemma sign_rotate (u : A → Bool) (ρ : Matrix A A ℂ) (i j : A) :
    rotate (signUnitary u) ρ i j = signs u i * star (signs u j) * ρ i j := by
  simp [rotate, signUnitary, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, mul_ite]
  ring

lemma sign_twirl (ρ : Matrix A A ℂ) :
    twirl (signLaw A) signUnitary ρ = Matrix.diagonal (fun i => ρ i i) := by
  ext i j
  simp only [twirl, average, signLaw, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sign_rotate,
    ← Finset.mul_sum, ← Finset.sum_mul]
  by_cases h : i = j
  · subst j
    simp only [signs_norm, Matrix.diagonal_apply_eq, Finset.sum_const, nsmul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [Finset.card_univ, mul_one, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [flip_sum i j h, Matrix.diagonal_apply_ne _ h, zero_mul, mul_zero]

omit [DecidableEq D] [DecidableEq B] in
lemma signs_design (V : A × D → Matrix B E ℂ) (σ : A × D → Matrix E E ℂ)
    (hc : ClassicalComplement V σ) :
    LocalDesign V id (signLaw A) signUnitary (fun _ => 1) := by
  refine ⟨Function.surjective_id,sign_iso,fun _ => by simp,?_,?_⟩
  · intro u ρ τ
    have he (M : Matrix A A ℂ) : env V M τ = ∑ x, (M x.1 x.1 * τ x.2 x.2) • σ x :=
      hc (M ⊗ₖ τ)
    rw [he, he]
    simp only [sign_rotate, signs_norm, one_mul]
    simp only [rotate, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
  · intro a b
    rw [sign_twirl]
    by_cases h : a = b
    · subst b
      have hf : fiberDim id a = 1 := by
        have he : (Finset.univ.filter fun i : A => id i = a) = {a} := by ext; simp
        rw [fiberDim, he, Finset.card_singleton]
      simp [hf, Matrix.single_apply, eq_comm]
    rw [ite_eq_right h]
    ext i j
    by_cases ha : i = a
    · simp [ha,Matrix.diagonal_apply,Matrix.single_apply,Ne.symm h]
    · simp [Matrix.diagonal_apply,Matrix.single_apply,Ne.symm ha]

def cqMarginal {R : Type} [DecidableEq R]
    (σ : A × D → Matrix E E ℂ) (p : ProbDist A) (q : ProbDist D)
    (f : A × D → R) : Matrix (R × E) (R × E) ℂ :=
  Matrix.of fun u v => ∑ x, if f x = u.1 ∧ f x = v.1 then
    (p.pmf x.1 : ℂ) * q.pmf x.2 * σ x u.2 v.2 else 0

def cqTriple (σ : A × D → Matrix E E ℂ) (p : ProbDist A) (q : ProbDist D) : RateTriple :=
  (cond (cqMarginal σ p q Prod.fst), cond (cqMarginal σ p q Prod.snd),
    cond (cqMarginal σ p q id))

def roots (p : ProbDist A) := Matrix.diagonal (fun i => (Real.sqrt (p.pmf i) : ℂ))

lemma cross_roots (p : ProbDist A) (a b i : A) :
    crossRow (roots p) a b i i =
      if i = a ∧ i = b then (p.pmf i : ℂ) else 0 := by
  by_cases h : i = a
  · subst a
    by_cases hb : i = b
    · subst b
      simp [roots, crossRow, ← Complex.ofReal_mul, Real.mul_self_sqrt (p.nonneg i)]
    · simp [crossRow, roots, Matrix.diagonal_apply, hb, Ne.symm hb]
  · simp [crossRow, roots, Matrix.diagonal_apply, h, Ne.symm h]

lemma prepared_id (p : ProbDist A) :
    prepared (sectorAmp id) p = Matrix.diagonal (fun a => (p.pmf a : ℂ)) := by
  ext i j
  have hf (a : A) : fiberDim id a = 1 := by
        have he : (Finset.univ.filter fun i : A => id i = a) = {a} := by ext; simp
        rw [fiberDim, he, Finset.card_singleton]
  unfold prepared average lettersState
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,sector_reduced, hf,
    Matrix.diagonal_apply,id_eq]
  by_cases h : i = j <;> simp [h, mul_ite]

lemma roots_reduce (p : ProbDist A) : reduced (roots p) = prepared (sectorAmp id) p := by
  rw [prepared_id, reduced, roots, Matrix.diagonal_transpose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (p.nonneg i)]

omit [DecidableEq A] [DecidableEq D] [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma env_classical (V : A × D → Matrix B E ℂ) (σ : A × D → Matrix E E ℂ)
    (hc : ClassicalComplement V σ) (M : Matrix A A ℂ) (N : Matrix D D ℂ) (i j : E) :
    env V M N i j = ∑ x, M x.1 x.1 * N x.2 x.2 * σ x i j := by
  change environment V (M ⊗ₖ N) i j = _
  rw [hc]
  simp [Matrix.sum_apply]

theorem matrixTriple_cq (V : A × D → Matrix B E ℂ) (σ : A × D → Matrix E E ℂ)
    (hc : ClassicalComplement V σ) (p : ProbDist A) (q : ProbDist D) :
    matrixTriple V (prepared (sectorAmp id) p) (prepared (sectorAmp id) q) = cqTriple σ p q := by
  have hp : (prepared (sectorAmp id) p).PosSemidef := by
    rw [← roots_reduce]
    exact posSemidef_self_mul_conjTranspose _
  have hq : (prepared (sectorAmp id) q).PosSemidef := by
    rw [← roots_reduce]
    exact posSemidef_self_mul_conjTranspose _
  unfold matrixTriple cqTriple
  rw [individual_as_cond _ _ _ _ hq (roots_reduce p), individual_as_cond _ _ _ _ hp (roots_reduce q),
    ← roots_reduce p, ← roots_reduce q, ← joint_cond]
  apply Prod.ext
  · dsimp only
    apply congrArg cond
    ext ⟨r,i⟩ ⟨s,j⟩
    change slice (through (imageUnits (fixSender (exchange (reversed V)) (roots p))) (reduced (roots q))) r s i j = _
    rw [reference_slice, env_swap, env_classical V σ hc]
    simp [cqMarginal, cross_roots, roots_reduce, prepared_id, ite_mul]
  apply Prod.ext
  · dsimp only
    apply congrArg cond
    ext ⟨r,i⟩ ⟨s,j⟩
    change slice (through (imageUnits (fixSender (exchange V) (roots q))) (reduced (roots p))) r s i j = _
    rw [reference_slice, env_classical V σ hc]
    simp [cqMarginal, cross_roots, roots_reduce, prepared_id, ite_mul, mul_ite]
  · dsimp only
    apply congrArg cond
    ext ⟨r,i⟩ ⟨s,j⟩
    change slice (complementaryState V (roots p ⊗ₖ roots q)) r s i j = _
    rw [joint_slice, env_classical V σ hc]
    unfold cqMarginal
    simp only [Matrix.of_apply, id_eq, cross_roots]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Prod.ext_iff]
    split_ifs <;> try tauto
    all_goals ring

open Set in
/-- The conditional entropies for a classical time-sharing symbol are
written as their probability-weighted conditional entropies at each
symbol. Each cq marginal is evaluated on the given density matrices. -/
theorem matrix_hadamard_region [Nonempty A] [Nonempty D] [Nonempty B]
    (ssa : StrongSubadditivity) (pure : PureSSA) (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (hv : Isometry V) (σ : A × D → Matrix E E ℂ)
    (hc : ClassicalComplement V σ) :
    (system V hv).IsDegradable ∧ (system V hv).CQ =
      {r | ∃ (w : ProbDist (Fin 4)) (p : Fin 4 → ProbDist A) (q : Fin 4 → ProbDist D),
        r ∈ pentagon (∑ u, w.pmf u • cqTriple σ (p u) (q u))} := by
  obtain ⟨L,hl,hd⟩ := recovery_isometry _ hv _ hc
  have hr := classical_reverse V σ hc
  have hs := matrix_sector_region ssa pure conc (signs_design _ _ hc) (signs_design _ _ hr)
    (classical_off _ _ hc) (classical_off _ _ hr) L hv hl hd
  refine ⟨system_degradable _ hv _ hl hd,?_⟩
  rw [hs.1,hs.2]
  ext r
  constructor
  · intro hr
    obtain ⟨t,ht,hp⟩ := Set.mem_iUnion₂.mp hr
    obtain ⟨w,z,hz,rfl⟩ := caratheodory_four_rateTriple ht
    have hx (u : Fin 4) : ∃ (p : ProbDist A) (q : ProbDist D), z u = cqTriple σ p q := by
      obtain ⟨p,q,he⟩ := hz u
      exact ⟨p,q,he.trans (matrixTriple_cq V σ hc p q)⟩
    choose p q hh using hx
    exact ⟨w,p,q,by simpa only [hh] using hp⟩
  · rintro ⟨w,p,q,hp⟩
    refine Set.mem_iUnion₂.mpr ⟨_,?_,hp⟩
    rw [_root_.convexHull_eq]
    refine ⟨Fin 4, Finset.univ, w.pmf, fun u => cqTriple σ (p u) (q u),
      fun u _ => w.nonneg u,w.sum_one,
      fun u _ => ⟨p u,q u,(matrixTriple_cq V σ hc _ _).symm⟩,?_⟩
    exact Finset.univ.centerMass_eq_of_sum_1 (fun u => cqTriple σ (p u) (q u)) w.sum_one

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel
