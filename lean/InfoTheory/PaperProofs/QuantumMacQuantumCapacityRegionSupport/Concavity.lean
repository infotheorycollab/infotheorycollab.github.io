module

public import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.ConcreteCuts
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Matrix.PosDef

/-! # Conditional entropy implies the single-user facts used for a fixed sender

The degrading isometry turns coherent information into conditional entropy.
The pure-input boundary value and a positive rank-one expansion then give
nonnegativity, including for singular densities. -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel

variable {D B E G : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]

def densities (D : Type) [Fintype D] : Set (Matrix D D ℂ) :=
  {ρ | ρ.PosSemidef ∧ ρ.trace = 1}

omit [Fintype D] [DecidableEq D] in
lemma real_smul_matrix (a : ℝ) (ρ : Matrix D D ℂ) : a • ρ = (a : ℂ) • ρ := by
  ext i j
  simp [Complex.real_smul]

omit [DecidableEq D] in
lemma convex_densities : Convex ℝ (densities D) := by
  intro ρ hρ σ hσ a b ha hb h
  rw [real_smul_matrix, real_smul_matrix]
  refine ⟨(hρ.1.smul (Complex.zero_le_real.mpr ha)).add
      (hσ.1.smul (Complex.zero_le_real.mpr hb)), ?_⟩
  simp [Matrix.trace_add, Matrix.trace_smul, hρ.2, hσ.2, ← Complex.ofReal_add, h]

omit [DecidableEq D] in
lemma ci_cond (V : D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hl : Isometry L) (hd : Degrades V L) (ρ : Matrix D D ℂ) (hp : ρ.PosSemidef) :
    ci V ρ = cond (through (imageUnits (embed L)) (through (imageUnits V) ρ)) := by
  rw [embed_cond L hl _ (through_psd V ρ hp), hd.action]
  rfl

lemma ci_concave (conc : ConditionalConcavity)
    (V : D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L) :
    ConcaveOn ℝ (densities D) (ci V) := by
  refine ⟨convex_densities, ?_⟩
  intro ρ hρ σ hσ a b ha hb h
  have hm := convex_densities hρ hσ ha hb h
  rw [ci_cond V L hl hd _ hρ.1, ci_cond V L hl hd _ hσ.1, ci_cond V L hl hd _ hm.1,
    real_smul_matrix, real_smul_matrix, map_add, map_smul, map_smul, map_add,
    map_smul, map_smul, show b = 1 - a by linarith]
  have ht (τ : Matrix D D ℂ) (ht : τ.trace = 1) :
      (through (imageUnits (embed L)) (through (imageUnits V) τ)).trace = 1 := by
    rw [through_trace _ (embed_iso L hl), through_trace _ hv, ht]
  exact conc G E _ _ (through_psd _ _ (through_psd V ρ hρ.1)) (ht ρ hρ.2)
    (through_psd _ _ (through_psd V σ hσ.1)) (ht σ hσ.2) a ha (by linarith)

omit [DecidableEq D] in
lemma ci_pure (V : D → Matrix B E ℂ) (φ : Matrix Unit D ℂ) :
    ci V (reduced φ) = 0 := by
  let T := (dilate V φ)ᵀ
  have hf : forgetR (T * Tᴴ) =
      Matrix.reindex (Equiv.punitProd E) (Equiv.punitProd E) (T * Tᴴ) := by
    ext i j
    simp [forgetR, Matrix.reindex_apply, Equiv.punitProd]
  unfold ci
  rw [← dilate_receiver, ← dilate_environment, pureEntropy _ _ _, hf,
    entropy_reindex _ _ (posSemidef_self_mul_conjTranspose _)]
  exact sub_self _

omit [Fintype D] [DecidableEq D] in
lemma reduced_scale (a : ℝ) (ha : 0 ≤ a) (φ : Matrix Unit D ℂ) :
    reduced ((Real.sqrt a : ℂ) • φ) = a • reduced φ := by
  rw [real_smul_matrix]
  ext i j
  simp [reduced, Matrix.mul_apply]
  have h : (Real.sqrt a : ℂ) * Real.sqrt a = a := by exact_mod_cast Real.mul_self_sqrt ha
  linear_combination φ PUnit.unit i * (starRingEnd ℂ) (φ PUnit.unit j) * h

lemma ci_nonneg (V : D → Matrix B E ℂ) (hc : ConcaveOn ℝ (densities D) (ci V))
    (ρ : Matrix D D ℂ) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) : 0 ≤ ci V ρ := by
  obtain ⟨φ,rfl⟩ := hasPurification ρ hp
  let f := fun i : D => Matrix.of (fun _ : Unit => φ i)
  let X := fun i => reduced (f i)
  have hX (i : D) : (X i).PosSemidef := posSemidef_self_mul_conjTranspose _
  have hs : ∑ i, X i = reduced φ := by
    ext i j
    simp [X, f, reduced, Matrix.mul_apply, Matrix.sum_apply]
  let w := fun i => (X i).trace.re
  have hw (i : D) : 0 ≤ w i := (RCLike.nonneg_iff.mp (hX i).trace_nonneg).1
  have htr (i : D) : (w i : ℂ) = (X i).trace := by
    apply Complex.ext
    · rfl
    · exact (RCLike.nonneg_iff.mp (hX i).trace_nonneg).2.symm
  let s := Finset.univ.filter fun i => w i ≠ 0
  have hw' (i : D) (hi : i ∈ s) : w i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hsum : ∑ i ∈ s, w i = 1 := by
    rw [Finset.sum_filter_of_ne fun i _ hi => hi]
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, htr, ← Matrix.trace_sum, hs, ht, Complex.ofReal_one]
  let τ := fun i => (w i)⁻¹ • X i
  have hτ (i : D) (hi : i ∈ s) : τ i ∈ densities D := by
    unfold τ
    rw [real_smul_matrix]
    refine ⟨(hX i).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (hw i))), ?_⟩
    rw [Matrix.trace_smul, ← htr, smul_eq_mul, Complex.ofReal_inv, inv_mul_cancel₀]
    exact_mod_cast hw' i hi
  have htau : ∑ i ∈ s, w i • τ i = reduced φ := by
    calc
      _ = ∑ i ∈ s, X i := Finset.sum_congr rfl fun i hi => smul_inv_smul₀ (hw' i hi) _
      _ = ∑ i, X i := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        have hz : w i = 0 := by simpa [s] using hi
        exact (hX i).trace_eq_zero_iff.mp (by rw [← htr, hz, Complex.ofReal_zero])
      _ = _ := hs
  have hj := hc.le_map_sum (fun i _ => hw i) hsum hτ
  have hz (i : D) : ci V (τ i) = 0 := by
    unfold τ X
    rw [← reduced_scale _ (inv_nonneg.mpr (hw i)), ci_pure]
  simpa only [htau, hz, smul_zero, Finset.sum_const_zero] using hj

theorem singleUserFacts (conc : ConditionalConcavity) : SingleUserFacts := by
  intro D B E G fD dD fB dB fE dE fG V L hv hl hd f ρ σ hp ht hp' ht'
  classical
  have hc := ci_concave conc V L hv hl hd
  refine ⟨ci_nonneg V hc ρ hp ht, ?_⟩
  intro a ha hb
  have hh := hc.2 (show ρ ∈ densities D from ⟨hp, ht⟩)
    (show σ ∈ densities D from ⟨hp', ht'⟩) ha (sub_nonneg.mpr hb) (by ring)
  rw [real_smul_matrix, real_smul_matrix] at hh
  exact hh
variable {A R S : Type} [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S]

def swapReferences (T : Matrix (R × B) (S × E) ℂ) : Matrix (S × B) (R × E) ℂ :=
  Matrix.of fun u v => T (v.1,u.2) (u.1,v.2)

/-- Ordinary strong subadditivity on R,S,B for a pure state on R,S,B,E.
By purity, the entropy of RSB is the entropy of E. -/
def PureSSA : Prop :=
  ∀ (R S B E : Type) [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (T : Matrix (R × B) (S × E) ℂ), (T * Tᴴ).trace = 1 →
    entropy (forgetR (T * Tᴴ)) + entropy (forgetR (Tᵀ * (Tᵀ)ᴴ)) ≤
      entropy (T * Tᴴ) + entropy (swapReferences T * (swapReferences T)ᴴ)

def reversed (V : A × D → Matrix B E ℂ) (p : D × A) := V (p.2,p.1)

omit [DecidableEq D] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [DecidableEq A] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] in
lemma reversed_amplitude (V : A × D → Matrix B E ℂ) (ψ : Matrix R A ℂ) (φ : Matrix S D ℂ) :
    dilate (fixSender (reversed V) φ) ψ = swapReferences (dilate (fixSender V ψ) φ) := by
  ext i j
  simp only [dilate, fixSender, reversed, swapReferences, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq B] [Fintype E] [DecidableEq E] [DecidableEq R] [DecidableEq S] in
lemma forget_swapped (T : Matrix (R × B) (S × E) ℂ) :
    forgetR ((swapReferences T)ᵀ * ((swapReferences T)ᵀ)ᴴ) = forgetR (Tᵀ * (Tᵀ)ᴴ) := by
  ext i j
  simp only [forgetR, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, swapReferences, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Sum rate at independent densities. Discard the purifying reference of
the fixed sender at the receiver. The environment was already traced over
that reference in the complementary channel. -/
def sumCut (V : A × D → Matrix B E ℂ) (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) : ℝ :=
  let U := fixSender V (purification ρ)
  entropy (forgetR (through (imageUnits U) σ)) - entropy (through (compUnits U) σ)

theorem sumCut_le_add (ssa : PureSSA) (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) (hρ : ρ ∈ densities A) (hσ : σ ∈ densities D) :
    sumCut V ρ σ ≤ individual V ρ σ + individual (reversed V) σ ρ := by
  let ψ := purification ρ
  let φ := purification σ
  let T := dilate (fixSender V ψ) φ
  have he : reduced ψ = ρ := reduced_purification _ hρ.1
  have hf : reduced φ = σ := reduced_purification _ hσ.1
  have ht : (ψ * ψᴴ).trace = 1 := by rw [← reduced_trace, he, hρ.2]
  have htT : (T * Tᴴ).trace = 1 := by
    unfold T
    rw [dilate_receiver, through_trace _ (fixSender_isometry V hv ψ ht), hf, hσ.2]
  have hh := ssa A D B E T htT
  have h0 : sumCut V ρ σ = entropy (forgetR (T * Tᴴ)) - entropy (forgetR (Tᵀ * (Tᵀ)ᴴ)) := by
    unfold T
    rw [dilate_receiver, dilate_environment, hf]
    rfl
  have h1 : individual V ρ σ = entropy (T * Tᴴ) - entropy (forgetR (Tᵀ * (Tᵀ)ᴴ)) := by
    unfold T
    rw [dilate_receiver, dilate_environment, hf]
    rfl
  have h2 : individual (reversed V) σ ρ =
      entropy (swapReferences T * (swapReferences T)ᴴ) - entropy (forgetR (Tᵀ * (Tᵀ)ᴴ)) := by
    rw [← forget_swapped T]
    unfold T
    rw [← reversed_amplitude, dilate_receiver, dilate_environment, he]
    rfl
  rw [h0, h1, h2]
  linarith

omit [DecidableEq G] in
theorem individual_nonneg (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) (hρ : ρ ∈ densities A) (hσ : σ ∈ densities D) :
    0 ≤ individual V ρ σ := by
  have ht : (purification ρ * (purification ρ)ᴴ).trace = 1 := by
    rw [← reduced_trace, reduced_purification _ hρ.1, hρ.2]
  exact (induced_nonneg_concave (singleUserFacts conc) V L hv hl hd _ ht σ σ
    hσ.1 hσ.2 hσ.1 hσ.2).1

theorem individual_concave_left (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (σ : Matrix D D ℂ) (hσ : σ ∈ densities D) :
    ConcaveOn ℝ (densities A) (fun ρ => individual V ρ σ) := by
  obtain ⟨φ,rfl⟩ := hasPurification σ hσ.1
  refine ⟨convex_densities, ?_⟩
  intro ρ hρ τ hτ a b ha hb h
  have hm := convex_densities hρ hτ ha hb h
  have ht : (φ * φᴴ).trace = 1 := (reduced_trace φ).symm.trans hσ.2
  have hh := fixed_sender_concave conc V hv (purification ρ) (purification τ)
    (purification (a • ρ + b • τ)) φ ht
    (by rw [reduced_purification _ hρ.1, hρ.2]) (by rw [reduced_purification _ hτ.1, hτ.2])
    a ha (by linarith) (by
      rw [reduced_purification _ hm.1, reduced_purification _ hρ.1, reduced_purification _ hτ.1,
        real_smul_matrix, real_smul_matrix, show b = 1 - a by linarith])
  rw [show 1 - a = b by linarith] at hh
  exact hh

theorem individual_concave_right (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (ρ : Matrix A A ℂ) (hρ : ρ ∈ densities A) :
    ConcaveOn ℝ (densities D) (individual V ρ) := by
  have ht : (purification ρ * (purification ρ)ᴴ).trace = 1 := by
    rw [← reduced_trace, reduced_purification _ hρ.1, hρ.2]
  exact ci_concave conc _ (discardThen A L) (fixSender_isometry V hv _ ht)
    (discardThen_isometry L hl) (fixSender_degrades V L hd _)

open scoped Kronecker

omit [Fintype D]
  [DecidableEq D] [Fintype B] [DecidableEq B] [DecidableEq E] [DecidableEq A] [DecidableEq R] in
lemma fixed_receiver_units (V : A × D → Matrix B E ℂ) (ψ : Matrix R A ℂ) (x y : D) :
    forgetR (imageUnits (fixSender V ψ) x y) =
    ∑ a, ∑ b, (reduced ψ) a b • imageUnits V (a,x) (b,y) := by
  rw [fixed_output]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul,
    reduced, Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Finset.sum_smul, Finset.smul_sum, imageUnits, mul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

omit [Fintype D]
  [DecidableEq D] [DecidableEq B] [Fintype E] [DecidableEq E] [DecidableEq A] [DecidableEq R] in
lemma fixed_environment_units (V : A × D → Matrix B E ℂ) (ψ : Matrix R A ℂ) (x y : D) :
    compUnits (fixSender V ψ) x y =
    ∑ a, ∑ b, (reduced ψ) a b • compUnits V (a,x) (b,y) := by
  rw [fixed_complement]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.transpose_sum, Matrix.transpose_smul,
    reduced, Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Finset.sum_smul, Finset.smul_sum, compUnits, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq D] [Fintype B] [DecidableEq B] [DecidableEq A] in
lemma through_product (K : A × D → A × D → Matrix B B ℂ)
    (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) :
    through K (ρ ⊗ₖ σ) =
      through (fun x y => ∑ a, ∑ b, ρ a b • K (a,x) (b,y)) σ := by
  simp only [through_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

omit [DecidableEq D] in
lemma sumCut_eq_ci (V : A × D → Matrix B E ℂ) (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ)
    (hp : ρ.PosSemidef) : sumCut V ρ σ = ci V (ρ ⊗ₖ σ) := by
  unfold sumCut ci
  dsimp only
  rw [← traceRef_output, through_product _ ρ σ, through_product _ ρ σ]
  have h1 : imageUnits (traceRef (fixSender V (purification ρ))) =
      fun x y => ∑ a, ∑ b, ρ a b • imageUnits V (a,x) (b,y) := by
    funext x y
    rw [image_traceRef, fixed_receiver_units, reduced_purification _ hp]
  have h2 : compUnits (fixSender V (purification ρ)) =
      fun x y => ∑ a, ∑ b, ρ a b • compUnits V (a,x) (b,y) := by
    funext x y
    rw [fixed_environment_units, reduced_purification _ hp]
  rw [h1, h2]

omit [DecidableEq D] [DecidableEq A] in
lemma product_density (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ)
    (hρ : ρ ∈ densities A) (hσ : σ ∈ densities D) : ρ ⊗ₖ σ ∈ densities (A × D) :=
  ⟨hρ.1.kronecker hσ.1, by rw [Matrix.trace_kronecker, hρ.2, hσ.2, one_mul]⟩

theorem sumCut_nonneg (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) (hρ : ρ ∈ densities A) (hσ : σ ∈ densities D) :
    0 ≤ sumCut V ρ σ := by
  rw [sumCut_eq_ci V _ _ hρ.1]
  have hp := product_density ρ σ hρ hσ
  exact ci_nonneg V (ci_concave conc V L hv hl hd) _ hp.1 hp.2
theorem sumCut_concave_left (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (σ : Matrix D D ℂ) (hσ : σ ∈ densities D) :
    ConcaveOn ℝ (densities A) (fun ρ => sumCut V ρ σ) := by
  refine ⟨convex_densities, ?_⟩
  intro ρ hρ τ hτ a b ha hb h
  have hm := convex_densities hρ hτ ha hb h
  change a • sumCut V ρ σ + b • sumCut V τ σ ≤ sumCut V (a • ρ + b • τ) σ
  rw [sumCut_eq_ci _ _ _ hρ.1, sumCut_eq_ci _ _ _ hτ.1, sumCut_eq_ci _ _ _ hm.1,
    Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.smul_kronecker]
  exact (ci_concave conc V L hv hl hd).2 (product_density ρ σ hρ hσ)
    (product_density τ σ hτ hσ) ha hb h

theorem sumCut_concave_right (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (ρ : Matrix A A ℂ) (hρ : ρ ∈ densities A) :
    ConcaveOn ℝ (densities D) (sumCut V ρ) := by
  refine ⟨convex_densities, ?_⟩
  intro σ hσ τ hτ a b ha hb h
  rw [sumCut_eq_ci _ _ _ hρ.1, sumCut_eq_ci _ _ _ hρ.1, sumCut_eq_ci _ _ _ hρ.1,
    Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.kronecker_smul]
  exact (ci_concave conc V L hv hl hd).2 (product_density ρ σ hρ hσ)
    (product_density ρ τ hρ hτ) ha hb h

variable {I : Type} [Fintype I] [DecidableEq I]

def pairState (ρ : Matrix (I → A) (I → A) ℂ) (σ : Matrix (I → D) (I → D) ℂ) :=
  (ρ ⊗ₖ σ).submatrix (pairAxes I A D) (pairAxes I A D)

omit [DecidableEq D] [Fintype B] [DecidableEq B] [DecidableEq A] in
lemma through_pairState (K : (I → A × D) → (I → A × D) → Matrix B B ℂ)
    (ρ : Matrix (I → A) (I → A) ℂ) (σ : Matrix (I → D) (I → D) ℂ) :
    through K (pairState ρ σ) =
      through (fun x y => K ((pairAxes I A D).symm x) ((pairAxes I A D).symm y)) (ρ ⊗ₖ σ) := by
  simp only [through_apply, pairState, Matrix.submatrix_apply]
  let e := pairAxes I A D
  apply Fintype.sum_equiv e
  intro x
  apply Fintype.sum_equiv e
  intro y
  simp [e]

lemma slot_pairState (t : I) (ρ : Matrix (I → A) (I → A) ℂ) (σ : Matrix (I → D) (I → D) ℂ) :
    slot t (pairState ρ σ) = slot t ρ ⊗ₖ slot t σ := by
  unfold slot
  rw [through_pairState, through_product]
  ext ⟨a,d⟩ ⟨b,z⟩
  simp only [through_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply, Matrix.single_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hd (i : I) :
      (if (u i, x i) = (v i, y i) then (1 : ℂ) else 0) =
        (if u i = v i then 1 else 0) * (if x i = y i then 1 else 0) := by
    by_cases h : u i = v i <;> simp [h]
  simp only [Prod.mk.injEq] at hd
  simp only [pairAxes, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, hd,
    Finset.prod_mul_distrib, Prod.mk.injEq]
  split_ifs <;> try tauto
  all_goals ring

/-- Sum cut for arbitrary independent block inputs, including singular
states and correlations across different uses within either input. -/
theorem sumCut_subadditive [Nonempty A] [Nonempty B] (ssa : StrongSubadditivity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (ρ : Matrix (I → A) (I → A) ℂ) (σ : Matrix (I → D) (I → D) ℂ)
    (hρ : ρ ∈ densities (I → A)) (hσ : σ ∈ densities (I → D)) :
    sumCut (jointPowers I V) ρ σ ≤ ∑ i, sumCut V (slot i ρ) (slot i σ) := by
  have hp := product_density ρ σ hρ hσ
  have ht : (pairState ρ σ).trace = 1 := by
    rw [← hp.2]
    exact (pairAxes I A D).sum_comp (fun x => (ρ ⊗ₖ σ) x x)
  have hh := ci_subadditive ssa V L hv hl hd (pairState ρ σ) (hp.1.submatrix _) ht
  rw [sumCut_eq_ci _ _ _ hρ.1]
  simp_rw [fun i => sumCut_eq_ci V _ (slot i σ) (slot_psd i ρ hρ.1)]
  simp_rw [slot_pairState] at hh
  unfold ci at hh
  rw [through_pairState, through_pairState] at hh
  exact hh

/-- The two sender cuts and the joint cut in that order. The reference of
the nontransmitting sender is retained when computing an individual cut. -/
def matrixTriple (V : A × D → Matrix B E ℂ) (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) :
    ℝ × ℝ × ℝ := (individual (reversed V) σ ρ, individual V ρ σ, sumCut V ρ σ)

omit [Fintype A] [Fintype D] [DecidableEq B] [DecidableEq E] in
lemma reversed_isometry (V : A × D → Matrix B E ℂ) (hv : Isometry V) :
    Isometry (reversed V) := by
  rintro ⟨x,a⟩ ⟨y,b⟩
  simpa only [reversed, Prod.mk.injEq, and_comm] using hv (a,x) (b,y)

/-- Both individual comparisons and the joint comparison for a single
memoryless channel, whenever either independent sender is product across
uses. No region assumptions or entropy representation parameters occur. -/
theorem matrix_one_sided [Nonempty A] [Nonempty D] [Nonempty B]
    (ssa : StrongSubadditivity) (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (ρ : Matrix (I → A) (I → A) ℂ) (σ : Matrix (I → D) (I → D) ℂ)
    (hρ : ρ ∈ densities (I → A)) (hσ : σ ∈ densities (I → D))
    (h : ρ = tensor (fun i => slot i ρ) ∨ σ = tensor (fun i => slot i σ)) :
    matrixTriple (jointPowers I V) ρ σ ≤ ∑ i, matrixTriple V (slot i ρ) (slot i σ) := by
  have hr := reversed_isometry V hv
  have hdr : Degrades (reversed V) L := fun x y => hd (x.2,x.1) (y.2,y.1)
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.fst_sum]
    rcases h with h|h
    · exact own_density_product ssa _ hr σ ρ hσ.1 hσ.2 hρ.1 hρ.2 h
    · exact other_density_product ssa _ L hr hl hdr σ ρ hσ.1 hσ.2 hρ.1 hρ.2 h
  · rw [Prod.snd_sum, Prod.fst_sum]
    rcases h with h|h
    · exact other_density_product ssa _ L hv hl hd ρ σ hρ.1 hρ.2 hσ.1 hσ.2 h
    · exact own_density_product ssa _ hv ρ σ hρ.1 hρ.2 hσ.1 hσ.2 h
  · rw [Prod.snd_sum, Prod.snd_sum]
    exact sumCut_subadditive ssa V L hv hl hd ρ σ hρ hσ

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel
