import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Matrix.Normed
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Concavity
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Theorem1OneSided

/-! # One-sided capacity comparison for a channel on finite matrix alphabets

The physical state space consists of positive matrices of trace one, with
no rank restriction. The tensor proof generalizes the spectral method of
InfoTheory.Bridge.matEntropy_kronMat from two flattened systems
to arbitrary finite families with function-valued indices.
-/
noncomputable section
open Matrix Finset Set
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel

variable {I A D B E R G : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]

omit [DecidableEq A] in
lemma weights_tensor (p : I → A → ℝ) (hp : ∀ i x, 0 ≤ p i x) (ht : ∀ i, ∑ x, p i x = 1) :
    ∑ x : I → A, negPLogP (∏ i, p i (x i)) = ∑ i, ∑ y, negPLogP (p i y) := by
  have hf (u : ℝ) (hu : 0 ≤ u) : negPLogP u = -u * log2 u := by
    rcases hu.eq_or_lt with h|h
    · simp [← h, negPLogP]
    · simp [negPLogP, not_le.mpr h]
  have prodlog (x : I → A) :
      negPLogP (∏ i, p i (x i)) = ∑ t, -(∏ i, p i (x i)) * log2 (p t (x t)) := by
    rw [hf _ (Finset.prod_nonneg fun i _ => hp i _), ← Finset.mul_sum]
    by_cases h : ∏ i, p i (x i) = 0
    · simp [h]
    unfold log2
    rw [Real.log_prod (Finset.prod_ne_zero_iff.mp h), Finset.sum_div]
  simp_rw [prodlog]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  let f := fun i y => p i y * (if i = t then -log2 (p i y) else 1)
  have hterm (x : I → A) :
      -(∏ i, p i (x i)) * log2 (p t (x t)) = ∏ i, f i (x i) := by
    simp only [f, Finset.prod_mul_distrib]
    simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
  have hrest : ∏ i ∈ Finset.univ.erase t, ∑ y, f i y = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    simp [f, (Finset.mem_erase.mp hi).1, ht]
  rw [hrest, mul_one]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [f, hf _ (hp t y)]

omit [DecidableEq A] in
lemma tensor_mul (X Y : I → Matrix A A ℂ) :
    tensor (fun i => X i * Y i) = tensor X * tensor Y := by
  ext x y
  simp only [Matrix.mul_apply, tensor_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun i j => X i (x i) j * Y i j (y i))

omit [DecidableEq I] [Fintype A] in
lemma tensor_diagonal (d : I → A → ℂ) :
    tensor (fun i => Matrix.diagonal (d i)) =
      Matrix.diagonal (fun x : I → A => ∏ i, d i (x i)) := by
  ext x y
  by_cases h : x = y
  · simp [h, tensor_apply]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [Matrix.diagonal_apply_ne _ h, tensor_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

lemma entropy_spectrum (M : Matrix A A ℂ) (hm : M.IsHermitian) (p : A → ℝ)
    (h : M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (p i : ℂ))) :
    entropy M = ∑ i, negPLogP (p i) := by
  have he := hm.roots_charpoly_eq_eigenvalues
  rw [h, Polynomial.roots_prod] at he
  · simp only [Polynomial.roots_X_sub_C] at he
    have hr := congrArg (Multiset.map Complex.re) he
    have heq : Finset.univ.val.map p = Finset.univ.val.map hm.eigenvalues := by
      simpa [Multiset.map_map, Function.comp_def] using hr
    unfold entropy
    rw [dite_eq_left hm]
    change (Finset.univ.val.map (negPLogP ∘ hm.eigenvalues)).sum =
      (Finset.univ.val.map (negPLogP ∘ p)).sum
    rw [← Multiset.map_map, ← Multiset.map_map, heq]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

theorem entropy_tensor (M : I → Matrix A A ℂ) (hm : ∀ i, M i ∈ densities A) :
    entropy (tensor M) = ∑ i, entropy (M i) := by
  let h := fun i => (hm i).1.isHermitian
  let U : I → Matrix A A ℂ := fun i => (h i).eigenvectorUnitary
  let p := fun i => (h i).eigenvalues
  let d := fun i a => (p i a : ℂ)
  have he (i : I) : M i = U i * Matrix.diagonal (d i) * (U i)ᴴ := by
    simpa [U, d, p, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using (h i).spectral_theorem
  have hu (i : I) : (U i)ᴴ * U i = 1 := by
    exact (h i).eigenvectorUnitary.property.1
  have hid : tensor (fun _ : I => (1 : Matrix A A ℂ)) = 1 := by
    simpa [Matrix.diagonal_one] using tensor_diagonal (I := I) (A := A) (fun _ _ => 1)
  have hc : (tensor M).charpoly =
      ∏ x : I → A, (Polynomial.X - Polynomial.C ((∏ i, p i (x i) : ℝ) : ℂ)) := by
    rw [funext he, tensor_mul, tensor_mul, Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc, ← tensor_mul, funext hu,
      hid, Matrix.one_mul, tensor_diagonal, Matrix.charpoly_diagonal]
    simp [d]
  have ht (i : I) : ∑ a, p i a = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← (hm i).2]
    exact (h i).trace_eq_sum_eigenvalues.symm
  rw [entropy_spectrum _ (tensor_psd M fun i => (hm i).1).isHermitian _ hc,
      weights_tensor p (fun i => (hm i).1.eigenvalues_nonneg) ht]
  exact Finset.sum_congr rfl fun i _ => (entropy_spectrum _ (h i) _ (h i).charpoly_eq).symm

omit [DecidableEq D] [Fintype B] [DecidableEq B] in
lemma parallel_tensor (K : I → D → D → Matrix B B ℂ) (ρ : I → Matrix D D ℂ) :
    parallel K (tensor ρ) = tensor (fun i => through (K i) (ρ i)) := by
  ext a b
  simp only [parallel, through_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    tensor_apply, ← Finset.prod_mul_distrib]
  let f := fun i x y => ρ i x y * K i x y (a i) (b i)
  rw [Fintype.prod_sum (fun i x => ∑ y, f i x y)]
  exact Finset.sum_congr rfl fun x _ =>
    (Fintype.prod_sum (fun i y => f i (x i) y)).symm

omit [DecidableEq B] [DecidableEq E] in
lemma output_density (V : D → Matrix B E ℂ) (hv : Isometry V)
    (ρ : Matrix D D ℂ) (hp : ρ ∈ densities D) :
    through (imageUnits V) ρ ∈ densities B :=
  ⟨through_psd V ρ hp.1, (through_trace V hv ρ).trans hp.2⟩

omit [DecidableEq E] in
lemma blockCond_tensor (W : I → D → Matrix (R × B) E ℂ) (hw : ∀ i, Isometry (W i))
    (ρ : I → Matrix D D ℂ) (hρ : ∀ i, ρ i ∈ densities D) :
    blockCond (parallel (fun i => imageUnits (W i)) (tensor ρ)) =
      ∑ i, cond (through (imageUnits (W i)) (ρ i)) := by
  unfold blockCond cond
  rw [← traceRef_block, parallel_tensor, parallel_tensor,
    entropy_tensor _ (fun i => output_density _ (hw i) _ (hρ i)),
    entropy_tensor _ (fun i => output_density _ (traceRef_isometry _ (hw i)) _ (hρ i)),
    Finset.sum_sub_distrib]
  simp_rw [traceRef_output]

lemma individual_add (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (ρ : I → Matrix A A ℂ) (σ : I → Matrix D D ℂ)
    (hρ : ∀ i, ρ i ∈ densities A) (hσ : ∀ i, σ i ∈ densities D) :
    individual (jointPowers I V) (tensor ρ) (tensor σ) = ∑ i, individual V (ρ i) (σ i) := by
  let φ := fun i => purification (σ i)
  have he (i : I) : reduced (φ i) = σ i := reduced_purification _ (hσ i).1
  have hf (i : I) : (φ i * (φ i)ᴴ).trace = 1 := by rw [← reduced_trace, he, (hσ i).2]
  have ht : reduced (productAmplitude φ) = tensor σ := by
    rw [reduced_product, funext he]
  unfold individual
  rw [← ht, ci_product_eq, reduced_purification _ (tensor_psd _ fun i => (hρ i).1),
    blockCond_tensor _ (fun i => fixSender_isometry _ (exchange_isometry V hv) _ (hf i)) _ hρ]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => arg 2; rw [← he i]
  rw [ci_eq_cond, reduced_purification _ (hρ i).1]

lemma ci_tensor (V : D → Matrix B E ℂ) (hv : Isometry V) (ρ : I → Matrix D D ℂ)
    (hρ : ∀ i, ρ i ∈ densities D) :
    ci (powers I V) (tensor ρ) = ∑ i, ci V (ρ i) := by
  let W := fun x => (V x)ᵀ
  have he : compUnits V = imageUnits W := by
    funext x y
    simp [compUnits, imageUnits, W, Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose]
  have hw : Isometry W := by
    intro x y
    change (imageUnits W x y).trace = _
    rw [← he]
    unfold compUnits
    rw [Matrix.trace_transpose, Matrix.trace_mul_comm]
    exact hv x y
  have hwp : compUnits (powers I V) = imageUnits (powers I W) := by
    funext x y
    rw [powers_comp, powers_image, he]
  unfold ci
  simp_rw [hwp, he, on_tensor]
  rw [entropy_tensor _ (fun i => output_density _ hv _ (hρ i)),
    entropy_tensor _ (fun i => output_density _ hw _ (hρ i)), Finset.sum_sub_distrib]

lemma sumCut_add (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (ρ : I → Matrix A A ℂ) (σ : I → Matrix D D ℂ)
    (hρ : ∀ i, ρ i ∈ densities A) (hσ : ∀ i, σ i ∈ densities D) :
    sumCut (jointPowers I V) (tensor ρ) (tensor σ) = ∑ i, sumCut V (ρ i) (σ i) := by
  have hh := ci_tensor V hv _ (fun i => product_density _ _ (hρ i) (hσ i))
  have he : tensor (fun i => ρ i ⊗ₖ σ i) = pairState (tensor ρ) (tensor σ) := by
    ext i j
    simp only [tensor_apply, pairState, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Finset.prod_mul_distrib]
    rfl
  rw [sumCut_eq_ci _ _ _ (tensor_psd _ fun i => (hρ i).1)]
  simp_rw [fun i => sumCut_eq_ci V _ (σ i) (hρ i).1]
  rw [he] at hh
  unfold ci at hh
  rw [through_pairState, through_pairState] at hh
  exact hh

theorem matrixTriple_add (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (ρ : I → Matrix A A ℂ) (σ : I → Matrix D D ℂ)
    (hρ : ∀ i, ρ i ∈ densities A) (hσ : ∀ i, σ i ∈ densities D) :
    matrixTriple (jointPowers I V) (tensor ρ) (tensor σ) =
      ∑ i, matrixTriple V (ρ i) (σ i) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact individual_add _ (reversed_isometry V hv) σ ρ hσ hρ
  rw [Prod.snd_sum]
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact individual_add V hv ρ σ hρ hσ
  rw [Prod.snd_sum]
  exact sumCut_add V hv ρ σ hρ hσ


/-- States on n uses of one sender's alphabet. -/
abbrev Block (A : Type) [Fintype A] (n : ℕ) := ↥(densities (Fin n → A))

lemma slot_density [Nonempty A] (t : I) (ρ : Matrix (I → A) (I → A) ℂ)
    (hp : ρ ∈ densities (I → A)) : slot t ρ ∈ densities A :=
  ⟨slot_psd t ρ hp.1, (slot_trace t ρ).trans hp.2⟩

lemma tensor_density (ρ : I → Matrix A A ℂ) (hρ : ∀ i, ρ i ∈ densities A) :
    tensor ρ ∈ densities (I → A) := by
  refine ⟨tensor_psd ρ (fun i => (hρ i).1), ?_⟩
  rw [trace_tensor]
  exact Finset.prod_eq_one (fun i _ => (hρ i).2)

lemma slot_tensor_density (t : I) (ρ : I → Matrix A A ℂ) (hρ : ∀ i, ρ i ∈ densities A) :
    slot t (tensor ρ) = ρ t := by
  rw [slot_tensor, Finset.prod_eq_one (fun i _ => (hρ i).2), one_smul]

lemma tensor_one (ρ : Matrix (Fin 1 → A) (Fin 1 → A) ℂ) :
    tensor (fun _ : Fin 1 => slot 0 ρ) = ρ := by
  let U : Matrix A A ℂ := ρ.submatrix (fun x _ => x) (fun y _ => y)
  have he : ρ = tensor (fun _ : Fin 1 => U) := by
    ext x y
    simp only [tensor_apply, Fin.prod_univ_one]
    have h (z : Fin 1 → A) : (fun _ : Fin 1 => z 0) = z := by
      funext i
      exact congrArg z (Subsingleton.elim _ _)
    simp only [U, Matrix.submatrix_apply, h]
  rw [he, slot_tensor]
  simp

variable [Nonempty A] [Nonempty D] [Nonempty B]

def oneUseState (ρ : Matrix A A ℂ) (hp : ρ ∈ densities A) : Block A 1 :=
  ⟨tensor (fun _ => ρ), tensor_density _ (fun _ => hp)⟩

def marginalBlock {n : ℕ} (ρ : Block A n) (t : Fin n) : Block A 1 :=
  oneUseState (slot t ρ.val) (slot_density t _ ρ.property)

def productBlock {n : ℕ} (f : Fin n → Block A 1) : Block A n :=
  ⟨tensor (fun i => slot 0 (f i).val), tensor_density _
    (fun i => slot_density _ _ (f i).property)⟩

lemma marginal_product {n : ℕ} (f : Fin n → Block A 1) (t : Fin n) :
    marginalBlock (productBlock f) t = f t := by
  apply Subtype.ext
  change tensor (fun _ : Fin 1 => slot t (tensor (fun i => slot 0 (f i).val))) = (f t).val
  rw [slot_tensor_density t _ (fun i => slot_density _ _ (f i).property)]
  exact tensor_one _

lemma product_marginal {n : ℕ} (ρ : Block A n) :
    (productBlock (marginalBlock ρ)).val = tensor (fun i => slot i ρ.val) := by
  apply congrArg tensor
  funext i
  exact slot_tensor_density 0 (fun _ : Fin 1 => slot i ρ.val)
    (fun _ => slot_density i _ ρ.property)

def mixBlockState {n : ℕ} (a : ℝ) (ρ σ : Block A n) : Block A n :=
  if h : 0 ≤ a ∧ a ≤ 1 then
    ⟨a • ρ.val + (1 - a) • σ.val, convex_densities ρ.property σ.property
      h.1 (sub_nonneg.mpr h.2) (by ring)⟩
  else ρ

def blockTriple (V : A × D → Matrix B E ℂ) (n : ℕ) (ρ : Block A n) (σ : Block D n) :=
  matrixTriple (jointPowers (Fin n) V) ρ.val σ.val

omit [Nonempty B] in
lemma block_one (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (ρ : Block A 1) (σ : Block D 1) :
    blockTriple V 1 ρ σ = matrixTriple V (slot 0 ρ.val) (slot 0 σ.val) := by
  have h := matrixTriple_add V hv (fun _ : Fin 1 => slot 0 ρ.val)
    (fun _ => slot 0 σ.val) (fun _ => slot_density 0 _ ρ.property)
    (fun _ => slot_density 0 _ σ.property)
  rw [tensor_one, tensor_one, Fin.sum_univ_one] at h
  exact h

omit [Nonempty B] in
lemma block_marginal (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    {n : ℕ} (ρ : Block A n) (σ : Block D n) (t : Fin n) :
    blockTriple V 1 (marginalBlock ρ t) (marginalBlock σ t) =
      matrixTriple V (slot t ρ.val) (slot t σ.val) := by
  rw [block_one V hv]
  unfold marginalBlock oneUseState
  dsimp only
  rw [slot_tensor_density _ _ (fun _ => slot_density t _ ρ.property),
      slot_tensor_density _ _ (fun _ => slot_density t _ σ.property)]

/-- A physical instance for any finite channel. The auxiliary receiver
conditional entropies use their equivalent cut-difference expression. -/
def system (V : A × D → Matrix B E ℂ) (hv : Isometry V) : QMACSystem where
  d1 := Fintype.card A
  d2 := Fintype.card D
  hd1 := Fintype.card_pos
  hd2 := Fintype.card_pos
  State1 := Block A
  State2 := Block D
  marg1 := marginalBlock
  marg2 := marginalBlock
  prod1 := productBlock
  prod2 := productBlock
  marg1_prod1 := marginal_product
  marg2_prod2 := marginal_product
  mix1 := mixBlockState
  mix2 := mixBlockState
  triple := blockTriple V
  hR1_given_B := fun n x y => (blockTriple V n x y).2.1 - (blockTriple V n x y).2.2
  hR2_given_B := fun n x y => (blockTriple V n x y).1 - (blockTriple V n x y).2.2
  cut_diff_1 := by intros; ring
  cut_diff_2 := by intros; ring
  triple_prod := by
    intro n f g
    have hh := matrixTriple_add V hv (fun i => slot 0 (f i).val)
      (fun i => slot 0 (g i).val) (fun i => slot_density 0 _ (f i).property)
      (fun i => slot_density 0 _ (g i).property)
    simp_rw [block_one V hv]
    unfold blockTriple productBlock
    dsimp only
    rw [hh]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  IsDegradable := ∃ (G : Type) (_ : Fintype G) (L : B → Matrix E G ℂ), Isometry L ∧ Degrades V L

omit [DecidableEq G] [Nonempty B] in
lemma system_degradable (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (L : B → Matrix E G ℂ) (hl : Isometry L) (hd : Degrades V L) :
    (system V hv).IsDegradable := ⟨G, inferInstance, L, hl, hd⟩


omit [Nonempty A] [Nonempty D] [Nonempty B] in
lemma matrix_nonneg (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) (hρ : ρ ∈ densities A) (hσ : σ ∈ densities D) :
    RateTriple.Nonneg (matrixTriple V ρ σ) := by
  have hr : Degrades (reversed V) L := fun x y => hd (x.2,x.1) (y.2,y.1)
  exact ⟨individual_nonneg conc _ L (reversed_isometry V hv) hl hr σ ρ hσ hρ,
    individual_nonneg conc V L hv hl hd ρ σ hρ hσ, sumCut_nonneg conc V L hv hl hd ρ σ hρ hσ⟩

omit [Nonempty A] [Nonempty D] [Nonempty B] in
lemma matrix_concave_left (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (σ : Matrix D D ℂ) (hσ : σ ∈ densities D) :
    ConcaveOn ℝ (densities A) (fun ρ => matrixTriple V ρ σ) := by
  have hr : Degrades (reversed V) L := fun x y => hd (x.2,x.1) (y.2,y.1)
  refine ⟨convex_densities, ?_⟩
  intro ρ hρ τ hτ a b ha hb h
  exact ⟨(individual_concave_right conc _ L (reversed_isometry V hv) hl hr _ hσ).2 hρ hτ ha hb h,
    (individual_concave_left conc V hv _ hσ).2 hρ hτ ha hb h,
    (sumCut_concave_left conc V L hv hl hd _ hσ).2 hρ hτ ha hb h⟩

omit [Nonempty A] [Nonempty D] [Nonempty B] in
lemma matrix_concave_right (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (ρ : Matrix A A ℂ) (hρ : ρ ∈ densities A) :
    ConcaveOn ℝ (densities D) (matrixTriple V ρ) := by
  refine ⟨convex_densities, ?_⟩
  intro σ hσ τ hτ a b ha hb h
  exact ⟨(individual_concave_left conc _ (reversed_isometry V hv) _ hρ).2 hσ hτ ha hb h,
    (individual_concave_right conc V L hv hl hd _ hρ).2 hσ hτ ha hb h,
    (sumCut_concave_right conc V L hv hl hd _ hρ).2 hσ hτ ha hb h⟩

theorem system_inputs (ssa : StrongSubadditivity) (pure : PureSSA) (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (hc : IsCompact (system V hv).T1) (hne : (system V hv).T1.Nonempty) :
    QMACQuantumEntropyInputs (system V hv) where
  T1_compact := hc
  T1_nonempty := hne
  degradable_nonneg := by
    rintro ⟨G,fG,L,hl,hd⟩ n x y
    classical
    exact matrix_nonneg conc _ _ (jointPowers_isometry V hv) (powers_isometry L hl)
      (jointPowers_degrades V L hd) _ _ x.property y.property
  sum_le_add := by
    intro n x y
    have h := sumCut_le_add pure _ (jointPowers_isometry (I := Fin n) V hv) _ _ x.property y.property
    rw [add_comm] at h
    exact h
  concave_in_1 := by
    rintro ⟨G,fG,L,hl,hd⟩ n a ha hb x x' y
    classical
    have h := (matrix_concave_left conc _ _ (jointPowers_isometry (I := Fin n) V hv)
      (powers_isometry L hl) (jointPowers_degrades V L hd) _ y.property).2
      x.property x'.property ha (sub_nonneg.mpr hb) (by ring)
    have he : (mixBlockState a x x').val = a • x.val + (1 - a) • x'.val := by
      simp [mixBlockState, ha, hb]
    rw [← he] at h
    exact h
  concave_in_2 := by
    rintro ⟨G,fG,L,hl,hd⟩ n a ha hb x y y'
    classical
    have h := (matrix_concave_right conc _ _ (jointPowers_isometry (I := Fin n) V hv)
      (powers_isometry L hl) (jointPowers_degrades V L hd) _ x.property).2
      y.property y'.property ha (sub_nonneg.mpr hb) (by ring)
    have he : (mixBlockState a y y').val = a • y.val + (1 - a) • y'.val := by
      simp [mixBlockState, ha, hb]
    rw [← he] at h
    exact h
  sum_cut_subadd := by
    rintro ⟨G,fG,L,hl,hd⟩ n x y
    classical
    change Block A n at x
    change Block D n at y
    change (blockTriple V n x y).2.2 ≤
      ∑ t, (blockTriple V 1 (marginalBlock x t) (marginalBlock y t)).2.2
    simp_rw [block_marginal V hv]
    exact sumCut_subadditive ssa V L hv hl hd _ _ x.property y.property

lemma system_one_sided (ssa : StrongSubadditivity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (n : ℕ) (x : Block A n) (y : Block D n)
    (h : (system V hv).IsProd1 x ∨ (system V hv).IsProd2 y) :
    RateTriple.leComp (blockTriple V n x y)
      (∑ t, (blockTriple V 1 (marginalBlock x t) (marginalBlock y t)).1,
       ∑ t, (blockTriple V 1 (marginalBlock x t) (marginalBlock y t)).2.1,
       ∑ t, (blockTriple V 1 (marginalBlock x t) (marginalBlock y t)).2.2) := by
  have hm := matrix_one_sided ssa V L hv hl hd _ _ x.property y.property
  have hp : x.val = tensor (fun i => slot i x.val) ∨ y.val = tensor (fun i => slot i y.val) := by
    rcases h with h|h
    · exact Or.inl ((congrArg Subtype.val (show x = productBlock (marginalBlock x) from h)).trans
        (product_marginal x))
    · exact Or.inr ((congrArg Subtype.val (show y = productBlock (marginalBlock y) from h)).trans
        (product_marginal y))
  specialize hm hp
  simp_rw [block_marginal V hv]
  unfold blockTriple
  exact ⟨by simpa only [Prod.fst_sum] using hm.1,
    by simpa only [Prod.snd_sum, Prod.fst_sum] using hm.2.1,
    by simpa only [Prod.snd_sum] using hm.2.2⟩


omit [Nonempty A] [Nonempty D] [Nonempty B] in
lemma sumCut_reversed (V : A × D → Matrix B E ℂ) (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ)
    (hp : ρ.PosSemidef) (hq : σ.PosSemidef) :
    sumCut (reversed V) σ ρ = sumCut V ρ σ := by
  have swap {H : Type} (K : A × D → A × D → Matrix H H ℂ) :
      through (fun x y : D × A => K (x.2,x.1) (y.2,y.1)) (σ ⊗ₖ ρ) =
      through K (ρ ⊗ₖ σ) := by
    rw [through_apply, through_apply]
    apply Fintype.sum_equiv (Equiv.prodComm D A)
    intro x
    apply Fintype.sum_equiv (Equiv.prodComm D A)
    intro y
    simp only [Matrix.kroneckerMap_apply, Equiv.prodComm_apply]
    rw [mul_comm]
    rfl
  rw [sumCut_eq_ci _ _ _ hq, sumCut_eq_ci _ _ _ hp]
  exact congrArg₂ (fun u v => entropy u - entropy v) (swap (imageUnits V)) (swap (compUnits V))

omit [Nonempty A] [Nonempty D] [Nonempty B] in
lemma cut_difference (V : A × D → Matrix B E ℂ) (ψ : Matrix R A ℂ)
    (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) (he : reduced ψ = ρ) (hp : σ.PosSemidef) :
    individual V ρ σ - sumCut V ρ σ =
      cond (through (imageUnits (fixSender V ψ)) σ) := by
  have hr : ρ.PosSemidef := by rw [← he]; exact posSemidef_self_mul_conjTranspose _
  rw [individual_eq V ψ ρ σ he hp, sumCut_eq_ci _ _ _ hr]
  have h1 : imageUnits (traceRef (fixSender V ψ)) =
      fun x y => ∑ a, ∑ b, ρ a b • imageUnits V (a,x) (b,y) := by
    funext x y
    rw [image_traceRef, fixed_receiver_units, he]
  have h2 : compUnits (fixSender V ψ) =
      fun x y => ∑ a, ∑ b, ρ a b • compUnits V (a,x) (b,y) := by
    funext x y
    rw [fixed_environment_units, he]
  unfold ci cond
  rw [through_product _ ρ σ, through_product _ ρ σ, ← h1, ← h2, traceRef_output]
  ring

omit [Nonempty B] in
lemma realizes_own (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (ρ : Matrix (I → A) (I → A) ℂ) (σ : Matrix (I → D) (I → D) ℂ)
    (hρ : ρ ∈ densities (I → A)) (hσ : σ ∈ densities (I → D))
    (hp : σ = tensor (fun i => slot i σ)) :
    RealizesCut (individual (jointPowers I V) ρ σ)
      (fun t => individual V (slot t ρ) (slot t σ)) := by
  let φ := fun i => purification (slot i σ)
  have he (i : I) : reduced (φ i) = slot i σ := reduced_purification _ (slot_psd i _ hσ.1)
  have ht (i : I) : (φ i * (φ i)ᴴ).trace = 1 := by rw [← reduced_trace, he, slot_trace, hσ.2]
  have hf : reduced (productAmplitude φ) = σ := by rw [reduced_product, funext he, ← hp]
  refine ⟨D, A, D, E, B, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    exchange V, φ, ρ, exchange_isometry V hv, ht, hρ.1, hρ.2, ?_, ?_⟩
  · unfold individual
    rw [← hf, ci_product_eq, reduced_purification _ hρ.1]
  · intro t
    dsimp only [individual]
    rw [← he t, ci_eq_cond, reduced_purification _ (slot_psd t _ hρ.1)]

omit [Nonempty B] in
lemma realizes_receiver (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (ρ : Matrix (I → A) (I → A) ℂ) (σ : Matrix (I → D) (I → D) ℂ)
    (hρ : ρ ∈ densities (I → A)) (hσ : σ ∈ densities (I → D))
    (hp : ρ = tensor (fun i => slot i ρ)) :
    RealizesCut (individual (jointPowers I V) ρ σ - sumCut (jointPowers I V) ρ σ)
      (fun t => individual V (slot t ρ) (slot t σ) - sumCut V (slot t ρ) (slot t σ)) := by
  let ψ := fun i => purification (slot i ρ)
  have he (i : I) : reduced (ψ i) = slot i ρ := reduced_purification _ (slot_psd i _ hρ.1)
  have ht (i : I) : (ψ i * (ψ i)ᴴ).trace = 1 := by rw [← reduced_trace, he, slot_trace, hρ.2]
  have hf : reduced (productAmplitude ψ) = ρ := by rw [reduced_product, funext he, ← hp]
  refine ⟨A, D, A, B, E, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    V, ψ, σ, hv, ht, hσ.1, hσ.2, ?_, ?_⟩
  · rw [cut_difference _ _ _ _ hf hσ.1, fixProduct_output,
      blockCond_eq _ (parallel_psd _ _ hσ.1)]
  · exact fun t => cut_difference _ _ _ _ (he t) (slot_psd t _ hσ.1)

omit [Nonempty B] in
theorem system_product_inputs (V : A × D → Matrix B E ℂ) (hv : Isometry V) :
    ProductInputs (system V hv) where
  env1 := by
    intro n x y hx
    change Block A n at x
    change Block D n at y
    change RealizesCut (blockTriple V n x y).1
      (fun t => (blockTriple V 1 (marginalBlock x t) (marginalBlock y t)).1)
    simp_rw [block_marginal V hv]
    exact realizes_own _ (reversed_isometry V hv) _ _ y.property x.property
      ((congrArg Subtype.val (show x = productBlock (marginalBlock x) from hx)).trans
        (product_marginal x))
  env2 := by
    intro n x y hy
    change Block A n at x
    change Block D n at y
    change RealizesCut (blockTriple V n x y).2.1
      (fun t => (blockTriple V 1 (marginalBlock x t) (marginalBlock y t)).2.1)
    simp_rw [block_marginal V hv]
    exact realizes_own V hv _ _ x.property y.property
      ((congrArg Subtype.val (show y = productBlock (marginalBlock y) from hy)).trans
        (product_marginal y))
  recv1 := by
    intro n x y hx
    change Block A n at x
    change Block D n at y
    let q := fun t => blockTriple V 1 (marginalBlock x t) (marginalBlock y t)
    change RealizesCut ((blockTriple V n x y).2.1 - (blockTriple V n x y).2.2)
      (fun t => (q t).2.1 - (q t).2.2)
    unfold q
    simp_rw [block_marginal V hv]
    exact realizes_receiver V hv _ _ x.property y.property
      ((congrArg Subtype.val (show x = productBlock (marginalBlock x) from hx)).trans
        (product_marginal x))
  recv2 := by
    intro n x y hy
    change Block A n at x
    change Block D n at y
    let q := fun t => blockTriple V 1 (marginalBlock x t) (marginalBlock y t)
    change RealizesCut ((blockTriple V n x y).1 - (blockTriple V n x y).2.2)
      (fun t => (q t).1 - (q t).2.2)
    unfold q
    simp_rw [block_marginal V hv]
    have hr := realizes_receiver _ (reversed_isometry V hv) _ _ y.property x.property
      ((congrArg Subtype.val (show y = productBlock (marginalBlock y) from hy)).trans
        (product_marginal y))
    have he : jointPowers (Fin n) (reversed V) = reversed (jointPowers (Fin n) V) := rfl
    rw [he, sumCut_reversed _ _ _ x.property.1 y.property.1] at hr
    simp_rw [fun t => sumCut_reversed V _ _ (slot_psd t _ x.property.1)
      (slot_psd t _ y.property.1)] at hr
    exact hr


/-- The continuity consequence of Winter's conditional entropy bound,
with a one-dimensional conditioning system. -/
def EntropyContinuity : Prop :=
  ∀ (H : Type) [Fintype H] [DecidableEq H],
    ContinuousOn entropy (densities H)

open scoped Matrix.Norms.L2Operator in
/-- Continuity without a full-rank hypothesis. Apply continuous functional
calculus to the continuous extension of the scalar entropy summand. -/
theorem entropy_continuity : EntropyContinuity := by
  intro H fH dH
  let f := fun x : ℝ => -(x * Real.log x) / Real.log 2
  have hf : Continuous f := Real.continuous_mul_log.neg.div_const _
  have hc : ContinuousOn (fun M : Matrix H H ℂ => cfc f M) (densities H) :=
    ContinuousOn.cfc_of_mem_nhdsSet (p := IsSelfAdjoint) (a := id) f
      Filter.univ_mem continuousOn_id (fun _ h => h.1.isHermitian.isSelfAdjoint) hf.continuousOn
  have ht : Continuous (fun M : Matrix H H ℂ => M.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  refine (ht.comp_continuousOn hc).congr ?_
  intro M hM
  have h := hM.1.isHermitian
  change entropy M = (cfc f M).trace.re
  rw [h.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]
  simp only [Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal,
    Function.comp_apply, Complex.re_sum]
  unfold entropy
  rw [dite_eq_left h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : 0 ≤ h.eigenvalues i := hM.1.eigenvalues_nonneg i
  change (if h.eigenvalues i ≤ 0 then 0 else -h.eigenvalues i *
    (Real.log (h.eigenvalues i) / Real.log 2)) = (f (h.eigenvalues i) : ℂ).re
  rcases hp.eq_or_lt with hz|hz
  · simp [← hz, f]
  · rw [ite_eq_right (not_le.mpr hz), Complex.ofReal_re]
    unfold f
    ring

def unitAmplitude (A : Type) [Fintype A] : Set (Matrix A A ℂ) :=
  {ψ | (ψ * ψᴴ).trace = 1}

open scoped Matrix.Norms.Frobenius in
omit [Nonempty A] in
lemma compact_amplitude : IsCompact (unitAmplitude A) := by
  have hc : IsClosed (unitAmplitude A) := by
    unfold unitAmplitude
    exact isClosed_eq ((continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_trace)
      continuous_const
  let _ := FiniteDimensional.proper ℂ (Matrix A A ℂ)
  refine (isCompact_sphere (0 : Matrix A A ℂ) 1).of_isClosed_subset hc ?_
  intro ψ hψ
  have h : (ψ * ψᴴ).trace = 1 := hψ
  have hu : ∑ i, ∑ j, ‖ψ i j‖ ^ 2 = (1 : ℝ) := by
    apply Complex.ofReal_injective
    simpa [Matrix.trace, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      using h
  rw [Metric.mem_sphere, dist_zero_right, Matrix.frobenius_norm_def]
  simp [hu]

omit [DecidableEq A] [Nonempty A] in
lemma reduced_density (ψ : Matrix A A ℂ) (hψ : ψ ∈ unitAmplitude A) :
    reduced ψ ∈ densities A :=
  ⟨posSemidef_self_mul_conjTranspose _, (reduced_trace ψ).trans hψ⟩

omit [DecidableEq A] [Nonempty A] in
lemma continuous_reduced : Continuous (reduced (S := A) (D := A)) :=
  continuous_id.matrix_transpose.matrix_mul
    continuous_id.matrix_transpose.matrix_conjTranspose

omit [Fintype D] [DecidableEq B] [DecidableEq E] [Nonempty D] [Nonempty B] in
lemma complementary_iso (W : D → Matrix B E ℂ) (h : Isometry W) :
    Isometry (fun x => (W x)ᵀ) := by
  intro x y
  have he : (W x)ᵀ * ((W y)ᵀ)ᴴ = ((W y)ᴴ * W x)ᵀ := by
    simp [Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose]
  rw [he, Matrix.trace_transpose, Matrix.trace_mul_comm]
  exact h x y

def amplitudeCI (V : A × D → Matrix B E ℂ) (z : Matrix A A ℂ × Matrix D D ℂ) :=
  ci (fixSender V z.1) (reduced z.2)

omit [Nonempty A] [Nonempty D] [Nonempty B] in
lemma continuous_amplitudeCI (hw : EntropyContinuity) (V : A × D → Matrix B E ℂ)
    (hv : Isometry V) :
    ContinuousOn (amplitudeCI V) (unitAmplitude A ×ˢ unitAmplitude D) := by
  let W := fun z : Matrix A A ℂ × Matrix D D ℂ => fixSender V z.1
  have hc (x : D) : Continuous (fun z => W z x) := by
    refine continuous_matrix fun i j => ?_
    simp only [W, fixSender, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hd := continuous_reduced (A := D) |>.comp
    (continuous_snd (X := Matrix A A ℂ))
  have he : ∀ z, compUnits (W z) = imageUnits (fun x => (W z x)ᵀ) := by
    intro z
    funext x y
    simp [compUnits, imageUnits, Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose]
  have h1 : Continuous (fun z => through (imageUnits (W z)) (reduced z.2)) := by
    simp only [through_apply, imageUnits]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (hd.matrix_elem i j).smul ((hc i).matrix_mul (hc j).matrix_conjTranspose)
  have h2 : Continuous (fun z => through (compUnits (W z)) (reduced z.2)) := by
    simp only [through_apply, compUnits]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (hd.matrix_elem i j).smul (((hc j).matrix_conjTranspose.matrix_mul
      (hc i)).matrix_transpose)
  refine ContinuousOn.sub ((hw (A × B)).comp h1.continuousOn ?_)
    ((hw E).comp h2.continuousOn ?_)
  · intro z hz
    exact output_density (W z) (fixSender_isometry V hv z.1 hz.1) _
      (reduced_density z.2 hz.2)
  · intro z hz
    change through (compUnits (W z)) (reduced z.2) ∈ densities E
    rw [he]
    exact output_density _ (complementary_iso (W z) (fixSender_isometry V hv z.1 hz.1)) _
      (reduced_density z.2 hz.2)

omit [Nonempty A] [Nonempty D] [Nonempty B] in
lemma continuous_sum_amplitude (hw : EntropyContinuity) (V : A × D → Matrix B E ℂ)
    (hv : Isometry V) :
    ContinuousOn (fun z : Matrix A A ℂ × Matrix D D ℂ =>
      ci V (reduced z.1 ⊗ₖ reduced z.2)) (unitAmplitude A ×ˢ unitAmplitude D) := by
  let r := fun z : Matrix A A ℂ × Matrix D D ℂ => reduced z.1 ⊗ₖ reduced z.2
  have hr : Continuous r := by
    apply continuous_matrix
    intro i j
    exact ((continuous_reduced.comp continuous_fst).matrix_elem i.1 j.1).mul
      ((continuous_reduced.comp continuous_snd).matrix_elem i.2 j.2)
  have hp (z : Matrix A A ℂ × Matrix D D ℂ) (hz : z ∈ unitAmplitude A ×ˢ unitAmplitude D) :
      r z ∈ densities (A × D) :=
    product_density _ _ (reduced_density _ hz.1) (reduced_density _ hz.2)
  have he : compUnits V = imageUnits (fun x => (V x)ᵀ) := by
    funext x y
    simp [compUnits, imageUnits, Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose]
  have hc {H : Type} (K : A × D → A × D → Matrix H H ℂ) :
      Continuous (fun z => through K (r z)) := by
    simp only [through_apply]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hr.matrix_elem i j).smul continuous_const
  unfold ci
  simp_rw [he]
  exact ((hw B).comp (hc (imageUnits V)).continuousOn (fun z hz => output_density _
    hv _ (hp z hz))).sub ((hw E).comp (hc _).continuousOn
      (fun z hz => output_density _ (complementary_iso V hv) _ (hp z hz)))

omit [Nonempty B] in
lemma system_T1 (V : A × D → Matrix B E ℂ) (hv : Isometry V) :
    (system V hv).T1 =
      (fun z : Matrix A A ℂ × Matrix D D ℂ =>
        (amplitudeCI (reversed V) z.swap, amplitudeCI V z,
          ci V (reduced z.1 ⊗ₖ reduced z.2))) '' (unitAmplitude A ×ˢ unitAmplitude D) := by
  have h (ψ : Matrix A A ℂ) (φ : Matrix D D ℂ) :
      matrixTriple V (reduced ψ) (reduced φ) =
        (amplitudeCI (reversed V) (φ,ψ), amplitudeCI V (ψ,φ),
          ci V (reduced ψ ⊗ₖ reduced φ)) := by
    have h1 : (reduced ψ).PosSemidef := posSemidef_self_mul_conjTranspose _
    have h2 : (reduced φ).PosSemidef := posSemidef_self_mul_conjTranspose _
    unfold matrixTriple
    rw [individual_eq _ φ _ _ rfl h1, individual_eq _ ψ _ _ rfl h2, sumCut_eq_ci _ _ _ h1]
    rfl
  ext τ
  constructor
  · rintro ⟨x, y, rfl⟩
    change Block A 1 at x
    change Block D 1 at y
    change blockTriple V 1 x y ∈ _
    rw [block_one V hv]
    have hρ := slot_density 0 _ x.property
    have hσ := slot_density 0 _ y.property
    obtain ⟨ψ,he⟩ := hasPurification _ hρ.1
    obtain ⟨φ,hf⟩ := hasPurification _ hσ.1
    have ht : ψ ∈ unitAmplitude A := (reduced_trace ψ).symm.trans
      ((congrArg Matrix.trace he).trans hρ.2)
    have hu : φ ∈ unitAmplitude D := (reduced_trace φ).symm.trans
      ((congrArg Matrix.trace hf).trans hσ.2)
    exact ⟨(ψ,φ), ⟨ht,hu⟩, by rw [← he, ← hf]; exact (h ψ φ).symm⟩
  · rintro ⟨⟨ψ,φ⟩, ⟨hψ,hφ⟩, rfl⟩
    have hρ := reduced_density ψ hψ
    have hσ := reduced_density φ hφ
    refine ⟨oneUseState _ hρ, oneUseState _ hσ, ?_⟩
    change _ = blockTriple V 1 (oneUseState _ hρ) (oneUseState _ hσ)
    rw [block_one V hv]
    unfold oneUseState
    dsimp only
    rw [slot_tensor_density _ _ (fun _ => hρ), slot_tensor_density _ _ (fun _ => hσ)]
    exact (h ψ φ).symm

omit [Nonempty B] in
lemma compact_system_T1 (hw : EntropyContinuity) (V : A × D → Matrix B E ℂ) (hv : Isometry V) :
    IsCompact (system V hv).T1 := by
  rw [system_T1 V hv]
  refine (compact_amplitude.prod compact_amplitude).image_of_continuousOn ?_
  exact ((continuous_amplitudeCI hw _ (reversed_isometry V hv)).comp
    (continuous_swap.continuousOn (s := unitAmplitude A ×ˢ unitAmplitude D))
    (fun _ h => ⟨h.2,h.1⟩)).prodMk
      ((continuous_amplitudeCI hw V hv).prodMk (continuous_sum_amplitude hw V hv))

lemma amplitude_nonempty : (unitAmplitude A).Nonempty := by
  let i := Classical.arbitrary A
  refine ⟨Matrix.single i i 1, ?_⟩
  simp [unitAmplitude, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]

omit [Nonempty B] in
lemma system_nonempty (V : A × D → Matrix B E ℂ) (hv : Isometry V) :
    (system V hv).T1.Nonempty := by
  rw [system_T1 V hv]
  exact (amplitude_nonempty.prod amplitude_nonempty).image _

omit [DecidableEq G] in
/-- Equality for the regularized one-sided formula, with no
channel-specific entropy, product, or compactness assumptions. -/
theorem matrix_region (ssa : StrongSubadditivity) (pure : PureSSA) (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L) :
    (system V hv).OneSidedCQ = (system V hv).QTS :=
  (theorem1_part3_one_sided_collapse _ (system_degradable V hv L hl hd) ssa
    (system_product_inputs V hv) (system_inputs ssa pure conc V hv
      (compact_system_T1 entropy_continuity V hv) (system_nonempty V hv))).2
/-- All Lemma 1 properties hold in the same concrete system. The
continuity and tensor laws have been discharged above. -/
theorem matrix_inputs (ssa : StrongSubadditivity) (pure : PureSSA) (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (hv : Isometry V) :
    QMACQuantumEntropyInputs (system V hv) :=
  system_inputs ssa pure conc V hv (compact_system_T1 entropy_continuity V hv) (system_nonempty V hv)

omit [DecidableEq G] in
theorem matrix_strict (ssa : StrongSubadditivity) (pure : PureSSA) (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    {l₁ l₂ M : ℝ} (hl₂ : 0 ≤ l₂) (h : l₂ ≤ l₁)
    (hu : ∀ q ∈ (system V hv).QTS, supportVal l₁ l₂ q ≤ M)
    {q : ℝ × ℝ} (hq : q ∈ (system V hv).CQ) (hx : M < supportVal l₁ l₂ q) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (x : Block A n) (y : Block D n),
      ¬ (system V hv).IsProd1 x ∧ ¬ (system V hv).IsProd2 y ∧
      ∑ t, (blockTriple V 1 (marginalBlock x t) (marginalBlock y t)).1 < (blockTriple V n x y).1 :=
  theorem1_part4_strict_separation _ (system_degradable V hv L hl hd) ssa
    (system_product_inputs V hv) (matrix_inputs ssa pure conc V hv) hl₂ h hu hq hx

def transposeRate : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun := Prod.swap
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def transposeTriple : RateTriple →ₗ[ℝ] RateTriple where
  toFun t := (t.2.1, t.1, t.2.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma transpose_pentagon {t : RateTriple} {q : ℝ × ℝ} (hq : q ∈ pentagon t) :
    q.swap ∈ pentagon (transposeTriple t) :=
  ⟨hq.2.1, hq.1, hq.2.2.2.1, hq.2.2.1, (add_comm _ _).trans_le hq.2.2.2.2⟩

omit [Nonempty A] [Nonempty D] [Nonempty B] in
lemma transpose_block (V : A × D → Matrix B E ℂ) {n : ℕ} (x : Block A n) (y : Block D n) :
    transposeTriple (blockTriple V n x y) = blockTriple (reversed V) n y x := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  exact (sumCut_reversed (jointPowers (Fin n) V) x.val y.val x.property.1 y.property.1).symm

omit [Nonempty B] in
lemma transpose_map (V : A × D → Matrix B E ℂ) (hv : Isometry V) (n : ℕ) :
    Set.MapsTo transposeTriple ((system V hv).Tblock n)
      ((system (reversed V) (reversed_isometry V hv)).Tblock n) := by
  rintro _ ⟨x,y,rfl⟩
  exact ⟨y,x,transpose_block V x y⟩

omit [Nonempty B] in
lemma transpose_qts (V : A × D → Matrix B E ℂ) (hv : Isometry V) :
    Set.MapsTo Prod.swap (system V hv).QTS
      (system (reversed V) (reversed_isometry V hv)).QTS := by
  intro q hq
  obtain ⟨t, ht, hp⟩ := Set.mem_iUnion₂.mp hq
  refine Set.mem_iUnion₂.mpr ⟨_, ?_, transpose_pentagon hp⟩
  have hh := Set.mem_image_of_mem transposeTriple ht
  rw [LinearMap.image_convexHull] at hh
  exact convexHull_mono (transpose_map V hv 1).image_subset hh

omit [Nonempty B] in
lemma transpose_cq (V : A × D → Matrix B E ℂ) (hv : Isometry V) :
    Set.MapsTo Prod.swap (system V hv).CQ
      (system (reversed V) (reversed_isometry V hv)).CQ := by
  apply Set.MapsTo.closure _ continuous_swap
  intro q hq
  obtain ⟨n,hn,x,hx,rfl⟩ := Set.mem_iUnion₂.mp hq
  refine Set.mem_iUnion₂.mpr ⟨n,hn,x.swap,?_,rfl⟩
  let S := fun N : QMACSystem => ⋃ t ∈ N.Tblock n, pentagon t
  have hs : Set.MapsTo transposeRate (S (system V hv))
      (S (system (reversed V) (reversed_isometry V hv))) := by
    intro y hy
    obtain ⟨t,ht,hp⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_iUnion₂.mpr ⟨_,transpose_map V hv n ht,transpose_pentagon hp⟩
  have hm : Set.MapsTo Prod.swap (convexHull ℝ (S (system V hv)))
      (convexHull ℝ (S (system (reversed V) (reversed_isometry V hv)))) := by
    intro y hy
    have hh := Set.mem_image_of_mem transposeRate hy
    rw [LinearMap.image_convexHull] at hh
    exact convexHull_mono hs.image_subset hh
  exact hm.closure continuous_swap hx

omit [DecidableEq G] in
theorem matrix_strict_second (ssa : StrongSubadditivity) (pure : PureSSA) (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    {l₁ l₂ M : ℝ} (hl₁ : 0 ≤ l₁) (h : l₁ ≤ l₂)
    (hu : ∀ q ∈ (system V hv).QTS, supportVal l₁ l₂ q ≤ M)
    {q : ℝ × ℝ} (hq : q ∈ (system V hv).CQ) (hx : M < supportVal l₁ l₂ q) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (x : Block A n) (y : Block D n),
      ¬ (system V hv).IsProd1 x ∧ ¬ (system V hv).IsProd2 y ∧
      ∑ t, (blockTriple V 1 (marginalBlock x t) (marginalBlock y t)).2.1 <
        (blockTriple V n x y).2.1 := by
  have hr := reversed_isometry V hv
  have hdr : Degrades (reversed V) L := fun x y => hd (x.2,x.1) (y.2,y.1)
  have hu' : ∀ u ∈ (system (reversed V) hr).QTS, supportVal l₂ l₁ u ≤ M := by
    intro u hmem
    simpa [supportVal,add_comm] using hu u.swap (transpose_qts _ hr hmem)
  have hx' : M < supportVal l₂ l₁ q.swap := by simpa [supportVal, add_comm] using hx
  obtain ⟨n,hn,y,x,hy,hx,hs⟩ := matrix_strict ssa pure conc _ L hr hl hdr hl₁ h hu'
    (transpose_cq V hv hq) hx'
  exact ⟨n,hn,x,y,hx,hy,hs⟩


end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel
