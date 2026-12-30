module

public import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.SlotTrace

/-!
# Degrading a channel with a purified input held fixed

The degrading map on R × B discards R before applying the original degrading
map. We construct a Stinespring isometry for this composition and verify the
channel identity on all matrices. The alphabets may already be block alphabets.
-/
@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel

variable {A D R B E G : Type}
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype G]

/-- The complementary channel on a matrix unit, via the transposed
Stinespring columns. -/
def compUnits (V : D → Matrix B E ℂ) (x y : D) := ((V y)ᴴ * V x)ᵀ

/-- The intertwining equation, separately from the two isometry conditions. -/
def Degrades (V : D → Matrix B E ℂ) (L : B → Matrix E G ℂ) : Prop :=
  ∀ x y, through (imageUnits L) (imageUnits V x y) = compUnits V x y

def discardThen (R : Type) [DecidableEq R] (L : B → Matrix E G ℂ) :
    R × B → Matrix E (R × G) ℂ :=
  fun p => Matrix.of fun e q => if p.1 = q.1 then L p.2 e q.2 else 0

omit [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma discardThen_units (L : B → Matrix E G ℂ) (r s : R) (x y : B) :
    imageUnits (discardThen R L) (r,x) (s,y) =
      if r = s then imageUnits L x y else 0 := by
  ext i j
  by_cases h : r = s
  · subst s
    simp [imageUnits, discardThen, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul]
  · simp [imageUnits, discardThen, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul,
      h, Ne.symm h]

omit [DecidableEq B] [DecidableEq E] [Fintype E] in
theorem discardThen_action (L : B → Matrix E G ℂ) (ρ : Matrix (R × B) (R × B) ℂ) :
    through (imageUnits (discardThen R L)) ρ = through (imageUnits L) (forgetR ρ) := by
  simp only [through_apply, Fintype.sum_prod_type, discardThen_units, smul_ite, smul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, mem_univ, ite_true,
    forgetR, Matrix.of_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

omit [Fintype D] [DecidableEq D] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    [Fintype B] [DecidableEq R] in
lemma fixed_output (V : A × D → Matrix B E ℂ) (ψ : Matrix R A ℂ) (x y : D) :
    forgetR (imageUnits (fixSender V ψ) x y) =
      ∑ r, ((∑ a, ψ r a • V (a,x)) * (∑ a, ψ r a • V (a,y))ᴴ) := by
  ext i j
  simp only [forgetR, imageUnits, fixSender, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]

omit [Fintype D] [DecidableEq D] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    [Fintype E] [DecidableEq R] in
lemma fixed_complement (V : A × D → Matrix B E ℂ) (ψ : Matrix R A ℂ) (x y : D) :
    compUnits (fixSender V ψ) x y =
      ∑ r, ((∑ a, ψ r a • V (a,y))ᴴ * (∑ a, ψ r a • V (a,x)))ᵀ := by
  ext i j
  simp only [compUnits, fixSender, Matrix.transpose_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]

omit [DecidableEq A] [DecidableEq B] [DecidableEq E] [Fintype D] [DecidableEq D] in
lemma degrades_linear_combination (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hd : Degrades V L) (w : A → ℂ) (x y : D) :
    through (imageUnits L) ((∑ a, w a • V (a,x)) * (∑ a, w a • V (a,y))ᴴ) =
      ((∑ a, w a • V (a,y))ᴴ * (∑ a, w a • V (a,x)))ᵀ := by
  have hu : ∀ a b, through (imageUnits L) (V (a,x) * (V (b,y))ᴴ) =
      ((V (b,y))ᴴ * V (a,x))ᵀ := fun a b => hd (a,x) (b,y)
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  simp only [Matrix.sum_mul, Matrix.smul_mul]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.transpose_sum, Matrix.transpose_smul,
    map_sum, map_smul, hu, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  exact smul_comm _ _ _

omit [DecidableEq E] [Fintype B] in
theorem discardThen_isometry (L : B → Matrix E G ℂ) (hL : Isometry L) :
    Isometry (discardThen R L) := by
  rintro ⟨r,x⟩ ⟨s,y⟩
  change (imageUnits (discardThen R L) (r,x) (s,y)).trace = _
  rw [discardThen_units]
  by_cases h : r = s
  · simpa [h, imageUnits] using hL x y
  · simp [h]

omit [DecidableEq A] [DecidableEq B] [DecidableEq E] [Fintype D] [DecidableEq D] in
theorem fixSender_degrades (V : A × D → Matrix B E ℂ)
    (L : B → Matrix E G ℂ) (hd : Degrades V L) (ψ : Matrix R A ℂ) :
    Degrades (fixSender V ψ) (discardThen R L) := by
  intro x y
  rw [discardThen_action, fixed_output, fixed_complement, map_sum]
  exact Finset.sum_congr rfl fun r _ => degrades_linear_combination V L hd (ψ r) x y

variable {I : Type} [Fintype I] [DecidableEq I]

def powers (I : Type) [Fintype I] (V : D → Matrix B E ℂ) :
    (I → D) → Matrix (I → B) (I → E) ℂ :=
  fun x => Matrix.of fun i j => ∏ t, V (x t) (i t) (j t)

omit [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [DecidableEq E] in
lemma powers_image (V : D → Matrix B E ℂ) (x y : I → D) :
    imageUnits (powers I V) x y = tensor (fun i => imageUnits V (x i) (y i)) :=
  (tensor_imageUnits (fun _ => V) x y).symm

omit [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [DecidableEq B] in
lemma powers_comp (V : D → Matrix B E ℂ) (x y : I → D) :
    compUnits (powers I V) x y = tensor (fun i => compUnits V (x i) (y i)) := by
  ext a b
  simp only [compUnits, Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    powers, Matrix.of_apply, tensor_apply, star_prod, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => star (V (y i) z (b i)) * V (x i) z (a i))).symm

omit [Fintype D] [DecidableEq E] [DecidableEq B] in
lemma powers_isometry (V : D → Matrix B E ℂ) (h : Isometry V) :
    Isometry (powers I V) := by
  intro x y
  change (imageUnits (powers I V) x y).trace = _
  rw [powers_image, trace_tensor]
  have hu : ∀ i, (imageUnits V (x i) (y i)).trace = if x i = y i then 1 else 0 :=
    fun i => h _ _
  simp_rw [hu, Fintype.prod_boole, ← funext_iff]

omit [DecidableEq B] [DecidableEq E] [Fintype E] in
lemma on_tensor (L : B → Matrix E G ℂ) (A : I → Matrix B B ℂ) :
    through (imageUnits (powers I L)) (tensor A) =
    tensor (fun i => through (imageUnits L) (A i)) := by
  ext a b
  simp only [through_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    powers_image, tensor_apply, ← prod_mul_distrib]
  let f := fun i x y => A i x y * imageUnits L x y (a i) (b i)
  rw [Fintype.prod_sum (fun i x => ∑ y, f i x y)]
  exact Finset.sum_congr rfl fun x _ =>
    (Fintype.prod_sum (fun i y => f i (x i) y)).symm

omit [Fintype D] [DecidableEq D] [DecidableEq E] [DecidableEq B] in
lemma powers_degrades (V : D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (h : Degrades V L) : Degrades (powers I V) (powers I L) := by
  intro x y
  rw [powers_image, on_tensor, powers_comp]
  exact congrArg tensor (funext fun i => h (x i) (y i))

omit [DecidableEq D] [DecidableEq E] [DecidableEq B] in
/-- Intertwining on matrix units implies the channel identity on arbitrary
inputs, including inputs correlated across the different channel uses. -/
lemma Degrades.action {V : D → Matrix B E ℂ} {L : B → Matrix E G ℂ}
    (h : Degrades V L) (ρ : Matrix D D ℂ) :
    through (imageUnits L) (through (imageUnits V) ρ) = through (compUnits V) ρ := by
  conv_lhs =>
    arg 2
    rw [through_apply]
  conv_rhs => rw [through_apply]
  unfold Degrades at h
  simp only [map_sum, map_smul, h]

/-- Quantum mutual-information processing for a pure reference-channel
state, and conditional-entropy concavity for arbitrary receiver outputs,
in their usual single-user coherent-information forms. The latter is the
degradable-channel concavity theorem. -/
def SingleUserFacts : Prop :=
  ∀ (D B E G : Type) [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype G]
    (V : D → Matrix B E ℂ) (L : B → Matrix E G ℂ),
    Isometry V → Isometry L → Degrades V L →
    let f := fun ρ => entropy (through (imageUnits V) ρ) - entropy (through (compUnits V) ρ)
    ∀ ρ σ : Matrix D D ℂ, ρ.PosSemidef → ρ.trace = 1 → σ.PosSemidef → σ.trace = 1 →
      0 ≤ f ρ ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
        a * f ρ + (1 - a) * f σ ≤ f ((a : ℂ) • ρ + ((1 - a : ℝ) : ℂ) • σ)

def ci (V : D → Matrix B E ℂ) (ρ : Matrix D D ℂ) : ℝ :=
  entropy (through (imageUnits V) ρ) - entropy (through (compUnits V) ρ)

/-- The individual coherent-information cut is nonnegative and concave
in the free sender's density operator, for any fixed pure input of the
other sender and any dimensions (including block alphabets). -/
theorem induced_nonneg_concave (h : SingleUserFacts)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (ψ : Matrix R A ℂ) (hψ : (ψ * ψᴴ).trace = 1) (ρ σ : Matrix D D ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hp' : σ.PosSemidef) (ht' : σ.trace = 1) :
    0 ≤ ci (fixSender V ψ) ρ ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      a * ci (fixSender V ψ) ρ + (1 - a) * ci (fixSender V ψ) σ ≤
        ci (fixSender V ψ) ((a : ℂ) • ρ + ((1 - a : ℝ) : ℂ) • σ) :=
  h D (R × B) E (R × G) _ _ (fixSender_isometry V hv ψ hψ)
    (discardThen_isometry L hl) (fixSender_degrades V L hd ψ) ρ σ hp ht hp' ht'

variable {S : Type} [Fintype S] [DecidableEq S]

/-- Output amplitude of a single-input dilation on a purification. -/
def dilate (V : D → Matrix B E ℂ) (φ : Matrix S D ℂ) : Matrix B (S × E) ℂ :=
  Matrix.of fun b p => ∑ d, φ p.1 d * V d b p.2

def reduced (φ : Matrix S D ℂ) := φᵀ * (φᵀ)ᴴ

omit [DecidableEq D] [Fintype B] [DecidableEq B] [DecidableEq E] [DecidableEq S] in
lemma dilate_receiver (V : D → Matrix B E ℂ) (φ : Matrix S D ℂ) :
    dilate V φ * (dilate V φ)ᴴ = through (imageUnits V) (reduced φ) := by
  ext i j
  simp only [dilate, through_apply, reduced, imageUnits, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Fintype.sum_prod_type, star_sum, star_mul]
  have hL : ∀ (s : S) (e : E),
      (∑ d, φ s d * V d i e) * (∑ d, star (V d j e) * star (φ s d)) =
      ∑ x, ∑ y, φ s x * star (φ s y) * (V x i e * star (V y j e)) := by
    intro s e
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp_rw [hL]
  have swap (f : S → E → D → D → ℂ) :
      (∑ s, ∑ e, ∑ x, ∑ y, f s e x y) = ∑ x, ∑ y, ∑ s, ∑ e, f s e x y := by
    calc
      _ = ∑ s, ∑ x, ∑ e, ∑ y, f s e x y :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ x, ∑ s, ∑ e, ∑ y, f s e x y := Finset.sum_comm
      _ = ∑ x, ∑ s, ∑ y, ∑ e, f s e x y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [swap]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]

omit [DecidableEq D] [DecidableEq B] [Fintype E] [DecidableEq E] [DecidableEq S] in
lemma dilate_environment (V : D → Matrix B E ℂ) (φ : Matrix S D ℂ) :
    forgetR ((dilate V φ)ᵀ * ((dilate V φ)ᵀ)ᴴ) =
      through (compUnits V) (reduced φ) := by
  have he : compUnits V = imageUnits (fun x => (V x)ᵀ) := by
    funext x y
    simp [compUnits, imageUnits, Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose]
  rw [he, ← dilate_receiver]
  ext i j
  simp [forgetR, Matrix.mul_apply, Fintype.sum_prod_type, dilate]

def exchange (V : A × D → Matrix B E ℂ) : D × A → Matrix E B ℂ :=
  fun p => (V (p.2,p.1))ᵀ

omit [DecidableEq A] [DecidableEq D] [Fintype R] [DecidableEq R] [Fintype B]
  [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S] in
lemma dilate_exchange (V : A × D → Matrix B E ℂ) (ψ : Matrix R A ℂ) (φ : Matrix S D ℂ) :
    (dilate (fixSender V ψ) φ)ᵀ = dilate (fixSender (exchange V) φ) ψ := by
  ext i j
  simp only [Matrix.transpose_apply, dilate, fixSender, exchange, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring

/-- Schmidt's pure-state marginal entropy equality, in matrix coordinates. -/
def PureEntropy : Prop :=
  ∀ (B E : Type) [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (T : Matrix B E ℂ), entropy (T * Tᴴ) = entropy (Tᵀ * (Tᵀ)ᴴ)

private def entWeight (z : ℂ) :=
  if z.re ≤ 0 then (0 : ℝ) else -z.re * (Real.log z.re / Real.log 2)

private lemma roots_entropy (M : Matrix B B ℂ) (h : M.IsHermitian) (n : ℕ) :
    (((Polynomial.X ^ n * M.charpoly).roots).map entWeight).sum = entropy M := by
  classical
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    (Matrix.charpoly_monic M).ne_zero), Polynomial.roots_X_pow, h.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_add, Multiset.sum_add]
  have hz : (Multiset.map entWeight (n • ({0} : Multiset ℂ))).sum = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, Multiset.map_add, Multiset.sum_add, ih]
      simp [entWeight]
  rw [hz, zero_add, Multiset.map_map]
  unfold entropy
  rw [dite_eq_left h]
  change (∑ i, entWeight (RCLike.ofReal (h.eigenvalues i))) = _
  simp [entWeight]

/-- Rectangular cyclic permutation of characteristic polynomials cancels
the zero eigenvalues. No normalization or full-rank assumptions are needed. -/
theorem pureEntropy : PureEntropy := by
  intro B E fB dB fE dE T
  have h := Matrix.charpoly_mul_comm' T Tᴴ
  have he : (Tᴴ * T).charpoly = (Tᵀ * (Tᵀ)ᴴ).charpoly := by
    rw [← Matrix.charpoly_transpose (Tᴴ * T)]
    simp [Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose]
  rw [he] at h
  rw [← roots_entropy _ (isHermitian_mul_conjTranspose_self T) (Fintype.card E),
      ← roots_entropy _ (isHermitian_mul_conjTranspose_self Tᵀ) (Fintype.card B), h]

omit [DecidableEq A] [DecidableEq D] in
/-- Dual expression for one sender's cut. The receiver-side coherent
information equals the conditional entropy of the reference at the environment. -/
theorem ci_eq_cond (V : A × D → Matrix B E ℂ)
    (ψ : Matrix R A ℂ) (φ : Matrix S D ℂ) :
    ci (fixSender V ψ) (reduced φ) =
      cond (through (imageUnits (fixSender (exchange V) φ)) (reduced ψ)) := by
  unfold ci cond
  rw [← dilate_receiver, ← dilate_environment, pureEntropy _ _ _, dilate_exchange, dilate_receiver]

/-- Concavity of conditional entropy (Lieb–Ruskai) on arbitrary paired
systems. -/
def ConditionalConcavity : Prop :=
  ∀ (R E : Type) [Fintype R] [DecidableEq R] [Fintype E] [DecidableEq E]
    (ρ σ : Matrix (R × E) (R × E) ℂ),
    ρ.PosSemidef → ρ.trace = 1 → σ.PosSemidef → σ.trace = 1 →
    ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      a * cond ρ + (1 - a) * cond σ ≤ cond ((a : ℂ) • ρ + ((1 - a : ℝ) : ℂ) • σ)

omit [DecidableEq B] [DecidableEq E] in
lemma through_trace (V : D → Matrix B E ℂ) (hv : Isometry V) (ρ : Matrix D D ℂ) :
    (through (imageUnits V) ρ).trace = ρ.trace := by
  unfold Isometry at hv
  simp only [through_apply, imageUnits, Matrix.trace_sum, Matrix.trace_smul, hv,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp [Matrix.trace]

omit [Fintype A] [Fintype D] [DecidableEq B] [DecidableEq E] in
lemma exchange_isometry (V : A × D → Matrix B E ℂ) (h : Isometry V) : Isometry (exchange V) := by
  rintro ⟨x,a⟩ ⟨y,b⟩
  have hh := h (a,x) (b,y)
  have he : (V (a,x))ᵀ * ((V (b,y))ᵀ)ᴴ = ((V (b,y))ᴴ * V (a,x))ᵀ := by simp [Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose]
  change ((V (a,x))ᵀ * ((V (b,y))ᵀ)ᴴ).trace = _
  rw [he, Matrix.trace_transpose, Matrix.trace_mul_comm]
  simpa only [Prod.mk.injEq, and_comm] using hh

/-- Concavity in the sender whose purification occurs in the induced
channel. Three purifications are arbitrary, provided their input reductions
have the indicated mixture relation. No degradability is needed here. -/
theorem fixed_sender_concave (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (ψ ψ' ψm : Matrix R A ℂ) (φ : Matrix S D ℂ)
    (hφ : (φ * φᴴ).trace = 1)
    (hψ : (reduced ψ).trace = 1) (hψ' : (reduced ψ').trace = 1)
    (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hm : reduced ψm = (a : ℂ) • reduced ψ + ((1 - a : ℝ) : ℂ) • reduced ψ') :
    a * ci (fixSender V ψ) (reduced φ) + (1 - a) * ci (fixSender V ψ') (reduced φ) ≤
        ci (fixSender V ψm) (reduced φ) := by
  let U := fixSender (exchange V) φ
  have hU : Isometry U := fixSender_isometry _ (exchange_isometry V hv) φ hφ
  have h1 := through_psd U (reduced ψ) (posSemidef_self_mul_conjTranspose _)
  have h2 := through_psd U (reduced ψ') (posSemidef_self_mul_conjTranspose _)
  have ht1 := (through_trace U hU _).trans hψ
  have ht2 := (through_trace U hU _).trans hψ'
  simp_rw [ci_eq_cond, hm, map_add, map_smul]
  exact conc S E _ _ h1 ht1 h2 ht2 a ha hb


/-- n-use dilation with one block alphabet per sender. -/
def jointPowers (I : Type) [Fintype I] (V : A × D → Matrix B E ℂ) :
    (I → A) × (I → D) → Matrix (I → B) (I → E) ℂ :=
  fun p => powers I V (fun i => (p.1 i, p.2 i))

def productAmplitude (φ : I → Matrix S D ℂ) : Matrix (I → S) (I → D) ℂ :=
  Matrix.of fun s d => ∏ i, φ i (s i) (d i)

def pairAxes (I S E : Type) : (I → S × E) ≃ ((I → S) × (I → E)) :=
  Equiv.arrowProdEquivProdArrow I (fun _ => S) (fun _ => E)

omit [Fintype D] [DecidableEq D] [DecidableEq S] in
lemma reduced_product (φ : I → Matrix S D ℂ) :
    reduced (productAmplitude φ) = tensor (fun i => reduced (φ i)) := by
  ext x y
  simp only [reduced, productAmplitude, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, tensor_apply, star_prod,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i s => φ i s (x i) * star (φ i s (y i)))).symm

omit [Fintype A] [Fintype D] [DecidableEq B] [DecidableEq E] in
lemma jointPowers_isometry (V : A × D → Matrix B E ℂ) (h : Isometry V) :
    Isometry (jointPowers I V) := by
  intro x y
  let e := (pairAxes I A D).symm
  have he := powers_isometry (I := I) V h (e x) (e y)
  simp only [e.injective.eq_iff] at he
  exact he

omit [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [DecidableEq B] [DecidableEq E] in
lemma jointPowers_degrades (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (h : Degrades V L) :
    Degrades (jointPowers I V) (powers I L) := by
  intro x y
  exact powers_degrades (I := I) V L h ((pairAxes I A D).symm x) ((pairAxes I A D).symm y)

omit [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype B]
  [DecidableEq B] [Fintype E] [DecidableEq E] [DecidableEq I] in
lemma jointPowers_exchange (V : A × D → Matrix B E ℂ) :
    exchange (jointPowers I V) = jointPowers I (exchange V) := by
  funext p
  ext e b
  rfl

omit [Fintype A] [DecidableEq A] [DecidableEq D] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S] in
/-- Contraction of independent local purifications commutes with the
memoryless dilation, up to the canonical grouping of reference systems. -/
lemma fixProduct_apply (V : D × A → Matrix E B ℂ) (φ : I → Matrix S D ℂ)
    (x : I → A) (u : (I → S) × (I → E)) (z : I → B) :
    fixSender (jointPowers I V) (productAmplitude φ) x u z =
      ∏ i, fixSender V (φ i) (x i) (u.1 i,u.2 i) (z i) := by
  simp only [fixSender, jointPowers, powers, productAmplitude, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i d => φ i (u.1 i) d * V (d,x i) (u.2 i) (z i))).symm

omit [DecidableEq A]
  [DecidableEq D] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S] in
lemma fixProduct_output (V : D × A → Matrix E B ℂ) (φ : I → Matrix S D ℂ)
    (ρ : Matrix (I → A) (I → A) ℂ) :
    through (imageUnits (fixSender (jointPowers I V) (productAmplitude φ))) ρ =
      Matrix.reindex (pairAxes I S E) (pairAxes I S E)
        (parallel (fun i => imageUnits (fixSender V (φ i))) ρ) := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, parallel, through_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensor_apply, imageUnits, Matrix.mul_apply,
    Matrix.conjTranspose_apply, ↓fixProduct_apply, star_prod, ← Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  exact (Fintype.prod_sum (fun i b => fixSender V (φ i) (x i) (u.1 i,u.2 i) b *
    star (fixSender V (φ i) (y i) (v.1 i,v.2 i) b))).symm

lemma entropy_reindex (e : B ≃ E) (M : Matrix B B ℂ) (h : M.PosSemidef) :
    entropy (Matrix.reindex e e M) = entropy M := by
  have hp : (Matrix.reindex e e M).PosSemidef := h.submatrix e.symm
  rw [← roots_entropy _ hp.isHermitian 0, Matrix.charpoly_reindex,
    roots_entropy _ h.isHermitian]

lemma blockCond_eq (M : Matrix (I → S × E) (I → S × E) ℂ)
    (h : M.PosSemidef) :
    cond (Matrix.reindex (pairAxes I S E) (pairAxes I S E) M) = blockCond M := by
  unfold cond blockCond
  rw [entropy_reindex _ _ h]
  rfl

omit [DecidableEq A] in
/-- The product sender's block coherent-information cut, evaluated with
the other sender's arbitrary purification, is the conditional entropy of
the output of the parallel complementary actions. -/
theorem ci_product_eq (V : A × D → Matrix B E ℂ)
    (ψ : Matrix R (I → A) ℂ) (φ : I → Matrix S D ℂ) :
    ci (fixSender (jointPowers I V) ψ) (reduced (productAmplitude φ)) =
    blockCond (parallel (fun i => imageUnits (fixSender (exchange V) (φ i))) (reduced ψ)) := by
  rw [ci_eq_cond, jointPowers_exchange, fixProduct_output]
  apply blockCond_eq
  exact parallel_psd _ _ (posSemidef_self_mul_conjTranspose _)

def splitSlot (t : I) (a₀ : A) (x : I → A) : Matrix A (I → A) ℂ :=
  Matrix.single (x t) (Function.update x t a₀) 1

lemma slot_as_channel (t : I) (a₀ : A) :
    slot t = through (imageUnits (splitSlot t a₀)) := by
  unfold slot
  congr 1
  funext x y
  have he : (∀ i ∈ univ.erase t, x i = y i) ↔
      Function.update x t a₀ = Function.update y t a₀ := by
    constructor
    · intro h
      funext i
      by_cases hi : i = t
      · simp [hi]
      · simpa [hi] using h i (by simp [hi])
    · intro h i hi
      simpa [(mem_erase.mp hi).1] using congrFun h i
  simp only [Finset.prod_boole, he]
  ext i j
  simp only [splitSlot, imageUnits, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, ite_and]
  by_cases hx : x t = i <;> by_cases hy : y t = j <;>
    simp [hx, hy, mul_ite, eq_comm]

lemma slot_psd [Nonempty A] (t : I) (ρ : Matrix (I → A) (I → A) ℂ)
    (hp : ρ.PosSemidef) : (slot t ρ).PosSemidef := by
  rw [slot_as_channel t (Classical.arbitrary A)]
  exact through_psd _ ρ hp

lemma slot_purification [Nonempty A] (ρ : Matrix (I → A) (I → A) ℂ)
    (hp : ρ.PosSemidef) (t : I) : ∃ ψ : Matrix A A ℂ, reduced ψ = slot t ρ := by
  obtain ⟨T,hT⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp (slot_psd t ρ hp).nonneg
  exact ⟨Tᵀ, by simp [reduced, hT, Matrix.star_eq_conjTranspose]⟩

theorem own_product_ci_le [Nonempty A] (ssa : StrongSubadditivity)
    (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (ψ : Matrix R (I → A) ℂ) (φ : I → Matrix S D ℂ)
    (hψ : (reduced ψ).trace = 1) (hφ : ∀ i, (φ i * (φ i)ᴴ).trace = 1)
    (ρ : Matrix (I → D) (I → D) ℂ) (hprod : ρ = tensor (fun i => reduced (φ i))) :
    ∃ u : I → Matrix A A ℂ, (∀ t, reduced (u t) = slot t (reduced ψ)) ∧
      ci (fixSender (jointPowers I V) ψ) ρ ≤
        ∑ t, ci (fixSender V (u t)) (reduced (φ t)) := by
  have hp : (reduced ψ).PosSemidef := posSemidef_self_mul_conjTranspose _
  choose u hu using slot_purification (reduced ψ) hp
  refine ⟨u, hu, ?_⟩
  rw [hprod, ← reduced_product, ci_product_eq]
  simp_rw [ci_eq_cond, hu]
  exact product_cond_le ssa _ (exchange_isometry V hv) φ hφ (reduced ψ) hp hψ

omit [DecidableEq D] [DecidableEq S] in
lemma reduced_trace (φ : Matrix S D ℂ) :
    (reduced φ).trace = (φ * φᴴ).trace := by
  unfold reduced
  have he : φᵀ * (φᵀ)ᴴ = (φᴴ * φ)ᵀ := by simp [Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose]
  rw [he, Matrix.trace_transpose, Matrix.trace_mul_comm]

lemma slot_trace (t : I) (ρ : Matrix (I → A) (I → A) ℂ) :
    (slot t ρ).trace = ρ.trace := by
  have hδ : ∀ x y : I → A,
      (∏ i ∈ univ.erase t, if x i = y i then (1 : ℂ) else 0) *
      (Matrix.single (x t) (y t) (1 : ℂ)).trace = if x = y then 1 else 0 := by
    intro x y
    have he : (∀ i ∈ univ.erase t, x i = y i) ∧ x t = y t ↔ x = y := by
      constructor
      · rintro ⟨h,ht⟩
        funext i
        by_cases hi : i = t
        · exact hi.symm ▸ ht
        · exact h i (by simp [hi])
      · rintro rfl
        simp
    simp only [Finset.prod_boole, ← he, ite_and]
    by_cases ht : x t = y t <;>
      simp [Matrix.trace, ht, eq_comm]
  simp only [slot, through_apply, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    hδ, mul_ite, mul_one, mul_zero]
  simp [Matrix.trace]

omit [DecidableEq S] in
lemma slot_tensor_normalized (t : I) (φ : I → Matrix S D ℂ)
    (hφ : ∀ i, (φ i * (φ i)ᴴ).trace = 1) :
    slot t (tensor (fun i => reduced (φ i))) = reduced (φ t) := by
  rw [slot_tensor]
  simp [reduced_trace, hφ]

theorem own_product_ci_marginal [Nonempty A] (ssa : StrongSubadditivity)
    (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (ψ : Matrix R (I → A) ℂ) (φ : I → Matrix S D ℂ)
    (hψ : (reduced ψ).trace = 1) (hφ : ∀ i, (φ i * (φ i)ᴴ).trace = 1)
    (ρ : Matrix (I → D) (I → D) ℂ) (hprod : ρ = tensor (fun i => reduced (φ i))) :
    ∃ u : I → Matrix A A ℂ, (∀ t, reduced (u t) = slot t (reduced ψ)) ∧
      (∀ t, (reduced (u t)).trace = 1) ∧
      ci (fixSender (jointPowers I V) ψ) ρ ≤ ∑ t, ci (fixSender V (u t)) (slot t ρ) := by
  obtain ⟨u, hu, h⟩ := own_product_ci_le ssa V hv ψ φ hψ hφ ρ hprod
  refine ⟨u, hu, fun t => by rw [hu, slot_trace, hψ], ?_⟩
  have hslot : ∀ t, slot t ρ = reduced (φ t) := fun t =>
    hprod.symm ▸ slot_tensor_normalized t φ hφ
  simp_rw [hslot]
  exact h


variable [DecidableEq G]

/-- Unitary dilation followed by no partial trace. -/
def embed (L : B → Matrix E G ℂ) (x : B) : Matrix (G × E) Unit ℂ :=
  Matrix.of fun p _ => L x p.2 p.1

def columns (L : B → Matrix E G ℂ) : Matrix (G × E) B ℂ :=
  Matrix.of fun p b => L b p.2 p.1

omit [Fintype B] [DecidableEq E] [DecidableEq G] in
lemma columns_iso (L : B → Matrix E G ℂ) (h : Isometry L) :
    (columns L)ᴴ * columns L = 1 := by
  ext i j
  have hh := h j i
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at hh
  simp only [columns, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_comm]
  simpa only [mul_comm, eq_comm] using hh

omit [Fintype B] [DecidableEq E] [DecidableEq G] in
lemma embed_iso (L : B → Matrix E G ℂ) (h : Isometry L) : Isometry (embed L) := by
  intro x y
  have hh := h x y
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at hh
  simp only [embed, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Finset.sum_comm]
  exact hh

omit [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
lemma embed_action (L : B → Matrix E G ℂ) (ρ : Matrix B B ℂ) :
    through (imageUnits (embed L)) ρ = columns L * ρ * (columns L)ᴴ := by
  rw [through_kraus, Fintype.sum_unique]
  rfl

omit [DecidableEq B] [Fintype E] [DecidableEq E] [DecidableEq G] in
lemma embed_drop (L : B → Matrix E G ℂ) (ρ : Matrix B B ℂ) :
    forgetR (through (imageUnits (embed L)) ρ) = through (imageUnits L) ρ := by
  ext i j
  simp only [forgetR, through_apply, imageUnits, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    embed, Fintype.sum_unique, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma entropy_embed (L : B → Matrix E G ℂ) (h : Isometry L)
    (ρ : Matrix B B ℂ) (hp : ρ.PosSemidef) :
    entropy (through (imageUnits (embed L)) ρ) = entropy ρ := by
  rw [embed_action]
  have hc := Matrix.charpoly_mul_comm' (columns L * ρ) (columns L)ᴴ
  rw [← Matrix.mul_assoc _ _ ρ, columns_iso L h, Matrix.one_mul] at hc
  rw [← roots_entropy _ (hp.mul_mul_conjTranspose_same _).isHermitian (Fintype.card B),
      ← roots_entropy _ hp.isHermitian (Fintype.card (G × E)), hc]

lemma embed_cond (L : B → Matrix E G ℂ) (h : Isometry L)
    (ρ : Matrix B B ℂ) (hp : ρ.PosSemidef) :
    cond (through (imageUnits (embed L)) ρ) =
      entropy ρ - entropy (through (imageUnits L) ρ) := by
  unfold cond
  rw [entropy_embed L h ρ hp, embed_drop]

omit [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
lemma embed_parallel (L : B → Matrix E G ℂ) (ρ : Matrix (I → B) (I → B) ℂ) :
    Matrix.reindex (pairAxes I G E) (pairAxes I G E)
      (parallel (fun _ => imageUnits (embed L)) ρ) =
    through (imageUnits (embed (powers I L))) ρ := by
  ext u v
  simp only [parallel, through_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, imageUnits, tensor_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, embed, Matrix.of_apply, powers,
    Fintype.sum_unique, star_prod, ← Finset.prod_mul_distrib]
  rfl

theorem entropy_difference_subadditive [Nonempty B] (ssa : StrongSubadditivity)
    (L : B → Matrix E G ℂ) (h : Isometry L)
    (ρ : Matrix (I → B) (I → B) ℂ) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    entropy ρ - entropy (through (imageUnits (powers I L)) ρ) ≤
      ∑ t, (entropy (slot t ρ) - entropy (through (imageUnits L) (slot t ρ))) := by
  have hb := parallel_cond_le ssa (fun _ : I => embed L) (fun _ => embed_iso L h) ρ hp ht
  have hblock := blockCond_eq _ (parallel_psd (fun _ : I => embed L) ρ hp)
  rw [embed_parallel, embed_cond _ (powers_isometry L h) _ hp] at hblock
  rw [hblock]
  simp_rw [fun t => embed_cond L h _ (slot_psd t ρ hp)] at hb
  exact hb

theorem ci_subadditive [Nonempty B] (ssa : StrongSubadditivity)
    (V : D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (ρ : Matrix (I → D) (I → D) ℂ) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ci (powers I V) ρ ≤ ∑ t, ci V (slot t ρ) := by
  let U := powers I V
  have hpos := through_psd U ρ hp
  have htr := (through_trace U (powers_isometry V hv) ρ).trans ht
  have hslot : ∀ t, slot t (through (imageUnits U) ρ) =
      through (imageUnits V) (slot t ρ) := by
    intro t
    have hu : imageUnits U = fun x y => tensor (fun i => imageUnits V (x i) (y i)) :=
      funext fun x => funext fun y => powers_image V x y
    rw [hu]
    exact slot_parallel t (fun _ => imageUnits V) (fun _ => hv) ρ
  have h := entropy_difference_subadditive ssa L hl _ hpos htr
  have hh := (powers_degrades (I := I) V L hd).action ρ
  simp_rw [hslot, hd.action] at h
  change through (imageUnits (powers I L)) (through (imageUnits U) ρ) = _ at hh
  rw [hh] at h
  exact h

/-- Regard the retained reference as another discarded output. -/
def traceRef (W : D → Matrix (R × B) E ℂ) (x : D) : Matrix B (R × E) ℂ :=
  Matrix.of fun b p => W x (p.1,b) p.2

omit [Fintype D] [DecidableEq D] [DecidableEq R] [Fintype B] [DecidableEq B] [DecidableEq E] in
lemma image_traceRef (W : D → Matrix (R × B) E ℂ) (x y : D) :
    imageUnits (traceRef W) x y = forgetR (imageUnits W x y) := by
  ext i j
  simp only [traceRef, imageUnits, forgetR, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]

omit [Fintype D] [DecidableEq R] [DecidableEq B] [DecidableEq E] in
lemma traceRef_isometry (W : D → Matrix (R × B) E ℂ) (h : Isometry W) :
    Isometry (traceRef W) := by
  intro x y
  change (imageUnits (traceRef W) x y).trace = _
  rw [image_traceRef]
  have hh : (imageUnits W x y).trace = _ := h x y
  rw [← hh]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, forgetR, Matrix.of_apply]
  exact Finset.sum_comm

omit [DecidableEq D] [DecidableEq R] [Fintype B] [DecidableEq B] [DecidableEq E] in
lemma traceRef_output (W : D → Matrix (R × B) E ℂ) (ρ : Matrix D D ℂ) :
    through (imageUnits (traceRef W)) ρ = forgetR (through (imageUnits W) ρ) := by
  ext i j
  simp only [through_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, image_traceRef,
    forgetR, Matrix.of_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq D] [DecidableEq R] [Fintype B] [DecidableEq B] [DecidableEq E] in
lemma traceRef_block (W : I → D → Matrix (R × B) E ℂ)
    (ρ : Matrix (I → D) (I → D) ℂ) :
    parallel (fun t => imageUnits (traceRef (W t))) ρ =
      forgetAllR (parallel (fun t => imageUnits (W t)) ρ) := by
  ext i j
  simp only [parallel, through_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    image_traceRef, forgetAllR, forgetR, Matrix.of_apply, tensor_apply, Fintype.prod_sum,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq A] [DecidableEq D] [DecidableEq G] in
lemma induced_ci_split (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hd : Degrades V L) (ψ : Matrix R A ℂ) (ρ : Matrix D D ℂ) :
    let σ := through (imageUnits (fixSender V ψ)) ρ
    ci (fixSender V ψ) ρ = cond σ +
      (entropy (forgetR σ) - entropy (through (imageUnits L) (forgetR σ))) := by
  dsimp only [ci, cond]
  rw [← (fixSender_degrades V L hd ψ).action ρ, discardThen_action]
  ring

omit [DecidableEq G] [DecidableEq A] [DecidableEq D] in
lemma induced_ci_block_split (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hd : Degrades V L) (ψ : I → Matrix R A ℂ) (ρ : Matrix (I → D) (I → D) ℂ)
    (hp : ρ.PosSemidef) :
    let σ := parallel (fun i => imageUnits (fixSender V (ψ i))) ρ
    ci (fixSender (jointPowers I V) (productAmplitude ψ)) ρ = blockCond σ +
      (entropy (forgetAllR σ) - entropy (through (imageUnits (powers I L)) (forgetAllR σ))) := by
  rw [induced_ci_split _ _ (jointPowers_degrades V L hd)]
  dsimp only
  rw [fixProduct_output, blockCond_eq _ (parallel_psd _ ρ hp)]
  rfl

theorem other_product_ci_le [Nonempty B] (ssa : StrongSubadditivity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (ψ : I → Matrix R A ℂ) (hψ : ∀ t, (ψ t * (ψ t)ᴴ).trace = 1)
    (ρ : Matrix (I → D) (I → D) ℂ) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ci (fixSender (jointPowers I V) (productAmplitude ψ)) ρ ≤
      ∑ t, ci (fixSender V (ψ t)) (slot t ρ) := by
  let W := fun t => fixSender V (ψ t)
  let K := fun t => imageUnits (traceRef (W t))
  have hk : ∀ i x y, (K i x y).trace = if x = y then 1 else 0 :=
    fun i => traceRef_isometry _ (fixSender_isometry V hv _ (hψ i))
  have hpos := parallel_psd (fun i => traceRef (W i)) ρ hp
  have htr := (parallel_trace K hk ρ).trans ht
  have hsum := entropy_difference_subadditive ssa L hl (parallel K ρ) hpos htr
  simp_rw [fun t => slot_parallel t K hk ρ] at hsum
  unfold K at hsum
  simp_rw [traceRef_block, traceRef_output] at hsum
  rw [induced_ci_block_split V L hd ψ ρ hp]
  simp_rw [induced_ci_split V L hd]
  rw [Finset.sum_add_distrib]
  exact add_le_add (product_cond_le ssa V hv ψ hψ ρ hp ht) hsum

/-- Every positive input has a purification with reference dimension equal
to the input dimension. -/
lemma hasPurification (ρ : Matrix D D ℂ) (hp : ρ.PosSemidef) :
    ∃ φ : Matrix D D ℂ, reduced φ = ρ := by
  obtain ⟨T,hT⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hp.nonneg
  exact ⟨Tᵀ, by simp [reduced, hT, Matrix.star_eq_conjTranspose]⟩

def purification (ρ : Matrix D D ℂ) : Matrix D D ℂ := by
  classical
  exact if hp : ρ.PosSemidef then (hasPurification ρ hp).choose else 0

lemma reduced_purification (ρ : Matrix D D ℂ) (hp : ρ.PosSemidef) :
    reduced (purification ρ) = ρ := by
  unfold purification
  rw [dite_eq_left hp]
  exact (hasPurification ρ hp).choose_spec

/-- The free sender's coherent information for a fixed density of the
other sender. -/
def individual (V : A × D → Matrix B E ℂ) (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) : ℝ :=
  ci (fixSender V (purification ρ)) σ

lemma individual_eq (V : A × D → Matrix B E ℂ) (ψ : Matrix R A ℂ)
    (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) (hρ : reduced ψ = ρ) (hp : σ.PosSemidef) :
    individual V ρ σ = ci (fixSender V ψ) σ := by
  have hp' : ρ.PosSemidef := by rw [← hρ]; exact posSemidef_self_mul_conjTranspose _
  obtain ⟨φ,rfl⟩ := hasPurification σ hp
  unfold individual
  rw [ci_eq_cond, ci_eq_cond, hρ, reduced_purification _ hp']

theorem own_density_product [Nonempty A] [Nonempty D] (ssa : StrongSubadditivity)
    (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (ρ : Matrix (I → A) (I → A) ℂ) (σ : Matrix (I → D) (I → D) ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hq : σ.PosSemidef) (hu : σ.trace = 1)
    (hprod : σ = tensor (fun i => slot i σ)) :
    individual (jointPowers I V) ρ σ ≤ ∑ t, individual V (slot t ρ) (slot t σ) := by
  let φ := fun t => purification (slot t σ)
  have hφ : ∀ t, reduced (φ t) = slot t σ :=
    fun t => reduced_purification _ (slot_psd t _ hq)
  have hn : ∀ t, (φ t * (φ t)ᴴ).trace = 1 := by
    intro t
    rw [← reduced_trace, hφ, slot_trace, hu]
  have he : σ = tensor (fun i => reduced (φ i)) := by simp_rw [hφ]; exact hprod
  have hf := reduced_purification ρ hp
  obtain ⟨u, hU, _, h⟩ := own_product_ci_marginal ssa V hv (purification ρ) φ
    (by rw [hf, ht]) hn σ he
  rw [hf] at hU
  simp_rw [fun t => individual_eq V (u t) _ _ (hU t) (slot_psd t σ hq)]
  exact h

theorem other_density_product [Nonempty A] [Nonempty D] [Nonempty B]
    (ssa : StrongSubadditivity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (ρ : Matrix (I → A) (I → A) ℂ) (σ : Matrix (I → D) (I → D) ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hq : σ.PosSemidef) (hu : σ.trace = 1)
    (hprod : ρ = tensor (fun i => slot i ρ)) :
    individual (jointPowers I V) ρ σ ≤ ∑ t, individual V (slot t ρ) (slot t σ) := by
  let ψ := fun t => purification (slot t ρ)
  have hψ : ∀ t, reduced (ψ t) = slot t ρ := fun t => reduced_purification _ (slot_psd t _ hp)
  have hn : ∀ t, (ψ t * (ψ t)ᴴ).trace = 1 := by
    intro t
    rw [← reduced_trace, hψ, slot_trace, ht]
  have he : reduced (productAmplitude ψ) = ρ := by
    rw [reduced_product]
    simp_rw [hψ]
    exact hprod.symm
  rw [individual_eq _ _ _ _ he hq]
  exact other_product_ci_le ssa V L hv hl hd ψ hn σ hq hu

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel
