import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Roof

/-!
# LOCC protocols: effective Kraus operators and the largest Schmidt weight
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc
namespace Locc

variable {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']

theorem sum_leaf_done {β : Type} [AddCommMonoid β]
    (f : (Locc.done : Locc A' B' A' B').Leaf → β) : ∑ l, f l = f () := by
  have : (leafFintype (Locc.done : Locc A' B' A' B')) = (inferInstanceAs (Fintype Unit)) :=
    Subsingleton.elim _ _
  rw [this]
  exact Fintype.sum_unique (ι := Unit) f

section
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {m : ℕ}
  {X : Fin m → Type} [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]

theorem sum_leaf_alice {β : Type} [AddCommMonoid β] (K : ∀ k, Matrix (X k) A ℂ)
    (hK : ∑ k, (K k)ᴴ * K k = 1) (next : ∀ k, Locc A' B' (X k) B)
    (f : (Locc.alice m X K hK next).Leaf → β) :
    ∑ l, f l = ∑ k, ∑ l : (next k).Leaf, f ⟨k, l⟩ := by
  have : leafFintype (Locc.alice m X K hK next) =
      (@Sigma.instFintype (Fin m) (fun k => (next k).Leaf) (fun k => leafFintype (next k)) _) :=
    Subsingleton.elim _ _
  rw [this]
  exact Fintype.sum_sigma (α := fun k => (next k).Leaf) f

theorem sum_leaf_bob {β : Type} [AddCommMonoid β] (K : ∀ k, Matrix (X k) B ℂ)
    (hK : ∑ k, (K k)ᴴ * K k = 1) (next : ∀ k, Locc A' B' A (X k))
    (f : (Locc.bob m X K hK next).Leaf → β) :
    ∑ l, f l = ∑ k, ∑ l : (next k).Leaf, f ⟨k, l⟩ := by
  have : leafFintype (Locc.bob m X K hK next) =
      (@Sigma.instFintype (Fin m) (fun k => (next k).Leaf) (fun k => leafFintype (next k)) _) :=
    Subsingleton.elim _ _
  rw [this]
  exact Fintype.sum_sigma (α := fun k => (next k).Leaf) f

end

/-- **Monotonicity.** Along any LOCC protocol the largest squared Schmidt coefficient does not
decrease on average, for unnormalized branches. The row index may carry a reference. -/
theorem lamMax_le_sum {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Locc A' B' A B) {R : Type} [Fintype R] [DecidableEq R] (M : Matrix (R × A) B ℂ) :
    lamMax M ≤ ∑ l, lamMax (((1 : Matrix R R ℂ) ⊗ₖ P.opA l) * M * (P.opB l)ᵀ) := by
  induction P with
  | done =>
    rw [sum_leaf_done]
    simp [opA, opB]
  | alice m X K hK next ih =>
    rw [sum_leaf_alice]
    have hK' : ∑ k, ((1 : Matrix R R ℂ) ⊗ₖ K k)ᴴ * ((1 : Matrix R R ℂ) ⊗ₖ K k) = 1 := by
      simp_rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one, Matrix.one_mul]
      rw [← Matrix.one_kronecker_one, ← hK]
      ext p q
      simp [Matrix.sum_apply, Finset.mul_sum]
    refine (lamMax_le_sum_left _ hK' M).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (ih k _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
    simp only [opA, opB]
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  | bob m X K hK next ih =>
    rw [sum_leaf_bob]
    refine (lamMax_le_sum_right K hK M).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (ih k _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
    simp only [opA, opB]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- The branches of a protocol preserve total weight. -/
theorem sum_hs {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Locc A' B' A B) {R : Type} [Fintype R] [DecidableEq R] (M : Matrix (R × A) B ℂ) :
    ∑ l, hs (((1 : Matrix R R ℂ) ⊗ₖ P.opA l) * M * (P.opB l)ᵀ) = hs M := by
  induction P with
  | done =>
    rw [sum_leaf_done]
    simp [opA, opB]
  | alice m X K hK next ih =>
    rw [sum_leaf_alice]
    have hK' : ∑ k, ((1 : Matrix R R ℂ) ⊗ₖ K k)ᴴ * ((1 : Matrix R R ℂ) ⊗ₖ K k) = 1 := by
      simp_rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one, Matrix.one_mul]
      rw [← Matrix.one_kronecker_one, ← hK]
      ext p q
      simp [Matrix.sum_apply, Finset.mul_sum]
    rw [← sum_hs_mul _ hK' M]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ih k]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [opA, opB]
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  | bob m X K hK next ih =>
    rw [sum_leaf_bob]
    rw [← sum_hs_mul_right K hK M]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ih k]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [opA, opB]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-! ### Effective Kraus operators of a simulator with a pure resource -/

section eff
variable {A D A₀ B₀ R : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype A₀] [DecidableEq A₀] [Fintype B₀] [DecidableEq B₀] [Fintype R] [DecidableEq R]

/-- The Kraus operator on the input implemented by a record of the protocol, given the resource
vector `Φ`. -/
def eff (P : Locc Unit D (A × A₀) B₀) (Φ : Matrix A₀ B₀ ℂ) (l : P.Leaf) : Matrix D A ℂ :=
  Matrix.of fun d a => ∑ a', ∑ b', P.opA l () (a, a') * Φ a' b' * P.opB l d b'

/-- Coefficient matrix of `X_{RA} ⊗ Φ_{A₀B₀}` across `(R A A₀) : B₀`. -/
def joint (X : Matrix R A ℂ) (Φ : Matrix A₀ B₀ ℂ) : Matrix (R × (A × A₀)) B₀ ℂ :=
  Matrix.of fun p b => X p.1 p.2.1 * Φ p.2.2 b

theorem branch_eq (P : Locc Unit D (A × A₀) B₀) (X : Matrix R A ℂ) (Φ : Matrix A₀ B₀ ℂ)
    (l : P.Leaf) :
    ((1 : Matrix R R ℂ) ⊗ₖ P.opA l) * joint X Φ * (P.opB l)ᵀ =
      (X * (P.eff Φ l)ᵀ).submatrix (fun p : R × Unit => p.1) id := by
  ext ⟨r, u⟩ d
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, joint, eff,
    Matrix.of_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => ?_
  cases u; ring

theorem hs_submatrix_unit (Y : Matrix R D ℂ) :
    hs (Y.submatrix (fun p : R × Unit => p.1) id) = hs Y := by
  simp [hs, Fintype.sum_prod_type]

theorem lamMax_submatrix_unit (Y : Matrix R D ℂ) :
    lamMax (Y.submatrix (fun p : R × Unit => p.1) id) = lamMax Y := by
  have h : ∀ x : D → ℂ, hv (Y.submatrix (fun p : R × Unit => p.1) id *ᵥ x) = hv (Y *ᵥ x) := by
    intro x; simp [hv, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
  exact le_antisymm (lamMax_le (lamMax_nonneg _) fun x => by rw [h]; exact hv_mulVec_le _ _)
    (lamMax_le (lamMax_nonneg _) fun x => by rw [← h]; exact hv_mulVec_le _ _)

theorem hs_joint (X : Matrix R A ℂ) (Φ : Matrix A₀ B₀ ℂ) : hs (joint X Φ) = hs X * hs Φ := by
  have h : ∀ r a, ∑ x : A₀, ∑ b, ‖X r a * Φ x b‖ ^ 2 = ‖X r a‖ ^ 2 * hs Φ := fun r a => by
    simp only [hs, norm_mul, mul_pow, Finset.mul_sum]
  simp only [hs, joint, Matrix.of_apply, Fintype.sum_prod_type] at h ⊢
  simp only [h, Finset.sum_mul]

theorem lamMax_joint (X : Matrix R A ℂ) (Φ : Matrix A₀ B₀ ℂ) :
    lamMax (joint X Φ) = hs X * lamMax Φ := by
  have h : ∀ x : B₀ → ℂ, hv (joint X Φ *ᵥ x) = hs X * hv (Φ *ᵥ x) := by
    intro x
    have : ∀ p, (joint X Φ *ᵥ x) p = X p.1 p.2.1 * (Φ *ᵥ x) p.2.2 := fun p => by
      simp [Matrix.mulVec, dotProduct, joint, Finset.mul_sum, mul_assoc]
    have h2 : ∀ r a, ∑ c : A₀, ‖X r a * (Φ *ᵥ x) c‖ ^ 2 = ‖X r a‖ ^ 2 * hv (Φ *ᵥ x) :=
      fun r a => by simp only [hv, norm_mul, mul_pow, Finset.mul_sum]
    simp only [hv, this, hs, Fintype.sum_prod_type] at h2 ⊢
    simp only [h2, Finset.sum_mul]
  refine le_antisymm (lamMax_le (mul_nonneg (hs_nonneg _) (lamMax_nonneg _)) fun x => ?_) ?_
  · rw [h, mul_assoc]; exact mul_le_mul_of_nonneg_left (hv_mulVec_le _ _) (hs_nonneg _)
  · rcases (hs_nonneg X).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact lamMax_nonneg _
    · rw [← le_div_iff₀' h0]
      refine lamMax_le (div_nonneg (lamMax_nonneg _) h0.le) fun x => ?_
      rw [div_mul_eq_mul_div, le_div_iff₀' h0, ← h]
      exact hv_mulVec_le _ _

/-- The simulated map in terms of effective Kraus operators. -/
theorem app_withResource (P : Locc Unit D (A × A₀) B₀) (Φ : Matrix A₀ B₀ ℂ) (σ : Matrix A A ℂ)
    (d d' : D) : P.app (withResource σ (proj Φ)) ((), d) ((), d') =
      (∑ l, P.eff Φ l * σ * (P.eff Φ l)ᴴ) d d' := by
  simp only [app, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  have inner : ∀ (c : A) (c₀ : A₀) (e₀ : B₀),
      ∑ p : (A × A₀) × B₀, (P.opA l ⊗ₖ P.opB l) ((), d) p *
        withResource σ (proj Φ) p ((c, c₀), e₀) =
      (∑ a, P.eff Φ l d a * σ a c) * star (Φ c₀ e₀) := fun c c₀ e₀ => by
    simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, withResource, proj,
      Matrix.of_apply, eff, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp only [eff, Matrix.of_apply, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun e₀ _ => ?_
  rw [Matrix.mul_apply, inner, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  simp only [eff, Matrix.of_apply, star_mul']
  ring

theorem simulates_iff (P : Locc Unit D (A × A₀) B₀) (Φ : Matrix A₀ B₀ ℂ) (N : Chan A D) :
    Simulates P (proj Φ) N ↔ SameFam N.K (P.eff Φ) := by
  rw [sameFam_iff]
  constructor
  · intro h σ
    ext d d'
    rw [← app_withResource, h σ d d']; rfl
  · intro h σ d d'
    rw [app_withResource, ← h σ]; rfl

/-- **Converse.** If `P` simulates `N` from the pure resource `Φ`, then every pure input leads to
an ensemble whose average largest Schmidt weight is at least that of `Φ`. -/
theorem lamMax_le_sum_eff (P : Locc Unit D (A × A₀) B₀) (Φ : Matrix A₀ B₀ ℂ) (X : Matrix R A ℂ) :
    hs X * lamMax Φ ≤ ∑ l, lamMax (X * (P.eff Φ l)ᵀ) := by
  have h := P.lamMax_le_sum (joint X Φ)
  rw [lamMax_joint] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
  rw [branch_eq, lamMax_submatrix_unit]

theorem sum_hs_eff (P : Locc Unit D (A × A₀) B₀) (Φ : Matrix A₀ B₀ ℂ) (X : Matrix R A ℂ) :
    ∑ l, hs (X * (P.eff Φ l)ᵀ) = hs X * hs Φ := by
  have h := P.sum_hs (joint X Φ)
  rw [hs_joint] at h
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => by rw [branch_eq, hs_submatrix_unit]

end eff
end Locc
end InfoTheory.PaperProofs.QubitLocc
