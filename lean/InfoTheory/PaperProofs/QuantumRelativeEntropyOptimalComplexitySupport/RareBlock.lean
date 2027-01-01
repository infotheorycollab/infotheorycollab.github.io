import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Ambient
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Toss
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Allocation

/-! Operational rare-block copy and query reductions (Theorem 6(c)), plus
reusable POVM pullback primitives (contraction, subsampling, median boosting,
and simulator-to-POVM pullback) shared with Theorem 6(b). -/
noncomputable section
open Matrix Finset Real MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.RareBlock
open Recovery (Op Hist power uniform GroupE)
open Product Toss Spectral Hinge Lobatto Fresh Adaptive Simulate Observation Program
attribute [local instance] Recovery.compact_unitaries Recovery.group_measurable Recovery.group_borel

section Primitives
variable {D D₀ A B H ι : Type} [Fintype D] [DecidableEq D] [Fintype D₀] [DecidableEq D₀]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype H] [DecidableEq H] [Fintype ι] [DecidableEq ι]

omit [DecidableEq A] [DecidableEq B] in
lemma trace_submatrix_mul (e : A ≃ B) (M N : Op B) :
    (M.submatrix e e * N.submatrix e e).trace = (M * N).trace := by
  have hmul : M.submatrix e e * N.submatrix e e = (M * N).submatrix e e := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e (fun z => M (e x) z * N z (e y))
  rw [hmul, Matrix.trace, Matrix.trace]
  exact Equiv.sum_comp e (fun z => (M * N) z z)

/-- Partial trace contraction of a fixed state `S` on the left tensor factor:
given `M : Op (A × B)` and `S : Op A` (`S ≥ 0`, `Tr S = 1`), returns an effect
`contractLeft S M : Op B` satisfying `Tr(contractLeft S M * T) = Tr(M * (S ⊗ T))`. -/
def contractLeft (S : Op A) (M : Op (A × B)) : Op B :=
  Matrix.of fun b₁ b₂ => ∑ a₁, ∑ a₂, M (a₁, b₁) (a₂, b₂) * S a₂ a₁

lemma contractLeft_eq_kraus {S : Op A} (hS : S.PosSemidef) (M : Op (A × B)) :
    let R := CFC.sqrt S
    let E (j : A) : Matrix (A × B) B ℂ := Matrix.of fun ab b => if ab.2 = b then R ab.1 j else 0
    contractLeft S M = ∑ j, (E j)ᴴ * M * E j := by
  intro R E
  have hR : R * Rᴴ = S := by
    have hs : Rᴴ = R := (CFC.sqrt_nonneg S).isSelfAdjoint.star_eq
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self S hS.nonneg
  ext b₁ b₂
  simp only [contractLeft, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, E]
  have h1 : (∑ a₁ : A, ∑ a₂ : A, M (a₁, b₁) (a₂, b₂) * S a₂ a₁) =
      ∑ j : A, ∑ a₂ : A, ∑ a₁ : A, star (R a₁ j) * M (a₁, b₁) (a₂, b₂) * R a₂ j := by
    have hS' : ∀ a₂ a₁, S a₂ a₁ = ∑ j : A, R a₂ j * star (R a₁ j) := by
      intro a₂ a₁
      have := congrFun (congrFun hR a₂) a₁
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this.symm
    simp_rw [hS', Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ a₂ : A, ∑ j : A, ∑ a₁ : A, M (a₁, b₁) (a₂, b₂) * (R a₂ j * star (R a₁ j))
    · refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a₂ _ =>
      Finset.sum_congr rfl fun a₁ _ => by ring
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma contractLeft_pos {S : Op A} (hS : S.PosSemidef) {M : Op (A × B)} (hM : M.PosSemidef) :
    (contractLeft S M).PosSemidef := by
  rw [contractLeft_eq_kraus hS]
  exact Matrix.posSemidef_sum univ fun j _ => hM.conjTranspose_mul_mul_same _

omit [Fintype B] in
lemma contractLeft_one {S : Op A} (hS : S.trace = 1) :
    contractLeft S (1 : Op (A × B)) = 1 := by
  ext b₁ b₂
  simp only [contractLeft, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hb : b₁ = b₂
  · subst hb
    simp only [and_true, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simpa [Matrix.trace, Matrix.diag_apply] using hS
  · simp [hb]

omit [Fintype B] [DecidableEq B] [DecidableEq A] [DecidableEq ι] in
lemma contractLeft_sum (S : Op A) (M : ι → Op (A × B)) :
    contractLeft S (∑ i, M i) = ∑ i, contractLeft S (M i) := by
  ext b₁ b₂
  simp only [contractLeft, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]
  trans ∑ a₁ : A, ∑ i : ι, ∑ a₂ : A, M i (a₁, b₁) (a₂, b₂) * S a₂ a₁
  · exact Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
  exact Finset.sum_comm

omit [DecidableEq A] [DecidableEq B] in
lemma contractLeft_eval (S : Op A) (M : Op (A × B)) (T : Op B) :
    (contractLeft S M * T).trace = (M * (S ⊗ₖ T)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, contractLeft, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul]
  trans ∑ b₁ : B, ∑ a₁ : A, ∑ b₂ : B, ∑ a₂ : A, M (a₁, b₁) (a₂, b₂) * S a₂ a₁ * T b₂ b₁
  · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => by ring

/-- Contract out the first component of `n` interleaved pairs `(A, B)` when `A` is fixed. -/
def pairEquiv (n : ℕ) (D : Type) : Hist n (D × D) ≃ Hist n D × Hist n D where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def contractFirst {n : ℕ} (S : Op D) (M : Op (Hist n (D × D))) : Op (Hist n D) :=
  contractLeft (power n S) (M.submatrix (pairEquiv n D).symm (pairEquiv n D).symm)

lemma contractFirst_pos {n : ℕ} {S : Op D} (hS : S.PosSemidef) {M : Op (Hist n (D × D))}
    (hM : M.PosSemidef) : (contractFirst S M).PosSemidef :=
  contractLeft_pos (power_pos hS n) (hM.submatrix _)

lemma contractFirst_one {n : ℕ} {S : Op D} (hS : S.trace = 1) :
    contractFirst S (1 : Op (Hist n (D × D))) = 1 := by
  have h1 : (1 : Op (Hist n (D × D))).submatrix (pairEquiv n D).symm (pairEquiv n D).symm = 1 := by
    ext x y; simp [Matrix.one_apply]
  have htr : (power n S).trace = 1 := by
    change (tensor (H := fun _ : Fin n => D) (fun _ => S)).trace = 1
    rw [tensor_trace]
    simp [hS]
  rw [contractFirst, h1]
  exact contractLeft_one htr

omit [DecidableEq D] [DecidableEq ι] in
lemma contractFirst_sum {n : ℕ} (S : Op D) (M : ι → Op (Hist n (D × D))) :
    contractFirst S (∑ i, M i) = ∑ i, contractFirst S (M i) := by
  have h : (∑ i, M i).submatrix (pairEquiv n D).symm (pairEquiv n D).symm =
      ∑ i, (M i).submatrix (pairEquiv n D).symm (pairEquiv n D).symm := by
    ext x y; simp
  rw [contractFirst, h, contractLeft_sum]
  rfl

omit [DecidableEq D] in
lemma contractFirst_eval {n : ℕ} (S T : Op D) (M : Op (Hist n (D × D))) :
    (contractFirst S M * power n T).trace = (M * power n (S ⊗ₖ T)).trace := by
  rw [contractFirst, contractLeft_eval]
  have hkr : (power n S ⊗ₖ power n T) =
      (power n (S ⊗ₖ T)).submatrix (pairEquiv n D).symm (pairEquiv n D).symm := by
    ext x y
    simp only [power, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.of_apply,
      pairEquiv, Equiv.coe_fn_symm_mk, Finset.prod_mul_distrib]
  rw [hkr]
  exact trace_submatrix_mul (pairEquiv n D).symm M (power n (S ⊗ₖ T))

/-- Pull back an effect `M` on `Hist j D` to `Hist m D` (for `j ≤ m`) by discarding
the last `m - j` copies. -/
def discardTail {j m : ℕ} (h : j ≤ m) (M : Op (Hist j D)) : Op (Hist m D) :=
  Matrix.of fun x y =>
    M (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩) (fun i => y ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩) *
    ∏ i : {k : Fin m // j ≤ k.1}, if x i.1 = y i.1 then 1 else 0

def discardTailEquiv {j m : ℕ} (h : j ≤ m) (D : Type) :
    Hist m D ≃ Hist j D × ({k : Fin m // j ≤ k.1} → D) where
  toFun x := (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩, fun i => x i.1)
  invFun p k := if hk : k.1 < j then p.1 ⟨k.1, hk⟩ else p.2 ⟨k, Nat.le_of_not_lt hk⟩
  left_inv x := by ext k; dsimp; split_ifs <;> rfl
  right_inv p := by
    ext i
    · simp [i.2]
    · simp [Nat.not_lt.mpr i.2]

omit [Fintype D] in
lemma discardTail_eq_kronecker {j m : ℕ} (h : j ≤ m) (M : Op (Hist j D)) :
    discardTail h M = (M ⊗ₖ (1 : Op ({k : Fin m // j ≤ k.1} → D))).submatrix
      (discardTailEquiv h D) (discardTailEquiv h D) := by
  ext x y
  simp only [discardTail, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  change _ * _ = _ * if (fun i : {k : Fin m // j ≤ k.1} => x i.1) = fun i => y i.1 then 1 else 0
  congr 1
  by_cases he : (fun i : {k : Fin m // j ≤ k.1} => x i.1) = fun i => y i.1
  · simp only [he, ↓reduceIte]
    exact Finset.prod_eq_one fun i _ => by simp [congrFun he i]
  · simp only [he, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

omit [Fintype D] in
lemma discardTail_pos {j m : ℕ} (h : j ≤ m) {M : Op (Hist j D)} (hM : M.PosSemidef) :
    (discardTail h M).PosSemidef := by
  rw [discardTail_eq_kronecker]
  exact (hM.kronecker Matrix.PosSemidef.one).submatrix _

omit [Fintype D] in
lemma discardTail_one {j m : ℕ} (h : j ≤ m) :
    discardTail h (1 : Op (Hist j D)) = 1 := by
  rw [discardTail_eq_kronecker, Matrix.one_kronecker_one]
  ext x y; simp [Matrix.one_apply]

omit [Fintype D] [DecidableEq ι] in
lemma discardTail_sum {j m : ℕ} (h : j ≤ m) (M : ι → Op (Hist j D)) :
    discardTail h (∑ i, M i) = ∑ i, discardTail h (M i) := by
  ext x y; simp [discardTail, Finset.sum_mul]

lemma discardTail_eval {j m : ℕ} (h : j ≤ m) (M : Op (Hist j D)) {T : Op D} (hT : T.trace = 1) :
    (discardTail h M * power m T).trace = (M * power j T).trace := by
  rw [discardTail_eq_kronecker]
  have hp : power m T =
      (power j T ⊗ₖ tensor (H := fun _ : {k : Fin m // j ≤ k.1} => D) (fun _ => T)).submatrix
        (discardTailEquiv h D) (discardTailEquiv h D) := by
    ext x y
    simp only [power, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, tensor]
    let e : Fin j ⊕ {k : Fin m // j ≤ k.1} ≃ Fin m :=
      { toFun := Sum.elim (fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩) Subtype.val
        invFun := fun k => if hk : k.1 < j then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k, Nat.le_of_not_lt hk⟩
        left_inv := fun s => by cases s with | inl i => simp [i.2] | inr i => simp [Nat.not_lt.mpr i.2]
        right_inv := fun k => by dsimp; split_ifs <;> rfl }
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    rfl
  rw [hp, trace_submatrix_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.trace_kronecker, tensor_trace]
  simp [hT]

/-- Pull back a branch `branch C (V * ω * Vᴴ) b` (with `used b ≤ K`) onto `Hist K D₀`. -/
def branchKraus {n : ℕ} (C : Op D) (V : Matrix D D₀ ℂ) (b : Mask n)
    (f : {i : Fin n // b i = false} → D) :
    Matrix (Hist n D) ({i : Fin n // b i = true} → D₀) ℂ :=
  let R := CFC.sqrt C
  Matrix.of fun x y =>
    (∏ i : {i : Fin n // b i = false}, R (x i.1) (f i)) *
    (∏ i : {i : Fin n // b i = true}, V (x i.1) (y i))

omit [Fintype D₀] in
lemma branchKraus_complete {n : ℕ} {C : Op D} (hC : C.PosSemidef) (hC' : C.trace = 1)
    {V : Matrix D D₀ ℂ} (hV : Vᴴ * V = 1) (b : Mask n) :
    ∑ f : {i : Fin n // b i = false} → D,
      (branchKraus C V b f)ᴴ * branchKraus C V b f = 1 := by
  let R := CFC.sqrt C
  have hR : Rᴴ * R = C := by
    have hs : Rᴴ = R := (CFC.sqrt_nonneg C).isSelfAdjoint.star_eq
    rw [hs]; exact CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hRtr : ∑ d : D, ∑ e : D, star (R d e) * R d e = 1 := by
    have h1 : (Rᴴ * R).trace = 1 := by rw [hR, hC']
    rw [Matrix.trace] at h1
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at h1
    rwa [Finset.sum_comm] at h1
  ext y₁ y₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, branchKraus,
    Matrix.of_apply, star_mul']
  rw [Finset.sum_comm]
  let e : Hist n D ≃ ({i : Fin n // b i = false} → D) × ({i : Fin n // b i = true} → D) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p i => if hi : b i = false then p.1 ⟨i, hi⟩ else p.2 ⟨i, by cases hb : b i <;> simp_all⟩
      left_inv := fun x => by ext i; dsimp; split_ifs <;> rfl
      right_inv := fun p => by
        ext i
        · simp [i.2]
        · simp [i.2] }
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type]
  have hf (x₁ : {i : Fin n // b i = false} → D) (x₂ : {i : Fin n // b i = true} → D)
      (f : {i : Fin n // b i = false} → D) :
      star (∏ i : {i : Fin n // b i = false}, R (e.symm (x₁, x₂) i.1) (f i)) *
        star (∏ i : {i : Fin n // b i = true}, V (e.symm (x₁, x₂) i.1) (y₁ i)) *
        ((∏ i : {i : Fin n // b i = false}, R (e.symm (x₁, x₂) i.1) (f i)) *
          ∏ i : {i : Fin n // b i = true}, V (e.symm (x₁, x₂) i.1) (y₂ i)) =
      (∏ i : {i : Fin n // b i = false}, star (R (x₁ i) (f i)) * R (x₁ i) (f i)) *
      (∏ i : {i : Fin n // b i = true}, star (V (x₂ i) (y₁ i)) * V (x₂ i) (y₂ i)) := by
    have h1 (i : {i : Fin n // b i = false}) : e.symm (x₁, x₂) i.1 = x₁ i := by
      change (if hi : b i.1 = false then x₁ ⟨i.1, hi⟩ else _) = x₁ i
      simp [i.2]
    have h2 (i : {i : Fin n // b i = true}) : e.symm (x₁, x₂) i.1 = x₂ i := by
      change (if hi : b i.1 = false then _ else x₂ ⟨i.1, _⟩) = x₂ i
      simp [i.2]
    have hp1 : (∏ i : {i : Fin n // b i = false}, star (R (e.symm (x₁, x₂) i.1) (f i))) *
        (∏ i : {i : Fin n // b i = false}, R (e.symm (x₁, x₂) i.1) (f i)) =
        ∏ i : {i : Fin n // b i = false}, star (R (x₁ i) (f i)) * R (x₁ i) (f i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [h1 i]
    have hp2 : (∏ i : {i : Fin n // b i = true}, star (V (e.symm (x₁, x₂) i.1) (y₁ i))) *
        (∏ i : {i : Fin n // b i = true}, V (e.symm (x₁, x₂) i.1) (y₂ i)) =
        ∏ i : {i : Fin n // b i = true}, star (V (x₂ i) (y₁ i)) * V (x₂ i) (y₂ i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [h2 i]
    rw [star_prod, star_prod, ← hp1, ← hp2]
    ring
  have hprod :
      (∑ x₁ : {i : Fin n // b i = false} → D, ∑ x₂ : {i : Fin n // b i = true} → D,
        ∑ f : {i : Fin n // b i = false} → D,
          star (∏ i : {i : Fin n // b i = false}, R (e.symm (x₁, x₂) i.1) (f i)) *
            star (∏ i : {i : Fin n // b i = true}, V (e.symm (x₁, x₂) i.1) (y₁ i)) *
            ((∏ i : {i : Fin n // b i = false}, R (e.symm (x₁, x₂) i.1) (f i)) *
              ∏ i : {i : Fin n // b i = true}, V (e.symm (x₁, x₂) i.1) (y₂ i))) =
      ∑ x₁ : {i : Fin n // b i = false} → D, ∑ x₂ : {i : Fin n // b i = true} → D,
        ∑ f : {i : Fin n // b i = false} → D,
          (∏ i : {i : Fin n // b i = false}, star (R (x₁ i) (f i)) * R (x₁ i) (f i)) *
          (∏ i : {i : Fin n // b i = true}, star (V (x₂ i) (y₁ i)) * V (x₂ i) (y₂ i)) :=
    Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
      Finset.sum_congr rfl fun f _ => hf x₁ x₂ f
  rw [hprod]
  trans (∑ x₁ : {i : Fin n // b i = false} → D, ∑ f : {i : Fin n // b i = false} → D,
      ∏ i, star (R (x₁ i) (f i)) * R (x₁ i) (f i)) *
    (∑ x₂ : {i : Fin n // b i = true} → D,
      ∏ i, star (V (x₂ i) (y₁ i)) * V (x₂ i) (y₂ i))
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_mul]
    trans ∑ f : {i : Fin n // b i = false} → D, ∑ x₂ : {i : Fin n // b i = true} → D,
        (∏ i : {i : Fin n // b i = false}, star (R (x₁ i) (f i)) * R (x₁ i) (f i)) *
          (∏ i : {i : Fin n // b i = true}, star (V (x₂ i) (y₁ i)) * V (x₂ i) (y₂ i))
    · exact Finset.sum_comm
    exact Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm
  have hfalse : (∑ x₁ : {i : Fin n // b i = false} → D, ∑ f : {i : Fin n // b i = false} → D,
      ∏ i, star (R (x₁ i) (f i)) * R (x₁ i) (f i)) = 1 := by
    have hinner (x₁ : {i : Fin n // b i = false} → D) :
        (∑ f : {i : Fin n // b i = false} → D, ∏ i, star (R (x₁ i) (f i)) * R (x₁ i) (f i)) =
        ∏ i, ∑ d : D, star (R (x₁ i) d) * R (x₁ i) d :=
      (Fintype.prod_sum (fun i d => star (R (x₁ i) d) * R (x₁ i) d)).symm
    simp_rw [hinner]
    rw [(Fintype.prod_sum (fun (_ : {i : Fin n // b i = false}) (d : D) =>
      ∑ e : D, star (R d e) * R d e)).symm]
    exact Finset.prod_eq_one fun _ _ => hRtr
  have htrue : (∑ x₂ : {i : Fin n // b i = true} → D,
      ∏ i, star (V (x₂ i) (y₁ i)) * V (x₂ i) (y₂ i)) = if y₁ = y₂ then 1 else 0 := by
    rw [(Fintype.prod_sum (fun (i : {i : Fin n // b i = true}) (d : D) =>
      star (V d (y₁ i)) * V d (y₂ i))).symm]
    have hcol (i : {i : Fin n // b i = true}) :
        ∑ d : D, star (V d (y₁ i)) * V d (y₂ i) = if y₁ i = y₂ i then 1 else 0 := by
      have := congrFun (congrFun hV (y₁ i)) (y₂ i)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp_rw [hcol]
    by_cases hy : y₁ = y₂
    · subst hy; simp
    · simp only [hy, ↓reduceIte]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])
  rw [hfalse, one_mul, htrue, Matrix.one_apply]

omit [DecidableEq D₀] in
lemma branchKraus_eval {n : ℕ} {C : Op D} (hC : C.PosSemidef)
    (V : Matrix D D₀ ℂ) (b : Mask n) (ω : Op D₀) :
    ∑ f : {i : Fin n // b i = false} → D,
      branchKraus C V b f * tensor (H := fun _ : {i : Fin n // b i = true} => D₀) (fun _ => ω) *
        (branchKraus C V b f)ᴴ =
    branch C (V * ω * Vᴴ) b := by
  let R := CFC.sqrt C
  have hR : R * Rᴴ = C := by
    have hs : Rᴴ = R := (CFC.sqrt_nonneg C).isSelfAdjoint.star_eq
    rw [hs]; exact CFC.sqrt_mul_sqrt_self C hC.nonneg
  ext x₁ x₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, branchKraus,
    Matrix.of_apply, tensor, star_mul, star_prod]
  have hf (f : {i : Fin n // b i = false} → D) :
      ∑ y₂ : {i : Fin n // b i = true} → D₀,
        (∑ y₁ : {i : Fin n // b i = true} → D₀,
          (∏ i : {i : Fin n // b i = false}, R (x₁ i.1) (f i)) *
          (∏ i : {i : Fin n // b i = true}, V (x₁ i.1) (y₁ i)) *
          ∏ i : {i : Fin n // b i = true}, ω (y₁ i) (y₂ i)) *
        ((∏ i : {i : Fin n // b i = true}, star (V (x₂ i.1) (y₂ i))) *
          ∏ i : {i : Fin n // b i = false}, star (R (x₂ i.1) (f i))) =
      (∏ i : {i : Fin n // b i = false}, R (x₁ i.1) (f i) * star (R (x₂ i.1) (f i))) *
      (∑ y₂ : {i : Fin n // b i = true} → D₀, ∑ y₁ : {i : Fin n // b i = true} → D₀,
        ∏ i : {i : Fin n // b i = true},
          V (x₁ i.1) (y₁ i) * ω (y₁ i) (y₂ i) * star (V (x₂ i.1) (y₂ i))) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun y₁ _ => ?_
    have hp1 : (∏ i : {i : Fin n // b i = false}, R (x₁ i.1) (f i)) *
        (∏ i : {i : Fin n // b i = false}, star (R (x₂ i.1) (f i))) =
        ∏ i : {i : Fin n // b i = false}, R (x₁ i.1) (f i) * star (R (x₂ i.1) (f i)) :=
      (Finset.prod_mul_distrib).symm
    have hp2 : (∏ i : {i : Fin n // b i = true}, V (x₁ i.1) (y₁ i)) *
        (∏ i : {i : Fin n // b i = true}, ω (y₁ i) (y₂ i)) *
        (∏ i : {i : Fin n // b i = true}, star (V (x₂ i.1) (y₂ i))) =
        ∏ i : {i : Fin n // b i = true}, V (x₁ i.1) (y₁ i) * ω (y₁ i) (y₂ i) * star (V (x₂ i.1) (y₂ i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [← hp1, ← hp2]
    ring
  have hsum : (∑ f : {i : Fin n // b i = false} → D,
      ∑ y₂ : {i : Fin n // b i = true} → D₀,
        (∑ y₁ : {i : Fin n // b i = true} → D₀,
          (∏ i : {i : Fin n // b i = false}, R (x₁ i.1) (f i)) *
          (∏ i : {i : Fin n // b i = true}, V (x₁ i.1) (y₁ i)) *
          ∏ i : {i : Fin n // b i = true}, ω (y₁ i) (y₂ i)) *
        ((∏ i : {i : Fin n // b i = true}, star (V (x₂ i.1) (y₂ i))) *
          ∏ i : {i : Fin n // b i = false}, star (R (x₂ i.1) (f i)))) =
      ∑ f : {i : Fin n // b i = false} → D,
        (∏ i : {i : Fin n // b i = false}, R (x₁ i.1) (f i) * star (R (x₂ i.1) (f i))) *
        (∑ y₂ : {i : Fin n // b i = true} → D₀, ∑ y₁ : {i : Fin n // b i = true} → D₀,
          ∏ i : {i : Fin n // b i = true},
            V (x₁ i.1) (y₁ i) * ω (y₁ i) (y₂ i) * star (V (x₂ i.1) (y₂ i))) :=
    Finset.sum_congr rfl fun f _ => hf f
  rw [hsum, ← Finset.sum_mul]
  have hfalse : (∑ f : {i : Fin n // b i = false} → D,
      ∏ i : {i : Fin n // b i = false}, R (x₁ i.1) (f i) * star (R (x₂ i.1) (f i))) =
      ∏ i : {i : Fin n // b i = false}, C (x₁ i.1) (x₂ i.1) := by
    rw [(Fintype.prod_sum (fun (i : {i : Fin n // b i = false}) (d : D) =>
      R (x₁ i.1) d * star (R (x₂ i.1) d))).symm]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := congrFun (congrFun hR (x₁ i.1)) (x₂ i.1)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
  have htrue : (∑ y₂ : {i : Fin n // b i = true} → D₀, ∑ y₁ : {i : Fin n // b i = true} → D₀,
      ∏ i : {i : Fin n // b i = true},
        V (x₁ i.1) (y₁ i) * ω (y₁ i) (y₂ i) * star (V (x₂ i.1) (y₂ i))) =
      ∏ i : {i : Fin n // b i = true}, (V * ω * Vᴴ) (x₁ i.1) (x₂ i.1) := by
    have hinner (y₂ : {i : Fin n // b i = true} → D₀) :
        (∑ y₁ : {i : Fin n // b i = true} → D₀,
          ∏ i : {i : Fin n // b i = true},
            V (x₁ i.1) (y₁ i) * ω (y₁ i) (y₂ i) * star (V (x₂ i.1) (y₂ i))) =
        ∏ i : {i : Fin n // b i = true},
          ∑ d : D₀, V (x₁ i.1) d * ω d (y₂ i) * star (V (x₂ i.1) (y₂ i)) :=
      (Fintype.prod_sum (fun i d => V (x₁ i.1) d * ω d (y₂ i) * star (V (x₂ i.1) (y₂ i)))).symm
    simp_rw [hinner]
    rw [(Fintype.prod_sum (fun (i : {i : Fin n // b i = true}) (e : D₀) =>
      ∑ d : D₀, V (x₁ i.1) d * ω d e * star (V (x₂ i.1) e))).symm]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [hfalse, htrue, branch, tensor, Matrix.of_apply]
  let e : {i : Fin n // b i = false} ⊕ {i : Fin n // b i = true} ≃ Fin n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i => if hi : b i = false then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, by cases hb : b i <;> simp_all⟩
      left_inv := fun s => by cases s with | inl i => simp [i.2] | inr i => simp [i.2]
      right_inv := fun i => by dsimp; split_ifs <;> rfl }
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by simp [e, i.2]
  · exact Finset.prod_congr rfl fun i _ => by simp [e, i.2]

lemma card_true_eq_used {n : ℕ} (b : Mask n) :
    Fintype.card {i : Fin n // b i = true} = used b := by
  rw [Fintype.card_subtype, used, Finset.card_filter]

def pullBranchEquiv {n : ℕ} (b : Mask n) (D₀ : Type) :
    Hist (used b) D₀ ≃ ({i : Fin n // b i = true} → D₀) where
  toFun x i := x (Fintype.equivFinOfCardEq (card_true_eq_used b) i)
  invFun y j := y ((Fintype.equivFinOfCardEq (card_true_eq_used b)).symm j)
  left_inv x := by ext j; simp
  right_inv y := by ext i; simp

/-- Pull back an effect `M : Op (Hist n D)` along a mask `b` with `used b ≤ K`
onto `Hist K D₀`. -/
def pullBranch {n K : ℕ} (C : Op D) (V : Matrix D D₀ ℂ) (b : Mask n) (hb : used b ≤ K)
    (M : Op (Hist n D)) : Op (Hist K D₀) :=
  let M' : Op ({i : Fin n // b i = true} → D₀) :=
    ∑ f : {i : Fin n // b i = false} → D, (branchKraus C V b f)ᴴ * M * branchKraus C V b f
  discardTail hb (M'.submatrix (pullBranchEquiv b D₀) (pullBranchEquiv b D₀))

omit [Fintype D₀] in
lemma pullBranch_pos {n K : ℕ} {C : Op D} (V : Matrix D D₀ ℂ) (b : Mask n) (hb : used b ≤ K)
    {M : Op (Hist n D)} (hM : M.PosSemidef) : (pullBranch C V b hb M).PosSemidef := by
  unfold pullBranch
  apply discardTail_pos
  apply Matrix.PosSemidef.submatrix
  exact Matrix.posSemidef_sum univ fun f _ => hM.conjTranspose_mul_mul_same _

omit [Fintype D₀] in
lemma pullBranch_one {n K : ℕ} {C : Op D} (hC : C.PosSemidef) (hC' : C.trace = 1)
    {V : Matrix D D₀ ℂ} (hV : Vᴴ * V = 1) (b : Mask n) (hb : used b ≤ K) :
    pullBranch C V b hb (1 : Op (Hist n D)) = 1 := by
  unfold pullBranch
  have h1 : (∑ f : {i : Fin n // b i = false} → D,
      (branchKraus C V b f)ᴴ * (1 : Op (Hist n D)) * branchKraus C V b f) = 1 := by
    simp only [Matrix.mul_one]
    exact branchKraus_complete hC hC' hV b
  rw [h1]
  have h2 : (1 : Op ({i : Fin n // b i = true} → D₀)).submatrix
      (pullBranchEquiv b D₀) (pullBranchEquiv b D₀) = 1 := by
    ext x y; simp [Matrix.one_apply]
  dsimp only
  rw [h2, discardTail_one]

omit [Fintype D₀] [DecidableEq ι] in
lemma pullBranch_sum {n K : ℕ} (C : Op D) (V : Matrix D D₀ ℂ) (b : Mask n) (hb : used b ≤ K)
    (M : ι → Op (Hist n D)) :
    pullBranch C V b hb (∑ i, M i) = ∑ i, pullBranch C V b hb (M i) := by
  dsimp only [pullBranch]
  rw [← discardTail_sum]
  congr 1
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]

lemma pullBranch_eval {n K : ℕ} {C : Op D} (hC : C.PosSemidef)
    (V : Matrix D D₀ ℂ) (b : Mask n) (hb : used b ≤ K)
    (M : Op (Hist n D)) {ω : Op D₀} (hω : ω.trace = 1) :
    (pullBranch C V b hb M * power K ω).trace = (M * branch C (V * ω * Vᴴ) b).trace := by
  unfold pullBranch
  rw [discardTail_eval hb _ hω]
  have hp : power (used b) ω =
      (tensor (H := fun _ : {i : Fin n // b i = true} => D₀) (fun _ => ω)).submatrix
        (pullBranchEquiv b D₀) (pullBranchEquiv b D₀) := by
    ext x y
    simp only [power, tensor, Matrix.submatrix_apply, Matrix.of_apply, pullBranchEquiv,
      Equiv.coe_fn_mk]
    exact (Equiv.prod_comp (Fintype.equivFinOfCardEq (card_true_eq_used b))
      (fun j => ω (x j) (y j))).symm
  rw [hp, trace_submatrix_mul, Finset.sum_mul, Matrix.trace_sum, ← branchKraus_eval hC V b ω,
    Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (branchKraus C V b f)ᴴ,
    Matrix.mul_assoc]

/-- Parameterized subsampling cap `⌊c * n * t⌋₊` and excess bound `≤ 1/c`. -/
def subCap (c n : ℕ) (t : ℝ) := ⌊(c : ℝ) * n * t⌋₊
def subKept (c : ℕ) (t : ℝ) {n : ℕ} (b : Mask n) : Mask n :=
  if used b ≤ subCap c n t then b else fun _ => false

lemma subExcess {c : ℕ} (hc : 0 < c) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ∑ b : Mask n, (if subCap c n t < used b then weight t b else 0) ≤ 1 / (c : ℝ) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hp := Nat.lt_floor_add_one ((c : ℝ) * n * t)
  have hh : 0 < (subCap c n t : ℝ) + 1 := by positivity
  apply le_of_mul_le_mul_left _ hh
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ b : Mask n, weight t b * used b) (Finset.sum_le_sum ?_) ?_
  · intro b _
    split
    · rename_i h
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h : (subCap c n t : ℝ) + 1 ≤ used b)
        (weight_nonneg ht _)
    · rw [mul_zero]
      exact mul_nonneg (weight_nonneg ht _) (Nat.cast_nonneg _)
  · rw [Toss.cost]
    unfold subCap
    have h1 : (n : ℝ) * t ≤ ((⌊(c : ℝ) * n * t⌋₊ : ℝ) + 1) / (c : ℝ) := by
      rw [le_div_iff₀ hc']
      linarith
    linarith [mul_div_cancel₀ ((⌊(c : ℝ) * n * t⌋₊ : ℝ) + 1) hc'.ne',
      show ((⌊(c : ℝ) * n * t⌋₊ : ℝ) + 1) * (1 / (c : ℝ)) =
        ((⌊(c : ℝ) * n * t⌋₊ : ℝ) + 1) / (c : ℝ) by ring]

lemma subKept_le {c n : ℕ} {t q : ℝ} (htq : t ≤ q) (b : Mask n) :
    used (subKept c t b) ≤ subCap c n q := by
  unfold subKept
  split
  · rename_i h
    exact h.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left htq (by positivity)))
  · simp [used]

/-- Subsampled POVM on `K = subCap c n q` copies of `ω` realizing a POVM on `n` copies
of `(1 - t) C + t (V ω Vᴴ)` up to additive loss `≤ 1/c` on every event. -/
def subsamplePOVM {n : ℕ} (c : ℕ) {t q : ℝ} (htq : t ≤ q)
    (C : Op D) (V : Matrix D D₀ ℂ) (M : ι → Op (Hist n D)) (i : ι) :
    Op (Hist (subCap c n q) D₀) :=
  ∑ b : Mask n, (weight t b : ℂ) • pullBranch C V (subKept c t b) (subKept_le htq b) (M i)

omit [Fintype D₀] [Fintype ι] [DecidableEq ι] in
lemma subsamplePOVM_pos {n : ℕ} (c : ℕ) {t q : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (htq : t ≤ q)
    (C : Op D) (V : Matrix D D₀ ℂ) {M : ι → Op (Hist n D)} (hM : ∀ i, (M i).PosSemidef) (i : ι) :
    (subsamplePOVM c htq C V M i).PosSemidef := by
  unfold subsamplePOVM
  exact Matrix.posSemidef_sum univ fun b _ =>
    (pullBranch_pos V _ _ (hM i)).smul (Complex.zero_le_real.mpr (weight_nonneg ht b))

omit [Fintype D₀] [DecidableEq ι] in
lemma subsamplePOVM_complete {n : ℕ} (c : ℕ) {t q : ℝ} (htq : t ≤ q)
    {C : Op D} (hC : C.PosSemidef) (hC' : C.trace = 1)
    {V : Matrix D D₀ ℂ} (hV : Vᴴ * V = 1)
    {M : ι → Op (Hist n D)} (hM : ∑ i, M i = 1) :
    ∑ i, subsamplePOVM c htq C V M i = 1 := by
  unfold subsamplePOVM
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, ← pullBranch_sum, hM, pullBranch_one hC hC' hV, ← Finset.sum_smul,
    ← Complex.ofReal_sum, Toss.total, Complex.ofReal_one, one_smul]

lemma subsamplePOVM_event {n : ℕ} {c : ℕ} (hc : 0 < c) {t q : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (htq : t ≤ q) {C : Op D} (hC : C.PosSemidef) (hC' : C.trace = 1)
    {V : Matrix D D₀ ℂ} (hV : Vᴴ * V = 1)
    {M : ι → Op (Hist n D)} (hM : ∀ i, (M i).PosSemidef) (hM1 : ∑ i, M i = 1)
    {ω : Op D₀} (hω : ω.PosSemidef) (hω' : ω.trace = 1) (S : Finset ι) :
    (∑ i ∈ S, (subsamplePOVM c htq C V M i * power (subCap c n q) ω).trace.re) ≤
      (∑ i ∈ S, (M i * power n (((1 - t : ℝ) : ℂ) • C + (t : ℂ) • (V * ω * Vᴴ))).trace.re) +
        1 / (c : ℝ) := by
  let E : Op (Hist n D) := ∑ i ∈ S, M i
  have hE0 : 0 ≤ E := (Matrix.posSemidef_sum S fun i _ => hM i).nonneg
  have hE1 : E ≤ 1 := by
    rw [← sub_nonneg, ← hM1]
    have : (∑ i, M i) - ∑ i ∈ S, M i = ∑ i ∈ Sᶜ, M i := by
      rw [← Finset.sum_add_sum_compl S M, add_sub_cancel_left]
    rw [this]
    exact (Matrix.posSemidef_sum _ fun i _ => hM i).nonneg
  have hBpos : (V * ω * Vᴴ).PosSemidef := hω.mul_mul_conjTranspose_same V
  have hBtr : (V * ω * Vᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, hω']
  have hm (b : Mask n) := Toss.effect (branch_pos hC hBpos b) (branch_trace hC' hBtr b) hE0 hE1
  have hLHS : ∑ i ∈ S, (subsamplePOVM c htq C V M i * power (subCap c n q) ω).trace.re =
      ∑ b : Mask n, weight t b * (E * branch C (V * ω * Vᴴ) (subKept c t b)).trace.re := by
    simp only [subsamplePOVM, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← Finset.mul_sum]
    congr 1
    simp_rw [pullBranch_eval hC V _ _ _ hω']
    simp [E, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have hRHS : ∑ i ∈ S, (M i * power n (((1 - t : ℝ) : ℂ) • C + (t : ℂ) • (V * ω * Vᴴ))).trace.re =
      ∑ b : Mask n, weight t b * (E * branch C (V * ω * Vᴴ) b).trace.re := by
    rw [Toss.expand, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
    change (E * ∑ b : Mask n, (weight t b : ℂ) • branch C (V * ω * Vᴴ) b).trace.re = _
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hLHS, hRHS]
  have hdiff : ∑ b : Mask n, weight t b * (E * branch C (V * ω * Vᴴ) (subKept c t b)).trace.re -
      ∑ b : Mask n, weight t b * (E * branch C (V * ω * Vᴴ) b).trace.re ≤
      ∑ b : Mask n, (if subCap c n t < used b then weight t b else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases h : subCap c n t < used b
    · simp only [h, ↓reduceIte]
      have h1 : weight t b * (E * branch C (V * ω * Vᴴ) (subKept c t b)).trace.re ≤ weight t b :=
        mul_le_of_le_one_right (weight_nonneg ht b) (hm _).2
      have h2 : 0 ≤ weight t b * (E * branch C (V * ω * Vᴴ) b).trace.re :=
        mul_nonneg (weight_nonneg ht b) (hm _).1
      linarith
    · simp only [h, ↓reduceIte, subKept, le_of_not_gt h, sub_self, le_refl]
  linarith [hdiff, subExcess hc ht n]

/-- Pull back `observe W (L M) (J * T * Jᴴ) (output K ρ)` from `Adaptive.simulator`
to a single fixed POVM on `power m ρ`. -/
def simPOVM {m : ℕ} {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (W : Op (Pool m B (Aux D E))) (T' : Work B D E)
    (K : ∀ j, Operators m j D E) (M : Work B D E) : Op (Hist m D) :=
  let Eprog : Op (Hist m (Aux D E)) := contractLeft T' (Wᴴ * (M ⊗ₖ 1) * W)
  ∑ j : Fin (m + 1),
    discardTail (Nat.le_of_lt_succ j.2)
      (∑ i, (K j.1 i)ᴴ * Eprog * K j.1 i)

lemma simPOVM_pos {m : ℕ} {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (W : Op (Pool m B (Aux D E))) {T' : Work B D E} (hT : T'.PosSemidef)
    (K : ∀ j, Operators m j D E) {M : Work B D E} (hM : M.PosSemidef) :
    (simPOVM W T' K M).PosSemidef := by
  unfold simPOVM
  refine Matrix.posSemidef_sum univ fun j _ => discardTail_pos _ ?_
  refine Matrix.posSemidef_sum univ fun i _ => ?_
  exact (contractLeft_pos hT ((hM.kronecker Matrix.PosSemidef.one).conjTranspose_mul_mul_same W)).conjTranspose_mul_mul_same _

lemma simPOVM_one {m : ℕ} {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {W : Op (Pool m B (Aux D E))} (hW : W ∈ unitary _)
    {T' : Work B D E} (hT : T'.trace = 1)
    {K : ∀ j, Operators m j D E} (hK : ∀ j, (∑ i, (K j i)ᴴ * K j i) = (Program.prob m j : ℂ) • 1) :
    simPOVM W T' K (1 : Work B D E) = 1 := by
  unfold simPOVM
  have h1 : Wᴴ * ((1 : Work B D E) ⊗ₖ (1 : Op (Hist m (Aux D E)))) * W = 1 := by
    rw [Matrix.one_kronecker_one, Matrix.mul_one]
    exact hW.1
  simp only [h1, contractLeft_one hT, Matrix.mul_one, hK]
  have hdis (j : Fin (m + 1)) :
      discardTail (Nat.le_of_lt_succ j.2) ((Program.prob m j.1 : ℂ) • (1 : Op (Hist j.1 D))) =
      (Program.prob m j.1 : ℂ) • (1 : Op (Hist m D)) := by
    ext x y
    have h1' := congrFun (congrFun (discardTail_one (D := D) (Nat.le_of_lt_succ j.2)) x) y
    simp only [discardTail, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc] at h1' ⊢
    rw [h1']
  simp_rw [hdis, ← Finset.sum_smul, ← Complex.ofReal_sum, Fin.sum_univ_eq_sum_range,
    Program.prob_sum, Complex.ofReal_one, one_smul]

omit [DecidableEq ι] in
lemma simPOVM_sum {m : ℕ} {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (W : Op (Pool m B (Aux D E))) (T' : Work B D E)
    (K : ∀ j, Operators m j D E) (M : ι → Work B D E) :
    simPOVM W T' K (∑ a, M a) = ∑ a, simPOVM W T' K (M a) := by
  unfold simPOVM
  have hkr : ((∑ a, M a) ⊗ₖ (1 : Op (Hist m (Aux D E)))) = ∑ a, (M a ⊗ₖ 1) := by
    ext x y; simp [Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [hkr, Matrix.mul_sum, Finset.sum_mul, contractLeft_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← discardTail_sum]
  congr 1
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]

lemma simPOVM_eval {m : ℕ} {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (W : Op (Pool m B (Aux D E))) (T' : Work B D E)
    (K : ∀ j, Operators m j D E) (M : Work B D E) {ρ : Op D} (hρ : ρ.trace = 1) :
    (simPOVM W T' K M * power m ρ).trace.re = observe W M T' (Program.output K ρ) := by
  unfold simPOVM observe Program.output
  congr 1
  rw [Finset.sum_mul, Matrix.trace_sum]
  have hterm (j : Fin (m + 1)) :
      (discardTail (Nat.le_of_lt_succ j.2)
        (∑ i, (K j.1 i)ᴴ * contractLeft T' (Wᴴ * (M ⊗ₖ 1) * W) * K j.1 i) * power m ρ).trace =
      (contractLeft T' (Wᴴ * (M ⊗ₖ 1) * W) *
        ∑ i, K j.1 i * power j.1 ρ * (K j.1 i)ᴴ).trace := by
    rw [discardTail_eval _ _ hρ, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (K j.1 i)ᴴ, Matrix.mul_assoc]
  simp_rw [hterm]
  have hrange : (∑ j : Fin (m + 1),
      (contractLeft T' (Wᴴ * (M ⊗ₖ 1) * W) * ∑ i, K j.1 i * power j.1 ρ * (K j.1 i)ᴴ).trace) =
      ∑ j ∈ range (m + 1),
        (contractLeft T' (Wᴴ * (M ⊗ₖ 1) * W) * ∑ i, K j i * power j ρ * (K j i)ᴴ).trace :=
    Fin.sum_univ_eq_sum_range (fun j =>
      (contractLeft T' (Wᴴ * (M ⊗ₖ 1) * W) * ∑ i, K j i * power j ρ * (K j i)ᴴ).trace) (m + 1)
  rw [hrange, ← Matrix.trace_sum, ← Matrix.mul_sum, contractLeft_eval]
  rfl

/-- Equivalence splitting `r * n` copies into `r` disjoint blocks of `n` copies. -/
def blockEquiv (r n : ℕ) (D : Type) : Hist (r * n) D ≃ (Fin r → Hist n D) where
  toFun x a b := x (finProdFinEquiv (a, b))
  invFun f k := f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := by ext k; dsimp; exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  right_inv f := by ext a b; simp

/-- Independent parallel POVM on `r` disjoint blocks of `n` copies. -/
def batchPOVM {r n : ℕ} (M : Fin r → ι → Op (Hist n D)) (y : Fin r → ι) :
    Op (Hist (r * n) D) :=
  (Product.measure (H := fun _ : Fin r => Hist n D) (Y := fun _ : Fin r => ι) M y).submatrix
    (blockEquiv r n D) (blockEquiv r n D)

omit [Fintype ι] [DecidableEq ι] in
lemma batchPOVM_pos {r n : ℕ} {M : Fin r → ι → Op (Hist n D)}
    (hM : ∀ a i, (M a i).PosSemidef) (y : Fin r → ι) :
    (batchPOVM M y).PosSemidef :=
  (tensor_pos fun a => hM a (y a)).submatrix _

omit [DecidableEq ι] in
lemma batchPOVM_complete {r n : ℕ} {M : Fin r → ι → Op (Hist n D)}
    (hM : ∀ a, ∑ i, M a i = 1) :
    ∑ y : Fin r → ι, batchPOVM M y = 1 := by
  have h1 : (∑ y : Fin r → ι,
      Product.measure (H := fun _ : Fin r => Hist n D) (Y := fun _ : Fin r => ι) M y) = 1 :=
    measure_complete M hM
  have h2 : ∑ y : Fin r → ι, batchPOVM M y =
      (∑ y : Fin r → ι,
        Product.measure (H := fun _ : Fin r => Hist n D) (Y := fun _ : Fin r => ι) M y).submatrix
          (blockEquiv r n D) (blockEquiv r n D) := by
    ext x z; simp [batchPOVM]
  rw [h2, h1]
  ext x z; simp [Matrix.one_apply]

omit [DecidableEq ι] in
lemma batchPOVM_eval {r n : ℕ} {M : Fin r → ι → Op (Hist n D)}
    (hM : ∀ a i, (M a i).PosSemidef) {T : Op D} (hT : T.PosSemidef) (y : Fin r → ι) :
    (batchPOVM M y * power (r * n) T).trace.re =
      ∏ a : Fin r, (M a (y a) * power n T).trace.re := by
  have hp : power (r * n) T =
      (tensor (H := fun _ : Fin r => Hist n D) (fun _ => power n T)).submatrix
        (blockEquiv r n D) (blockEquiv r n D) := by
    ext x z
    simp only [power, tensor, Matrix.submatrix_apply, Matrix.of_apply, blockEquiv, Equiv.coe_fn_mk]
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  rw [batchPOVM, hp, trace_submatrix_mul]
  exact measure_eval M (fun _ => power n T) hM (fun _ => power_pos hT n) y

omit [DecidableEq ι] in
/-- Median amplification from failure `≤ 3/8` to failure `≤ 1/3` using `41 = 2 * 20 + 1` runs. -/
lemma median_3_8 (p y : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    {a δ : ℝ} (hf : (∑ i, if δ < |y i - a| then p i else 0) ≤ 3 / 8) :
    (∑ x : Fin (2 * 20 + 1) → ι, if δ < |median (y ∘ x) - a| then ∏ i, p (x i) else 0) ≤ 1 / 3 := by
  have he : (∑ i, p i * penalty a δ (y i)) ≤ 11 / 8 := by
    calc
      _ = ∑ i, (p i + if δ < |y i - a| then p i else 0) :=
        Finset.sum_congr rfl fun i _ => by unfold penalty; split <;> ring
      _ ≤ _ := by rw [Finset.sum_add_distrib, hp₁]; linarith
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (2 : ℝ) ^ (20 + 1) by positivity)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ x : Fin (2 * 20 + 1) → ι, ∏ i, (p (x i) * penalty a δ (y (x i))) := by
      refine Finset.sum_le_sum fun x _ => ?_
      split
      · rename_i h
        rw [Finset.prod_mul_distrib, mul_comm]
        exact mul_le_mul_of_nonneg_left (median_penalty (y ∘ x) h)
          (Finset.prod_nonneg fun _ _ => hp _)
      · rw [mul_zero]
        exact Finset.prod_nonneg fun _ _ => mul_nonneg (hp _) (by unfold penalty; split <;> norm_num)
    _ = (∑ i, p i * penalty a δ (y i)) ^ (2 * 20 + 1) := by
      rw [← Fintype.prod_sum (fun (_ : Fin (2 * 20 + 1)) (i : ι) => p i * penalty a δ (y i))]
      simp
    _ ≤ (11 / 8 : ℝ) ^ (2 * 20 + 1) :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (hp _) (by unfold penalty; split <;> norm_num)) he _
    _ ≤ (2 : ℝ) ^ (20 + 1) * (1 / 3) := by norm_num

end Primitives

section Theorem6c
open InfoTheory

/-- Core single-state rare-block reduction: any `1/3`-failure POVM on `S` copies of the
second state `B` (for fixed `A = fixed d p`) yields a `1/6`-failure POVM on
`K ≤ C(η) * (ε / κ) * S` copies of `ω` estimating the operational trace distance
`distance ω = T(I_d/d, ω)` within `η`. -/
theorem single_state_rare_block {η : ℝ} (hη : 0 < η) :
    ∃ (e C : ℝ), 0 < e ∧ 0 < C ∧ ∀ {d : ℕ}, 0 < d → ∀ {κ ε : ℝ},
      2 ≤ κ → 0 < ε → ε ≤ e / 2 →
      ∀ {S : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
        (M : ι → Op (Hist S (Fin (d + 1)))) (val : ι → ℝ),
        (∀ i, (M i).PosSemidef) → ∑ i, M i = 1 →
        (∀ (A B : DensityMatrix (d + 1)), A.mat = fixed d (ε / e) → A.mat ≤ (κ : ℂ) • B.mat →
          (∑ i, if ε < |val i - entropyD A B| then (M i * power S B.mat).trace.re else 0) ≤ 1 / 3) →
        ∃ (K : ℕ) (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ)
          (N : γ → Op (Hist K (Fin d))) (out : γ → ℝ),
          (K : ℝ) ≤ C * (ε / κ) * S ∧
          (∀ y, (N y).PosSemidef) ∧ ∑ y, N y = 1 ∧
          ∀ ω : DensityMatrix d,
            (∑ y, if η < |out y - distance ω| then (N y * power K ω.mat).trace.re else 0) ≤ 1 / 3 := by
  obtain ⟨plan, e, he, hred⟩ := Spectral.reduction hη
  let mCalls : ℕ := plan.calls.card
  let kAmp : ℕ := ⌈9 * Real.log (4 * (((2 * mCalls : ℕ) : ℝ) + 3))⌉₊
  let rAmp : ℕ := 2 * kAmp + 1
  let cSub : ℕ := 4 * (2 * mCalls + 3)
  let C : ℝ := (mCalls : ℝ) * (cSub : ℝ) * (rAmp : ℝ) * (2 / e) + 1
  refine ⟨e, C, he, by positivity, ?_⟩
  intro d hd κ ε hk hε hε' S ι _ _ M val hMpos hMsum hEst
  let p : ℝ := ε / e
  let q : ℝ := 2 * p / κ
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    have hp1 : p ≤ 1 / 2 := (div_le_iff₀ he).mpr (by linarith)
    have : 2 * p ≤ κ := by linarith
    exact (div_le_one (by linarith : (0 : ℝ) < κ)).mpr this
  let callsEquiv : Fin mCalls ≃ {u : Param // u ∈ plan.calls} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe plan.calls)).symm
  let uAt (j : Fin mCalls) : Param := (callsEquiv j).1
  have hrec (j : Fin mCalls) := Toss.recipe hd ⟨hq0, hq1⟩ (uAt j)
  choose Cmat hCpos hCtr hCeq using fun j => (hrec j).2
  let Kblock : ℕ := subCap cSub (rAmp * S) q
  let Ktot : ℕ := mCalls * Kblock
  let Mamp : (Fin rAmp → ι) → Op (Hist (rAmp * S) (Fin (d + 1))) :=
    batchPOVM (fun _ => M)
  let Msub (j : Fin mCalls) : (Fin rAmp → ι) → Op (Hist Kblock (Fin d)) :=
    subsamplePOVM cSub (hrec j).1.2 (Cmat j) (Toss.pad d) Mamp
  let N : (Fin mCalls → Fin rAmp → ι) → Op (Hist Ktot (Fin d)) :=
    batchPOVM Msub
  let gOf (y : Fin mCalls → Fin rAmp → ι) (u : Param) : ℝ :=
    if hu : u ∈ plan.calls then
      median (val ∘ y (callsEquiv.symm ⟨u, hu⟩))
    else 0
  let out (y : Fin mCalls → Fin rAmp → ι) : ℝ :=
    plan.run (fun u => (gOf y u - binary p q) / p)
  refine ⟨Ktot, Fin mCalls → Fin rAmp → ι, inferInstance, inferInstance, N, out, ?_, ?_, ?_, ?_⟩
  · have hKb : (Kblock : ℝ) ≤ (cSub : ℝ) * (rAmp * S : ℕ) * q :=
      Nat.floor_le (by positivity)
    have hKtot : (Ktot : ℝ) = (mCalls : ℝ) * (Kblock : ℝ) := by exact_mod_cast rfl
    rw [hKtot]
    have hmul : (mCalls : ℝ) * ((cSub : ℝ) * (rAmp * S : ℕ) * q) =
        ((mCalls : ℝ) * (cSub : ℝ) * (rAmp : ℝ) * (2 / e)) * (ε / κ) * S := by
      simp only [Nat.cast_mul, q, p]
      ring
    calc
      (mCalls : ℝ) * (Kblock : ℝ) ≤ (mCalls : ℝ) * ((cSub : ℝ) * (rAmp * S : ℕ) * q) :=
        mul_le_mul_of_nonneg_left hKb (Nat.cast_nonneg _)
      _ = ((mCalls : ℝ) * (cSub : ℝ) * (rAmp : ℝ) * (2 / e)) * (ε / κ) * S := hmul
      _ ≤ C * (ε / κ) * S := by
        have : 0 ≤ (ε / κ) * S := by positivity
        nlinarith [show ((mCalls : ℝ) * (cSub : ℝ) * (rAmp : ℝ) * (2 / e)) ≤ C by unfold C; linarith]
  · intro y
    refine batchPOVM_pos (fun j x => ?_) y
    exact subsamplePOVM_pos cSub ⟨(hrec j).1.1, (hrec j).1.2.trans hq1⟩ (hrec j).1.2
      (Cmat j) (Toss.pad d) (fun z => batchPOVM_pos (fun _ => hMpos) z) x
  · refine batchPOVM_complete fun j => ?_
    exact subsamplePOVM_complete cSub (hrec j).1.2 (hCpos j) (hCtr j) (Toss.pad_iso d)
      (batchPOVM_complete fun _ => hMsum)
  · intro ω
    obtain ⟨A, B, hA, hB, hPlan⟩ := hred hd ω κ ε hk hε hε'
    let probN (j : Fin mCalls) (x : Fin rAmp → ι) : ℝ :=
      (Msub j x * power Kblock ω.mat).trace.re
    have hprobN_nn (j : Fin mCalls) (x : Fin rAmp → ι) : 0 ≤ probN j x :=
      Observation.expectation_nonneg
        (subsamplePOVM_pos cSub ⟨(hrec j).1.1, (hrec j).1.2.trans hq1⟩ (hrec j).1.2
          (Cmat j) (Toss.pad d) (fun z => batchPOVM_pos (fun _ => hMpos) z) x).nonneg
        (power_pos ω.posSemidef Kblock)
    have hprobN_sum (j : Fin mCalls) : ∑ x : Fin rAmp → ι, probN j x = 1 := by
      have h1 : ∑ x : Fin rAmp → ι, Msub j x = 1 :=
        subsamplePOVM_complete cSub (hrec j).1.2 (hCpos j) (hCtr j) (Toss.pad_iso d)
          (batchPOVM_complete fun _ => hMsum)
      simp only [probN, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, h1, Matrix.one_mul]
      have htr : (power Kblock ω.mat).trace = 1 := by
        change (tensor (H := fun _ : Fin Kblock => Fin d) (fun _ => ω.mat)).trace = 1
        rw [tensor_trace]
        simp [ω.trace_one]
      rw [htr, Complex.one_re]
    have hprob_each (j : Fin mCalls) :
        (∑ x : Fin rAmp → ι, if ε < |median (val ∘ x) - entropyD A (B (uAt j))|
          then probN j x else 0) ≤ 2 / (4 * (((2 * mCalls : ℕ) : ℝ) + 3)) := by
      let badS : Finset (Fin rAmp → ι) :=
        univ.filter fun x => ε < |median (val ∘ x) - entropyD A (B (uAt j))|
      have hsub := subsamplePOVM_event (c := cSub) (by positivity)
        ⟨(hrec j).1.1, (hrec j).1.2.trans hq1⟩ (hrec j).1.2 (hCpos j) (hCtr j) (Toss.pad_iso d)
        (fun z => batchPOVM_pos (fun _ => hMpos) z) (batchPOVM_complete fun _ => hMsum)
        ω.posSemidef ω.trace_one badS
      have hBmat : (B (uAt j)).mat =
          ((1 - q * (uAt j).val : ℝ) : ℂ) • Cmat j + ((q * (uAt j).val : ℝ) : ℂ) • (Toss.pad d * ω.mat * (Toss.pad d)ᴴ) :=
        (hB (uAt j)).1.trans (hCeq j ω)
      rw [← hBmat] at hsub
      have hLHS : (∑ x : Fin rAmp → ι, if ε < |median (val ∘ x) - entropyD A (B (uAt j))|
          then probN j x else 0) =
          ∑ x ∈ badS, (Msub j x * power Kblock ω.mat).trace.re := by
        rw [Finset.sum_filter]
      have hAmp : ∑ x ∈ badS, (Mamp x * power (rAmp * S) (B (uAt j)).mat).trace.re ≤
          1 / (4 * (((2 * mCalls : ℕ) : ℝ) + 3)) := by
        rw [Finset.sum_filter]
        let p1 (i : ι) : ℝ := (M i * power S (B (uAt j)).mat).trace.re
        have hp1_nn (i : ι) : 0 ≤ p1 i :=
          Observation.expectation_nonneg (hMpos i).nonneg (power_pos (B (uAt j)).posSemidef S)
        have hp1_sum : ∑ i, p1 i = 1 := by
          simp only [p1, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hMsum, Matrix.one_mul]
          have htr : (power S (B (uAt j)).mat).trace = 1 := by
            change (tensor (H := fun _ : Fin S => Fin (d + 1)) (fun _ => (B (uAt j)).mat)).trace = 1
            rw [tensor_trace]
            simp [(B (uAt j)).trace_one]
          rw [htr, Complex.one_re]
        have hfail1 : (∑ i, if ε < |val i - entropyD A (B (uAt j))| then p1 i else 0) ≤ 1 / 3 :=
          hEst A (B (uAt j)) hA (hB (uAt j)).2
        have hprod (x : Fin rAmp → ι) :
            (Mamp x * power (rAmp * S) (B (uAt j)).mat).trace.re = ∏ a : Fin rAmp, p1 (x a) :=
          batchPOVM_eval (fun _ => hMpos) (B (uAt j)).posSemidef x
        simp_rw [hprod]
        exact Lobatto.median_failure p1 val hp1_nn hp1_sum hfail1 (Nat.le_ceil _)
      have hcSub_eq : (1 : ℝ) / (cSub : ℝ) = 1 / (4 * (((2 * mCalls : ℕ) : ℝ) + 3)) := by
        unfold cSub; push_cast; rfl
      rw [hLHS]
      have hsub' : ∑ x ∈ badS, (Msub j x * power Kblock ω.mat).trace.re ≤
          ∑ x ∈ badS, (Mamp x * power (rAmp * S) (B (uAt j)).mat).trace.re + 1 / (cSub : ℝ) := hsub
      have h2 : (1 : ℝ) / (4 * (((2 * mCalls : ℕ) : ℝ) + 3)) + 1 / (4 * (((2 * mCalls : ℕ) : ℝ) + 3)) =
          2 / (4 * (((2 * mCalls : ℕ) : ℝ) + 3)) := by ring
      linarith [hsub', hAmp, hcSub_eq, h2]
    have hUnion :
        (∑ y : Fin mCalls → Fin rAmp → ι,
          if η < |out y - distance ω| then (N y * power Ktot ω.mat).trace.re else 0) ≤
        ∑ j : Fin mCalls, ∑ x : Fin rAmp → ι,
          if ε < |median (val ∘ x) - entropyD A (B (uAt j))| then probN j x else 0 := by
      have hN_eval (y : Fin mCalls → Fin rAmp → ι) :
          (N y * power Ktot ω.mat).trace.re = ∏ j : Fin mCalls, probN j (y j) :=
        batchPOVM_eval (fun j x => subsamplePOVM_pos cSub ⟨(hrec j).1.1, (hrec j).1.2.trans hq1⟩
          (hrec j).1.2 (Cmat j) (Toss.pad d) (fun z => batchPOVM_pos (fun _ => hMpos) z) x)
          ω.posSemidef y
      simp_rw [hN_eval]
      have hpoint (y : Fin mCalls → Fin rAmp → ι) :
          (if η < |out y - distance ω| then ∏ j : Fin mCalls, probN j (y j) else 0) ≤
          ∑ j : Fin mCalls,
            if ε < |median (val ∘ y j) - entropyD A (B (uAt j))| then
              ∏ l : Fin mCalls, probN l (y l)
            else 0 := by
        by_cases hbad : η < |out y - distance ω|
        · simp only [hbad, ↓reduceIte]
          have hex : ∃ j : Fin mCalls, ε < |median (val ∘ y j) - entropyD A (B (uAt j))| := by
            by_contra hall
            push Not at hall
            have hgood : ∀ u ∈ plan.calls, |gOf y u - entropyD A (B u)| ≤ ε := by
              intro u hu
              let j := callsEquiv.symm ⟨u, hu⟩
              have hj : uAt j = u := by simp [uAt, j]
              have hg : gOf y u = median (val ∘ y j) := by simp [gOf, hu, j]
              rw [hg, ← hj]
              exact hall j
            dsimp only [out, p, q] at hbad
            linarith [hPlan (gOf y) hgood]
          obtain ⟨j₀, hj₀⟩ := hex
          have hterm : ∏ l : Fin mCalls, probN l (y l) =
              if ε < |median (val ∘ y j₀) - entropyD A (B (uAt j₀))| then
                ∏ l : Fin mCalls, probN l (y l)
              else 0 := by simp [hj₀]
          refine hterm.trans_le (Finset.single_le_sum
            (f := fun j : Fin mCalls =>
              if ε < |median (val ∘ y j) - entropyD A (B (uAt j))| then
                ∏ l : Fin mCalls, probN l (y l)
              else 0)
            (fun j _ => by
              split_ifs
              · exact Finset.prod_nonneg fun l _ => hprobN_nn l (y l)
              · exact le_rfl) (mem_univ j₀))
        · simp only [hbad, ↓reduceIte]
          exact Finset.sum_nonneg fun j _ => by
            split_ifs
            · exact Finset.prod_nonneg fun l _ => hprobN_nn l (y l)
            · exact le_rfl
      calc
        _ ≤ ∑ y : Fin mCalls → Fin rAmp → ι, ∑ j : Fin mCalls,
            if ε < |median (val ∘ y j) - entropyD A (B (uAt j))| then
              ∏ l : Fin mCalls, probN l (y l)
            else 0 := Finset.sum_le_sum fun y _ => hpoint y
        _ = ∑ j : Fin mCalls, ∑ y : Fin mCalls → Fin rAmp → ι,
            if ε < |median (val ∘ y j) - entropyD A (B (uAt j))| then
              ∏ l : Fin mCalls, probN l (y l)
            else 0 := Finset.sum_comm
        _ = ∑ j : Fin mCalls, ∑ x : Fin rAmp → ι,
            if ε < |median (val ∘ x) - entropyD A (B (uAt j))| then probN j x else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          let f (l : Fin mCalls) (x : Fin rAmp → ι) : ℝ :=
            if l = j then
              if ε < |median (val ∘ x) - entropyD A (B (uAt j))| then probN l x else 0
            else probN l x
          have hprod (y : Fin mCalls → Fin rAmp → ι) :
              (if ε < |median (val ∘ y j) - entropyD A (B (uAt j))| then
                ∏ l : Fin mCalls, probN l (y l)
              else 0) = ∏ l : Fin mCalls, f l (y l) := by
            by_cases h : ε < |median (val ∘ y j) - entropyD A (B (uAt j))|
            · simp only [h, ↓reduceIte]
              refine Finset.prod_congr rfl fun l _ => ?_
              by_cases hl : l = j
              · subst hl; simp [f, h]
              · simp [f, hl]
            · simp only [h, ↓reduceIte]
              exact (Finset.prod_eq_zero (mem_univ j) (by simp [f, h])).symm
          simp_rw [hprod]
          rw [(Fintype.prod_sum f).symm]
          have hother (l : Fin mCalls) (hl : l ≠ j) : ∑ x, f l x = 1 := by
            simp [f, hl, hprobN_sum l]
          rw [← Finset.mul_prod_erase univ (fun l => ∑ x, f l x) (mem_univ j),
            Finset.prod_eq_one (fun l hl => hother l (Finset.ne_of_mem_erase hl)), mul_one]
          simp [f]
    calc
      _ ≤ ∑ j : Fin mCalls, (2 / (4 * (((2 * mCalls : ℕ) : ℝ) + 3))) :=
        hUnion.trans (Finset.sum_le_sum fun j _ => hprob_each j)
      _ = (mCalls : ℝ) * (2 / (4 * (((2 * mCalls : ℕ) : ℝ) + 3))) := by simp
      _ ≤ 1 / 3 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (((2 * mCalls : ℕ) : ℝ) + 3))]
        push_cast
        linarith

/-- Theorem 6(c), copy reduction: any `S`-copy POVM estimator for `D(A ‖ B)` on
`Fin (d + 1)` with `A ≤ κ B` yields an `η`-accurate estimator of the operational
trace distance `T(I_d/d, ω)` using `≤ C(η) * (ε / κ) * S` copies of `ω`. -/
theorem rare_block_copy_reduction {η : ℝ} (hη : 0 < η) :
    ∃ (e C : ℝ), 0 < e ∧ 0 < C ∧ ∀ {d : ℕ}, 0 < d → ∀ {κ ε : ℝ},
      2 ≤ κ → 0 < ε → ε ≤ e / 2 →
      ∀ {S : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
        (M : ι → Op (Hist S (Fin (d + 1) × Fin (d + 1)))) (val : ι → ℝ),
        (∀ i, (M i).PosSemidef) → ∑ i, M i = 1 →
        (∀ (A B : DensityMatrix (d + 1)), A.mat ≤ (κ : ℂ) • B.mat →
          (∑ i, if ε < |val i - entropyD A B| then
            (M i * power S (A.mat ⊗ₖ B.mat)).trace.re else 0) ≤ 1 / 3) →
        ∃ (K : ℕ) (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ)
          (N : γ → Op (Hist K (Fin d))) (out : γ → ℝ),
          (K : ℝ) ≤ C * (ε / κ) * S ∧
          (∀ y, (N y).PosSemidef) ∧ ∑ y, N y = 1 ∧
          ∀ ω : DensityMatrix d,
            (∑ y, if η < |out y - distance ω| then (N y * power K ω.mat).trace.re else 0) ≤ 1 / 3 := by
  obtain ⟨e, C, he, hC, hsingle⟩ := single_state_rare_block hη
  refine ⟨e, C, he, hC, ?_⟩
  intro d hd κ ε hk hε hε' S ι _ _ M val hMpos hMsum hEst
  have hp : ε / e ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one he).mpr (by linarith)⟩
  obtain ⟨hFpos, hFtr⟩ := Toss.base hd hp
  let M' (i : ι) : Op (Hist S (Fin (d + 1))) := contractFirst (fixed d (ε / e)) (M i)
  refine hsingle hd hk hε hε' M' val
    (fun i => contractFirst_pos hFpos (hMpos i))
    (by rw [← contractFirst_sum, hMsum, contractFirst_one hFtr])
    ?_
  intro A B hA hAB
  have hev (i : ι) : (M' i * power S B.mat).trace.re = (M i * power S (A.mat ⊗ₖ B.mat)).trace.re := by
    rw [hA]
    exact congrArg Complex.re (contractFirst_eval (fixed d (ε / e)) B.mat (M i))
  simp_rw [hev]
  exact hEst A B hAB

theorem ambient_copy_reduction {η : ℝ} (hη : 0 < η) :
    ∃ (e C : ℝ), 0 < e ∧ 0 < C ∧ ∀ {d D : ℕ}, 0 < d → d + 1 ≤ D → ∀ {κ ε : ℝ},
      2 ≤ κ → 0 < ε → ε ≤ e / 2 →
      ∀ {S : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
        (M : ι → Op (Hist S (Fin D × Fin D))) (val : ι → ℝ),
        (∀ i, (M i).PosSemidef) → ∑ i, M i = 1 →
        (∀ (A B : DensityMatrix D), A.mat.rank ≤ d+1 → B.mat.rank ≤ d+1 → A.mat ≤ (κ : ℂ) • B.mat →
          (∑ i, if ε < |val i - entropyD A B| then
            (M i * power S (A.mat ⊗ₖ B.mat)).trace.re else 0) ≤ 1 / 3) →
        ∃ (K : ℕ) (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ)
          (N : γ → Op (Hist K (Fin d))) (out : γ → ℝ),
          (K : ℝ) ≤ C * (ε / κ) * S ∧
          (∀ y, (N y).PosSemidef) ∧ ∑ y, N y = 1 ∧
          ∀ ω : DensityMatrix d,
            (∑ y, if η < |out y - distance ω| then (N y * power K ω.mat).trace.re else 0) ≤ 1 / 3 := by

  obtain ⟨e,C,he,hC,hsmall⟩ := rare_block_copy_reduction hη
  refine ⟨e,C,he,hC,?_⟩
  intro d D hd h κ ε hk hε hε' S ι _ _ M val hp hs hEst
  have hv : (Ambient.incl h ⊗ₖ Ambient.incl h)ᴴ * (Ambient.incl h ⊗ₖ Ambient.incl h) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul,Ambient.iso,one_kronecker_one]
  obtain ⟨N,hn,hn',heval⟩ := Ambient.pull S _ hv M hp hs
  refine hsmall hd hk hε hε' N val hn hn' ?_
  intro A B hAB
  have hq := hEst _ _ (Ambient.rank h A) (Ambient.rank h B) (Ambient.order h hAB)
  rw [Ambient.entropy] at hq
  simp_rw [heval, conjTranspose_kronecker, ← mul_kronecker_mul]
  exact hq

/-- An adaptive estimator for a fixed known first state gives a fixed
measurement on the variable state in the smaller dimension. -/
theorem query_to_fixed {d D : ℕ} (h : d+1 ≤ D+1) (κ ε p : ℝ) :
      ∀ {Q : ℕ} {A_w ι : Type} [Fintype A_w] [DecidableEq A_w] [Nonempty A_w]
        [Fintype ι] [DecidableEq ι]
        {F : Op (Aux (Fin (D + 1)) (Fin (D + 1))) → Work A_w (Fin (D + 1)) (Fin (D + 1)) →
          Work A_w (Fin (D + 1)) (Fin (D + 1))}
        (hr : Run A_w (Aux (Fin (D + 1)) (Fin (D + 1))) Q F)
        (T : Work A_w (Fin (D + 1)) (Fin (D + 1))) (hT : T.PosSemidef) (hT1 : T.trace = 1)
        (M : ι → Work A_w (Fin (D + 1)) (Fin (D + 1))) (val : ι → ℝ),
        (∀ i, (M i).PosSemidef) → ∑ i, M i = 1 →
        (∀ (A B : DensityMatrix (D + 1)), A.mat = Ambient.incl h * fixed d p * (Ambient.incl h)ᴴ →
          B.mat.rank ≤ d+1 → A.mat ≤ (κ : ℂ) • B.mat →
          ∀ P : Op (Aux (Fin (D + 1)) (Fin (D + 1))),
            validReflection (0 : Fin (D + 1)) (0 : Fin (D + 1)) B.mat P →
            (∑ i, if ε < |val i - entropyD A B| then (F P (M i) * T).trace.re else 0) ≤ 1 / 3) →
        ∃ (n : ℕ) (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ)
          (N : γ → Op (Hist n (Fin (d+1)))) (out : γ → ℝ),
          (n : ℝ) ≤ 41*(24 * (4 * Real.pi ^ 2 + 1) * (Q : ℝ) ^ 2) ∧
          (∀ y, (N y).PosSemidef) ∧ ∑ y, N y = 1 ∧
          ∀ (A B : DensityMatrix (d+1)), A.mat = fixed d p → A.mat ≤ (κ:ℂ) • B.mat →
            (∑ y, if ε < |out y-entropyD A B| then (N y * power n B.mat).trace.re else 0) ≤ 1/3 := by
  intro Q A_w ι _ _ _ _ _ F hr T hT hT1 M val hMpos hMsum hEst
  obtain ⟨m, B_w, _, _, _, L, J, K_op, W, z, hm, hL, hJ, hW, hz, hK, hsim⟩ :=
    Adaptive.simulator (0 : Fin (D + 1)) (0 : Fin (D + 1)) (δ := 1 / 24) (by norm_num) (by norm_num) hr
  let T' : Work B_w (Fin (D + 1)) (Fin (D + 1)) := J * T * Jᴴ
  have hT'pos : T'.PosSemidef := hT.mul_mul_conjTranspose_same J
  have hT'tr : T'.trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hJ, Matrix.one_mul, hT1]
  let Msim (i : ι) : Op (Hist m (Fin (D + 1))) := simPOVM W T' K_op (L (M i))
  have hMsim_pos (i : ι) : (Msim i).PosSemidef :=
    simPOVM_pos W hT'pos K_op ((hL.zero ▸ hL.mono (hMpos i).nonneg).posSemidef)
  have hMsim_sum : ∑ i, Msim i = 1 := by
    simp only [Msim, ← simPOVM_sum, ← hL.sum, hMsum, hL.one]
    exact simPOVM_one hW hT'tr hK
  let Mamp : (Fin (2 * 20 + 1) → ι) → Op (Hist ((2 * 20 + 1) * m) (Fin (D + 1))) :=
    batchPOVM (fun _ => Msim)
  let valAmp (x : Fin (2 * 20 + 1) → ι) : ℝ := median (val ∘ x)
  have hAmp_est : ∀ (A B : DensityMatrix (D + 1)), A.mat = Ambient.incl h * fixed d p * (Ambient.incl h)ᴴ →
          B.mat.rank ≤ d+1 → A.mat ≤ (κ : ℂ) • B.mat →
      (∑ x, if ε < |valAmp x - entropyD A B| then
        (Mamp x * power ((2 * 20 + 1) * m) B.mat).trace.re else 0) ≤ 1 / 3 := by
    intro A B hA hBr hAB
    have hrank : B.mat.rank ≤ Fintype.card (Fin (D + 1)) :=
      Matrix.rank_le_card_height B.mat
    obtain ⟨X, hX, hval, herr⟩ := hsim B.mat B.posSemidef hrank B.trace_one
    let badS : Finset ι := univ.filter fun i => ε < |val i - entropyD A B|
    let Ebad : Work A_w (Fin (D + 1)) (Fin (D + 1)) := ∑ i ∈ badS, M i
    have hE0 : 0 ≤ Ebad := (Matrix.posSemidef_sum badS fun i _ => hMpos i).nonneg
    have hE1 : Ebad ≤ 1 := by
      rw [← sub_nonneg, ← hMsum]
      have : (∑ i, M i) - ∑ i ∈ badS, M i = ∑ i ∈ badSᶜ, M i := by
        rw [← Finset.sum_add_sum_compl badS M, add_sub_cancel_left]
      rw [this]
      exact (Matrix.posSemidef_sum _ fun i _ => hMpos i).nonneg
    obtain ⟨hint, hclose⟩ := herr Ebad T hE0 hE1 hT hT1
    have hmean_le : ∀ g : GroupE (Fin (D + 1)),
        Adaptive.mean m (0 : Fin (D + 1)) (0 : Fin (D + 1)) z X F Ebad T g ≤ 1 / 3 := by
      intro g
      unfold Adaptive.mean avg
      have hterm (k : ℕ) :
          (F (Observation.pure (vector (0 : Fin (D + 1)) (0 : Fin (D + 1)) (rotate X g) (z ^ k))) Ebad * T).trace.re ≤ 1 / 3 := by
        have hsum_eq : (F (Observation.pure (vector (0 : Fin (D + 1)) (0 : Fin (D + 1)) (rotate X g) (z ^ k))) Ebad * T).trace.re =
            ∑ i ∈ badS, (F (Observation.pure (vector (0 : Fin (D + 1)) (0 : Fin (D + 1)) (rotate X g) (z ^ k))) (M i) * T).trace.re := by
          -- use linearity of F P
          have hlin : ∀ {n : ℕ} {G : Op (Aux (Fin (D + 1)) (Fin (D + 1))) → Work A_w (Fin (D + 1)) (Fin (D + 1)) →
              Work A_w (Fin (D + 1)) (Fin (D + 1))},
              Run A_w (Aux (Fin (D + 1)) (Fin (D + 1))) n G →
              ∀ P (s : Finset ι) (f : ι → Work A_w (Fin (D + 1)) (Fin (D + 1))),
                G P (∑ i ∈ s, f i) = ∑ i ∈ s, G P (f i) := by
            intro n G hrun
            induction hrun with
            | start => intro _ _ _; rfl
            | step K _ _ ih =>
              intro P s f
              have hpull : pull K (∑ i ∈ s, f i) = ∑ i ∈ s, pull K (f i) := by
                simp only [pull, Matrix.mul_sum, Matrix.sum_mul]
                exact Finset.sum_comm
              dsimp only
              rw [hpull, ih]
            | query _ _ _ ih =>
              intro P s f
              dsimp only
              simp only [Matrix.mul_sum, Matrix.sum_mul, ih]
          rw [hlin hr, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        rw [hsum_eq, Finset.sum_filter]
        exact hEst A B hA hBr hAB _ (hval g k)
      calc
        ((m : ℝ) + 1)⁻¹ * ∑ k ∈ range (m + 1),
            (F (Observation.pure (vector (0 : Fin (D + 1)) (0 : Fin (D + 1)) (rotate X g) (z ^ k))) Ebad * T).trace.re
          ≤ ((m : ℝ) + 1)⁻¹ * ∑ _k ∈ range (m + 1), (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) (by positivity)
        _ = 1 / 3 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ,
            inv_mul_cancel_left₀ (by positivity)]
    have hint_le : (∫ g, Adaptive.mean m (0 : Fin (D + 1)) (0 : Fin (D + 1)) z X F Ebad T g ∂uniform (Fin (D + 1))) ≤ 1 / 3 := by
      have hconst : Integrable (fun _ : GroupE (Fin (D + 1)) => (1 / 3 : ℝ)) (uniform (Fin (D + 1))) :=
        integrable_const _
      calc
        _ ≤ ∫ _g, (1 / 3 : ℝ) ∂uniform (Fin (D + 1)) := integral_mono hint hconst hmean_le
        _ = 1 / 3 := by simp
    have hsim_bad : (∑ i, if ε < |val i - entropyD A B| then (Msim i * power m B.mat).trace.re else 0) ≤ 3 / 8 := by
      have hEq : (∑ i, if ε < |val i - entropyD A B| then (Msim i * power m B.mat).trace.re else 0) =
          observe W (L Ebad) T' (Program.output K_op B.mat) := by
        rw [← Finset.sum_filter]
        simp_rw [Msim, simPOVM_eval W T' K_op _ B.trace_one]
        have hsumL : L Ebad = ∑ i ∈ badS, L (M i) := by
          unfold Ebad
          have hadd : ∀ (X Y : Work A_w (Fin (D + 1)) (Fin (D + 1))), L (X + Y) = L X + L Y := by
            intro X Y
            have := hL.sum (fun b : Bool => if b then X else Y)
            simpa using this
          induction badS using Finset.cons_induction with
          | empty => simpa using hL.zero
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hadd, ih]
        rw [hsumL]
        have hobs : ∀ (s : Finset ι),
            observe W (∑ i ∈ s, L (M i)) T' (Program.output K_op B.mat) =
              ∑ i ∈ s, observe W (L (M i)) T' (Program.output K_op B.mat) := by
          intro s
          unfold observe live
          have hkr : ((∑ i ∈ s, L (M i)) ⊗ₖ (1 : Op (Hist m (Aux (Fin (D + 1)) (Fin (D + 1)))))) =
              ∑ i ∈ s, (L (M i) ⊗ₖ (1 : Op (Hist m (Aux (Fin (D + 1)) (Fin (D + 1)))))) := by
            ext x y; simp [Matrix.kroneckerMap_apply, Finset.sum_mul]
          rw [hkr, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
        exact (hobs badS).symm
      rw [hEq]
      have h1 := (abs_sub_le_iff.mp hclose).1
      linarith
    let p1 (i : ι) : ℝ := (Msim i * power m B.mat).trace.re
    have hp1_nn (i : ι) : 0 ≤ p1 i :=
      Observation.expectation_nonneg (hMsim_pos i).nonneg (power_pos B.posSemidef m)
    have hp1_sum : ∑ i, p1 i = 1 := by
      simp only [p1, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hMsim_sum, Matrix.one_mul]
      have htr : (power m B.mat).trace = 1 := by
        change (tensor (H := fun _ : Fin m => Fin (D + 1)) (fun _ => B.mat)).trace = 1
        rw [tensor_trace]
        simp [B.trace_one]
      rw [htr, Complex.one_re]
    have hprod (x : Fin (2 * 20 + 1) → ι) :
        (Mamp x * power ((2 * 20 + 1) * m) B.mat).trace.re = ∏ a : Fin (2 * 20 + 1), p1 (x a) :=
      batchPOVM_eval (fun _ => hMsim_pos) B.posSemidef x
    simp_rw [hprod]
    exact median_3_8 p1 val hp1_nn hp1_sum hsim_bad
  obtain ⟨N₀,hN₀,hN₁,heval⟩ := Ambient.pull _ _ (Ambient.iso h) Mamp
    (fun x => batchPOVM_pos (fun _ => hMsim_pos) x) (batchPOVM_complete fun _ => hMsim_sum)
  have hsmall : ∀ (A B : DensityMatrix (d+1)), A.mat = fixed d p → A.mat ≤ (κ:ℂ) • B.mat →
      (∑ x, if ε < |valAmp x - entropyD A B| then
        (N₀ x * power ((2*20+1)*m) B.mat).trace.re else 0) ≤ 1/3 := by
    intro A B hA hAB
    have ht := hAmp_est (Ambient.lift h A) (Ambient.lift h B)
      (by simp only [Ambient.lift,hA]) (Ambient.rank h B) (Ambient.order h hAB)
    rw [Ambient.entropy] at ht
    simp_rw [heval]
    exact ht
  have hm' : (m : ℝ) ≤ 24 * (4 * Real.pi ^ 2 + 1) * (Q : ℝ) ^ 2 := by
    have : (4 * Real.pi ^ 2 + 1) * (Q : ℝ) ^ 2 / (1 / 24 : ℝ) =
        24 * (4 * Real.pi ^ 2 + 1) * (Q : ℝ) ^ 2 := by ring
    linarith [hm]
  refine ⟨_,_,inferInstance,inferInstance,N₀,valAmp,?_,hN₀,hN₁,hsmall⟩
  push_cast
  linarith

/-- Theorem 6(c), query reduction via Lemma 4 (`Adaptive.simulator`): any `Q`-query
adaptive procedure (`Adaptive.Run`) on the padded environment of dimension `2(D + 1)`
estimating `D(A ‖ B)` within `ε` with failure `≤ 1/3` yields an `η`-accurate estimator
of `T(I_d/d, ω)` using `≤ C'(η) * (ε / κ) * Q²` copies of `ω`. -/
theorem rare_block_query_reduction {η : ℝ} (hη : 0 < η) :
    ∃ (e C' : ℝ), 0 < e ∧ 0 < C' ∧ ∀ {d D : ℕ}, 0 < d → ∀ (h : d+1 ≤ D+1), ∀ {κ ε : ℝ},
      2 ≤ κ → 0 < ε → ε ≤ e / 2 →
      ∀ {Q : ℕ} {A_w ι : Type} [Fintype A_w] [DecidableEq A_w] [Nonempty A_w]
        [Fintype ι] [DecidableEq ι]
        {F : Op (Aux (Fin (D + 1)) (Fin (D + 1))) → Work A_w (Fin (D + 1)) (Fin (D + 1)) →
          Work A_w (Fin (D + 1)) (Fin (D + 1))}
        (hr : Run A_w (Aux (Fin (D + 1)) (Fin (D + 1))) Q F)
        (T : Work A_w (Fin (D + 1)) (Fin (D + 1))) (hT : T.PosSemidef) (hT1 : T.trace = 1)
        (M : ι → Work A_w (Fin (D + 1)) (Fin (D + 1))) (val : ι → ℝ),
        (∀ i, (M i).PosSemidef) → ∑ i, M i = 1 →
        (∀ (A B : DensityMatrix (D + 1)), A.mat = Ambient.incl h * fixed d (ε / e) * (Ambient.incl h)ᴴ →
          B.mat.rank ≤ d+1 → A.mat ≤ (κ : ℂ) • B.mat →
          ∀ P : Op (Aux (Fin (D + 1)) (Fin (D + 1))),
            validReflection (0 : Fin (D + 1)) (0 : Fin (D + 1)) B.mat P →
            (∑ i, if ε < |val i - entropyD A B| then (F P (M i) * T).trace.re else 0) ≤ 1 / 3) →
        ∃ (K : ℕ) (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ)
          (N : γ → Op (Hist K (Fin d))) (out : γ → ℝ),
          (K : ℝ) ≤ C' * (ε / κ) * (Q : ℝ) ^ 2 ∧
          (∀ y, (N y).PosSemidef) ∧ ∑ y, N y = 1 ∧
          ∀ ω : DensityMatrix d,
            (∑ y, if η < |out y - distance ω| then (N y * power K ω.mat).trace.re else 0) ≤ 1 / 3 := by
  obtain ⟨e, C, he, hC, hsingle⟩ := single_state_rare_block hη
  let C' : ℝ := C * 41 * (24 * (4 * Real.pi ^ 2 + 1))
  refine ⟨e, C', he, by positivity, ?_⟩
  intro d D hd h κ ε hk hε hε' Q A_w ι _ _ _ _ _ F hr T hT hT1 M val hMpos hMsum hEst
  obtain ⟨n,ι₀,_,_,N₀,valAmp,hn,hN₀,hN₁,hsmall⟩ :=
    query_to_fixed h κ ε (ε/e) hr T hT hT1 M val hMpos hMsum hEst
  obtain ⟨K, γ, _, _, N, out, hK, hNpos, hNsum, hNerr⟩ :=
    hsingle hd hk hε hε' N₀ valAmp hN₀ hN₁ hsmall
  refine ⟨K, γ, inferInstance, inferInstance, N, out, ?_, hNpos, hNsum, hNerr⟩
  calc
    (K : ℝ) ≤ C * (ε / κ) * n := hK
    _ ≤ C * (ε / κ) * (41 * (24 * (4 * Real.pi ^ 2 + 1) * (Q : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = C' * (ε / κ) * (Q : ℝ) ^ 2 := by unfold C'; ring

/-- Fixed-error lower bound supplied by Wang's trace-distance theorem.
The promise here concerns all finite-outcome collective measurements. -/
def Wang (d : ℕ) (η c : ℝ) : Prop :=
  ∀ {K : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ]
    (N : γ → Op (Hist K (Fin d))) (out : γ → ℝ),
    (∀ y, (N y).PosSemidef) → ∑ y, N y = 1 →
    (∀ ω : DensityMatrix d,
      (∑ y, if η < |out y - distance ω| then (N y * power K ω.mat).trace.re else 0) ≤ 1 / 3) →
    c * (d:ℝ)^2 / (log d)^4 ≤ K

lemma rare_scale {d : ℕ} {η κ ε c C B : ℝ} (hd : 2 ≤ d)
    (hc : 0 < c) (hC : 0 < C) (hk : 2 ≤ κ) (he : 0 < ε) (hw : Wang d η c)
    {K : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ]
    (N : γ → Op (Hist K (Fin d))) (out : γ → ℝ) (hK : K ≤ C*(ε/κ)*B)
    (hp : ∀ y, (N y).PosSemidef) (hn : ∑ y, N y = 1)
    (ha : ∀ ω : DensityMatrix d,
      (∑ y, if η < |out y - distance ω| then (N y * power K ω.mat).trace.re else 0) ≤ 1 / 3) :
    (c/(4*C))*κ*((d:ℝ)+1)^2/(ε*(log ((d:ℝ)+1))^4) ≤ B := by
  have hd' : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hlog := Real.log_pos hd'
  have hlog' := Real.log_le_log (by linarith : 0 < (d:ℝ)) (by linarith : (d:ℝ) ≤ d+1)
  have hk' : 0 < κ := by linarith
  have hbase := (hw N out hp hn ha).trans hK
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ c * (d:ℝ)^2 / (log d)^4).trans hbase) (by positivity)
  have hstep := (div_le_iff₀ (by positivity : 0 < (log d)^4)).mp hbase
  have hpow : ((d:ℝ)+1)^2 ≤ 4*(d:ℝ)^2 := by nlinarith
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le hlog' 4)
    (by positivity : 0 ≤ C*(ε/κ)*B)
  have h1 := (mul_le_mul_of_nonneg_left hpow hc.le).trans
    (show c*(4*(d:ℝ)^2) ≤ 4*(C*(ε/κ)*B*(log ((d:ℝ)+1))^4) by linarith only [hstep,hu])
  have hlog₁ := hlog.trans_le hlog'
  field_simp at h1 ⊢
  linarith only [h1]

end Theorem6c
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.RareBlock

