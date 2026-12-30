import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.ReflectionTheorem
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.WernerDomination
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.PeelingExamples

/-!
# Self-Conjugate LU-Eligible Classes and Corollary 1 (`cor:self-conj`)

Constructs explicit finite local-unitary convex-combination twirls (`LUEligibleTwirl`,
avoiding Haar measure) and proves Corollary 1 (`cor:self-conj`) of
`regularized-ree-additivity-bounds`:
- `quditBell_isLUEligible`: strengthens Proposition 1(a) to `LUEligibleTwirl` via the
  bilateral Weyl twirl.
- `multiQubitBellDiag_isLUEligible`: every `k`-qubit Bell-diagonal state (`k ≥ 1`) is
  real and LU-eligible via the `4^k`-element bilateral Pauli twirl.
- `orthInvState_isLUEligible`: every `O(d) ⊗ O(d)`-invariant state (`d ≥ 2`) is real and
  LU-eligible via a finite convex combination of signed-permutation and real-orthogonal
  bilateral unitaries.
- `wernerState_isLUEligible`: every `d × d` Werner state `W_x` (`d ≥ 2`) is real and
  LU-eligible via a finite convex combination of `T_{O(d)}` and a diagonal phase shift.
- `self_conjugate_ssa`: **Corollary 1 (`cor:self-conj`)** — strong superadditivity
  `E_R^∞(z) ≥ E_R^∞(r) + E_R^∞(s)` and exact cross-state additivity
  `E_R^∞(r ⊗ s) = E_R^∞(r) + E_R^∞(s)` for every pair `(r, s)` drawn from the union of
  all three classes (including unequal local dimensions and mixed pairs).
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

open InfoTheory

section SelfConjugateClasses

private lemma kron_one_one {A B : Type*} [DecidableEq A] [DecidableEq B] :
    kron (1 : Matrix A A ℂ) (1 : Matrix B B ℂ) = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;> simp [kron, Matrix.one_apply, h1, h2]

/-! ### Part 1: Finite Convex Combinations of Local-Unitary Conjugations -/

/-- A finite convex combination of local-unitary conjugations
`Φ(X) = ∑_k w_k (U_k ⊗ V_k) X (U_k ⊗ V_k)ᴴ`. -/
structure ConvexLUTwirl (A B : Type*) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] where
  num : ℕ
  w : Fin num → ℝ
  uA : Fin num → Matrix A A ℂ
  uB : Fin num → Matrix B B ℂ
  w_nonneg : ∀ k, 0 ≤ w k
  w_sum : ∑ k : Fin num, w k = 1
  uA_unitary : ∀ k, (uA k)ᴴ * uA k = 1
  uB_unitary : ∀ k, (uB k)ᴴ * uB k = 1

namespace ConvexLUTwirl

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Action of a finite convex combination of local-unitary conjugations. -/
noncomputable def apply (Φ : ConvexLUTwirl A B) (X : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  ∑ k : Fin Φ.num, (Φ.w k : ℂ) • (kron (Φ.uA k) (Φ.uB k) * X * (kron (Φ.uA k) (Φ.uB k))ᴴ)

lemma apply_add (Φ : ConvexLUTwirl A B) (X Y : Matrix (A × B) (A × B) ℂ) :
    Φ.apply (X + Y) = Φ.apply X + Φ.apply Y := by
  unfold apply
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by
    rw [Matrix.mul_add, Matrix.add_mul, smul_add]

lemma apply_smul (Φ : ConvexLUTwirl A B) (c : ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    Φ.apply (c • X) = c • Φ.apply X := by
  unfold apply
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]

lemma apply_preserves_SEP (Φ : ConvexLUTwirl A B) {σ : Matrix (A × B) (A × B) ℂ}
    (hσ : σ ∈ SEP A B) : Φ.apply σ ∈ SEP A B := by
  unfold apply
  have hterm : ∀ k : Fin Φ.num,
      kron (Φ.uA k) (Φ.uB k) * σ * (kron (Φ.uA k) (Φ.uB k))ᴴ ∈ SEP A B := fun k =>
    ⟨localUnitary_conj_mem_coneSEP (Φ.uA k) (Φ.uB k) hσ.1, by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, kron_unitary (Φ.uA_unitary k) (Φ.uB_unitary k),
        Matrix.one_mul, hσ.2]⟩
  refine ⟨sum_mem_coneSEP Finset.univ _ fun k _ =>
    smul_mem_coneSEP (hterm k).1 (Φ.w_nonneg k), ?_⟩
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, (hterm _).2, mul_one,
    ← Complex.ofReal_sum, Φ.w_sum, Complex.ofReal_one]

/-- Single local-unitary conjugation as a 1-element `ConvexLUTwirl`. -/
def single (UA : Matrix A A ℂ) (UB : Matrix B B ℂ)
    (hUA : UAᴴ * UA = 1) (hUB : UBᴴ * UB = 1) : ConvexLUTwirl A B where
  num := 1
  w := fun _ => 1
  uA := fun _ => UA
  uB := fun _ => UB
  w_nonneg := fun _ => zero_le_one
  w_sum := by simp
  uA_unitary := fun _ => hUA
  uB_unitary := fun _ => hUB

lemma single_apply (UA : Matrix A A ℂ) (UB : Matrix B B ℂ)
    (hUA : UAᴴ * UA = 1) (hUB : UBᴴ * UB = 1) (X : Matrix (A × B) (A × B) ℂ) :
    (single UA UB hUA hUB).apply X = kron UA UB * X * (kron UA UB)ᴴ := by
  unfold single apply; simp

/-- Composition `Φ₁ ∘ Φ₂` of two finite LU convex combinations. -/
noncomputable def comp (Φ₁ Φ₂ : ConvexLUTwirl A B) : ConvexLUTwirl A B :=
  let e : Fin (Φ₁.num * Φ₂.num) ≃ Fin Φ₁.num × Fin Φ₂.num := finProdFinEquiv.symm
  { num := Φ₁.num * Φ₂.num
    w := fun k => Φ₁.w (e k).1 * Φ₂.w (e k).2
    uA := fun k => Φ₁.uA (e k).1 * Φ₂.uA (e k).2
    uB := fun k => Φ₁.uB (e k).1 * Φ₂.uB (e k).2
    w_nonneg := fun k => mul_nonneg (Φ₁.w_nonneg _) (Φ₂.w_nonneg _)
    w_sum := by
      rw [e.sum_comp (fun p : Fin Φ₁.num × Fin Φ₂.num => Φ₁.w p.1 * Φ₂.w p.2),
        Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, Φ₂.w_sum, mul_one, Φ₁.w_sum]
    uA_unitary := fun k => by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Φ₁.uA (e k).1)ᴴ,
        Φ₁.uA_unitary (e k).1, Matrix.one_mul, Φ₂.uA_unitary (e k).2]
    uB_unitary := fun k => by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Φ₁.uB (e k).1)ᴴ,
        Φ₁.uB_unitary (e k).1, Matrix.one_mul, Φ₂.uB_unitary (e k).2] }

lemma comp_apply (Φ₁ Φ₂ : ConvexLUTwirl A B) (X : Matrix (A × B) (A × B) ℂ) :
    (Φ₁.comp Φ₂).apply X = Φ₁.apply (Φ₂.apply X) := by
  unfold comp apply
  dsimp only
  rw [finProdFinEquiv.symm.sum_comp (fun p : Fin Φ₁.num × Fin Φ₂.num =>
    ((Φ₁.w p.1 * Φ₂.w p.2 : ℝ) : ℂ) •
      (kron (Φ₁.uA p.1 * Φ₂.uA p.2) (Φ₁.uB p.1 * Φ₂.uB p.2) * X *
       (kron (Φ₁.uA p.1 * Φ₂.uA p.2) (Φ₁.uB p.1 * Φ₂.uB p.2))ᴴ)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul, ← smul_smul, Matrix.mul_smul, Matrix.smul_mul, ← kron_mul,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Convex mixture `(1 - p) • Φ₁ + p • Φ₂` of two finite LU convex combinations. -/
noncomputable def mix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Φ₁ Φ₂ : ConvexLUTwirl A B) : ConvexLUTwirl A B :=
  let e : Fin (Φ₁.num + Φ₂.num) ≃ Fin Φ₁.num ⊕ Fin Φ₂.num := finSumFinEquiv.symm
  { num := Φ₁.num + Φ₂.num
    w := fun k => match e k with
      | Sum.inl i => (1 - p) * Φ₁.w i
      | Sum.inr j => p * Φ₂.w j
    uA := fun k => match e k with
      | Sum.inl i => Φ₁.uA i
      | Sum.inr j => Φ₂.uA j
    uB := fun k => match e k with
      | Sum.inl i => Φ₁.uB i
      | Sum.inr j => Φ₂.uB j
    w_nonneg := fun k => by
      cases h : e k with
      | inl i => exact mul_nonneg (by linarith) (Φ₁.w_nonneg i)
      | inr j => exact mul_nonneg hp0 (Φ₂.w_nonneg j)
    w_sum := by
      have h := e.sum_comp (fun s : Fin Φ₁.num ⊕ Fin Φ₂.num =>
        match s with | Sum.inl i => (1 - p) * Φ₁.w i | Sum.inr j => p * Φ₂.w j)
      rw [h, Fintype.sum_sum_type]
      simp only [← Finset.mul_sum, Φ₁.w_sum, Φ₂.w_sum]; ring
    uA_unitary := fun k => by cases e k <;> [exact Φ₁.uA_unitary _; exact Φ₂.uA_unitary _]
    uB_unitary := fun k => by cases e k <;> [exact Φ₁.uB_unitary _; exact Φ₂.uB_unitary _] }

lemma mix_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Φ₁ Φ₂ : ConvexLUTwirl A B) (X : Matrix (A × B) (A × B) ℂ) :
    (mix p hp0 hp1 Φ₁ Φ₂).apply X =
      ((1 - p : ℝ) : ℂ) • Φ₁.apply X + (p : ℂ) • Φ₂.apply X := by
  unfold mix apply
  dsimp only
  have hcongr : ∀ k : Fin (Φ₁.num + Φ₂.num),
      ((match finSumFinEquiv.symm k with | Sum.inl i => (1 - p) * Φ₁.w i | Sum.inr j => p * Φ₂.w j : ℝ) : ℂ) •
        (kron (match finSumFinEquiv.symm k with | Sum.inl i => Φ₁.uA i | Sum.inr j => Φ₂.uA j)
              (match finSumFinEquiv.symm k with | Sum.inl i => Φ₁.uB i | Sum.inr j => Φ₂.uB j) * X *
         (kron (match finSumFinEquiv.symm k with | Sum.inl i => Φ₁.uA i | Sum.inr j => Φ₂.uA j)
               (match finSumFinEquiv.symm k with | Sum.inl i => Φ₁.uB i | Sum.inr j => Φ₂.uB j))ᴴ) =
      match finSumFinEquiv.symm k with
      | Sum.inl i => (((1 - p) * Φ₁.w i : ℝ) : ℂ) •
          (kron (Φ₁.uA i) (Φ₁.uB i) * X * (kron (Φ₁.uA i) (Φ₁.uB i))ᴴ)
      | Sum.inr j => ((p * Φ₂.w j : ℝ) : ℂ) •
          (kron (Φ₂.uA j) (Φ₂.uB j) * X * (kron (Φ₂.uA j) (Φ₂.uB j))ᴴ) := fun k => by
    cases finSumFinEquiv.symm k <;> rfl
  simp_rw [hcongr]
  have h := finSumFinEquiv.symm.sum_comp (fun s : Fin Φ₁.num ⊕ Fin Φ₂.num =>
    match s with
    | Sum.inl i => (((1 - p) * Φ₁.w i : ℝ) : ℂ) •
        (kron (Φ₁.uA i) (Φ₁.uB i) * X * (kron (Φ₁.uA i) (Φ₁.uB i))ᴴ)
    | Sum.inr j => ((p * Φ₂.w j : ℝ) : ℂ) •
        (kron (Φ₂.uA j) (Φ₂.uB j) * X * (kron (Φ₂.uA j) (Φ₂.uB j))ᴴ))
  rw [h, Fintype.sum_sum_type, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by dsimp only; rw [Complex.ofReal_mul, smul_smul]
  · refine Finset.sum_congr rfl fun j _ => by dsimp only; rw [Complex.ofReal_mul, smul_smul]

/-- Build an `LUEligibleTwirl` from an orthogonal-projection family and a `ConvexLUTwirl`
that implements its projection twirl. -/
noncomputable def toLUEligibleTwirl (Φ : ConvexLUTwirl A B)
    (m : ℕ) (proj : Fin m → Matrix (A × B) (A × B) ℂ)
    (herm : ∀ i, (proj i).IsHermitian)
    (idem : ∀ i, proj i * proj i = proj i)
    (orth : ∀ i j, i ≠ j → proj i * proj j = 0)
    (sum_one : ∑ i : Fin m, proj i = 1)
    (trace_pos : ∀ i, 0 < (proj i).trace.re)
    (himpl : ∀ X : Matrix (A × B) (A × B) ℂ,
      (∑ i : Fin m, (((proj i * X).trace / (proj i).trace) : ℂ) • proj i) = Φ.apply X) :
    LUEligibleTwirl A B where
  m := m
  proj := proj
  herm := herm
  idem := idem
  orth := orth
  sum_one := sum_one
  trace_pos := trace_pos
  preserves_SEP := fun σ hσ => by rw [himpl σ]; exact Φ.apply_preserves_SEP hσ
  numLU := Φ.num
  weight := Φ.w
  unitA := Φ.uA
  unitB := Φ.uB
  weight_nonneg := Φ.w_nonneg
  weight_sum := Φ.w_sum
  unitA_unitary := Φ.uA_unitary
  unitB_unitary := Φ.uB_unitary
  apply_eq_lu_avg := fun X => himpl X

end ConvexLUTwirl

/-! ### Part 2: `LUEligibleTwirl` for Qudit & Multi-Qubit Bell-Diagonal States (Prop. 1(a) & Cor. 1(iii)) -/

private lemma weyl_bilateral_mul_quditBellProj (d : ℕ) [NeZero d] (c e' a b : ZMod d) :
    kron (weylOp d c e') (conjMat (weylOp d c e')) * quditBellProj d a b =
      (weylOmega d ^ (e' * a - c * b).val) • quditBellProj d a b := by
  have hweyl_act :
      (kron (weylOp d c e') (conjMat (weylOp d c e'))).mulVec (quditBellVec d a b) =
        (weylOmega d ^ (e' * a - c * b).val) • quditBellVec d a b := by
    ext ⟨x, y⟩
    simp only [Matrix.mulVec, dotProduct, kron, Matrix.kroneckerMap_apply, conjMat,
      Matrix.map_apply, weylOp, quditBellVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (x - c)]
    · rw [Finset.sum_eq_single (y - c)]
      · have hx : x = x - c + c := by ring
        have hy : y = y - c + c := by ring
        rw [if_pos hx, if_pos hy]
        by_cases hxy : x = y + a
        · have hsub : x - c = y - c + a := by rw [hxy]; ring
          rw [if_pos hsub, if_pos hxy]
          have hpow : weylOmega d ^ (e'.val * (x - c).val) *
              star (weylOmega d ^ (e'.val * (y - c).val)) *
              weylOmega d ^ (b.val * (y - c).val) =
              weylOmega d ^ (e' * a - c * b).val * weylOmega d ^ (b.val * y.val) := by
            rw [← weylOmega_pow_zmod_mul, ← weylOmega_pow_zmod_mul, ← weylOmega_pow_zmod_mul,
              ← weylOmega_pow_zmod_mul, weylOmega_star_zmod, ← weylOmega_pow_zmod_add,
              ← weylOmega_pow_zmod_add, ← weylOmega_pow_zmod_add]
            congr 2; rw [hxy]; ring
          calc weylOmega d ^ (e'.val * (x - c).val) * star (weylOmega d ^ (e'.val * (y - c).val)) *
                (((Real.sqrt (d : ℝ))⁻¹ : ℂ) * weylOmega d ^ (b.val * (y - c).val))
              = ((Real.sqrt (d : ℝ))⁻¹ : ℂ) *
                (weylOmega d ^ (e'.val * (x - c).val) * star (weylOmega d ^ (e'.val * (y - c).val)) *
                  weylOmega d ^ (b.val * (y - c).val)) := by ring
            _ = ((Real.sqrt (d : ℝ))⁻¹ : ℂ) *
                (weylOmega d ^ (e' * a - c * b).val * weylOmega d ^ (b.val * y.val)) := by rw [hpow]
            _ = weylOmega d ^ (e' * a - c * b).val *
                (((Real.sqrt (d : ℝ))⁻¹ : ℂ) * weylOmega d ^ (b.val * y.val)) := by ring
        · have hsub : x - c ≠ y - c + a := fun h => hxy (by linear_combination h)
          rw [if_neg hsub, if_neg hxy]; simp
      · intro y' _ hy'
        have hne : y ≠ y' + c := fun h => hy' (by linear_combination -h)
        rw [if_neg hne]; simp
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun y' _ => ?_
      have hne : x ≠ x' + c := fun h => hx' (by linear_combination -h)
      rw [if_neg hne]; simp
    · intro hm; exact absurd (Finset.mem_univ _) hm
  ext p q
  have h1 := congrFun hweyl_act p
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
  simp only [Matrix.mul_apply, quditBellProj, outerProd, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]
  calc ∑ r : ZMod d × ZMod d,
        kron (weylOp d c e') (conjMat (weylOp d c e')) p r *
          (quditBellVec d a b r * star (quditBellVec d a b q))
      = (∑ r : ZMod d × ZMod d,
          kron (weylOp d c e') (conjMat (weylOp d c e')) p r * quditBellVec d a b r) *
          star (quditBellVec d a b q) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
    _ = (weylOmega d ^ (e' * a - c * b).val * quditBellVec d a b p) *
          star (quditBellVec d a b q) := by rw [h1]
    _ = weylOmega d ^ (e' * a - c * b).val *
          (quditBellVec d a b p * star (quditBellVec d a b q)) := by ring

private lemma quditBellProj_mul_eq (d : ℕ) [NeZero d] (ab ab' : ZMod d × ZMod d) :
    quditBellProj d ab.1 ab.2 * quditBellProj d ab'.1 ab'.2 =
      if ab = ab' then quditBellProj d ab.1 ab.2 else 0 := by
  ext p q
  simp only [Matrix.mul_apply, quditBellProj, outerProd, Matrix.of_apply]
  have hdot : ∑ r : ZMod d × ZMod d,
      quditBellVec d ab.1 ab.2 p * star (quditBellVec d ab.1 ab.2 r) *
      (quditBellVec d ab'.1 ab'.2 r * star (quditBellVec d ab'.1 ab'.2 q)) =
      quditBellVec d ab.1 ab.2 p * star (quditBellVec d ab'.1 ab'.2 q) *
      (star (quditBellVec d ab.1 ab.2) ⬝ᵥ quditBellVec d ab'.1 ab'.2) := by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hdot, quditBellVec_orthonormal]
  by_cases h : ab = ab'
  · subst h; simp
  · simp [h]

private lemma quditBellProj_trace_one (d : ℕ) [NeZero d] (ab : ZMod d × ZMod d) :
    (quditBellProj d ab.1 ab.2).trace = 1 := by
  have h1 := quditBellVec_orthonormal d ab.1 ab.2 ab.1 ab.2
  simp only [↓reduceIte, dotProduct, Pi.star_apply] at h1
  simp only [Matrix.trace, Matrix.diag, quditBellProj, outerProd, Matrix.of_apply]
  convert h1 using 1
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

/-- The `d²`-element bilateral Weyl `LUEligibleTwirl` projecting onto the `d²` qudit Bell
projectors indexed by `e : Fin (d * d) ≃ ZMod d × ZMod d`. -/
private noncomputable def weylLUEligibleTwirl (d : ℕ) [NeZero d]
    (e : Fin (d * d) ≃ ZMod d × ZMod d) : LUEligibleTwirl (ZMod d) (ZMod d) :=
  let Φ : ConvexLUTwirl (ZMod d) (ZMod d) :=
    { num := d * d
      w := fun _ => 1 / ((d * d : ℕ) : ℝ)
      uA := fun k => weylOp d (e k).1 (e k).2
      uB := fun k => conjMat (weylOp d (e k).1 (e k).2)
      w_nonneg := fun _ => by positivity
      w_sum := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hne : ((d * d : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne d) (NeZero.ne d))
        field_simp [hne]
      uA_unitary := fun k => weylOp_unitary d (e k).1 (e k).2
      uB_unitary := fun k => by
        rw [← conjMat_conjTranspose, ← conjMat_mul, weylOp_unitary]
        ext i j; by_cases h : i = j <;> simp [conjMat, Matrix.one_apply, h] }
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have htwirl_eq : ∀ Y : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ,
      (∑ i : Fin (d * d), (((quditBellProj d (e i).1 (e i).2 * Y).trace /
        (quditBellProj d (e i).1 (e i).2).trace) : ℂ) • quditBellProj d (e i).1 (e i).2) =
      Φ.apply Y := fun Y => by
    symm
    unfold Φ ConvexLUTwirl.apply
    dsimp only
    rw [← Finset.smul_sum, e.sum_comp (fun ce : ZMod d × ZMod d =>
      kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) * Y *
      (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ)]
    have hY_exp : Y = ∑ ab : ZMod d × ZMod d, ∑ ab' : ZMod d × ZMod d,
        quditBellProj d ab.1 ab.2 * Y * quditBellProj d ab'.1 ab'.2 := by
      calc Y = 1 * Y * 1 := by simp
        _ = (∑ ab : ZMod d × ZMod d, quditBellProj d ab.1 ab.2) * Y *
            (∑ ab' : ZMod d × ZMod d, quditBellProj d ab'.1 ab'.2) := by
              rw [quditBellProj_sum_one]
        _ = _ := by simp only [Matrix.sum_mul, Matrix.mul_sum]; exact Finset.sum_comm
    have hconj_proj : ∀ (ce ab ab' : ZMod d × ZMod d),
        kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) *
          (quditBellProj d ab.1 ab.2 * Y * quditBellProj d ab'.1 ab'.2) *
          (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ =
        (weylOmega d ^ (ce.2 * (ab.1 - ab'.1) - ce.1 * (ab.2 - ab'.2)).val) •
          (quditBellProj d ab.1 ab.2 * Y * quditBellProj d ab'.1 ab'.2) := fun ce ab ab' => by
      have hW := weyl_bilateral_mul_quditBellProj d ce.1 ce.2 ab.1 ab.2
      have hW' : quditBellProj d ab'.1 ab'.2 *
          (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ =
          star (weylOmega d ^ (ce.2 * ab'.1 - ce.1 * ab'.2).val) •
            quditBellProj d ab'.1 ab'.2 := by
        have h1 := congrArg Matrix.conjTranspose
          (weyl_bilateral_mul_quditBellProj d ce.1 ce.2 ab'.1 ab'.2)
        unfold quditBellProj at h1 ⊢
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
          (outerProd_posSemidef _).isHermitian.eq] at h1
        exact h1
      calc kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) *
            (quditBellProj d ab.1 ab.2 * Y * quditBellProj d ab'.1 ab'.2) *
            (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ
          = (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) * quditBellProj d ab.1 ab.2) *
            Y * (quditBellProj d ab'.1 ab'.2 *
              (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = (weylOmega d ^ (ce.2 * ab.1 - ce.1 * ab.2).val *
              star (weylOmega d ^ (ce.2 * ab'.1 - ce.1 * ab'.2).val)) •
              (quditBellProj d ab.1 ab.2 * Y * quditBellProj d ab'.1 ab'.2) := by
            rw [hW, hW', Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = _ := by
            congr 1
            rw [weylOmega_star_zmod, ← weylOmega_pow_zmod_add]
            congr 2; ring
    have hrhs_eq :
        (((1 / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) •
          ∑ ce : ZMod d × ZMod d,
            kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)) * Y *
            (kron (weylOp d ce.1 ce.2) (conjMat (weylOp d ce.1 ce.2)))ᴴ) =
        ∑ ab : ZMod d × ZMod d, (quditBellProj d ab.1 ab.2 * Y).trace •
          quditBellProj d ab.1 ab.2 := by
      conv_lhs => rw [hY_exp]
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      simp_rw [hconj_proj]
      rw [Finset.sum_comm]
      trans (((1 / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) •
        ∑ ab : ZMod d × ZMod d, ∑ ab' : ZMod d × ZMod d,
          (∑ ce : ZMod d × ZMod d,
            weylOmega d ^ (ce.2 * (ab.1 - ab'.1) - ce.1 * (ab.2 - ab'.2)).val) •
            (quditBellProj d ab.1 ab.2 * Y * quditBellProj d ab'.1 ab'.2))
      · congr 1
        refine Finset.sum_congr rfl fun ab _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ab' _ => ?_
        rw [Finset.sum_smul]
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun ab _ => ?_
        rw [Finset.smul_sum, Finset.sum_eq_single ab]
        · have hchar : (∑ ce : ZMod d × ZMod d,
              weylOmega d ^ (ce.2 * (ab.1 - ab.1) - ce.1 * (ab.2 - ab.2)).val) = ((d * d : ℕ) : ℂ) := by
            simp [sub_self, ZMod.card]
          rw [hchar, smul_smul]
          have hcoef : ((1 / ((d * d : ℕ) : ℝ) : ℝ) : ℂ) * ((d * d : ℕ) : ℂ) = 1 := by
            push_cast; field_simp [hd_ne]
          rw [hcoef, one_smul]
          have htr : (quditBellProj d ab.1 ab.2 * Y).trace =
              star (quditBellVec d ab.1 ab.2) ⬝ᵥ Y.mulVec (quditBellVec d ab.1 ab.2) := by
            rw [Matrix.trace_mul_comm]
            exact trace_mul_outerProd Y (quditBellVec d ab.1 ab.2)
          rw [htr]
          ext r s
          simp only [Matrix.mul_apply, quditBellProj, outerProd, Matrix.of_apply,
            Matrix.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Pi.star_apply,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
        · intro ab' _ hne
          have hchar : (∑ ce : ZMod d × ZMod d,
              weylOmega d ^ (ce.2 * (ab.1 - ab'.1) - ce.1 * (ab.2 - ab'.2)).val) = 0 := by
            simp only [Fintype.sum_prod_type]
            have hfact : ∀ c e' : ZMod d,
                weylOmega d ^ (e' * (ab.1 - ab'.1) - c * (ab.2 - ab'.2)).val =
                weylOmega d ^ ((ab.1 - ab'.1) * e').val * weylOmega d ^ ((ab'.2 - ab.2) * c).val := fun c e' => by
              rw [← weylOmega_pow_zmod_add]; congr 2; ring
            simp_rw [hfact, ← Finset.sum_mul, ← Finset.mul_sum, sum_weylOmega_zmod]
            by_cases h1 : ab.1 = ab'.1
            · have h2 : ab'.2 - ab.2 ≠ 0 := sub_ne_zero.mpr fun h => hne (Prod.ext h1 h.symm).symm
              simp [h2]
            · have h1' : ab.1 - ab'.1 ≠ 0 := sub_ne_zero.mpr h1
              simp [h1']
          rw [hchar, zero_smul, smul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hrhs_eq, ← e.sum_comp (fun ab => ((quditBellProj d ab.1 ab.2 * Y).trace) •
      quditBellProj d ab.1 ab.2)]
    refine Finset.sum_congr rfl fun i _ => by rw [quditBellProj_trace_one, div_one]
  Φ.toLUEligibleTwirl (d * d) (fun i => quditBellProj d (e i).1 (e i).2)
    (fun i => (outerProd_posSemidef _).isHermitian)
    (fun i => by simpa using quditBellProj_mul_eq d (e i) (e i))
    (fun i j hij => by
      have hne : e i ≠ e j := fun h => hij (e.injective h)
      simpa [hne] using quditBellProj_mul_eq d (e i) (e j))
    (by rw [e.sum_comp (fun ab => quditBellProj d ab.1 ab.2)]; exact quditBellProj_sum_one d)
    (fun i => by rw [quditBellProj_trace_one]; norm_num)
    htwirl_eq

/-- **Proposition 1(a) (`LUEligibleTwirl` form)**: every `d`-dimensional qudit Bell-diagonal
state `quditBellDiag d p` is LU-eligible via the `d²`-element bilateral Weyl twirl. -/
theorem quditBell_isLUEligible (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ) :
    IsLUEligible (quditBellDiag d p) := by
  let e : Fin (d * d) ≃ ZMod d × ZMod d :=
    (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm
  refine ⟨weylLUEligibleTwirl d e, ?_⟩
  unfold EligibleTwirl.apply weylLUEligibleTwirl ConvexLUTwirl.toLUEligibleTwirl
  dsimp only
  rw [e.sum_comp (fun ab => (((quditBellProj d ab.1 ab.2 * quditBellDiag d p).trace /
    (quditBellProj d ab.1 ab.2).trace) : ℂ) • quditBellProj d ab.1 ab.2)]
  unfold quditBellDiag
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [quditBellProj_trace_one, div_one, Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single ab]
  · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, quditBellProj_mul_eq, if_pos rfl,
      quditBellProj_trace_one, mul_one]
  · intro ab' _ hne
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, quditBellProj_mul_eq, if_neg (Ne.symm hne),
      Matrix.trace_zero, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `k`-fold tensor power of an `LUEligibleTwirl`. -/
noncomputable def LUEligibleTwirl.power {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (T : LUEligibleTwirl A B) (k : ℕ) :
    LUEligibleTwirl (Fin k → A) (Fin k → B) :=
  let eP : Fin (T.m ^ k) ≃ (Fin k → Fin T.m) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let eLU : Fin (T.numLU ^ k) ≃ (Fin k → Fin T.numLU) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let UA_seq : (Fin k → Fin T.numLU) → Matrix (Fin k → A) (Fin k → A) ℂ :=
    fun c => Matrix.of fun a₁ a₂ => ∏ t : Fin k, T.unitA (c t) (a₁ t) (a₂ t)
  let UB_seq : (Fin k → Fin T.numLU) → Matrix (Fin k → B) (Fin k → B) ℂ :=
    fun c => Matrix.of fun b₁ b₂ => ∏ t : Fin k, T.unitB (c t) (b₁ t) (b₂ t)
  have hUA : ∀ c, (UA_seq c)ᴴ * UA_seq c = 1 := fun c => by
    ext a₁ a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, UA_seq, Matrix.of_apply,
      Matrix.one_apply, star_prod]
    calc ∑ a : Fin k → A, (∏ t, star (T.unitA (c t) (a t) (a₁ t))) * (∏ t, T.unitA (c t) (a t) (a₂ t))
        = ∑ a : Fin k → A, ∏ t, star (T.unitA (c t) (a t) (a₁ t)) * T.unitA (c t) (a t) (a₂ t) :=
            Finset.sum_congr rfl fun a _ => Finset.prod_mul_distrib.symm
      _ = ∏ t : Fin k, ∑ x : A, star (T.unitA (c t) x (a₁ t)) * T.unitA (c t) x (a₂ t) :=
            (Fintype.prod_sum (fun (t : Fin k) (x : A) =>
              star (T.unitA (c t) x (a₁ t)) * T.unitA (c t) x (a₂ t))).symm
      _ = ∏ t : Fin k, if a₁ t = a₂ t then 1 else 0 :=
            Finset.prod_congr rfl fun t _ => by
              have h := congrFun (congrFun (T.unitA_unitary (c t)) (a₁ t)) (a₂ t)
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      _ = if a₁ = a₂ then 1 else 0 := by
            by_cases h : a₁ = a₂
            · subst h; simp
            · rw [if_neg h]
              have ⟨t₀, ht₀⟩ : ∃ t, a₁ t ≠ a₂ t := by by_contra hall; push_neg at hall; exact h (funext hall)
              exact Finset.prod_eq_zero (Finset.mem_univ t₀) (if_neg ht₀)
  have hUB : ∀ c, (UB_seq c)ᴴ * UB_seq c = 1 := fun c => by
    ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, UB_seq, Matrix.of_apply,
      Matrix.one_apply, star_prod]
    calc ∑ b : Fin k → B, (∏ t, star (T.unitB (c t) (b t) (b₁ t))) * (∏ t, T.unitB (c t) (b t) (b₂ t))
        = ∑ b : Fin k → B, ∏ t, star (T.unitB (c t) (b t) (b₁ t)) * T.unitB (c t) (b t) (b₂ t) :=
            Finset.sum_congr rfl fun b _ => Finset.prod_mul_distrib.symm
      _ = ∏ t : Fin k, ∑ x : B, star (T.unitB (c t) x (b₁ t)) * T.unitB (c t) x (b₂ t) :=
            (Fintype.prod_sum (fun (t : Fin k) (x : B) =>
              star (T.unitB (c t) x (b₁ t)) * T.unitB (c t) x (b₂ t))).symm
      _ = ∏ t : Fin k, if b₁ t = b₂ t then 1 else 0 :=
            Finset.prod_congr rfl fun t _ => by
              have h := congrFun (congrFun (T.unitB_unitary (c t)) (b₁ t)) (b₂ t)
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      _ = if b₁ = b₂ then 1 else 0 := by
            by_cases h : b₁ = b₂
            · subst h; simp
            · rw [if_neg h]
              have ⟨t₀, ht₀⟩ : ∃ t, b₁ t ≠ b₂ t := by by_contra hall; push_neg at hall; exact h (funext hall)
              exact Finset.prod_eq_zero (Finset.mem_univ t₀) (if_neg ht₀)
  let Φ : ConvexLUTwirl (Fin k → A) (Fin k → B) :=
    { num := T.numLU ^ k
      w := fun i => ∏ t : Fin k, T.weight (eLU i t)
      uA := fun i => UA_seq (eLU i)
      uB := fun i => UB_seq (eLU i)
      w_nonneg := fun i => Finset.prod_nonneg fun t _ => T.weight_nonneg _
      w_sum := by
        rw [eLU.sum_comp (fun c : Fin k → Fin T.numLU => ∏ t : Fin k, T.weight (c t)),
          ← Fintype.prod_sum (fun (_ : Fin k) (c : Fin T.numLU) => T.weight c)]
        simp [T.weight_sum]
      uA_unitary := fun i => hUA (eLU i)
      uB_unitary := fun i => hUB (eLU i) }
  have himpl : ∀ X : Matrix ((Fin k → A) × (Fin k → B)) ((Fin k → A) × (Fin k → B)) ℂ,
      (∑ i : Fin (T.m ^ k),
        (((sectorProj T.toEligibleTwirl k (eP i) * X).trace /
          (sectorProj T.toEligibleTwirl k (eP i)).trace) : ℂ) •
          sectorProj T.toEligibleTwirl k (eP i)) = Φ.apply X := fun X => by
    have h1copy : ∀ (a₁ b₁ a₂ b₂ r₁ s₁ r₂ s₂ : _),
        (∑ i : Fin T.m, (T.proj i (r₂, s₂) (r₁, s₁) / (T.proj i).trace) * T.proj i (a₁, b₁) (a₂, b₂)) =
        ∑ c : Fin T.numLU, (T.weight c : ℂ) *
          (T.unitA c a₁ r₁ * T.unitB c b₁ s₁ * star (T.unitA c a₂ r₂ * T.unitB c b₂ s₂)) := by
      intro a₁ b₁ a₂ b₂ r₁ s₁ r₂ s₂
      let E : Matrix (A × B) (A × B) ℂ := Matrix.of fun p q => if p = (r₁, s₁) ∧ q = (r₂, s₂) then 1 else 0
      have hE := congrFun (congrFun (T.apply_eq_lu_avg E) (a₁, b₁)) (a₂, b₂)
      simp only [EligibleTwirl.apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hE
      have hlhs : ∀ i : Fin T.m, (T.proj i * E).trace = T.proj i (r₂, s₂) (r₁, s₁) := fun i => by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, E, Matrix.of_apply]
        rw [Finset.sum_eq_single (r₂, s₂)]
        · rw [Finset.sum_eq_single (r₁, s₁)] <;> simp +contextual [Ne.symm]
        · intro p _ hp; exact Finset.sum_eq_zero fun q _ => by simp [hp]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hrhs : ∀ c : Fin T.numLU,
          (kron (T.unitA c) (T.unitB c) * E * (kron (T.unitA c) (T.unitB c))ᴴ) (a₁, b₁) (a₂, b₂) =
          T.unitA c a₁ r₁ * T.unitB c b₁ s₁ * star (T.unitA c a₂ r₂ * T.unitB c b₂ s₂) := fun c => by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kron, Matrix.kroneckerMap_apply, E, Matrix.of_apply]
        rw [Finset.sum_eq_single (r₂, s₂)]
        · rw [Finset.sum_eq_single (r₁, s₁)]
          · simp
          · intro q _ hq; simp [hq]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro p _ hp; rw [Finset.sum_eq_zero fun q _ => by simp [hp], zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hlhs, hrhs] at hE
      exact hE
    rw [eP.sum_comp (fun x : Fin k → Fin T.m =>
      (((sectorProj T.toEligibleTwirl k x * X).trace /
        (sectorProj T.toEligibleTwirl k x).trace) : ℂ) • sectorProj T.toEligibleTwirl k x)]
    unfold Φ ConvexLUTwirl.apply
    dsimp only
    rw [eLU.sum_comp (fun c : Fin k → Fin T.numLU =>
      ((∏ t : Fin k, T.weight (c t) : ℝ) : ℂ) •
        (kron (UA_seq c) (UB_seq c) * X * (kron (UA_seq c) (UB_seq c))ᴴ))]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have htr_num : ∀ x : Fin k → Fin T.m,
        (sectorProj T.toEligibleTwirl k x * X).trace =
        ∑ q : (Fin k → A) × (Fin k → B), ∑ p : (Fin k → A) × (Fin k → B),
          (∏ t : Fin k, T.proj (x t) (q.1 t, q.2 t) (p.1 t, p.2 t)) * X p q := fun x => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sectorProj, bipartiteSeq, Matrix.of_apply]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, htr_num, sectorProj, bipartiteSeq_trace]
    simp only [bipartiteSeq, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, kron, Matrix.kroneckerMap_apply, UA_seq, UB_seq,
      Complex.ofReal_prod, star_prod]
    -- Both sides are linear in `X p q` with matching `∏ t` kernel coefficients!
    have hL :
        (∑ x : Fin k → Fin T.m,
          (∑ q : (Fin k → A) × (Fin k → B), ∑ p : (Fin k → A) × (Fin k → B),
            (∏ t : Fin k, T.proj (x t) (q.1 t, q.2 t) (p.1 t, p.2 t)) * X p q) /
          (∏ t : Fin k, (T.proj (x t)).trace) *
          (∏ t : Fin k, T.proj (x t) (a₁ t, b₁ t) (a₂ t, b₂ t))) =
        ∑ q : (Fin k → A) × (Fin k → B), ∑ p : (Fin k → A) × (Fin k → B),
          X p q * ∏ t : Fin k, ∑ i : Fin T.m,
            (T.proj i (q.1 t, q.2 t) (p.1 t, p.2 t) / (T.proj i).trace) * T.proj i (a₁ t, b₁ t) (a₂ t, b₂ t) := by
      simp_rw [Finset.sum_div, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fintype.prod_sum (fun (t : Fin k) (i : Fin T.m) =>
        (T.proj i (q.1 t, q.2 t) (p.1 t, p.2 t) / (T.proj i).trace) * T.proj i (a₁ t, b₁ t) (a₂ t, b₂ t)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib]; ring
    have hR :
        (∑ c : Fin k → Fin T.numLU,
          (∏ t : Fin k, (T.weight (c t) : ℂ)) *
          ∑ q : (Fin k → A) × (Fin k → B),
            (∑ p : (Fin k → A) × (Fin k → B),
              ((∏ t, T.unitA (c t) (a₁ t) (p.1 t)) * (∏ t, T.unitB (c t) (b₁ t) (p.2 t))) * X p q) *
            star ((∏ t, T.unitA (c t) (a₂ t) (q.1 t)) * (∏ t, T.unitB (c t) (b₂ t) (q.2 t)))) =
        ∑ q : (Fin k → A) × (Fin k → B), ∑ p : (Fin k → A) × (Fin k → B),
          X p q * ∏ t : Fin k, ∑ c : Fin T.numLU, (T.weight c : ℂ) *
            (T.unitA c (a₁ t) (p.1 t) * T.unitB c (b₁ t) (p.2 t) *
             star (T.unitA c (a₂ t) (q.1 t) * T.unitB c (b₂ t) (q.2 t))) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fintype.prod_sum (fun (t : Fin k) (c : Fin T.numLU) => (T.weight c : ℂ) *
        (T.unitA c (a₁ t) (p.1 t) * T.unitB c (b₁ t) (p.2 t) *
         star (T.unitA c (a₂ t) (q.1 t) * T.unitB c (b₂ t) (q.2 t)))),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [star_mul', star_prod, Finset.prod_mul_distrib]; ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    congr 1; exact Finset.prod_congr rfl fun t _ => h1copy _ _ _ _ _ _ _ _
  Φ.toLUEligibleTwirl (T.m ^ k)
    (fun i => sectorProj T.toEligibleTwirl k (eP i))
    (fun i => sectorProj_herm T.toEligibleTwirl k (eP i))
    (fun i => sectorProj_idem T.toEligibleTwirl k (eP i))
    (fun i j hij => sectorProj_orth T.toEligibleTwirl k (fun h => hij (eP.injective h)))
    (by rw [eP.sum_comp (fun x => sectorProj T.toEligibleTwirl k x)]; exact sectorProj_sum_one T.toEligibleTwirl k)
    (fun i => sectorProj_trace_pos T.toEligibleTwirl k (eP i))
    himpl

/-- `k`-qubit tensor-product Bell basis projector `⨂_{t=1}^k |Φ_{a_t, b_t}⟩⟨Φ_{a_t, b_t}|`
on `(Fin k → ZMod 2) × (Fin k → ZMod 2)`. -/
noncomputable def multiQubitBellProj (k : ℕ) (f : Fin k → ZMod 2 × ZMod 2) :
    Matrix ((Fin k → ZMod 2) × (Fin k → ZMod 2)) ((Fin k → ZMod 2) × (Fin k → ZMod 2)) ℂ :=
  bipartiteSeq k (fun t => quditBellProj 2 (f t).1 (f t).2)

/-- `k`-qubit state diagonal in the tensor-product qubit Bell basis. -/
noncomputable def multiQubitBellDiag (k : ℕ) (p : (Fin k → ZMod 2 × ZMod 2) → ℝ) :
    Matrix ((Fin k → ZMod 2) × (Fin k → ZMod 2)) ((Fin k → ZMod 2) × (Fin k → ZMod 2)) ℂ :=
  ∑ f : Fin k → ZMod 2 × ZMod 2, (p f : ℂ) • multiQubitBellProj k f

/-- Every `k`-qubit Bell-diagonal state is entrywise real (`r̄ = r`). -/
lemma multiQubitBellDiag_conjMat (k : ℕ) (p : (Fin k → ZMod 2 × ZMod 2) → ℝ) :
    conjMat (multiQubitBellDiag k p) = multiQubitBellDiag k p := by
  unfold multiQubitBellDiag
  have h1 : ∀ a b : ZMod 2, conjMat (quditBellProj 2 a b) = quditBellProj 2 a b := fun a b => by
    rw [(quditBell_conj_eq_swap 2 (fun _ => 0)).1 a b]
    have hneg : -b = b := by fin_cases b <;> rfl
    rw [hneg]
  ext x y
  simp only [conjMat, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.star_def, map_sum, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  have hbp : conjMat (multiQubitBellProj k f) = multiQubitBellProj k f := by
    unfold multiQubitBellProj
    rw [bipartiteSeq_conjMat]
    congr 1; funext t; exact h1 (f t).1 (f t).2
  have := congrFun (congrFun hbp x) y
  simpa [conjMat, Complex.star_def] using this

/-- **Corollary 1(iii)**: every `k`-qubit Bell-diagonal state is LU-eligible. -/
theorem multiQubitBellDiag_isLUEligible (k : ℕ) (p : (Fin k → ZMod 2 × ZMod 2) → ℝ) :
    IsLUEligible (multiQubitBellDiag k p) := by
  let e2 : Fin (2 * 2) ≃ ZMod 2 × ZMod 2 := (Fintype.equivFinOfCardEq (by decide)).symm
  let Tbell2 : LUEligibleTwirl (ZMod 2) (ZMod 2) := weylLUEligibleTwirl 2 e2
  refine ⟨Tbell2.power k, ?_⟩
  let eFk : (Fin k → Fin Tbell2.m) ≃ (Fin k → ZMod 2 × ZMod 2) := Equiv.arrowCongr (Equiv.refl (Fin k)) e2
  have hfix_proj : ∀ f : Fin k → ZMod 2 × ZMod 2,
      (Tbell2.power k).toEligibleTwirl.apply (multiQubitBellProj k f) = multiQubitBellProj k f := fun f => by
    change ∑ i : Fin (Tbell2.m ^ k),
      (((sectorProj Tbell2.toEligibleTwirl k ((Fintype.equivFinOfCardEq (by simp)).symm i) *
          multiQubitBellProj k f).trace /
        (sectorProj Tbell2.toEligibleTwirl k ((Fintype.equivFinOfCardEq (by simp)).symm i)).trace) : ℂ) •
      sectorProj Tbell2.toEligibleTwirl k ((Fintype.equivFinOfCardEq (by simp)).symm i) =
      multiQubitBellProj k f
    rw [(Fintype.equivFinOfCardEq _).symm.sum_comp (fun x : Fin k → Fin Tbell2.m =>
      (((sectorProj Tbell2.toEligibleTwirl k x * multiQubitBellProj k f).trace /
        (sectorProj Tbell2.toEligibleTwirl k x).trace) : ℂ) • sectorProj Tbell2.toEligibleTwirl k x)]
    have hsp_eq : ∀ x : Fin k → Fin Tbell2.m,
        sectorProj Tbell2.toEligibleTwirl k x = multiQubitBellProj k (eFk x) := fun _ => rfl
    have htr1 : ∀ x : Fin k → Fin Tbell2.m, (sectorProj Tbell2.toEligibleTwirl k x).trace = 1 := fun x => by
      rw [sectorProj, bipartiteSeq_trace]
      have : ∀ t : Fin k, (Tbell2.proj (x t)).trace = 1 := fun t => by
        dsimp [Tbell2, weylLUEligibleTwirl, ConvexLUTwirl.toLUEligibleTwirl]
        exact quditBellProj_trace_one 2 (e2 (x t))
      simp [this]
    rw [Finset.sum_eq_single (eFk.symm f)]
    · have heq : multiQubitBellProj k f = sectorProj Tbell2.toEligibleTwirl k (eFk.symm f) := by
        rw [hsp_eq, Equiv.apply_symm_apply]
      rw [heq, sectorProj_idem, htr1, div_one, one_smul]
    · intro x _ hne
      have heq : multiQubitBellProj k f = sectorProj Tbell2.toEligibleTwirl k (eFk.symm f) := by
        rw [hsp_eq, Equiv.apply_symm_apply]
      rw [heq, sectorProj_orth Tbell2.toEligibleTwirl k hne, Matrix.trace_zero, zero_div, zero_smul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  unfold multiQubitBellDiag
  have happ_sum : ∀ (S : Finset (Fin k → ZMod 2 × ZMod 2))
      (g : (Fin k → ZMod 2 × ZMod 2) → Matrix ((Fin k → ZMod 2) × (Fin k → ZMod 2))
        ((Fin k → ZMod 2) × (Fin k → ZMod 2)) ℂ),
      (Tbell2.power k).toEligibleTwirl.apply (∑ f ∈ S, g f) =
        ∑ f ∈ S, (Tbell2.power k).toEligibleTwirl.apply (g f) := fun S g => by
    unfold EligibleTwirl.apply
    simp_rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_div, Finset.sum_smul]
    exact Finset.sum_comm
  have happ_smul : ∀ (c : ℂ) (X : Matrix ((Fin k → ZMod 2) × (Fin k → ZMod 2))
      ((Fin k → ZMod 2) × (Fin k → ZMod 2)) ℂ),
      (Tbell2.power k).toEligibleTwirl.apply (c • X) = c • (Tbell2.power k).toEligibleTwirl.apply X := fun c X => by
    unfold EligibleTwirl.apply
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, smul_smul]
  rw [happ_sum]
  refine Finset.sum_congr rfl fun f _ => by rw [happ_smul, hfix_proj f]

/-! ### Part 3: Finite LU Twirls for `O(d) ⊗ O(d)`-Invariant and Werner States (Cor. 1(i),(ii)) -/

/-- Orthogonal-invariant (`O(d) ⊗ O(d)`-invariant) projector `P₂ = P_+ - Φ_d` on `Fin d × Fin d`. -/
noncomputable def orthSymTracelessProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  symProj d - maxEntProj d

/-- `O(d) ⊗ O(d)`-invariant state `p₁ Φ_d + (p₂ / Tr P₂) (P_+ - Φ_d) + (p₃ / Tr P_-) P_-`. -/
noncomputable def orthInvState (d : ℕ) (p1 p2 p3 : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (p1 : ℂ) • maxEntProj d +
  ((p2 / (((d * (d + 1) : ℕ) : ℝ) / 2 - 1) : ℝ) : ℂ) • orthSymTracelessProj d +
  ((p3 / (((d * (d - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) • antisymProj d

private lemma maxEntProj_apply (d : ℕ) (p q : Fin d × Fin d) :
    maxEntProj d p q = if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℂ) / (d : ℂ) else 0 := by
  simp only [maxEntProj, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  split_ifs <;> simp

private lemma swapOp_conjMat (I : Type*) [DecidableEq I] : conjMat (swapOp I) = swapOp I := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [conjMat, Matrix.map_apply, swapOp, Matrix.of_apply]
  split_ifs <;> simp

private lemma symProj_conjMat (d : ℕ) : conjMat (symProj d) = symProj d := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [symProj, conjMat, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, swapOp, Matrix.of_apply, smul_eq_mul, Complex.star_def, map_mul, map_add,
    Complex.conj_ofReal]
  split_ifs <;> simp

private lemma antisymProj_conjMat (d : ℕ) : conjMat (antisymProj d) = antisymProj d := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [antisymProj, conjMat, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, swapOp, Matrix.of_apply, smul_eq_mul, Complex.star_def, map_mul, map_sub,
    Complex.conj_ofReal]
  split_ifs <;> simp

private lemma maxEntProj_conjMat (d : ℕ) : conjMat (maxEntProj d) = maxEntProj d := by
  ext p q; simp only [maxEntProj_apply, conjMat, Matrix.map_apply]
  split_ifs <;> simp

lemma wernerState_conjMat (d : ℕ) (x : ℝ) : conjMat (wernerState d x) = wernerState d x := by
  unfold wernerState
  ext p q
  have h1 := congrFun (congrFun (antisymProj_conjMat d) p) q
  have h2 := congrFun (congrFun (symProj_conjMat d) p) q
  simp only [conjMat, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.star_def, map_add, map_mul, Complex.conj_ofReal] at h1 h2 ⊢
  rw [h1, h2]

lemma orthInvState_conjMat (d : ℕ) (p1 p2 p3 : ℝ) :
    conjMat (orthInvState d p1 p2 p3) = orthInvState d p1 p2 p3 := by
  unfold orthInvState orthSymTracelessProj
  ext p q
  have h1 := congrFun (congrFun (maxEntProj_conjMat d) p) q
  have h2 := congrFun (congrFun (symProj_conjMat d) p) q
  have h3 := congrFun (congrFun (antisymProj_conjMat d) p) q
  simp only [conjMat, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.star_def, map_add, map_sub, map_mul, Complex.conj_ofReal] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

/-- Helper: trace of `symProj d`, `antisymProj d`, `maxEntProj d`, and `orthSymTracelessProj d`. -/
private lemma trace_maxEntProj_fin (d : ℕ) (hd : 1 ≤ d) :
    (maxEntProj d).trace = 1 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Matrix.trace, Matrix.diag, maxEntProj_apply, Matrix.of_apply, Fintype.sum_prod_type]
  have h1 : ∀ i : Fin d, (∑ j : Fin d, if i = j ∧ i = j then (1 : ℂ) / (d : ℂ) else 0) = 1 / (d : ℂ) := fun i => by
    rw [Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd0]

private lemma trace_symProj_fin (d : ℕ) :
    (symProj d).trace = ((((d * (d + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ) := by
  have htrF : (swapOp (Fin d)).trace = (d : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, swapOp, Matrix.of_apply, Fintype.sum_prod_type]
    have h1 : ∀ i : Fin d, (∑ j : Fin d, if i = j ∧ j = i then (1 : ℂ) else 0) = 1 := fun i => by
      rw [Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [symProj, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, htrF, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul]
  push_cast; ring

private lemma trace_antisymProj_fin (d : ℕ) (hd : 1 ≤ d) :
    (antisymProj d).trace = ((((d * (d - 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ) := by
  have htrF : (swapOp (Fin d)).trace = (d : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, swapOp, Matrix.of_apply, Fintype.sum_prod_type]
    have h1 : ∀ i : Fin d, (∑ j : Fin d, if i = j ∧ j = i then (1 : ℂ) else 0) = 1 := fun i => by
      rw [Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [antisymProj, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, htrF, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul]
  push_cast [Nat.cast_sub hd]; ring

private lemma trace_orthSymTracelessProj (d : ℕ) (hd : 1 ≤ d) :
    (orthSymTracelessProj d).trace = ((((d * (d + 1) : ℕ) : ℝ) / 2 - 1 : ℝ) : ℂ) := by
  rw [orthSymTracelessProj, Matrix.trace_sub, trace_symProj_fin, trace_maxEntProj_fin d hd]
  push_cast; ring

private lemma swapOp_mul_swapOp (I : Type*) [Fintype I] [DecidableEq I] :
    swapOp I * swapOp I = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, swapOp, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b₁]
  · rw [Finset.sum_eq_single a₁]
    · by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;> simp [h1, h2]
    · intro y _ hy; simp [Ne.symm hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma swapOp_mul_maxEntProj (d : ℕ) :
    swapOp (Fin d) * maxEntProj d = maxEntProj d := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, swapOp, maxEntProj_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b₁]
  · rw [Finset.sum_eq_single a₁]
    · by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2, eq_comm]
    · intro y _ hy; simp [Ne.symm hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma maxEntProj_mul_swapOp (d : ℕ) :
    maxEntProj d * swapOp (Fin d) = maxEntProj d := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, swapOp, maxEntProj_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b₂]
  · rw [Finset.sum_eq_single a₂]
    · by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2, eq_comm]
    · intro y _ hy; simp [hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma maxEntProj_idem (d : ℕ) (hd : 1 ≤ d) :
    maxEntProj d * maxEntProj d = maxEntProj d := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, maxEntProj_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂
  · subst h1; subst h2
    have hsum : ∀ x : Fin d, (∑ y : Fin d, (if x = y then (1 : ℂ) / (d : ℂ) else 0) *
        (if x = y then (1 : ℂ) / (d : ℂ) else 0)) = (1 / (d : ℂ)) * (1 / (d : ℂ)) := fun x => by
      rw [Finset.sum_eq_single x] <;> simp +contextual [Ne.symm]
    simp only [true_and, and_true, ↓reduceIte, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd0]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma symProj_idem (d : ℕ) : symProj d * symProj d = symProj d := by
  unfold symProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.one_mul, Matrix.mul_one, swapOp_mul_swapOp]
  ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring

private lemma antisymProj_idem (d : ℕ) : antisymProj d * antisymProj d = antisymProj d := by
  unfold antisymProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.one_mul, Matrix.mul_one, swapOp_mul_swapOp]
  ext p q; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring

private lemma symProj_mul_antisymProj (d : ℕ) : symProj d * antisymProj d = 0 := by
  unfold symProj antisymProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.one_mul, Matrix.mul_one, swapOp_mul_swapOp]
  ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul]; ring

private lemma antisymProj_mul_symProj (d : ℕ) : antisymProj d * symProj d = 0 := by
  unfold symProj antisymProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.one_mul, Matrix.mul_one, swapOp_mul_swapOp]
  ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul]; ring

private lemma symProj_mul_maxEntProj (d : ℕ) : symProj d * maxEntProj d = maxEntProj d := by
  unfold symProj; rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, swapOp_mul_maxEntProj]
  ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring

private lemma maxEntProj_mul_symProj (d : ℕ) : maxEntProj d * symProj d = maxEntProj d := by
  unfold symProj; rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, maxEntProj_mul_swapOp]
  ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring

private lemma antisymProj_mul_maxEntProj (d : ℕ) : antisymProj d * maxEntProj d = 0 := by
  unfold antisymProj; rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, swapOp_mul_maxEntProj, sub_self, smul_zero]

private lemma maxEntProj_mul_antisymProj (d : ℕ) : maxEntProj d * antisymProj d = 0 := by
  unfold antisymProj; rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, maxEntProj_mul_swapOp, sub_self, smul_zero]

/-- Signed permutation unitary `U_{s,π} |j⟩ = (if s j then -1 else 1) |π j⟩` on `Fin d`. -/
private def signedPermMat (d : ℕ) (s : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if i = π j then (if s j then -1 else 1) else 0

private lemma signedPermMat_unitary (d : ℕ) (s : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    (signedPermMat d s π)ᴴ * signedPermMat d s π = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, signedPermMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (π j₁)]
  · by_cases h : j₁ = j₂
    · subst h; cases s j₁ <;> simp
    · have hne : π j₁ ≠ π j₂ := fun h' => h (π.injective h')
      simp [h, hne]
  · intro i _ hi; simp [hi]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- The signed-permutation twirl `T_{B_d}` as a finite `ConvexLUTwirl`. -/
private noncomputable def signedPermTwirl (d : ℕ) : ConvexLUTwirl (Fin d) (Fin d) :=
  let G := (Fin d → Bool) × Equiv.Perm (Fin d)
  let N := Fintype.card G
  let e : Fin N ≃ G := (Fintype.equivFin G).symm
  { num := N
    w := fun _ => 1 / (N : ℝ)
    uA := fun k => signedPermMat d (e k).1 (e k).2
    uB := fun k => signedPermMat d (e k).1 (e k).2
    w_nonneg := fun _ => by positivity
    w_sum := by
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN]
    uA_unitary := fun k => signedPermMat_unitary d (e k).1 (e k).2
    uB_unitary := fun k => signedPermMat_unitary d (e k).1 (e k).2 }

/-- Exact 4-sector action of `signedPermTwirl d`:
projects onto `{P₁ = Φ_d, D₀ = D - Φ_d, Q_off = P_+ - D, P₃ = P_-}`. -/
private lemma signedPermTwirl_apply (d : ℕ) (hd : 2 ≤ d)
    (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    let P1 := maxEntProj d
    let D0 := diagProj d - maxEntProj d
    let Qoff := symProj d - diagProj d
    let P3 := antisymProj d
    (signedPermTwirl d).apply X =
      ((P1 * X).trace / P1.trace) • P1 +
      ((D0 * X).trace / D0.trace) • D0 +
      ((Qoff * X).trace / Qoff.trace) • Qoff +
      ((P3 * X).trace / P3.trace) • P3 := by
  intro P1 D0 Qoff P3
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : ((d : ℂ) - 1) ≠ 0 := by
    have : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    intro h; have := congrArg Complex.re h; simp at this; linarith
  -- Compute traces of the 4 sectors:
  have htr_D : (diagProj d).trace = (d : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, diagProj, Matrix.of_apply, Fintype.sum_prod_type]
    have h1 : ∀ i : Fin d, (∑ j : Fin d, if i = j then (1 : ℂ) else 0) = 1 := fun i => by
      rw [Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]
    simp only [and_true, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have htr_P1 : P1.trace = 1 := trace_maxEntProj_fin d (by omega)
  have htr_D0 : D0.trace = (d : ℂ) - 1 := by
    dsimp [D0]; rw [Matrix.trace_sub, htr_D, htr_P1]
  have htr_Qoff : Qoff.trace = (d : ℂ) * ((d : ℂ) - 1) / 2 := by
    dsimp [Qoff]; rw [Matrix.trace_sub, trace_symProj_fin, htr_D]; push_cast; ring
  have htr_P3 : P3.trace = (d : ℂ) * ((d : ℂ) - 1) / 2 := by
    dsimp [P3]; rw [trace_antisymProj_fin d (by omega), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
  -- Evaluate the 4 raw traces in terms of entry sums:
  let s_diag : ℂ := ∑ a : Fin d, X (a, a) (a, a)
  let s_offD : ℂ := ∑ a : Fin d, ∑ b : Fin d, if a ≠ b then X (a, a) (b, b) else 0
  let s_same : ℂ := ∑ a : Fin d, ∑ b : Fin d, if a ≠ b then X (a, b) (a, b) else 0
  let s_swap : ℂ := ∑ a : Fin d, ∑ b : Fin d, if a ≠ b then X (a, b) (b, a) else 0
  have htr_DX : (diagProj d * X).trace = s_diag := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, diagProj, Matrix.of_apply,
      Fintype.sum_prod_type, s_diag]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a] <;> simp +contextual [Ne.symm]
      · intro c _ hc; exact Finset.sum_eq_zero fun e _ => by simp [Prod.mk.injEq, Ne.symm hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro b _ hb; exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => by simp [Ne.symm hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have htr_P1X : (P1 * X).trace = (s_diag + s_offD) / (d : ℂ) := by
    simp only [P1, Matrix.trace, Matrix.diag, Matrix.mul_apply, maxEntProj_apply, Matrix.of_apply,
      Fintype.sum_prod_type, s_diag, s_offD]
    have h1 : ∀ a : Fin d, (∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (if a = b ∧ c = e then (1 : ℂ) / (d : ℂ) else 0) * X (c, e) (a, b)) =
        (1 / (d : ℂ)) * (X (a, a) (a, a) + ∑ c : Fin d, if a ≠ c then X (c, c) (a, a) else 0) := fun a => by
      rw [Finset.sum_eq_single a]
      · have h2 : ∀ c : Fin d, (∑ e : Fin d, (if a = a ∧ c = e then (1 : ℂ) / (d : ℂ) else 0) * X (c, e) (a, a)) =
            (1 / (d : ℂ)) * X (c, c) (a, a) := fun c => by
          rw [Finset.sum_eq_single c] <;> simp +contextual [Ne.symm]
        rw [Finset.sum_congr rfl fun c _ => h2 c, ← Finset.mul_sum]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext c; simp [ne_comm]) fun c _ => rfl
      · intro b _ hb; exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => by simp [Ne.symm hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hcomm : (∑ a : Fin d, ∑ c : Fin d, if a ≠ c then X (c, c) (a, a) else 0) =
        ∑ a : Fin d, ∑ b : Fin d, if a ≠ b then X (a, a) (b, b) else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        by_cases h : a = b <;> simp [h, ne_comm]
    rw [hcomm]; ring
  have htr_IX : X.trace = s_diag + s_same := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, s_diag, s_same, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext b; simp [ne_comm]) fun b _ => rfl
  have htr_FX' : (swapOp (Fin d) * X).trace = s_diag + s_swap := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapOp, Matrix.of_apply,
      Fintype.sum_prod_type, s_diag, s_swap]
    have h1 : ∀ a b : Fin d, (∑ c : Fin d, ∑ e : Fin d,
        (if a = e ∧ b = c then (1 : ℂ) else 0) * X (c, e) (a, b)) = X (b, a) (a, b) := fun a b => by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a] <;> simp +contextual [Ne.symm]
      · intro c _ hc; exact Finset.sum_eq_zero fun e _ => by simp [Ne.symm hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [h1]
    have hsplit : (∑ a : Fin d, ∑ b : Fin d, X (b, a) (a, b)) =
        (∑ a : Fin d, X (a, a) (a, a)) + ∑ a : Fin d, ∑ b : Fin d, if a ≠ b then X (b, a) (a, b) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext b; simp [ne_comm]) fun b _ => rfl
    rw [hsplit]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      by_cases h : a = b <;> simp [h, ne_comm]
  -- Now compare entrywise at `((i, j), (k, l))`!
  ext ⟨i, j⟩ ⟨k, l⟩
  -- Compute LHS = `(signedPermTwirl d).apply X (i, j) (k, l)`:
  have hLHS : (signedPermTwirl d).apply X (i, j) (k, l) =
      (1 / ((Fintype.card (Fin d → Bool) : ℂ) * (Fintype.card (Equiv.Perm (Fin d)) : ℂ))) *
      ∑ π : Equiv.Perm (Fin d),
        (∑ s : Fin d → Bool,
          ((if s (π.symm i) then (-1 : ℂ) else 1) * (if s (π.symm j) then (-1 : ℂ) else 1) *
           (if s (π.symm k) then (-1 : ℂ) else 1) * (if s (π.symm l) then (-1 : ℂ) else 1))) *
        X (π.symm i, π.symm j) (π.symm k, π.symm l) := by
    unfold signedPermTwirl ConvexLUTwirl.apply
    dsimp only
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [(Fintype.equivFin ((Fin d → Bool) × Equiv.Perm (Fin d))).symm.sum_comp
      (fun g : (Fin d → Bool) × Equiv.Perm (Fin d) =>
        (kron (signedPermMat d g.1 g.2) (signedPermMat d g.1 g.2) * X *
         (kron (signedPermMat d g.1 g.2) (signedPermMat d g.1 g.2))ᴴ) (i, j) (k, l)),
      Fintype.sum_prod_type, Finset.sum_comm]
    have hcard : (((Fintype.card ((Fin d → Bool) × Equiv.Perm (Fin d)) : ℕ) : ℝ) : ℂ) =
        (Fintype.card (Fin d → Bool) : ℂ) * (Fintype.card (Equiv.Perm (Fin d)) : ℂ) := by
      rw [Fintype.card_prod]; push_cast; rfl
    rw [Complex.ofReal_div, Complex.ofReal_one, hcard]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kron, Matrix.kroneckerMap_apply,
      signedPermMat, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (π.symm k)]
    · rw [Finset.sum_eq_single (π.symm l)]
      · rw [Finset.sum_eq_single (π.symm i)]
        · rw [Finset.sum_eq_single (π.symm j)]
          · simp only [Equiv.apply_symm_apply, ↓reduceIte]
            have hstar : ∀ b : Bool, star (if b then (-1 : ℂ) else 1) = if b then -1 else 1 := fun b => by
              cases b <;> simp
            rw [star_mul', hstar, hstar]; ring
          · intro b _ hb; have hne : j ≠ π b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by
            have hne : i ≠ π a := fun h => ha (by rw [h, Equiv.symm_apply_apply])
            simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro b _ hb; have hne : l ≠ π b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by
        have hne : k ≠ π a := fun h => ha (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Sign sum over `s : Fin d → Bool` vanishes unless `{i, j, k, l}` pairs up!
  have hsign_sum : ∀ (a b c e : Fin d),
      (∑ s : Fin d → Bool,
        ((if s a then (-1 : ℂ) else 1) * (if s b then (-1 : ℂ) else 1) *
         (if s c then (-1 : ℂ) else 1) * (if s e then (-1 : ℂ) else 1))) =
      if (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c) then
        (Fintype.card (Fin d → Bool) : ℂ)
      else 0 := fun a b c e => by
    by_cases hpair : (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c)
    · rw [if_pos hpair]
      have h1 : ∀ s : Fin d → Bool,
          (if s a then (-1 : ℂ) else 1) * (if s b then (-1 : ℂ) else 1) *
          (if s c then (-1 : ℂ) else 1) * (if s e then (-1 : ℂ) else 1) = 1 := fun s => by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases s a <;> cases s c <;> simp
        · cases s a <;> cases s b <;> simp
        · cases s a <;> cases s b <;> simp
      simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    · rw [if_neg hpair]
      -- Some element `x₀ ∈ {a, b, c, e}` appears an odd number of times (1 or 3)!
      have hex : ∃ x₀ : Fin d,
          ((if a = x₀ then 1 else 0) + (if b = x₀ then 1 else 0) +
           (if c = x₀ then 1 else 0) + (if e = x₀ then 1 else 0)) % 2 = 1 := by
        by_cases hab : a = b
        · subst hab
          have hce : c ≠ e := fun h => hpair (Or.inl ⟨rfl, h⟩)
          by_cases hac : a = c
          · subst hac; refine ⟨e, ?_⟩; simp [hce, Ne.symm hce]
          · refine ⟨c, ?_⟩; simp [hac, hce, Ne.symm hac, Ne.symm hce]
        · by_cases hac : a = c
          · subst hac
            have hbe : b ≠ e := fun h => hpair (Or.inr (Or.inl ⟨rfl, h⟩))
            by_cases hae : a = e
            · subst hae; refine ⟨b, ?_⟩; simp [hab, hbe, Ne.symm hab, Ne.symm hbe]
            · refine ⟨e, ?_⟩; simp [hae, hbe, Ne.symm hae, Ne.symm hbe]
          · by_cases hae : a = e
            · subst hae
              have hbc : b ≠ c := fun h => hpair (Or.inr (Or.inr ⟨rfl, h⟩))
              refine ⟨b, ?_⟩; simp [hab, hbc, Ne.symm hab, Ne.symm hbc]
            · refine ⟨a, ?_⟩; simp [hab, hac, hae, Ne.symm hab, Ne.symm hac, Ne.symm hae]
      obtain ⟨x₀, hx₀⟩ := hex
      -- Involution `flip x₀` negates every term!
      let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
        { toFun := fun s t => if t = x₀ then !(s t) else s t
          invFun := fun s t => if t = x₀ then !(s t) else s t
          left_inv := fun s => funext fun t => by dsimp; split_ifs <;> simp
          right_inv := fun s => funext fun t => by dsimp; split_ifs <;> simp }
      have hneg : ∀ s : Fin d → Bool,
          ((if flip s a then (-1 : ℂ) else 1) * (if flip s b then (-1 : ℂ) else 1) *
           (if flip s c then (-1 : ℂ) else 1) * (if flip s e then (-1 : ℂ) else 1)) =
          -((if s a then (-1 : ℂ) else 1) * (if s b then (-1 : ℂ) else 1) *
            (if s c then (-1 : ℂ) else 1) * (if s e then (-1 : ℂ) else 1)) := fun s => by
        have hf : ∀ y : Fin d, (if flip s y then (-1 : ℂ) else 1) =
            (if y = x₀ then (-1 : ℂ) else 1) * (if s y then (-1 : ℂ) else 1) := fun y => by
          dsimp only [flip]; by_cases hy : y = x₀
          · simp only [hy, ↓reduceIte]; cases hsy : s x₀ <;> simp [hsy]
          · simp [hy]
        rw [hf a, hf b, hf c, hf e]
        have hprod : (if a = x₀ then (-1 : ℂ) else 1) * (if b = x₀ then (-1 : ℂ) else 1) *
            (if c = x₀ then (-1 : ℂ) else 1) * (if e = x₀ then (-1 : ℂ) else 1) = -1 := by
          by_cases ha : a = x₀ <;> by_cases hb : b = x₀ <;> by_cases hc : c = x₀ <;> by_cases he : e = x₀ <;>
            simp [ha, hb, hc, he] at hx₀ ⊢
        calc ((if a = x₀ then (-1 : ℂ) else 1) * (if s a then (-1 : ℂ) else 1)) *
             ((if b = x₀ then (-1 : ℂ) else 1) * (if s b then (-1 : ℂ) else 1)) *
             ((if c = x₀ then (-1 : ℂ) else 1) * (if s c then (-1 : ℂ) else 1)) *
             ((if e = x₀ then (-1 : ℂ) else 1) * (if s e then (-1 : ℂ) else 1))
            = ((if a = x₀ then (-1 : ℂ) else 1) * (if b = x₀ then (-1 : ℂ) else 1) *
               (if c = x₀ then (-1 : ℂ) else 1) * (if e = x₀ then (-1 : ℂ) else 1)) *
              ((if s a then (-1 : ℂ) else 1) * (if s b then (-1 : ℂ) else 1) *
               (if s c then (-1 : ℂ) else 1) * (if s e then (-1 : ℂ) else 1)) := by ring
          _ = _ := by rw [hprod]; ring
      have hS := flip.sum_comp (fun s : Fin d → Bool =>
        (if s a then (-1 : ℂ) else 1) * (if s b then (-1 : ℂ) else 1) *
        (if s c then (-1 : ℂ) else 1) * (if s e then (-1 : ℂ) else 1))
      simp_rw [hneg, Finset.sum_neg_distrib] at hS
      have h2 : (2 : ℂ) * ∑ s : Fin d → Bool,
          (if s a then (-1 : ℂ) else 1) * (if s b then (-1 : ℂ) else 1) *
          (if s c then (-1 : ℂ) else 1) * (if s e then (-1 : ℂ) else 1) = 0 := by
        linear_combination -hS
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Permutation averages over `S_d` for 1-point and 2-point evaluations:
  have hperm1 : ∀ (i₀ : Fin d) (f : Fin d → ℂ),
      (∑ π : Equiv.Perm (Fin d), f (π.symm i₀)) =
        ((Fintype.card (Equiv.Perm (Fin d)) : ℂ) / (d : ℂ)) * ∑ a : Fin d, f a := fun i₀ f => by
    have h1 : ∀ a : Fin d, (Finset.univ.filter fun π : Equiv.Perm (Fin d) => π.symm i₀ = a).card * d =
        Fintype.card (Equiv.Perm (Fin d)) := fun a => by
      have hcard_eq : ∀ b : Fin d,
          (Finset.univ.filter fun π : Equiv.Perm (Fin d) => π.symm i₀ = b).card =
          (Finset.univ.filter fun π : Equiv.Perm (Fin d) => π.symm i₀ = a).card := fun b => by
        let τ : Equiv.Perm (Fin d) := Equiv.swap a b
        refine Finset.card_bij (fun π _ => π * τ) ?_ ?_ ?_
        · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          have hsym : (π * τ).symm i₀ = τ.symm (π.symm i₀) := rfl
          rw [hsym, hπ]; exact Equiv.swap_apply_right a b
        · intro π₁ _ π₂ _ h; exact mul_right_cancel h
        · intro π hπ; refine ⟨π * τ, ?_, by simp [τ, mul_assoc]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          have hsym : (π * τ).symm i₀ = τ.symm (π.symm i₀) := rfl
          rw [hsym, hπ]; exact Equiv.swap_apply_left a b
      have htot := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin d) => π.symm i₀)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simp_rw [hcard_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
      rw [mul_comm]; exact htot.symm
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
      (t := (Finset.univ : Finset (Fin d))) (g := fun π => π.symm i₀) (fun _ _ => Finset.mem_univ _)
      (fun π => f (π.symm i₀))
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl (fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]), Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.filter fun π : Equiv.Perm (Fin d) => π.symm i₀ = a).card : ℂ) =
        (Fintype.card (Equiv.Perm (Fin d)) : ℂ) / (d : ℂ) := by
      have h := congrArg (fun n : ℕ => (n : ℂ)) (h1 a)
      push_cast at h; exact eq_div_of_mul_eq hd_ne h
    rw [hc]
  have hperm2 : ∀ (i₀ j₀ : Fin d), i₀ ≠ j₀ → ∀ (f : Fin d → Fin d → ℂ),
      (∑ π : Equiv.Perm (Fin d), f (π.symm i₀) (π.symm j₀)) =
        ((Fintype.card (Equiv.Perm (Fin d)) : ℂ) / ((d : ℂ) * ((d : ℂ) - 1))) *
        ∑ a : Fin d, ∑ b : Fin d, if a ≠ b then f a b else 0 := fun i₀ j₀ hij f => by
    -- Same transitivity of `S_d` on ordered distinct pairs `(a, b)` with `a ≠ b`:
    let pairs : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    have hpairs_card : pairs.card = d * (d - 1) := by
      have h1 : pairs.card + d = d * d := by
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d × Fin d)))
          (p := fun p : Fin d × Fin d => p.1 ≠ p.2)
        have hdiag : (Finset.univ.filter fun p : Fin d × Fin d => ¬p.1 ≠ p.2).card = d := by
          have : (Finset.univ.filter fun p : Fin d × Fin d => ¬p.1 ≠ p.2) =
              Finset.univ.image (fun a : Fin d => (a, a)) := by
            ext ⟨a, b⟩; simp [eq_comm]
          rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]; simp
        rw [hdiag] at hpart
        simpa [pairs] using hpart
      have : d * (d - 1) + d = d * d := by
        cases d with | zero => omega | succ m => simp [Nat.mul_succ, add_comm]
      omega
    have hcard_eq : ∀ p₁ p₂ : Fin d × Fin d, p₁ ∈ pairs → p₂ ∈ pairs →
        (Finset.univ.filter fun π : Equiv.Perm (Fin d) => (π.symm i₀, π.symm j₀) = p₁).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin d) => (π.symm i₀, π.symm j₀) = p₂).card := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hp₁ hp₂
      have hne1 : a₁ ≠ b₁ := (Finset.mem_filter.mp hp₁).2
      have hne2 : a₂ ≠ b₂ := (Finset.mem_filter.mp hp₂).2
      -- Build `τ ∈ S_d` with `τ a₁ = a₂` and `τ b₁ = b₂`:
      let τ₁ := Equiv.swap a₁ a₂
      let τ₂ := Equiv.swap (τ₁ b₁) b₂
      let τ : Equiv.Perm (Fin d) := τ₁.trans τ₂
      have hτa : τ a₁ = a₂ := by
        dsimp [τ, τ₁, τ₂]; rw [Equiv.swap_apply_left]
        have h1 : τ₁ b₁ ≠ a₂ := fun h => hne1 (by
          have h' := congrArg τ₁ h
          simpa [τ₁] using h'.symm)
        exact Equiv.swap_apply_of_ne_of_ne h1.symm hne2
      have hτb : τ b₁ = b₂ := by dsimp [τ, τ₂]; exact Equiv.swap_apply_left _ _
      refine Finset.card_bij (fun π _ => π * τ.symm) ?_ ?_ ?_
      · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hπ ⊢
        have hsym : ∀ x, (π * τ.symm).symm x = τ (π.symm x) := fun _ => rfl
        exact ⟨by rw [hsym, hπ.1, hτa], by rw [hsym, hπ.2, hτb]⟩
      · intro π₁ _ π₂ _ h; exact mul_right_cancel h
      · intro π hπ; refine ⟨π * τ, ?_, by
          change (π * τ) * τ.symm = π; rw [mul_assoc, show τ * τ.symm = 1 from mul_inv_cancel τ, mul_one]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hπ ⊢
        have hτia : τ.symm a₂ = a₁ := by rw [← hτa, Equiv.symm_apply_apply]
        have hτib : τ.symm b₂ = b₁ := by rw [← hτb, Equiv.symm_apply_apply]
        have hsym : ∀ x, (π * τ).symm x = τ.symm (π.symm x) := fun _ => rfl
        exact ⟨by rw [hsym, hπ.1, hτia], by rw [hsym, hπ.2, hτib]⟩
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
      (t := pairs) (g := fun π => (π.symm i₀, π.symm j₀))
      (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hij (π.symm.injective h)⟩)
      (fun π => f (π.symm i₀) (π.symm j₀))
    rw [← hfib]
    have hrhs_pairs : (∑ a : Fin d, ∑ b : Fin d, if a ≠ b then f a b else 0) = ∑ p ∈ pairs, f p.1 p.2 := by
      symm; rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [hrhs_pairs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_congr rfl (fun π hπ => by
      have h := (Finset.mem_filter.mp hπ).2
      rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]), Finset.sum_const, nsmul_eq_mul]
    have htot := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin d) => (π.symm i₀, π.symm j₀))
      (s := Finset.univ) (t := pairs)
      (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hij (π.symm.injective h)⟩)
    rw [Finset.sum_congr rfl (fun q hq => hcard_eq q p hq hp), Finset.sum_const, smul_eq_mul, hpairs_card] at htot
    have hc : ((Finset.univ.filter fun π : Equiv.Perm (Fin d) => (π.symm i₀, π.symm j₀) = p).card : ℂ) =
        (Fintype.card (Equiv.Perm (Fin d)) : ℂ) / ((d : ℂ) * ((d : ℂ) - 1)) := by
      have h := congrArg (fun n : ℕ => (n : ℂ)) htot.symm
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h
      exact eq_div_of_mul_eq (mul_ne_zero hd_ne hd1_ne) (by rw [mul_comm]; exact h)
    rw [hc]
  -- Simplify LHS using `hsign_sum`, `hperm1`, `hperm2`:
  rw [hLHS]
  simp_rw [hsign_sum]
  have hcond_eq : ∀ π : Equiv.Perm (Fin d),
      ((π.symm i = π.symm j ∧ π.symm k = π.symm l) ∨
       (π.symm i = π.symm k ∧ π.symm j = π.symm l) ∨
       (π.symm i = π.symm l ∧ π.symm j = π.symm k)) ↔
      ((i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)) := fun π => by
    simp [π.symm.injective.eq_iff]
  simp_rw [hcond_eq]
  -- Simplify RHS entries using `htr_P1X`, `htr_DX`, `htr_IX`, `htr_FX'`:
  have htr_D0X : (D0 * X).trace = s_diag - (s_diag + s_offD) / (d : ℂ) := by
    dsimp [D0]; rw [Matrix.sub_mul, Matrix.trace_sub, htr_DX, htr_P1X]
  have htr_QoffX : (Qoff * X).trace = (s_same + s_swap) / 2 := by
    dsimp [Qoff, symProj]
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_add, htr_IX, htr_FX', htr_DX, Complex.real_smul]
    push_cast; ring
  have htr_P3X : (P3 * X).trace = (s_same - s_swap) / 2 := by
    dsimp [P3, antisymProj]
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub,
      htr_IX, htr_FX', Complex.real_smul]
    push_cast; ring
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, htr_P1X, htr_D0X, htr_QoffX, htr_P3X,
    htr_P1, htr_D0, htr_Qoff, htr_P3]
  have hB_ne : (Fintype.card (Fin d → Bool) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hS_ne : (Fintype.card (Equiv.Perm (Fin d)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  -- Split into the 5 disjoint index patterns for `(i, j, k, l)`:
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · subst hkl
      by_cases hik : i = k
      · subst hik
        -- Case 1: `i = j = k = l`:
        rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
        simp_rw [← Finset.mul_sum]
        rw [hperm1 i (fun a => X (a, a) (a, a))]
        simp only [P1, D0, Qoff, P3, maxEntProj_apply, diagProj, symProj, antisymProj, swapOp,
          Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
          smul_eq_mul, ↓reduceIte, and_self]
        push_cast; field_simp [hB_ne, hS_ne, hd_ne, hd1_ne]; ring
      · -- Case 2: `i = j ≠ k = l`:
        rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
        simp_rw [← Finset.mul_sum]
        rw [hperm2 i k hik (fun a b => X (a, a) (b, b))]
        simp only [P1, D0, Qoff, P3, maxEntProj_apply, diagProj, symProj, antisymProj, swapOp,
          Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
          Prod.mk.injEq, smul_eq_mul, hik, Ne.symm hik, ↓reduceIte, and_self, and_false, false_and]
        push_cast; field_simp [hB_ne, hS_ne, hd_ne, hd1_ne]; ring
    · -- `i = j`, `k ≠ l`: neither of the 3 pairings holds!
      have hno : ¬((i = i ∧ k = l) ∨ (i = k ∧ i = l) ∨ (i = l ∧ i = k)) := by
        rintro (⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact hkl (by first | exact h | exact h.symm)
      rw [if_neg hno]
      simp only [zero_mul, Finset.sum_const_zero, mul_zero, P1, D0, Qoff, P3, maxEntProj_apply, diagProj,
        symProj, antisymProj, swapOp, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul, hkl, Ne.symm hkl]
      by_cases hik : i = k <;> by_cases hil : i = l <;> simp [hik, hil, hkl, Ne.symm hkl]
  · -- `i ≠ j`:
    by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        -- Case 3: `i = k ≠ j = l`:
        rw [if_pos (Or.inr (Or.inl ⟨rfl, rfl⟩))]
        simp_rw [← Finset.mul_sum]
        rw [hperm2 i j hij (fun a b => X (a, b) (a, b))]
        simp only [P1, D0, Qoff, P3, maxEntProj_apply, diagProj, symProj, antisymProj, swapOp,
          Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
          Prod.mk.injEq, smul_eq_mul, hij, Ne.symm hij, ↓reduceIte, and_self, and_false, false_and]
        push_cast; field_simp [hB_ne, hS_ne, hd_ne, hd1_ne]; ring
      · have hno : ¬((i = j ∧ i = l) ∨ (i = i ∧ j = l) ∨ (i = l ∧ j = i)) := by
          rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
          · exact hij h
          · exact hjl h
          · exact hij h.symm
        rw [if_neg hno]
        simp only [zero_mul, Finset.sum_const_zero, mul_zero, P1, D0, Qoff, P3, maxEntProj_apply, diagProj,
          symProj, antisymProj, swapOp, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul, hij, hjl, Ne.symm hij, Ne.symm hjl]
        simp
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk
          -- Case 4: `i = l ≠ j = k`:
          rw [if_pos (Or.inr (Or.inr ⟨rfl, rfl⟩))]
          simp_rw [← Finset.mul_sum]
          rw [hperm2 i j hij (fun a b => X (a, b) (b, a))]
          simp only [P1, D0, Qoff, P3, maxEntProj_apply, diagProj, symProj, antisymProj, swapOp,
            Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
            Prod.mk.injEq, smul_eq_mul, hij, Ne.symm hij, ↓reduceIte, and_self, and_false, false_and]
          push_cast; field_simp [hB_ne, hS_ne, hd_ne, hd1_ne]; ring
        · have hno : ¬((i = j ∧ k = i) ∨ (i = k ∧ j = i) ∨ (i = i ∧ j = k)) := by
            rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
            · exact hij h
            · exact hij h.symm
            · exact hjk h
          rw [if_neg hno]
          simp only [zero_mul, Finset.sum_const_zero, mul_zero, P1, D0, Qoff, P3, maxEntProj_apply, diagProj,
            symProj, antisymProj, swapOp, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul, hij, hjk, hik,
            Ne.symm hij, Ne.symm hjk, Ne.symm hik]
          simp
      · -- Case 5: `i ≠ j`, `i ≠ k`, `i ≠ l`:
        have hno : ¬((i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)) := by
          rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> first | exact hij h | exact hik h | exact hil h
        rw [if_neg hno]
        simp only [zero_mul, Finset.sum_const_zero, mul_zero, P1, D0, Qoff, P3, maxEntProj_apply, diagProj,
          symProj, antisymProj, swapOp, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul, hij, hik, hil]
        simp

/-- Existence of a real orthogonal matrix `R ∈ O(d)` with `∑_{i,j} R_{ij}⁴ < 3d / (d + 2)`
for every `d ≥ 2`:
- `d = 2`: Hadamard matrix `(1/√2)[[1,1],[1,-1]]` (`S₄ = 1 < 3/2`);
- `d = 3, 4`: Householder reflection `I - (2/d) J` (`S₄ ≤ 11/9 < 9/5`);
- `d ≥ 5`: real DFT `R = W * F` (`S₄ ≤ 2 < 3d / (d + 2)`). -/
private lemma exists_realOrth_small_l4 (d : ℕ) (hd : 2 ≤ d) :
    ∃ R : Matrix (Fin d) (Fin d) ℂ,
      conjMat R = R ∧ Rᴴ * R = 1 ∧
      ∑ i : Fin d, ∑ j : Fin d, (R i j).re ^ 4 < 3 * (d : ℝ) / ((d : ℝ) + 2) := by
  by_cases hd2 : d = 2
  · subst hd2
    let c : ℝ := (Real.sqrt 2)⁻¹
    let R : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j => if i = 1 ∧ j = 1 then -(c : ℂ) else (c : ℂ)
    have hc2 : c ^ 2 = 1 / 2 := by dsimp [c]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    refine ⟨R, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [R, conjMat]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.one_apply, Complex.star_def, map_neg, Complex.conj_ofReal] <;>
        norm_num <;>
        (try norm_cast) <;> (try nlinarith [hc2])
    · simp only [R, Fin.sum_univ_two, Matrix.of_apply, Complex.neg_re, Complex.ofReal_re,
        show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, hc2]
      norm_num [hc2]
  · by_cases hd4 : d ≤ 4
    · -- `d = 3` or `d = 4`: Householder reflection `H = I - (2/d) J`!
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      let H : Matrix (Fin d) (Fin d) ℂ :=
        Matrix.of fun i j => (if i = j then (1 : ℂ) else 0) - (2 / (d : ℂ))
      refine ⟨H, ?_, ?_, ?_⟩
      · ext i j; by_cases h : i = j <;> simp [H, conjMat, h, Complex.star_def, map_div₀, map_natCast, map_ofNat]
      · ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, H, Matrix.of_apply, Matrix.one_apply]
        have hst : ∀ k : Fin d, star ((if k = i then (1 : ℂ) else 0) - 2 / (d : ℂ)) =
            (if k = i then (1 : ℂ) else 0) - 2 / (d : ℂ) := fun k => by
          by_cases h : k = i <;> simp [h]
        simp_rw [hst]
        have hexp : ∀ k : Fin d, ((if k = i then (1 : ℂ) else 0) - 2 / (d : ℂ)) *
            ((if k = j then (1 : ℂ) else 0) - 2 / (d : ℂ)) =
            (if k = i ∧ k = j then (1 : ℂ) else 0) -
            (if k = i then (2 : ℂ) / (d : ℂ) else 0) -
            (if k = j then (2 : ℂ) / (d : ℂ) else 0) + (4 : ℂ) / ((d : ℂ) * (d : ℂ)) := fun k => by
          by_cases hi : k = i <;> by_cases hj : k = j <;> by_cases hij : i = j
          · simp [hi, hj, hij, eq_comm]; ring
          · exact absurd (hi.symm.trans hj) hij
          · simp [hi, hj, hij, eq_comm]; ring
          · simp [hi, hj, hij, eq_comm]; ring
          · simp [hi, hj, hij, eq_comm]; ring
          · simp [hi, hj, hij, eq_comm]; ring
          · simp [hi, hj, hij, eq_comm]; ring
          · simp [hi, hj, hij, eq_comm]; ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h1 : (∑ k : Fin d, if k = i ∧ k = j then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
          rw [Finset.sum_eq_single i]
          · by_cases h : i = j <;> simp [h]
          · intro k _ hk; simp [hk]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have h2 : (∑ k : Fin d, if k = i then (2 : ℂ) / (d : ℂ) else 0) = 2 / (d : ℂ) := by
          rw [Finset.sum_eq_single i] <;> simp +contextual
        have h3 : (∑ k : Fin d, if k = j then (2 : ℂ) / (d : ℂ) else 0) = 2 / (d : ℂ) := by
          rw [Finset.sum_eq_single j] <;> simp +contextual
        rw [h1, h2, h3]
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        by_cases h : i = j <;> simp [h] <;> field_simp [hd0] <;> ring
      · -- Compute `∑_{i,j} H_{ij}⁴ = d * (1 - 2/d)⁴ + d(d-1) * (2/d)⁴`:
        have hre : ∀ i j : Fin d, (H i j).re = (if i = j then (1 : ℝ) else 0) - 2 / (d : ℝ) := fun i j => by
          by_cases h : i = j <;> simp [H, h]
        simp_rw [hre]
        have hrow : ∀ i : Fin d,
            (∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) - 2 / (d : ℝ)) ^ 4) =
            (1 - 2 / (d : ℝ)) ^ 4 + ((d : ℝ) - 1) * (2 / (d : ℝ)) ^ 4 := fun i => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl]
          congr 1
          have hne : ∀ j ∈ Finset.univ.erase i, ((if i = j then (1 : ℝ) else 0) - 2 / (d : ℝ)) ^ 4 =
              (2 / (d : ℝ)) ^ 4 := fun j hj => by
            rw [if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]; ring
          rw [Finset.sum_congr rfl hne, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd34 : d = 3 ∨ d = 4 := by omega
        rcases hd34 with rfl | rfl <;> norm_num
    · -- `d ≥ 5`: real DFT `R = W * F`, with `S₄(R) ≤ 2 < 3d / (d + 2)`!
      have hd5 : 5 ≤ d := by omega
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      haveI : NeZero d := ⟨by omega⟩
      -- Define `R k j` directly on `Fin d`:
      -- `k = 0`: `1 / √d`
      -- `2 * k = d`: `(-1)^j / √d`
      -- `2 * k < d` (`k ≠ 0`): `√(2/d) * cos(2π k j / d)`
      -- `2 * k > d`: `√(2/d) * sin(2π (d - k) j / d)`
      -- Equivalently, `R = W * F` where `F k j = (1/√d) * exp(2πi k j / d)`!
      let θ : Fin d → Fin d → ℝ := fun k j => 2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / (d : ℝ)
      let Rr : Fin d → Fin d → ℝ := fun k j =>
        if hk0 : k.val = 0 then (Real.sqrt (d : ℝ))⁻¹
        else if 2 * k.val = d then ((-1 : ℝ) ^ j.val) * (Real.sqrt (d : ℝ))⁻¹
        else if 2 * k.val < d then Real.sqrt (2 / (d : ℝ)) * Real.cos (θ k j)
        else Real.sqrt (2 / (d : ℝ)) * Real.sin (θ ⟨d - k.val, by omega⟩ j)
      let R : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun k j => (Rr k j : ℂ)
      -- Express `R = W * F` where `F k j = (1/√d) * weylOmega d ^ (k.val * j.val)`:
      let F : Matrix (Fin d) (Fin d) ℂ :=
        Matrix.of fun k j => (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * weylOmega d ^ (k.val * j.val)
      have hF_unit : Fᴴ * F = 1 := by
        ext j₁ j₂
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, F, Matrix.of_apply, Matrix.one_apply]
        have hterm : ∀ k : Fin d,
            star ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * weylOmega d ^ (k.val * j₁.val)) *
            ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * weylOmega d ^ (k.val * j₂.val)) =
            ((d : ℂ)⁻¹) * weylOmega d ^ ((((j₂.val : ZMod d) - (j₁.val : ZMod d)) * (k.val : ZMod d)).val) := fun k => by
          rw [star_mul', Complex.star_def, Complex.conj_ofReal]
          have hsq : (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) = (d : ℂ)⁻¹ := by
            rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt hd_pos.le]; push_cast; rfl
          have hstar_w : star (weylOmega d ^ (k.val * j₁.val)) =
              weylOmega d ^ ((-(j₁.val : ZMod d) * (k.val : ZMod d)).val) := by
            have h1 : weylOmega d ^ (k.val * j₁.val) = weylOmega d ^ (((j₁.val : ZMod d) * (k.val : ZMod d)).val) := by
              rw [weylOmega_pow_zmod_mul, mul_comm, ZMod.val_natCast, ZMod.val_natCast,
                Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt j₁.isLt]
            rw [h1, weylOmega_star_zmod]; congr 2; ring
          have hw2 : weylOmega d ^ (k.val * j₂.val) =
              weylOmega d ^ (((j₂.val : ZMod d) * (k.val : ZMod d)).val) := by
            rw [weylOmega_pow_zmod_mul, mul_comm, ZMod.val_natCast, ZMod.val_natCast,
              Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt j₂.isLt]
          calc ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (weylOmega d ^ (k.val * j₁.val))) *
                ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * weylOmega d ^ (k.val * j₂.val))
              = ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)) *
                (star (weylOmega d ^ (k.val * j₁.val)) * weylOmega d ^ (k.val * j₂.val)) := by
                  simp only [Complex.star_def]; ring
            _ = (d : ℂ)⁻¹ * (weylOmega d ^ ((-(j₁.val : ZMod d) * (k.val : ZMod d)).val) *
                  weylOmega d ^ (((j₂.val : ZMod d) * (k.val : ZMod d)).val)) := by rw [hsq, hstar_w, hw2]
            _ = _ := by rw [← weylOmega_pow_zmod_add]; congr 3; ring
        simp_rw [hterm, ← Finset.mul_sum]
        have hsum_z : (∑ k : Fin d, weylOmega d ^ ((((j₂.val : ZMod d) - (j₁.val : ZMod d)) * (k.val : ZMod d)).val)) =
            ∑ z : ZMod d, weylOmega d ^ ((((j₂.val : ZMod d) - (j₁.val : ZMod d)) * z).val) := by
          let eZ : Fin d ≃ ZMod d :=
            { toFun := fun k => (k.val : ZMod d)
              invFun := fun z => ⟨z.val, z.val_lt⟩
              left_inv := fun k => Fin.ext (by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])
              right_inv := fun z => ZMod.natCast_zmod_val z }
          exact eZ.sum_comp (fun z : ZMod d => weylOmega d ^ ((((j₂.val : ZMod d) - (j₁.val : ZMod d)) * z).val))
        rw [hsum_z, sum_weylOmega_zmod]
        have heq_iff : (j₂.val : ZMod d) - (j₁.val : ZMod d) = 0 ↔ j₁ = j₂ := by
          rw [sub_eq_zero]
          constructor
          · intro h
            have h1 := congrArg ZMod.val h
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt j₂.isLt, Nat.mod_eq_of_lt j₁.isLt] at h1
            exact Fin.ext h1.symm
          · rintro rfl; rfl
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        by_cases h : j₁ = j₂
        · rw [if_pos h, if_pos (heq_iff.mpr h), inv_mul_cancel₀ hd0]
        · rw [if_neg h, if_neg (fun h' => h (heq_iff.mp h')), mul_zero]
      -- Build the block-unitary `W` such that `R = W * F`:
      let negFin : Fin d → Fin d := fun k => if hk : k.val = 0 then k else ⟨d - k.val, by omega⟩
      have hnegFin_zero : ∀ k : Fin d, k.val = 0 → negFin k = k := fun k h0 => by
        dsimp [negFin]; rw [dif_pos h0]
      have hnegFin_val : ∀ k : Fin d, k.val ≠ 0 → (negFin k).val = d - k.val := fun k h0 => by
        dsimp [negFin]; rw [dif_neg h0]
      have hnegFin_invol : ∀ k : Fin d, negFin (negFin k) = k := fun k => by
        by_cases h0 : k.val = 0
        · rw [hnegFin_zero k h0, hnegFin_zero k h0]
        · have hv : (negFin k).val = d - k.val := hnegFin_val k h0
          have hv0 : (negFin k).val ≠ 0 := by omega
          exact Fin.ext (by rw [hnegFin_val (negFin k) hv0, hv]; omega)
      let W : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun k m =>
        if k.val = 0 then (if m = k then 1 else 0)
        else if 2 * k.val = d then (if m = k then 1 else 0)
        else if 2 * k.val < d then
          (if m = k then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else if m = negFin k then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0)
        else
          (if m = negFin k then -Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
           else if m = k then Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0)
      have hW_unit : W * Wᴴ = 1 := by
        -- Prove rows of `W` are orthonormal (so `W * Wᴴ = 1`, hence `Wᴴ * W = 1` by finite-dim)!
        have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]; push_cast; norm_num
        ext k₁ k₂
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
        -- Helper: for `k` with `k.val ≠ 0` and `2 * k.val ≠ d`, `negFin k ≠ k` and `negFin (negFin k) = k`:
        have hneg_ne : ∀ k : Fin d, k.val ≠ 0 → 2 * k.val ≠ d → negFin k ≠ k := fun k h0 h2 h => by
          have := congrArg Fin.val h; rw [hnegFin_val k h0] at this; omega
        have hneg_invol : ∀ k : Fin d, negFin (negFin k) = k := hnegFin_invol
        -- Case split on `k₁`:
        by_cases h10 : k₁.val = 0
        · rw [Finset.sum_eq_single k₁]
          · simp only [W, Matrix.of_apply, h10, ↓reduceIte, one_mul]
            by_cases h20 : k₂.val = 0
            · have heq : k₁ = k₂ := Fin.ext (h10.trans h20.symm)
              subst heq; simp [h10]
            · have hne : k₁ ≠ k₂ := fun h => h20 (h ▸ h10)
              have hne_neg : k₁ ≠ negFin k₂ := fun h => by
                have := congrArg Fin.val h; rw [hnegFin_val k₂ h20] at this; omega
              rw [if_neg hne]
              by_cases h22 : 2 * k₂.val = d <;> by_cases h2l : 2 * k₂.val < d <;>
                simp [h20, h22, h2l, hne, hne_neg]
          · intro m _ hm; simp only [W, Matrix.of_apply, h10, ↓reduceIte, hm, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · by_cases h12 : 2 * k₁.val = d
          · rw [Finset.sum_eq_single k₁]
            · simp only [W, Matrix.of_apply, h10, h12, ↓reduceIte, one_mul]
              by_cases h22 : 2 * k₂.val = d
              · have heq : k₁ = k₂ := Fin.ext (by omega)
                subst heq; simp [h10, h12]
              · have hne : k₁ ≠ k₂ := fun h => h22 (h ▸ h12)
                have hne_neg : k₁ ≠ negFin k₂ := fun h => by
                  by_cases h20 : k₂.val = 0
                  · rw [hnegFin_zero k₂ h20] at h; exact hne h
                  · have := congrArg Fin.val h; rw [hnegFin_val k₂ h20] at this; omega
                rw [if_neg hne]
                by_cases h20 : k₂.val = 0 <;> by_cases h2l : 2 * k₂.val < d <;>
                  simp [h20, h22, h2l, hne, hne_neg]
            · intro m _ hm; simp [W, h10, h12, hm]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · have hnk1 : negFin k₁ ≠ k₁ := hneg_ne k₁ h10 h12
            have hsum2 : (∑ m : Fin d, W k₁ m * star (W k₂ m)) =
                W k₁ k₁ * star (W k₂ k₁) + W k₁ (negFin k₁) * star (W k₂ (negFin k₁)) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁),
                  ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hnk1, Finset.mem_univ _⟩)]
              have hrest : ∑ m ∈ (Finset.univ.erase k₁).erase (negFin k₁), W k₁ m * star (W k₂ m) = 0 :=
                Finset.sum_eq_zero fun m hm => by
                  have hm2 : m ≠ negFin k₁ := (Finset.mem_erase.mp hm).1
                  have hm1 : m ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
                  by_cases h1l : 2 * k₁.val < d <;> simp [W, h10, h12, h1l, hm1, hm2]
              rw [hrest, add_zero]
            rw [hsum2]
            by_cases h12eq : k₁ = k₂
            · subst h12eq; rw [if_pos rfl]
              by_cases h1l : 2 * k₁.val < d
              · simp only [W, Matrix.of_apply, h10, h12, h1l, ↓reduceIte, hnk1, Ne.symm hnk1,
                  Complex.star_def, Complex.conj_ofReal]
                rw [hs2]; norm_num
              · simp only [W, Matrix.of_apply, h10, h12, h1l, ↓reduceIte, hnk1, Ne.symm hnk1,
                  star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
                have : (-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 1 / 2 := by
                  calc (-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
                      = (-(Complex.I * Complex.I)) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
                    _ = 1 / 2 := by rw [Complex.I_mul_I, hs2]; ring
                have h2' : (Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 1 / 2 := by
                  rw [mul_comm]; exact this
                rw [neg_neg]; linear_combination h2' + this
            · rw [if_neg h12eq]
              by_cases hpair : k₂ = negFin k₁
              · subst hpair
                have h20 : (negFin k₁).val ≠ 0 := by rw [hnegFin_val k₁ h10]; omega
                have h22 : 2 * (negFin k₁).val ≠ d := by rw [hnegFin_val k₁ h10]; omega
                have hinv : negFin (negFin k₁) = k₁ := hneg_invol k₁
                by_cases h1l : 2 * k₁.val < d
                · have h2l : ¬(2 * (negFin k₁).val < d) := by rw [hnegFin_val k₁ h10]; omega
                  simp only [W, Matrix.of_apply, h10, h12, h1l, h20, h22, h2l, hinv, ↓reduceIte,
                    hnk1, Ne.symm hnk1, star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
                  ring
                · have h2l : 2 * (negFin k₁).val < d := by rw [hnegFin_val k₁ h10]; omega
                  simp only [W, Matrix.of_apply, h10, h12, h1l, h20, h22, h2l, hinv, ↓reduceIte,
                    hnk1, Ne.symm hnk1, star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
                  ring
              · -- `k₂ ∉ {k₁, negFin k₁}`, so `W k₂ k₁ = 0` and `W k₂ (negFin k₁) = 0`!
                have hW0 : ∀ m, (m = k₁ ∨ m = negFin k₁) → W k₂ m = 0 := fun m hm => by
                  have hmk2 : m ≠ k₂ := by
                    rintro rfl; rcases hm with h | h
                    · exact h12eq h.symm
                    · exact hpair h
                  have hmnk2 : m ≠ negFin k₂ := by
                    rintro rfl; rcases hm with h | h
                    · exact hpair (by rw [← h, hneg_invol])
                    · have : k₁ = k₂ := by rw [← hneg_invol k₁, ← h, hneg_invol]
                      exact h12eq this
                  by_cases h20 : k₂.val = 0 <;> by_cases h22 : 2 * k₂.val = d <;>
                    by_cases h2l : 2 * k₂.val < d <;> simp [W, h20, h22, h2l, hmk2, hmnk2]
                rw [hW0 k₁ (Or.inl rfl), hW0 (negFin k₁) (Or.inr rfl), star_zero, mul_zero, mul_zero, add_zero]
      have hWF : W * F = R := by
        ext k j
        simp only [Matrix.mul_apply, R, Matrix.of_apply, Rr]
        have hneg_ne : k.val ≠ 0 → 2 * k.val ≠ d → negFin k ≠ k := fun h0 h2 h => by
          have := congrArg Fin.val h; rw [hnegFin_val k h0] at this; omega
        have homega_exp : ∀ (a : Fin d), weylOmega d ^ (a.val * j.val) =
            Complex.exp ((θ a j : ℂ) * Complex.I) := fun a => by
          unfold weylOmega θ
          rw [← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        by_cases h0 : k.val = 0
        · rw [dif_pos h0, Finset.sum_eq_single k]
          · simp only [W, F, Matrix.of_apply, h0, ↓reduceIte, one_mul, zero_mul, pow_zero, mul_one]
          · intro m _ hm; simp only [W, Matrix.of_apply, h0, ↓reduceIte, hm, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [dif_neg h0]
          by_cases h2 : 2 * k.val = d
          · rw [if_pos h2, Finset.sum_eq_single k]
            · simp only [W, F, Matrix.of_apply, h0, h2, ↓reduceIte, one_mul, homega_exp]
              have hθ : θ k j = (j.val : ℝ) * Real.pi := by
                dsimp [θ]; have hk : (2 : ℝ) * (k.val : ℝ) = (d : ℝ) := by exact_mod_cast h2
                rw [show 2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) = (2 * (k.val : ℝ)) * ((j.val : ℝ) * Real.pi) by ring,
                  hk, mul_div_cancel_left₀ _ hd_pos.ne']
              rw [hθ]
              push_cast
              rw [mul_assoc, Complex.exp_nat_mul, Complex.exp_pi_mul_I]; ring
            · intro m _ hm; simp [W, h0, h2, hm]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [if_neg h2]
            have hnk : negFin k ≠ k := hneg_ne h0 h2
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hnk, Finset.mem_univ _⟩)]
            have hrest : ∑ m ∈ (Finset.univ.erase k).erase (negFin k), W k m * F m j = 0 :=
              Finset.sum_eq_zero fun m hm => by
                have hm2 : m ≠ negFin k := (Finset.mem_erase.mp hm).1
                have hm1 : m ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
                by_cases hl : 2 * k.val < d <;> simp [W, h0, h2, hl, hm1, hm2]
            rw [hrest, add_zero]
            have hstar_nk : weylOmega d ^ ((negFin k).val * j.val) =
                Complex.exp (-(θ k j : ℂ) * Complex.I) := by
              have hval : (negFin k).val = d - k.val := hnegFin_val k h0
              rw [hval]
              have h1 : weylOmega d ^ ((d - k.val) * j.val) * weylOmega d ^ (k.val * j.val) = 1 := by
                rw [← pow_add, ← add_mul, Nat.sub_add_cancel k.isLt.le, pow_mul,
                  weylOmega_pow_d, one_pow]
              have h2' : Complex.exp (-(θ k j : ℂ) * Complex.I) * Complex.exp ((θ k j : ℂ) * Complex.I) = 1 := by
                rw [← Complex.exp_add]; simp
              rw [homega_exp k] at h1
              exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2'.symm)
            have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) =
                ((Real.sqrt (2 / (d : ℝ)) : ℝ) : ℂ) / 2 := by
              rw [← Complex.ofReal_mul]
              have hreal : (Real.sqrt 2)⁻¹ * (Real.sqrt (d : ℝ))⁻¹ = Real.sqrt (2 / (d : ℝ)) / 2 := by
                rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
                have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
                have hdsp : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
                field_simp [h2pos.ne', hdsp.ne']
                rw [Real.sq_sqrt (by norm_num)]
              rw [hreal]; push_cast; rfl
            by_cases hl : 2 * k.val < d
            · rw [if_pos hl]
              simp only [W, F, Matrix.of_apply, h0, h2, hl, ↓reduceIte, hnk, Ne.symm hnk,
                homega_exp k, hstar_nk]
              rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
              calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * Complex.exp ((θ k j : ℂ) * Complex.I)) +
                   (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * Complex.exp (-(θ k j : ℂ) * Complex.I))
                  = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)) *
                    (Complex.exp ((θ k j : ℂ) * Complex.I) + Complex.exp (-(θ k j : ℂ) * Complex.I)) := by ring
                _ = _ := by rw [hsqrt]; ring
            · rw [if_neg hl]
              simp only [W, F, Matrix.of_apply, h0, h2, hl, ↓reduceIte, hnk, Ne.symm hnk]
              have hval_nk : negFin k = ⟨d - k.val, by omega⟩ := Fin.ext (hnegFin_val k h0)
              have hstar_k : weylOmega d ^ (k.val * j.val) =
                  Complex.exp (-(θ ⟨d - k.val, by omega⟩ j : ℂ) * Complex.I) := by
                have h1 : weylOmega d ^ (k.val * j.val) * weylOmega d ^ ((d - k.val) * j.val) = 1 := by
                  rw [← pow_add, ← add_mul, Nat.add_sub_of_le k.isLt.le, pow_mul,
                    weylOmega_pow_d, one_pow]
                have h2' : Complex.exp (-(θ ⟨d - k.val, by omega⟩ j : ℂ) * Complex.I) *
                    Complex.exp ((θ ⟨d - k.val, by omega⟩ j : ℂ) * Complex.I) = 1 := by
                  rw [← Complex.exp_add]; simp
                have h3' := homega_exp ⟨d - k.val, by omega⟩
                dsimp only at h3'
                rw [h3'] at h1
                exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2'.symm)
              rw [hval_nk, homega_exp ⟨d - k.val, by omega⟩, hstar_k, Complex.ofReal_mul, Complex.ofReal_sin, Complex.sin]
              calc Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * Complex.exp (-(θ ⟨d - k.val, by omega⟩ j : ℂ) * Complex.I)) +
                   -Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * Complex.exp ((θ ⟨d - k.val, by omega⟩ j : ℂ) * Complex.I))
                  = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)) *
                    ((Complex.exp (-(θ ⟨d - k.val, by omega⟩ j : ℂ) * Complex.I) -
                      Complex.exp ((θ ⟨d - k.val, by omega⟩ j : ℂ) * Complex.I)) * Complex.I) := by ring
                _ = ((Real.sqrt (2 / (d : ℝ)) : ℝ) : ℂ) *
                    ((Complex.exp (-(θ ⟨d - k.val, by omega⟩ j : ℂ) * Complex.I) -
                      Complex.exp ((θ ⟨d - k.val, by omega⟩ j : ℂ) * Complex.I)) * Complex.I / 2) := by
                      rw [hsqrt]; ring
      have hW_unit' : Wᴴ * W = 1 := mul_eq_one_comm.mp hW_unit
      have hR_unit : Rᴴ * R = 1 := by
        rw [← hWF, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW_unit',
          Matrix.one_mul, hF_unit]
      refine ⟨R, ?_, hR_unit, ?_⟩
      · ext k j; simp [R, conjMat]
      · -- Bound `∑ k, ∑ j, Rr k j ^ 4 ≤ 2 < 3d / (d + 2)` (for `d ≥ 5`)!
        have hsum_le : ∑ k : Fin d, ∑ j : Fin d, (R k j).re ^ 4 ≤ 2 := by
          simp only [R, Matrix.of_apply, Complex.ofReal_re]
          rw [Finset.sum_comm]
          have hcol : ∀ j : Fin d, ∑ k : Fin d, Rr k j ^ 4 ≤ 2 / (d : ℝ) := fun j => by
            -- Pair each `k` with `negFin k`: `(Rr k j)^4 + (Rr (negFin k) j)^4 ≤ 4 / d²`!
            have havg : 2 * ∑ k : Fin d, Rr k j ^ 4 =
                ∑ k : Fin d, (Rr k j ^ 4 + Rr (negFin k) j ^ 4) := by
              rw [Finset.sum_add_distrib, two_mul]
              congr 1
              let eNeg : Equiv.Perm (Fin d) :=
                { toFun := negFin, invFun := negFin
                  left_inv := hnegFin_invol
                  right_inv := hnegFin_invol }
              exact (Equiv.sum_comp eNeg (fun k => Rr k j ^ 4)).symm
            have hpair_le : ∀ k : Fin d, Rr k j ^ 4 + Rr (negFin k) j ^ 4 ≤ 4 / ((d : ℝ) ^ 2) := fun k => by
              have hsd : ((Real.sqrt (d : ℝ))⁻¹) ^ 4 = 1 / (d : ℝ) ^ 2 := by
                rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, inv_pow, Real.sq_sqrt hd_pos.le]; ring
              by_cases h0 : k.val = 0
              · have hnk : negFin k = k := hnegFin_zero k h0
                rw [hnk]; simp only [Rr, dif_pos h0, hsd]
                have : (0 : ℝ) ≤ 1 / (d : ℝ) ^ 2 := by positivity
                linarith [show (4 : ℝ) / (d : ℝ) ^ 2 = 4 * (1 / (d : ℝ) ^ 2) by ring]
              · by_cases h2 : 2 * k.val = d
                · have hnk : negFin k = k := Fin.ext (by rw [hnegFin_val k h0]; omega)
                  rw [hnk]; simp only [Rr, dif_neg h0, if_pos h2]
                  have h1 : (((-1 : ℝ) ^ j.val) * (Real.sqrt (d : ℝ))⁻¹) ^ 4 = 1 / (d : ℝ) ^ 2 := by
                    rw [mul_pow, ← pow_mul, show j.val * 4 = 2 * (2 * j.val) by ring, pow_mul,
                      neg_one_sq, one_pow, one_mul, hsd]
                  rw [h1]
                  have : (0 : ℝ) ≤ 1 / (d : ℝ) ^ 2 := by positivity
                  linarith [show (4 : ℝ) / (d : ℝ) ^ 2 = 4 * (1 / (d : ℝ) ^ 2) by ring]
                · have h20 : (negFin k).val ≠ 0 := by rw [hnegFin_val k h0]; omega
                  have h22 : 2 * (negFin k).val ≠ d := by rw [hnegFin_val k h0]; omega
                  have hnk_val : (⟨d - (negFin k).val, by omega⟩ : Fin d) = k := by
                    apply Fin.ext; dsimp only; rw [hnegFin_val k h0]; omega
                  have hsq2d : (Real.sqrt (2 / (d : ℝ))) ^ 4 = 4 / (d : ℝ) ^ 2 := by
                    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]; ring
                  by_cases hl : 2 * k.val < d
                  · have h2l : ¬(2 * (negFin k).val < d) := by rw [hnegFin_val k h0]; omega
                    dsimp only [Rr]
                    rw [dif_neg h0, if_neg h2, if_pos hl, dif_neg h20, if_neg h22, if_neg h2l, hnk_val]
                    rw [mul_pow, mul_pow, ← mul_add, hsq2d]
                    have hcs : Real.cos (θ k j) ^ 4 + Real.sin (θ k j) ^ 4 ≤ 1 := by
                      nlinarith [Real.sin_sq_add_cos_sq (θ k j), sq_nonneg (Real.sin (θ k j) * Real.cos (θ k j))]
                    nlinarith [show (0 : ℝ) ≤ 4 / (d : ℝ) ^ 2 by positivity]
                  · have h2l : 2 * (negFin k).val < d := by rw [hnegFin_val k h0]; omega
                    have hnk_eq : (⟨d - k.val, by omega⟩ : Fin d) = negFin k :=
                      Fin.ext (by rw [hnegFin_val k h0])
                    dsimp only [Rr]
                    rw [dif_neg h0, if_neg h2, if_neg hl, dif_neg h20, if_neg h22, if_pos h2l, hnk_eq]
                    rw [mul_pow, mul_pow, ← mul_add, hsq2d]
                    have hcs : Real.sin (θ (negFin k) j) ^ 4 + Real.cos (θ (negFin k) j) ^ 4 ≤ 1 := by
                      nlinarith [Real.sin_sq_add_cos_sq (θ (negFin k) j),
                        sq_nonneg (Real.sin (θ (negFin k) j) * Real.cos (θ (negFin k) j))]
                    nlinarith [show (0 : ℝ) ≤ 4 / (d : ℝ) ^ 2 by positivity]
            have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun k _ => hpair_le k
            rw [← havg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
            have hrhs : (d : ℝ) * (4 / (d : ℝ) ^ 2) = 2 * (2 / (d : ℝ)) := by field_simp [hd_pos.ne']; ring
            linarith
          calc ∑ j : Fin d, ∑ k : Fin d, Rr k j ^ 4
              ≤ ∑ _j : Fin d, (2 / (d : ℝ)) := Finset.sum_le_sum fun j _ => hcol j
            _ = 2 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd_pos.ne']
        have hlt : (2 : ℝ) < 3 * (d : ℝ) / ((d : ℝ) + 2) := by
          rw [lt_div_iff₀ (by positivity)]
          have : (5 : ℝ) ≤ d := by exact_mod_cast hd5
          linarith
        linarith

/-- Explicit finite `ConvexLUTwirl` implementing the `O(d) ⊗ O(d)` twirl `T_{O(d)}`
onto `{P₁ = Φ_d, P₂ = P_+ - Φ_d, P₃ = P_-}` for every `d ≥ 2`. -/
private noncomputable def orthTwirlData (d : ℕ) (hd : 2 ≤ d) :
    { Φ : ConvexLUTwirl (Fin d) (Fin d) //
      ∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
        ((maxEntProj d * X).trace / (maxEntProj d).trace) • maxEntProj d +
        ((orthSymTracelessProj d * X).trace / (orthSymTracelessProj d).trace) • orthSymTracelessProj d +
        ((antisymProj d * X).trace / (antisymProj d).trace) • antisymProj d = Φ.apply X } := by
  classical
  let R := (exists_realOrth_small_l4 d hd).choose
  have hR_spec := (exists_realOrth_small_l4 d hd).choose_spec
  have hR_real : conjMat R = R := hR_spec.1
  have hR_unit : Rᴴ * R = 1 := hR_spec.2.1
  have hR_l4 : ∑ i : Fin d, ∑ j : Fin d, (R i j).re ^ 4 < 3 * (d : ℝ) / ((d : ℝ) + 2) := hR_spec.2.2
  -- Key facts about `Ad_{R ⊗ R}`: fixes `P₁`, `P₂`, `P₃` (since `R` is real orthogonal)!
  have hR_RR : R * Rᴴ = 1 := mul_eq_one_comm.mp hR_unit
  have hR_entry_real : ∀ i j : Fin d, R i j = ((R i j).re : ℂ) := fun i j => by
    have h := congrFun (congrFun hR_real i) j
    simp only [conjMat, Matrix.map_apply] at h
    apply Complex.ext; · simp
    · simp only [Complex.ofReal_im]
      have him := congrArg Complex.im h
      simp only [Complex.star_def, Complex.conj_im] at him; linarith
  have hR_fix_P1 : kron R R * maxEntProj d * (kron R R)ᴴ = maxEntProj d := by
    have hRRT : ∀ a c : Fin d, ∑ x : Fin d, R a x * R c x = if a = c then 1 else 0 := fun a c => by
      have h := congrFun (congrFun hR_RR a) c
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      convert h using 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [hR_entry_real c x, Complex.star_def, Complex.conj_ofReal]
    ext ⟨a, b⟩ ⟨c, e⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kron, Matrix.kroneckerMap_apply,
      maxEntProj_apply, Matrix.of_apply, Fintype.sum_prod_type]
    have h1 : ∀ u v : Fin d,
        (∑ x : Fin d, ∑ y : Fin d, R a x * R b y * (if x = y ∧ u = v then (1 : ℂ) / (d : ℂ) else 0)) =
        if u = v then ((1 : ℂ) / (d : ℂ)) * (if a = b then 1 else 0) else 0 := fun u v => by
      by_cases huv : u = v
      · rw [if_pos huv]
        have h2 : ∀ x : Fin d, (∑ y : Fin d, R a x * R b y * (if x = y ∧ u = v then (1 : ℂ) / (d : ℂ) else 0)) =
            ((1 : ℂ) / (d : ℂ)) * (R a x * R b x) := fun x => by
          rw [Finset.sum_eq_single x]
          · simp [huv]; ring
          · intro y _ hy; simp [Ne.symm hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [h2, ← Finset.mul_sum, hRRT a b]
      · simp [huv]
    simp_rw [h1]
    have h2 : ∀ u : Fin d, (∑ v : Fin d, (if u = v then (1 : ℂ) / (d : ℂ) * (if a = b then 1 else 0) else 0) *
        star (R c u * R e v)) = ((1 : ℂ) / (d : ℂ) * (if a = b then 1 else 0)) * (R c u * R e u) := fun u => by
      rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte, star_mul']
        rw [hR_entry_real c u, hR_entry_real e u, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
      · intro v _ hv; simp [Ne.symm hv]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [h2, ← Finset.mul_sum, hRRT c e]
    by_cases hab : a = b <;> by_cases hce : c = e <;> simp [hab, hce]
  have hR_fix_F : kron R R * swapOp (Fin d) * (kron R R)ᴴ = swapOp (Fin d) := by
    have hcomm : kron R R * swapOp (Fin d) = swapOp (Fin d) * kron R R := by
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.mul_apply, kron, Matrix.kroneckerMap_apply, swapOp, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single e]
      · rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a]
            · simp [mul_comm]
            · intro y _ hy; simp [Ne.symm hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro y _ hy; simp [hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hcomm, Matrix.mul_assoc, kron_conjTranspose, kron_mul, hR_RR, kron_one_one, Matrix.mul_one]
  have hR_fix_I : kron R R * (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) * (kron R R)ᴴ = 1 := by
    rw [Matrix.mul_one, kron_conjTranspose, kron_mul, hR_RR, kron_one_one]
  have hR_fix_Pplus : kron R R * symProj d * (kron R R)ᴴ = symProj d := by
    unfold symProj; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hR_fix_I, hR_fix_F]
  have hR_fix_Pminus : kron R R * antisymProj d * (kron R R)ᴴ = antisymProj d := by
    unfold antisymProj; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hR_fix_I, hR_fix_F]
  have hR_fix_P2 : kron R R * orthSymTracelessProj d * (kron R R)ᴴ = orthSymTracelessProj d := by
    unfold orthSymTracelessProj; rw [Matrix.mul_sub, Matrix.sub_mul, hR_fix_Pplus, hR_fix_P1]
  -- Compute `Tr(D * (R ⊗ R) D (R ⊗ R)ᴴ) = ∑_{i, j} R_{ij}⁴`:
  let S4 : ℝ := ∑ i : Fin d, ∑ j : Fin d, (R i j).re ^ 4
  have hS4_tr : (diagProj d * (kron R R * diagProj d * (kron R R)ᴴ)).trace = (S4 : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      diagProj, kron, Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type, S4,
      Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul, and_self]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single j]
              · simp only [↓reduceIte, mul_one, and_self, star_mul']
                rw [hR_entry_real i j, Complex.star_def, Complex.conj_ofReal]
                simp only [Complex.ofReal_re]; ring
              · intro y _ hy; simp [Ne.symm hy]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Prod.mk.injEq, hx]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro b _ hb
            rw [Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
              by_cases hxy : x = y <;> by_cases hxj : x = j <;> by_cases hyb : y = b
              · exact absurd (hyb.symm.trans (hxy.symm.trans hxj)) hb
              · simp [hxy, hxj, hyb, hb, Ne.symm hb]
              · simp [hxy, hxj, hyb, hb, Ne.symm hb]
              · simp [hxy, hxj, hyb, hb, Ne.symm hb]
              · simp [hxy, hxj, hyb, hb, Ne.symm hb]
              · simp [hxy, hxj, hyb, hb, Ne.symm hb]
              · simp [hxy, hxj, hyb, hb, Ne.symm hb]
              · simp [hxy, hxj, hyb, hb, Ne.symm hb], zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro y _ hy; simp [Prod.mk.injEq, Ne.symm hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Prod.mk.injEq, Ne.symm hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro b _ hb; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Let `lam := ((d + 2) * S4 - 3 * d) / (d * (d - 1)) < 0`, and `p := (1 - lam)⁻¹ ∈ (0, 1)`!
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  let lam : ℝ := (((d : ℝ) + 2) * S4 - 3 * (d : ℝ)) / ((d : ℝ) * ((d : ℝ) - 1))
  have hlam_neg : lam < 0 := by
    dsimp [lam]
    rw [div_neg_iff]
    right
    refine ⟨?_, mul_pos hd_pos hd1_pos⟩
    have := (lt_div_iff₀ hd2_pos).mp hR_l4
    linarith
  let p : ℝ := (1 - lam)⁻¹
  have hp0 : 0 ≤ p := inv_nonneg.mpr (by linarith)
  have hp1 : p ≤ 1 := by
    dsimp [p]; rw [inv_le_one₀ (by linarith)]; linarith
  -- Define `Φ := mix p hp0 hp1 TB (TB.comp ((single R R).comp TB))`!
  let TB := signedPermTwirl d
  let ΦR := ConvexLUTwirl.single R R hR_unit hR_unit
  let Φ : ConvexLUTwirl (Fin d) (Fin d) := ConvexLUTwirl.mix p hp0 hp1 TB (TB.comp (ΦR.comp TB))
  refine ⟨Φ, fun X => ?_⟩
  -- Let `P1, D0, Qoff, P3` be the 4 sectors of `TB`!
  let P1 := maxEntProj d
  let D0 := diagProj d - maxEntProj d
  let Qoff := symProj d - diagProj d
  let P3 := antisymProj d
  have hP2_split : orthSymTracelessProj d = D0 + Qoff := by
    dsimp [orthSymTracelessProj, D0, Qoff]; abel
  -- Traces of the 4 sectors and `P₂`:
  have htr_D : (diagProj d).trace = (d : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, diagProj, Matrix.of_apply, Fintype.sum_prod_type]
    have h1 : ∀ i : Fin d, (∑ j : Fin d, if i = j then (1 : ℂ) else 0) = 1 := fun i => by
      rw [Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]
    simp only [and_true, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have htr_P1 : P1.trace = 1 := trace_maxEntProj_fin d (by omega)
  have htr_D0 : D0.trace = (d : ℂ) - 1 := by dsimp [D0]; rw [Matrix.trace_sub, htr_D, htr_P1]
  have htr_Qoff : Qoff.trace = (d : ℂ) * ((d : ℂ) - 1) / 2 := by
    dsimp [Qoff]; rw [Matrix.trace_sub, trace_symProj_fin, htr_D]; push_cast; ring
  have htr_P2 : (orthSymTracelessProj d).trace = ((d : ℂ) - 1) * ((d : ℂ) + 2) / 2 := by
    rw [trace_orthSymTracelessProj d (by omega)]; push_cast; ring
  have htr_P3 : P3.trace = (d : ℂ) * ((d : ℂ) - 1) / 2 := by
    dsimp [P3]; rw [trace_antisymProj_fin d (by omega), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
  -- Compute `(TB.comp (ΦR.comp TB)).apply X` using linearity of `TB` and `ΦR` on the 4 sectors!
  have hTB_P1 : TB.apply (ΦR.apply P1) = P1 := by
    rw [ConvexLUTwirl.single_apply, hR_fix_P1, signedPermTwirl_apply d hd]
    have hD0P1 : (D0 * P1).trace = 0 := by
      dsimp [D0, P1]; rw [Matrix.sub_mul, maxEntProj_idem d (by omega), Matrix.trace_sub, htr_P1]
      have : (diagProj d * maxEntProj d).trace = 1 := by
        have h1 : diagProj d * maxEntProj d = maxEntProj d := by
          ext ⟨a, b⟩ ⟨c, e⟩
          simp only [Matrix.mul_apply, diagProj, maxEntProj_apply, Matrix.of_apply, Fintype.sum_prod_type]
          by_cases hab : a = b
          · subst hab
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single a] <;> simp +contextual [Ne.symm]
            · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Prod.mk.injEq, Ne.symm hx]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp [hab]
        rw [h1, htr_P1]
      rw [this, sub_self]
    have hQP1 : (Qoff * P1).trace = 0 := by
      dsimp [Qoff, P1]; rw [Matrix.sub_mul, symProj_mul_maxEntProj, Matrix.trace_sub, htr_P1]
      have h1 : diagProj d * maxEntProj d = maxEntProj d := by
        ext ⟨a, b⟩ ⟨c, e⟩
        simp only [Matrix.mul_apply, diagProj, maxEntProj_apply, Matrix.of_apply, Fintype.sum_prod_type]
        by_cases hab : a = b
        · subst hab
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single a] <;> simp +contextual [Ne.symm]
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Prod.mk.injEq, Ne.symm hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [hab]
      rw [h1, htr_P1, sub_self]
    rw [maxEntProj_idem d (by omega), htr_P1, div_one, one_smul, hD0P1, hQP1,
      antisymProj_mul_maxEntProj, Matrix.trace_zero, zero_div, zero_div, zero_div,
      zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero]
  have hTB_P3 : TB.apply (ΦR.apply P3) = P3 := by
    rw [ConvexLUTwirl.single_apply, hR_fix_Pminus, signedPermTwirl_apply d hd]
    have hDP3 : diagProj d * P3 = 0 := by
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.mul_apply, diagProj, P3, antisymProj, swapOp, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.zero_apply, Fintype.sum_prod_type]
      by_cases hab : a = b
      · subst hab
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single a]
          · by_cases hac : a = c <;> by_cases hae : a = e <;> simp [hac, hae]
          · intro y _ hy; simp [Prod.mk.injEq, Ne.symm hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Prod.mk.injEq, Ne.symm hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hab]
    have hD0P3 : D0 * P3 = 0 := by
      dsimp [D0]; rw [Matrix.sub_mul, hDP3, maxEntProj_mul_antisymProj, sub_self]
    have hQP3 : Qoff * P3 = 0 := by
      dsimp [Qoff]; rw [Matrix.sub_mul, symProj_mul_antisymProj, hDP3, sub_self]
    have htr3_ne : P3.trace ≠ 0 := by
      rw [htr_P3]; have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (d : ℂ) - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      exact div_ne_zero (mul_ne_zero this h1) two_ne_zero
    rw [maxEntProj_mul_antisymProj, hD0P3, hQP3, antisymProj_idem, Matrix.trace_zero,
      div_self htr3_ne, one_smul]
    simp only [zero_div, zero_smul, zero_add, add_zero]
    rfl
  have hTB_P2 : TB.apply (ΦR.apply (orthSymTracelessProj d)) = orthSymTracelessProj d := by
    rw [ConvexLUTwirl.single_apply, hR_fix_P2, signedPermTwirl_apply d hd]
    have hP1P2 : P1 * orthSymTracelessProj d = 0 := by
      dsimp [P1, orthSymTracelessProj]; rw [Matrix.mul_sub, maxEntProj_mul_symProj, maxEntProj_idem d (by omega), sub_self]
    have hP3P2 : P3 * orthSymTracelessProj d = 0 := by
      dsimp [P3, orthSymTracelessProj]; rw [Matrix.mul_sub, antisymProj_mul_symProj, antisymProj_mul_maxEntProj, sub_self]
    have hD0_idem : D0 * orthSymTracelessProj d = D0 := by
      have hDP : diagProj d * symProj d = diagProj d := by
        ext ⟨a, b⟩ ⟨c, e⟩
        simp only [Matrix.mul_apply, diagProj, symProj, swapOp, Matrix.smul_apply, Matrix.add_apply,
          Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type]
        by_cases hab : a = b
        · subst hab
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single a]
            · by_cases hac : a = c <;> by_cases hae : a = e <;> simp [hac, hae] <;> split_ifs <;> ring
            · intro y _ hy; simp [Prod.mk.injEq, Ne.symm hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Prod.mk.injEq, Ne.symm hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [hab]
      have hDM : diagProj d * maxEntProj d = maxEntProj d := by
        ext ⟨a, b⟩ ⟨c, e⟩
        simp only [Matrix.mul_apply, diagProj, maxEntProj_apply, Matrix.of_apply, Fintype.sum_prod_type]
        by_cases hab : a = b
        · subst hab
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single a] <;> simp +contextual [Ne.symm]
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Prod.mk.injEq, Ne.symm hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [hab]
      dsimp [D0, orthSymTracelessProj]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hDP, hDM, maxEntProj_mul_symProj,
        maxEntProj_idem d (by omega), sub_self, sub_zero]
    have hQ_idem : Qoff * orthSymTracelessProj d = Qoff := by
      have hDM : diagProj d * maxEntProj d = maxEntProj d := by
        ext ⟨a, b⟩ ⟨c, e⟩
        simp only [Matrix.mul_apply, diagProj, maxEntProj_apply, Matrix.of_apply, Fintype.sum_prod_type]
        by_cases hab : a = b
        · subst hab
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single a] <;> simp +contextual [Ne.symm]
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Prod.mk.injEq, Ne.symm hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [hab]
      have hDP : diagProj d * symProj d = diagProj d := by
        ext ⟨a, b⟩ ⟨c, e⟩
        simp only [Matrix.mul_apply, diagProj, symProj, swapOp, Matrix.smul_apply, Matrix.add_apply,
          Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type]
        by_cases hab : a = b
        · subst hab
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single a]
            · by_cases hac : a = c <;> by_cases hae : a = e <;> simp [hac, hae] <;> split_ifs <;> ring
            · intro y _ hy; simp [Prod.mk.injEq, Ne.symm hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Prod.mk.injEq, Ne.symm hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [hab]
      dsimp [Qoff, orthSymTracelessProj]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, symProj_idem, symProj_mul_maxEntProj, hDP, hDM]
      abel
    have htrD0_ne : D0.trace ≠ 0 := by
      rw [htr_D0]; intro h; have := congrArg Complex.re h; simp at this; linarith
    have htrQ_ne : Qoff.trace ≠ 0 := by
      rw [htr_Qoff]
      have h1 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : (d : ℂ) - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      exact div_ne_zero (mul_ne_zero h1 h2) two_ne_zero
    rw [hP1P2, hP3P2, hD0_idem, hQ_idem, Matrix.trace_zero, div_self htrD0_ne, div_self htrQ_ne,
      one_smul, one_smul, hP2_split]
    simp only [zero_div, zero_smul, zero_add, add_zero]
    rfl
  -- Now compute `TB.apply (ΦR.apply D0)`!
  have hDM : diagProj d * maxEntProj d = maxEntProj d := by
    ext ⟨a, b⟩ ⟨c, e⟩
    simp only [Matrix.mul_apply, diagProj, maxEntProj_apply, Matrix.of_apply, Fintype.sum_prod_type]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a] <;> simp +contextual [Ne.symm]
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Prod.mk.injEq, Ne.symm hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [hab]
  have hMD : maxEntProj d * diagProj d = maxEntProj d := by
    have h1 := congrArg Matrix.conjTranspose hDM
    have hDH : (diagProj d).IsHermitian := by
      ext ⟨a, b⟩ ⟨c, e⟩; simp only [Matrix.conjTranspose_apply, diagProj, Matrix.of_apply, Prod.mk.injEq]
      have hiff : (c = e ∧ c = a ∧ e = b) ↔ (a = b ∧ a = c ∧ b = e) := by
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by rw [← h2, ← h3, h1], h2.symm, h3.symm⟩
      simp [hiff]
    have hMH : (maxEntProj d).IsHermitian := by
      ext ⟨a, b⟩ ⟨c, e⟩; simp only [Matrix.conjTranspose_apply, maxEntProj_apply, Matrix.of_apply]
      by_cases h : c = e ∧ a = b
      · simp [h, h.1, h.2]
      · have h' : ¬(a = b ∧ c = e) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
        simp [h, h']
    rw [Matrix.conjTranspose_mul, hDH.eq, hMH.eq] at h1
    exact h1
  have htr_cyc : ∀ (A B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
      (A * (kron R R * B * (kron R R)ᴴ)).trace = ((kron R R)ᴴ * A * kron R R * B).trace := fun A B => by
    calc (A * (kron R R * B * (kron R R)ᴴ)).trace
        = ((kron R R)ᴴ * (A * (kron R R * B))).trace := by
            rw [← Matrix.mul_assoc A, Matrix.trace_mul_comm]
      _ = ((kron R R)ᴴ * A * kron R R * B).trace := by simp only [Matrix.mul_assoc]
  have hR_fix_adj : ∀ M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      kron R R * M * (kron R R)ᴴ = M → (kron R R)ᴴ * M * kron R R = M := fun M hM => by
    calc (kron R R)ᴴ * M * kron R R
        = (kron R R)ᴴ * (kron R R * M * (kron R R)ᴴ) * kron R R := by rw [hM]
      _ = ((kron R R)ᴴ * kron R R) * M * ((kron R R)ᴴ * kron R R) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [kron_unitary hR_unit hR_unit, Matrix.one_mul, Matrix.mul_one]
  have hDP3 : diagProj d * P3 = 0 := by
    ext ⟨a, b⟩ ⟨c, e⟩
    simp only [Matrix.mul_apply, diagProj, P3, antisymProj, swapOp, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.zero_apply, Fintype.sum_prod_type]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · by_cases hac : a = c <;> by_cases hae : a = e <;> simp [hac, hae]
        · intro y _ hy; simp [Prod.mk.injEq, Ne.symm hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Prod.mk.injEq, Ne.symm hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [hab]
  have hTB_D0 : TB.apply (ΦR.apply D0) =
      (((S4 - 1) / ((d : ℝ) - 1) : ℝ) : ℂ) • D0 +
      ((((d : ℝ) - S4) / ((d : ℝ) * ((d : ℝ) - 1) / 2) : ℝ) : ℂ) • Qoff := by
    rw [ConvexLUTwirl.single_apply, signedPermTwirl_apply d hd]
    have htr_P1_R : (P1 * (kron R R * D0 * (kron R R)ᴴ)).trace = 0 := by
      rw [htr_cyc, hR_fix_adj P1 hR_fix_P1]
      dsimp [D0, P1]; rw [Matrix.mul_sub, hMD, maxEntProj_idem d (by omega), sub_self, Matrix.trace_zero]
    have htr_P3_R : (P3 * (kron R R * D0 * (kron R R)ᴴ)).trace = 0 := by
      rw [htr_cyc, hR_fix_adj P3 hR_fix_Pminus, Matrix.trace_mul_comm]
      dsimp [D0, P3]; rw [Matrix.sub_mul, hDP3, maxEntProj_mul_antisymProj, sub_self, Matrix.trace_zero]
    have htr_D0_R : (D0 * (kron R R * D0 * (kron R R)ᴴ)).trace = (S4 : ℂ) - 1 := by
      have h1 : kron R R * D0 * (kron R R)ᴴ = kron R R * diagProj d * (kron R R)ᴴ - P1 := by
        dsimp [D0, P1]; rw [Matrix.mul_sub, Matrix.sub_mul, hR_fix_P1]
      rw [h1]
      dsimp [D0]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        hS4_tr, hDM, htr_P1, maxEntProj_idem d (by omega), htr_P1,
        htr_cyc P1 (diagProj d), hR_fix_adj P1 hR_fix_P1, hMD, htr_P1]
      ring
    have htr_Qoff_R : (Qoff * (kron R R * D0 * (kron R R)ᴴ)).trace = (d : ℂ) - (S4 : ℂ) := by
      have hsum_P2 : (orthSymTracelessProj d * (kron R R * D0 * (kron R R)ᴴ)).trace = (d : ℂ) - 1 := by
        rw [htr_cyc, hR_fix_adj _ hR_fix_P2]
        have h1 : orthSymTracelessProj d * D0 = D0 := by
          have hP2D : symProj d * diagProj d = diagProj d := by
            have h1 := congrArg Matrix.conjTranspose (show diagProj d * symProj d = diagProj d by
              ext ⟨a, b⟩ ⟨c, e⟩
              simp only [Matrix.mul_apply, diagProj, symProj, swapOp, Matrix.smul_apply, Matrix.add_apply,
                Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type]
              by_cases hab : a = b
              · subst hab
                rw [Finset.sum_eq_single a]
                · rw [Finset.sum_eq_single a]
                  · by_cases hac : a = c <;> by_cases hae : a = e <;> simp [hac, hae] <;> split_ifs <;> ring
                  · intro y _ hy; simp [Prod.mk.injEq, Ne.symm hy]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Prod.mk.injEq, Ne.symm hx]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · simp [hab])
            have hDH : (diagProj d).IsHermitian := by
              ext ⟨a, b⟩ ⟨c, e⟩; simp only [Matrix.conjTranspose_apply, diagProj, Matrix.of_apply, Prod.mk.injEq]
              have hiff : (c = e ∧ c = a ∧ e = b) ↔ (a = b ∧ a = c ∧ b = e) := by
                constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by rw [← h2, ← h3, h1], h2.symm, h3.symm⟩
              simp [hiff]
            have hSH : (symProj d).IsHermitian := by
              ext ⟨a, b⟩ ⟨c, e⟩; simp only [Matrix.conjTranspose_apply, symProj, swapOp, Matrix.smul_apply,
                Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, star_mul', star_add,
                Complex.star_def, Complex.conj_ofReal]
              by_cases ha : a = c <;> by_cases hb : b = e <;> by_cases h1 : a = e <;> by_cases h2 : b = c <;>
                simp [ha, hb, h1, h2, eq_comm]
            rw [Matrix.conjTranspose_mul, hDH.eq, hSH.eq] at h1; exact h1
          dsimp [orthSymTracelessProj, D0]
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP2D, symProj_mul_maxEntProj, hMD,
            maxEntProj_idem d (by omega), sub_self, sub_zero]
        rw [h1, htr_D0]
      rw [hP2_split, Matrix.add_mul, Matrix.trace_add, htr_D0_R] at hsum_P2
      linear_combination hsum_P2
    rw [htr_P1_R, htr_P3_R, htr_D0_R, htr_Qoff_R, htr_D0, htr_Qoff]
    simp only [zero_div, zero_smul, zero_add, add_zero]
    push_cast; rfl
  -- From `hTB_P2` and `hTB_D0`, deduce `TB.apply (ΦR.apply Qoff)` = `P₂ - TB.apply (ΦR.apply D0)`!
  have hTB_Qoff : TB.apply (ΦR.apply Qoff) =
      ((1 - (S4 - 1) / ((d : ℝ) - 1) : ℝ) : ℂ) • D0 +
      ((1 - ((d : ℝ) - S4) / ((d : ℝ) * ((d : ℝ) - 1) / 2) : ℝ) : ℂ) • Qoff := by
    have hadd : TB.apply (ΦR.apply D0) + TB.apply (ΦR.apply Qoff) = D0 + Qoff := by
      rw [← TB.apply_add, ← ΦR.apply_add, ← hP2_split, hTB_P2]
    have hsub : TB.apply (ΦR.apply Qoff) = (D0 + Qoff) - TB.apply (ΦR.apply D0) :=
      eq_sub_of_add_eq' hadd
    rw [hsub, hTB_D0]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  -- Now evaluate `Φ.apply X = (1 - p) TB(X) + p (TB ∘ ΦR ∘ TB)(X)`!
  rw [ConvexLUTwirl.mix_apply, ConvexLUTwirl.comp_apply, ConvexLUTwirl.comp_apply]
  have hTBX := signedPermTwirl_apply d hd X
  -- Expand `TB(ΦR(TB(X)))` by linearity on the 4 sectors:
  have h2 : TB.apply (ΦR.apply (TB.apply X)) =
      ((P1 * X).trace / P1.trace) • P1 +
      ((D0 * X).trace / D0.trace) • TB.apply (ΦR.apply D0) +
      ((Qoff * X).trace / Qoff.trace) • TB.apply (ΦR.apply Qoff) +
      ((P3 * X).trace / P3.trace) • P3 := by
    have hTBX' : TB.apply X =
        ((P1 * X).trace / P1.trace) • P1 + ((D0 * X).trace / D0.trace) • D0 +
        ((Qoff * X).trace / Qoff.trace) • Qoff + ((P3 * X).trace / P3.trace) • P3 := hTBX
    rw [hTBX']
    simp only [ΦR.apply_add, ΦR.apply_smul, TB.apply_add, TB.apply_smul, hTB_P1, hTB_P3]
  rw [h2, hTBX, hTB_D0, hTB_Qoff, hP2_split]
  -- Now compare coefficients of `P1, D0, Qoff, P3` entrywise!
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℂ) - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hd2_ne : (d : ℂ) + 2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1mlam_ne : (1 : ℂ) - (lam : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hp_eq : (p : ℂ) = ((1 : ℂ) - (lam : ℂ))⁻¹ := by dsimp [p]; push_cast; rfl
  have hlam_eq : (lam : ℂ) = (((d : ℂ) + 2) * (S4 : ℂ) - 3 * (d : ℂ)) / ((d : ℂ) * ((d : ℂ) - 1)) := by
    dsimp [lam]; push_cast; rfl
  -- Notice `(P2 * X).trace = (D0 * X).trace + (Qoff * X).trace`!
  have htr_P2X : ((D0 + Qoff) * X).trace = (D0 * X).trace + (Qoff * X).trace := by
    rw [Matrix.add_mul, Matrix.trace_add]
  have htr_P2' : (D0 + Qoff).trace = ((d : ℂ) - 1) * ((d : ℂ) + 2) / 2 := by
    rw [← hP2_split, htr_P2]
  rw [htr_P2X, htr_P2', htr_D0, htr_Qoff]
  -- Pure scalar algebra on the coefficients of `D0` and `Qoff`!
  set num : ℂ := (d : ℂ) * 2 - (d : ℂ) * (S4 : ℂ) + (d : ℂ) ^ 2 - (S4 : ℂ) * 2
  have hnum_ne : num ≠ 0 := by
    intro h; apply h1mlam_ne; rw [hlam_eq]; field_simp [hd_ne, hd1_ne]; dsimp only [num] at h; linear_combination h
  have hp_frac : (p : ℂ) = ((d : ℂ) * ((d : ℂ) - 1)) / num := by
    rw [hp_eq, hlam_eq]
    have h1 : (1 : ℂ) - (((d : ℂ) + 2) * (S4 : ℂ) - 3 * (d : ℂ)) / ((d : ℂ) * ((d : ℂ) - 1)) =
        num / ((d : ℂ) * ((d : ℂ) - 1)) := by
      dsimp only [num]; field_simp [hd_ne, hd1_ne]; ring
    rw [h1, inv_div]
  have hcoeff_D0 :
      ((1 - p : ℝ) : ℂ) * ((D0 * X).trace / ((d : ℂ) - 1)) +
      (p : ℂ) * (((D0 * X).trace / ((d : ℂ) - 1)) * (((S4 - 1) / ((d : ℝ) - 1) : ℝ) : ℂ) +
                 ((Qoff * X).trace / ((d : ℂ) * ((d : ℂ) - 1) / 2)) *
                   ((1 - (S4 - 1) / ((d : ℝ) - 1) : ℝ) : ℂ)) =
      ((D0 * X).trace + (Qoff * X).trace) / (((d : ℂ) - 1) * ((d : ℂ) + 2) / 2) := by
    push_cast
    rw [hp_frac]
    field_simp [hd_ne, hd1_ne, hd2_ne, hnum_ne]
    dsimp only [num]; ring
  have hcoeff_Qoff :
      ((1 - p : ℝ) : ℂ) * ((Qoff * X).trace / ((d : ℂ) * ((d : ℂ) - 1) / 2)) +
      (p : ℂ) * (((D0 * X).trace / ((d : ℂ) - 1)) * ((((d : ℝ) - S4) / ((d : ℝ) * ((d : ℝ) - 1) / 2) : ℝ) : ℂ) +
                 ((Qoff * X).trace / ((d : ℂ) * ((d : ℂ) - 1) / 2)) *
                   ((1 - ((d : ℝ) - S4) / ((d : ℝ) * ((d : ℝ) - 1) / 2) : ℝ) : ℂ)) =
      ((D0 * X).trace + (Qoff * X).trace) / (((d : ℂ) - 1) * ((d : ℂ) + 2) / 2) := by
    push_cast
    rw [hp_frac]
    field_simp [hd_ne, hd1_ne, hd2_ne, hnum_ne]
    dsimp only [num]; ring
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast at hcoeff_D0 hcoeff_Qoff ⊢
  linear_combination
    -(D0 a b) * hcoeff_D0 - (Qoff a b) * hcoeff_Qoff

/-- **Corollary 1(ii)**: every `O(d) ⊗ O(d)`-invariant state (`d ≥ 2`) is LU-eligible. -/
theorem orthInvState_isLUEligible (d : ℕ) (hd : 2 ≤ d) (p1 p2 p3 : ℝ) :
    IsLUEligible (orthInvState d p1 p2 p3) := by
  let Φ := (orthTwirlData d hd).1
  have hΦ := (orthTwirlData d hd).2
  let P : Fin 3 → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    ![maxEntProj d, orthSymTracelessProj d, antisymProj d]
  have hH0 : (maxEntProj d).IsHermitian := by
    ext ⟨a, b⟩ ⟨c, e⟩; simp only [Matrix.conjTranspose_apply, maxEntProj_apply, Matrix.of_apply]
    by_cases h : c = e ∧ a = b
    · simp [h, h.1, h.2]
    · have h' : ¬(a = b ∧ c = e) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩; simp [h, h']
  have hH_sym : (symProj d).IsHermitian := by
    ext ⟨a, b⟩ ⟨c, e⟩; simp only [Matrix.conjTranspose_apply, symProj, swapOp, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, star_mul', star_add,
      Complex.star_def, Complex.conj_ofReal]
    by_cases ha : a = c <;> by_cases hb : b = e <;> by_cases h1 : a = e <;> by_cases h2 : b = c <;>
      simp [ha, hb, h1, h2, eq_comm]
  have hH2 : (antisymProj d).IsHermitian := by
    ext ⟨a, b⟩ ⟨c, e⟩; simp only [Matrix.conjTranspose_apply, antisymProj, swapOp, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, star_mul', star_sub,
      Complex.star_def, Complex.conj_ofReal]
    by_cases ha : a = c <;> by_cases hb : b = e <;> by_cases h1 : a = e <;> by_cases h2 : b = c <;>
      simp [ha, hb, h1, h2, eq_comm]
  have hH1 : (orthSymTracelessProj d).IsHermitian := hH_sym.sub hH0
  have hP1_idem : orthSymTracelessProj d * orthSymTracelessProj d = orthSymTracelessProj d := by
    unfold orthSymTracelessProj
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, symProj_idem, symProj_mul_maxEntProj,
      maxEntProj_mul_symProj, maxEntProj_idem d (by omega)]
    abel
  have h01 : maxEntProj d * orthSymTracelessProj d = 0 := by
    unfold orthSymTracelessProj; rw [Matrix.mul_sub, maxEntProj_mul_symProj, maxEntProj_idem d (by omega), sub_self]
  have h10 : orthSymTracelessProj d * maxEntProj d = 0 := by
    unfold orthSymTracelessProj; rw [Matrix.sub_mul, symProj_mul_maxEntProj, maxEntProj_idem d (by omega), sub_self]
  have h12 : orthSymTracelessProj d * antisymProj d = 0 := by
    unfold orthSymTracelessProj; rw [Matrix.sub_mul, symProj_mul_antisymProj, maxEntProj_mul_antisymProj, sub_self]
  have h21 : antisymProj d * orthSymTracelessProj d = 0 := by
    unfold orthSymTracelessProj; rw [Matrix.mul_sub, antisymProj_mul_symProj, antisymProj_mul_maxEntProj, sub_self]
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let T : LUEligibleTwirl (Fin d) (Fin d) :=
    Φ.toLUEligibleTwirl 3 P
      (fun i => by fin_cases i <;> [exact hH0; exact hH1; exact hH2])
      (fun i => by fin_cases i <;> [exact maxEntProj_idem d (by omega); exact hP1_idem; exact antisymProj_idem d])
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp_all [P, h01, h10, h12, h21, maxEntProj_mul_antisymProj, antisymProj_mul_maxEntProj])
      (by
        rw [Fin.sum_univ_three]; dsimp [P, orthSymTracelessProj, symProj, antisymProj]
        ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast; ring)
      (fun i => by
        fin_cases i
        · dsimp [P]; rw [trace_maxEntProj_fin d (by omega)]; norm_num
        · dsimp [P]; rw [trace_orthSymTracelessProj d (by omega), Complex.ofReal_re]
          push_cast; nlinarith
        · dsimp [P]; rw [trace_antisymProj_fin d (by omega), Complex.ofReal_re, Nat.cast_mul,
            Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; nlinarith)
      (fun X => by rw [Fin.sum_univ_three]; exact hΦ X)
  refine ⟨T, ?_⟩
  change ∑ i : Fin 3, (((P i * orthInvState d p1 p2 p3).trace / (P i).trace) : ℂ) • P i = orthInvState d p1 p2 p3
  rw [Fin.sum_univ_three]
  change (((maxEntProj d * orthInvState d p1 p2 p3).trace / (maxEntProj d).trace) : ℂ) • maxEntProj d +
    (((orthSymTracelessProj d * orthInvState d p1 p2 p3).trace / (orthSymTracelessProj d).trace) : ℂ) • orthSymTracelessProj d +
    (((antisymProj d * orthInvState d p1 p2 p3).trace / (antisymProj d).trace) : ℂ) • antisymProj d =
    orthInvState d p1 p2 p3
  dsimp only [orthInvState]
  have htr0 : (maxEntProj d).trace = 1 := trace_maxEntProj_fin d (by omega)
  have htr1 : (orthSymTracelessProj d).trace = ((((d * (d + 1) : ℕ) : ℝ) / 2 - 1 : ℝ) : ℂ) :=
    trace_orthSymTracelessProj d (by omega)
  have htr2 : (antisymProj d).trace = ((((d * (d - 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ) :=
    trace_antisymProj_fin d (by omega)
  have htr1_ne : (orthSymTracelessProj d).trace ≠ 0 := by
    rw [htr1]; exact Complex.ofReal_ne_zero.mpr (by push_cast; nlinarith)
  have htr2_ne : (antisymProj d).trace ≠ 0 := by
    rw [htr2]; exact Complex.ofReal_ne_zero.mpr (by rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; nlinarith)
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    maxEntProj_idem d (by omega), hP1_idem, antisymProj_idem d, h01, h10, h12, h21,
    maxEntProj_mul_antisymProj, antisymProj_mul_maxEntProj, Matrix.trace_zero, mul_zero, add_zero, zero_add]
  rw [htr0, mul_one, div_one, mul_div_cancel_right₀ _ htr1_ne, mul_div_cancel_right₀ _ htr2_ne]

/-- **Corollary 1(i)**: every `d × d` Werner state `wernerState d x` (`d ≥ 2`) is LU-eligible
via an explicit finite convex combination of `T_{O(d)}` and a diagonal phase unitary `D_θ ⊗ D_θ`. -/
theorem wernerState_isLUEligible (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    IsLUEligible (wernerState d x) := by
  haveI : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let ΦO := (orthTwirlData d hd).1
  have hΦO := (orthTwirlData d hd).2
  -- Diagonal phase unitary `D_θ = diag(exp(i π k / d))` so `⟨Φ_d | (D_θ ⊗ D_θ) | Φ_d⟩ = 0`!
  let Dθ : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun k => Complex.exp (((Real.pi * (k.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)
  have hDθ_unit : Dθᴴ * Dθ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Dθ, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst h; rw [if_pos rfl, if_pos rfl, Complex.star_def, Complex.conj_mul',
          Complex.norm_exp_ofReal_mul_I]; norm_num
      · simp [h]
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hDθ_DD : Dθ * Dθᴴ = 1 := mul_eq_one_comm.mp hDθ_unit
  let ΦD := ConvexLUTwirl.single Dθ Dθ hDθ_unit hDθ_unit
  -- `Ad_{Dθ ⊗ Dθ}` fixes `P_+` and `P_-`, and satisfies `Tr(P_1 * Ad_{Dθ ⊗ Dθ}(P_1)) = 0`!
  have hD_fix_F : kron Dθ Dθ * swapOp (Fin d) * (kron Dθ Dθ)ᴴ = swapOp (Fin d) := by
    have hcomm : kron Dθ Dθ * swapOp (Fin d) = swapOp (Fin d) * kron Dθ Dθ := by
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.mul_apply, kron, Matrix.kroneckerMap_apply, swapOp, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single e]
      · rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a]
            · simp [mul_comm]
            · intro y _ hy; simp [Ne.symm hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro y _ hy; simp [hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hcomm, Matrix.mul_assoc, kron_conjTranspose, kron_mul, hDθ_DD, kron_one_one, Matrix.mul_one]
  have hD_fix_I : kron Dθ Dθ * (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) * (kron Dθ Dθ)ᴴ = 1 := by
    rw [Matrix.mul_one, kron_conjTranspose, kron_mul, hDθ_DD, kron_one_one]
  have hD_fix_Pplus : kron Dθ Dθ * symProj d * (kron Dθ Dθ)ᴴ = symProj d := by
    unfold symProj; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hD_fix_I, hD_fix_F]
  have hD_fix_Pminus : kron Dθ Dθ * antisymProj d * (kron Dθ Dθ)ᴴ = antisymProj d := by
    unfold antisymProj; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hD_fix_I, hD_fix_F]
  have hP1_orth_D : (maxEntProj d * (kron Dθ Dθ * maxEntProj d * (kron Dθ Dθ)ᴴ)).trace = 0 := by
    -- Equals `|(1/d) ∑_k exp(2πi k / d)|² = 0`!
    have hsum0 : ∑ k : Fin d, Complex.exp (((2 * Real.pi * (k.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) = 0 := by
      have h1 : ∀ k : Fin d, Complex.exp (((2 * Real.pi * (k.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) =
          weylOmega d ^ k.val := fun k => by
        unfold weylOmega; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      simp_rw [h1]
      have hsum_z : (∑ k : Fin d, weylOmega d ^ k.val) = ∑ z : ZMod d, weylOmega d ^ ((1 : ZMod d) * z).val := by
        let eZ : Fin d ≃ ZMod d :=
          { toFun := fun k => (k.val : ZMod d)
            invFun := fun z => ⟨z.val, z.val_lt⟩
            left_inv := fun k => Fin.ext (by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])
            right_inv := fun z => ZMod.natCast_zmod_val z }
        rw [← eZ.sum_comp (fun z : ZMod d => weylOmega d ^ ((1 : ZMod d) * z).val)]
        refine Finset.sum_congr rfl fun k _ => by
          dsimp [eZ]; rw [one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
      rw [hsum_z, sum_weylOmega_zmod]
      haveI : Fact (1 < d) := ⟨by omega⟩
      have h1ne : (1 : ZMod d) ≠ 0 := by
        intro h; have := congrArg ZMod.val h
        rw [ZMod.val_one, ZMod.val_zero] at this; exact one_ne_zero this
      rw [if_neg h1ne]
    -- Compute `Tr(Φ_d * (Dθ ⊗ Dθ) Φ_d (Dθ ⊗ Dθ)ᴴ)` explicitly:
    have hprod_entry : ∀ (i j : Fin d),
        (kron Dθ Dθ * maxEntProj d * (kron Dθ Dθ)ᴴ) (i, i) (j, j) =
        (1 / (d : ℂ)) * Complex.exp (((2 * Real.pi * (i.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) *
          star (Complex.exp (((2 * Real.pi * (j.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)) := fun i j => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kron, Matrix.kroneckerMap_apply,
        Dθ, Matrix.diagonal_apply, maxEntProj_apply, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte, and_self, star_mul']
              have h2exp : ∀ k : Fin d,
                  Complex.exp (((Real.pi * (k.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) *
                  Complex.exp (((Real.pi * (k.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) =
                  Complex.exp (((2 * Real.pi * (k.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := fun k => by
                rw [← Complex.exp_add]; congr 1; push_cast; ring
              rw [h2exp i, ← star_mul', h2exp j]; ring
            · intro y _ hy; simp [Ne.symm hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro y _ hy; simp [Ne.symm hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    let M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := kron Dθ Dθ * maxEntProj d * (kron Dθ Dθ)ᴴ
    change (maxEntProj d * M).trace = 0
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, maxEntProj_apply, Fintype.sum_prod_type]
    have hrow : ∀ a : Fin d,
        (∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          (if a = b ∧ c = e then (1 : ℂ) / (d : ℂ) else 0) * M (c, e) (a, b)) =
        (1 / (d : ℂ)) * ∑ c : Fin d, M (c, c) (a, a) := fun a => by
      rw [Finset.sum_eq_single a]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single c] <;> simp +contextual [Ne.symm]
      · intro b _ hb; exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => by simp [Ne.symm hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Finset.sum_congr rfl fun a _ => hrow a]
    simp_rw [M, hprod_entry, ← Finset.sum_mul, ← Finset.mul_sum, hsum0]; simp
  -- Mixing weight `q := Tr(P₂) / Tr(P_+) = (d(d+1)/2 - 1) / (d(d+1)/2) ∈ (0, 1)`!
  let trPlus : ℝ := ((d * (d + 1) : ℕ) : ℝ) / 2
  let trP2 : ℝ := trPlus - 1
  have htrPlus_pos : 0 < trPlus := by dsimp [trPlus]; push_cast; nlinarith
  have htrP2_pos : 0 < trP2 := by dsimp [trP2, trPlus]; push_cast; nlinarith
  let q : ℝ := trP2 / trPlus
  have hq0 : 0 ≤ q := div_nonneg htrP2_pos.le htrPlus_pos.le
  have hq1 : q ≤ 1 := (div_le_one htrPlus_pos).mpr (by dsimp [trP2]; linarith)
  let ΦW : ConvexLUTwirl (Fin d) (Fin d) := ConvexLUTwirl.mix q hq0 hq1 ΦO (ΦO.comp (ΦD.comp ΦO))
  -- Verify `ΦW.apply X = (Tr(P_+ X) / Tr(P_+)) • P_+ + (Tr(P_- X) / Tr(P_-)) • P_-`!
  have hΦW_eq : ∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      ((symProj d * X).trace / (symProj d).trace) • symProj d +
      ((antisymProj d * X).trace / (antisymProj d).trace) • antisymProj d = ΦW.apply X := fun X => by
    rw [ConvexLUTwirl.mix_apply, ConvexLUTwirl.comp_apply, ConvexLUTwirl.comp_apply]
    have htr1 : (maxEntProj d).trace = 1 := trace_maxEntProj_fin d (by omega)
    have htr2 : (orthSymTracelessProj d).trace = (trP2 : ℂ) :=
      trace_orthSymTracelessProj d (by omega)
    have htrPlus_eq : (symProj d).trace = (trPlus : ℂ) :=
      trace_symProj_fin d
    have htrMinus_eq : (antisymProj d).trace = ((((d * (d - 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ) :=
      trace_antisymProj_fin d (by omega)
    have htrP2_ne : (trP2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htrP2_pos.ne'
    have htrPlus_ne : (trPlus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htrPlus_pos.ne'
    have htrMinus_ne : (antisymProj d).trace ≠ 0 := by
      rw [htrMinus_eq]; exact Complex.ofReal_ne_zero.mpr
        (by rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; nlinarith)
    -- Action of `ΦO ∘ ΦD` on `P₁`, `P₂`, `P₃`:
    have hM_P3 : ΦO.apply (ΦD.apply (antisymProj d)) = antisymProj d := by
      rw [ConvexLUTwirl.single_apply, hD_fix_Pminus, ← hΦO]
      have h23 : orthSymTracelessProj d * antisymProj d = 0 := by
        unfold orthSymTracelessProj; rw [Matrix.sub_mul, symProj_mul_antisymProj, maxEntProj_mul_antisymProj, sub_self]
      rw [maxEntProj_mul_antisymProj, h23, antisymProj_idem, Matrix.trace_zero,
        div_self htrMinus_ne, one_smul]
      simp only [zero_div, zero_smul, zero_add, add_zero]
    have hM_Pplus : ΦO.apply (ΦD.apply (symProj d)) = symProj d := by
      rw [ConvexLUTwirl.single_apply, hD_fix_Pplus, ← hΦO]
      have h2p : orthSymTracelessProj d * symProj d = orthSymTracelessProj d := by
        unfold orthSymTracelessProj; rw [Matrix.sub_mul, symProj_idem, maxEntProj_mul_symProj]
      rw [maxEntProj_mul_symProj, h2p, antisymProj_mul_symProj, Matrix.trace_zero, zero_div, zero_smul,
        add_zero, htr1, div_one, one_smul, htr2, div_self htrP2_ne, one_smul]
      unfold orthSymTracelessProj; abel
    have hM_P1 : ΦO.apply (ΦD.apply (maxEntProj d)) = ((1 / trP2 : ℝ) : ℂ) • orthSymTracelessProj d := by
      rw [ConvexLUTwirl.single_apply, ← hΦO]
      have htr_P3_D1 : (antisymProj d * (kron Dθ Dθ * maxEntProj d * (kron Dθ Dθ)ᴴ)).trace = 0 := by
        have hcyc : (antisymProj d * (kron Dθ Dθ * maxEntProj d * (kron Dθ Dθ)ᴴ)).trace =
            ((kron Dθ Dθ)ᴴ * antisymProj d * kron Dθ Dθ * maxEntProj d).trace := by
          rw [← Matrix.mul_assoc (antisymProj d), Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        have hadj : (kron Dθ Dθ)ᴴ * antisymProj d * kron Dθ Dθ = antisymProj d := by
          calc (kron Dθ Dθ)ᴴ * antisymProj d * kron Dθ Dθ
              = (kron Dθ Dθ)ᴴ * (kron Dθ Dθ * antisymProj d * (kron Dθ Dθ)ᴴ) * kron Dθ Dθ := by rw [hD_fix_Pminus]
            _ = ((kron Dθ Dθ)ᴴ * kron Dθ Dθ) * antisymProj d * ((kron Dθ Dθ)ᴴ * kron Dθ Dθ) := by simp only [Matrix.mul_assoc]
            _ = antisymProj d := by rw [kron_unitary hDθ_unit hDθ_unit, Matrix.one_mul, Matrix.mul_one]
        rw [hcyc, hadj, antisymProj_mul_maxEntProj, Matrix.trace_zero]
      have htr_P2_D1 : (orthSymTracelessProj d * (kron Dθ Dθ * maxEntProj d * (kron Dθ Dθ)ᴴ)).trace = 1 := by
        have htr_Pp : (symProj d * (kron Dθ Dθ * maxEntProj d * (kron Dθ Dθ)ᴴ)).trace = 1 := by
          have hcyc : (symProj d * (kron Dθ Dθ * maxEntProj d * (kron Dθ Dθ)ᴴ)).trace =
              ((kron Dθ Dθ)ᴴ * symProj d * kron Dθ Dθ * maxEntProj d).trace := by
            rw [← Matrix.mul_assoc (symProj d), Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          have hadj : (kron Dθ Dθ)ᴴ * symProj d * kron Dθ Dθ = symProj d := by
            calc (kron Dθ Dθ)ᴴ * symProj d * kron Dθ Dθ
                = (kron Dθ Dθ)ᴴ * (kron Dθ Dθ * symProj d * (kron Dθ Dθ)ᴴ) * kron Dθ Dθ := by rw [hD_fix_Pplus]
              _ = ((kron Dθ Dθ)ᴴ * kron Dθ Dθ) * symProj d * ((kron Dθ Dθ)ᴴ * kron Dθ Dθ) := by simp only [Matrix.mul_assoc]
              _ = symProj d := by rw [kron_unitary hDθ_unit hDθ_unit, Matrix.one_mul, Matrix.mul_one]
          rw [hcyc, hadj, symProj_mul_maxEntProj, htr1]
        unfold orthSymTracelessProj
        rw [Matrix.sub_mul, Matrix.trace_sub, htr_Pp, hP1_orth_D, sub_zero]
      rw [hP1_orth_D, htr_P2_D1, htr_P3_D1, htr2]
      simp only [zero_div, zero_smul, zero_add, add_zero, Complex.ofReal_div, Complex.ofReal_one]
    have hM_P2 : ΦO.apply (ΦD.apply (orthSymTracelessProj d)) =
        maxEntProj d + ((1 - 1 / trP2 : ℝ) : ℂ) • orthSymTracelessProj d := by
      have hadd : ΦO.apply (ΦD.apply (maxEntProj d)) +
          ΦO.apply (ΦD.apply (orthSymTracelessProj d)) = symProj d := by
        rw [← ΦO.apply_add, ← ΦD.apply_add]
        have : maxEntProj d + orthSymTracelessProj d = symProj d := by
          unfold orthSymTracelessProj; abel
        rw [this, hM_Pplus]
      have hsub := eq_sub_of_add_eq' hadd
      rw [hsub, hM_P1]
      have hsplit : symProj d = maxEntProj d + orthSymTracelessProj d := by
        unfold orthSymTracelessProj; abel
      rw [hsplit]
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    -- Expand `ΦO.apply (ΦD.apply (ΦO.apply X))`:
    have h2 : ΦO.apply (ΦD.apply (ΦO.apply X)) =
        ((maxEntProj d * X).trace / (maxEntProj d).trace) • ΦO.apply (ΦD.apply (maxEntProj d)) +
        ((orthSymTracelessProj d * X).trace / (orthSymTracelessProj d).trace) • ΦO.apply (ΦD.apply (orthSymTracelessProj d)) +
        ((antisymProj d * X).trace / (antisymProj d).trace) • antisymProj d := by
      rw [← hΦO X]
      simp only [ΦD.apply_add, ΦD.apply_smul, ΦO.apply_add, ΦO.apply_smul, hM_P3]
    rw [h2, ← hΦO X, hM_P1, hM_P2, htr1, htr2, htrPlus_eq]
    have hsplit : symProj d = maxEntProj d + orthSymTracelessProj d := by
      unfold orthSymTracelessProj; abel
    have htr_PpX : (symProj d * X).trace = (maxEntProj d * X).trace + (orthSymTracelessProj d * X).trace := by
      rw [hsplit, Matrix.add_mul, Matrix.trace_add]
    rw [htr_PpX, hsplit]
    have hq_eq : (q : ℂ) = (trP2 : ℂ) / (trPlus : ℂ) := by dsimp [q]; push_cast; rfl
    have htr_rel : (trPlus : ℂ) = (trP2 : ℂ) + 1 := by dsimp [trP2]; push_cast; ring
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, div_one]
    push_cast; rw [hq_eq, htr_rel]
    have htrP2_1_ne : (trP2 : ℂ) + 1 ≠ 0 := by rwa [← htr_rel]
    field_simp [htrP2_ne, htrP2_1_ne]; ring
  -- Package `ΦW` as an `LUEligibleTwirl` on `{symProj d, antisymProj d}`!
  let PW : Fin 2 → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := ![symProj d, antisymProj d]
  have hH_sym : (symProj d).IsHermitian := by
    ext ⟨a, b⟩ ⟨c, e⟩; simp only [Matrix.conjTranspose_apply, symProj, swapOp, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, star_mul', star_add,
      Complex.star_def, Complex.conj_ofReal]
    by_cases ha : a = c <;> by_cases hb : b = e <;> by_cases h1 : a = e <;> by_cases h2 : b = c <;>
      simp [ha, hb, h1, h2, eq_comm]
  have hH_anti : (antisymProj d).IsHermitian := by
    ext ⟨a, b⟩ ⟨c, e⟩; simp only [Matrix.conjTranspose_apply, antisymProj, swapOp, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, star_mul', star_sub,
      Complex.star_def, Complex.conj_ofReal]
    by_cases ha : a = c <;> by_cases hb : b = e <;> by_cases h1 : a = e <;> by_cases h2 : b = c <;>
      simp [ha, hb, h1, h2, eq_comm]
  let TW : LUEligibleTwirl (Fin d) (Fin d) :=
    ΦW.toLUEligibleTwirl 2 PW
      (fun i => by fin_cases i <;> [exact hH_sym; exact hH_anti])
      (fun i => by fin_cases i <;> [exact symProj_idem d; exact antisymProj_idem d])
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [PW, symProj_mul_antisymProj, antisymProj_mul_symProj])
      (by
        rw [Fin.sum_univ_two]; dsimp [PW, symProj, antisymProj]
        ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast; ring)
      (fun i => by
        fin_cases i
        · dsimp [PW]; rw [trace_symProj_fin, Complex.ofReal_re]; push_cast; nlinarith
        · dsimp [PW]; rw [trace_antisymProj_fin d (by omega), Complex.ofReal_re, Nat.cast_mul,
            Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; nlinarith)
      (fun X => by rw [Fin.sum_univ_two]; exact hΦW_eq X)
  refine ⟨TW, ?_⟩
  change ∑ i : Fin 2, (((PW i * wernerState d x).trace / (PW i).trace) : ℂ) • PW i = wernerState d x
  rw [Fin.sum_univ_two]
  dsimp only [PW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, wernerState]
  have htr_p_ne : (symProj d).trace ≠ 0 := by
    rw [trace_symProj_fin]; exact Complex.ofReal_ne_zero.mpr (by push_cast; nlinarith)
  have htr_m_ne : (antisymProj d).trace ≠ 0 := by
    rw [trace_antisymProj_fin d (by omega)]
    exact Complex.ofReal_ne_zero.mpr (by rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; nlinarith)
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    symProj_idem d, antisymProj_idem d, symProj_mul_antisymProj, antisymProj_mul_symProj,
    Matrix.trace_zero, mul_zero, add_zero, zero_add]
  rw [mul_div_cancel_right₀ _ htr_p_ne, mul_div_cancel_right₀ _ htr_m_ne, add_comm]

/-! ### Part 4: Corollary 1 (`cor:self-conj`) — Strong Superadditivity & Cross-State Additivity -/

/-- A bipartite state belongs to the self-conjugate LU-eligible union `C_sc` of Corollary 1
if it is entrywise real (`r̄ = r`) and LU-eligible (`IsLUEligible r`). Every Werner state
(`d ≥ 2`), every `O(d) ⊗ O(d)`-invariant state (`d ≥ 2`), and every `k`-qubit Bell-diagonal
state (`k ≥ 1`) satisfies this predicate. -/
def IsRealLUEligible {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (r : Matrix (A × B) (A × B) ℂ) : Prop :=
  IsLUEligible r ∧ conjMat r = r

lemma wernerState_isRealLUEligible (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    IsRealLUEligible (wernerState d x) :=
  ⟨wernerState_isLUEligible d hd x, wernerState_conjMat d x⟩

lemma orthInvState_isRealLUEligible (d : ℕ) (hd : 2 ≤ d) (p1 p2 p3 : ℝ) :
    IsRealLUEligible (orthInvState d p1 p2 p3) :=
  ⟨orthInvState_isLUEligible d hd p1 p2 p3, orthInvState_conjMat d p1 p2 p3⟩

lemma multiQubitBellDiag_isRealLUEligible (k : ℕ) (p : (Fin k → ZMod 2 × ZMod 2) → ℝ) :
    IsRealLUEligible (multiQubitBellDiag k p) :=
  ⟨multiQubitBellDiag_isLUEligible k p, multiQubitBellDiag_conjMat k p⟩

/-- **Corollary 1 (`cor:self-conj`)**:
For any two states `r ∈ D(A₁B₁)` and `s ∈ D(A₂B₂)` in the self-conjugate LU-eligible class
(in particular, any pair drawn from the union of all `d × d` Werner states `W_x` with `d ≥ 2`,
all `O(d) ⊗ O(d)`-invariant states with `d ≥ 2`, and all `k`-qubit Bell-diagonal states with
`k ≥ 1`, including unequal local dimensions and mixed pairs):
1. Every joint density matrix `z` with marginals `r, s` satisfies strong superadditivity
   `E_R^∞(z) ≥ E_R^∞(r) + E_R^∞(s)`.
2. Exact cross-state additivity holds: `E_R^∞(r ⊗ s) = E_R^∞(r) + E_R^∞(s)`. -/
theorem self_conjugate_ssa {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Nonempty A₁]
    [Fintype B₁] [DecidableEq B₁] [Nonempty B₁]
    [Fintype A₂] [DecidableEq A₂] [Nonempty A₂]
    [Fintype B₂] [DecidableEq B₂] [Nonempty B₂]
    {r : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} {s : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    (hr : IsDensityMatrix r) (hs : IsDensityMatrix s)
    (hr_sc : IsRealLUEligible r) (hs_sc : IsRealLUEligible s) :
    (∀ (z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ),
      IsDensityMatrix z → marginal1 z = r → marginal2 z = s →
      regRelEntEntang r + regRelEntEntang s ≤ regRelEntEntang z) ∧
    regRelEntEntang (tensorBipartite r s) = regRelEntEntang r + regRelEntEntang s := by
  have hone1 : (1 : Matrix A₁ A₁ ℂ)ᴴ * 1 = 1 := by simp
  have hone2 : (1 : Matrix B₁ B₁ ℂ)ᴴ * 1 = 1 := by simp
  have hone3 : (1 : Matrix A₂ A₂ ℂ)ᴴ * 1 = 1 := by simp
  have hone4 : (1 : Matrix B₂ B₂ ℂ)ᴴ * 1 = 1 := by simp
  have hr_conj : kron (1 : Matrix A₁ A₁ ℂ) (1 : Matrix B₁ B₁ ℂ) * r *
      (kron (1 : Matrix A₁ A₁ ℂ) (1 : Matrix B₁ B₁ ℂ))ᴴ = conjMat r := by
    rw [kron_one_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, hr_sc.2]
  have hs_conj : kron (1 : Matrix A₂ A₂ ℂ) (1 : Matrix B₂ B₂ ℂ) * s *
      (kron (1 : Matrix A₂ A₂ ℂ) (1 : Matrix B₂ B₂ ℂ))ᴴ = conjMat s := by
    rw [kron_one_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, hs_sc.2]
  refine ⟨fun z hz hm1 hm2 => (reflection_LU_self_conj_ssa hz hm1 hm2 hr_sc.1 hs_sc.1
    1 1 hone1 hone2 hr_conj 1 1 hone3 hone4 hs_conj).1, ?_⟩
  have hrs : IsDensityMatrix (tensorBipartite r s) :=
    ⟨tensorBipartite_posSemidef hr.1 hs.1, by rw [tensorBipartite_trace, hr.2, hs.2, mul_one]⟩
  have hm1 : marginal1 (tensorBipartite r s) = r := by
    ext ⟨a₁, b₁⟩ ⟨a₁', b₁'⟩
    simp only [marginal1, partialTraceRight, regroupEquiv, tensorBipartite,
      Matrix.submatrix_apply, Matrix.of_apply, Equiv.coe_fn_mk, ← Finset.mul_sum]
    have htrs : (∑ x : A₂ × B₂, s x x) = 1 := hs.2
    rw [htrs, mul_one]
  have hm2 : marginal2 (tensorBipartite r s) = s := by
    ext ⟨a₂, b₂⟩ ⟨a₂', b₂'⟩
    simp only [marginal2, partialTraceLeft, regroupEquiv, tensorBipartite,
      Matrix.submatrix_apply, Matrix.of_apply, Equiv.coe_fn_mk, ← Finset.sum_mul]
    have htrr : (∑ x : A₁ × B₁, r x x) = 1 := hr.2
    rw [htrr, one_mul]
  exact (reflection_LU_self_conj_ssa hrs hm1 hm2 hr_sc.1 hs_sc.1
    1 1 hone1 hone2 hr_conj 1 1 hone3 hone4 hs_conj).2

end SelfConjugateClasses

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
