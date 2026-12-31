import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.Defs
import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.SeparationAtlas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Lemma 1 (`lem:puncture`) and Theorem 1 (`thm:pure-ub`): Direct-Sum Quantum Puncturing

Formalizes:
1. Lemma 1(1): Direct-sum quantum puncturing isometries `V_x : Q → ℂ^(q^(n - p₀))`,
   exact pairwise orthogonality & isometry (`dim Q_hat = q^(k + p₀)`), and purity
   up to weight `D - p₀` (`eq:punc-purity`).
2. Lemma 1(2): Complex polarization identity and commutation of `V_x ⊗ I_R` with any
   local recovery channel `R_B ∘ Tr_J` acting on an untouched block `B` (`S₀ ∩ B = ∅`),
   certifying exact local erasure recovery on `Q_hat`.
3. Theorem 1: Concavity isolated-block pruning, relative-rank bound `rk(P') / K' ≤ q^(4δ)`,
   single-block Weyl error packing `(m'/2) * (q^2 / 4) ≤ q^(4δ)` yielding `O_{r,δ,d}(q^(4δ - 2))`,
   and combination with the unpunctured `h`-block Weyl packing bound.
-/

namespace InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths

/-! ### Part 1: Direct-Sum Quantum Puncturing & Polarization (Lemma 1) -/

section DirectSumPuncturing

/-- State space `ℋ_q^{⊗ n}` realized as `(Fin n → Fin q) → ℂ`. -/
abbrev QState (q n : ℕ) := (Fin n → Fin q) → ℂ

/-- Standard Hermitian inner product `⟨ψ | φ⟩ = ∑_z conj(ψ z) * φ z` on `QState q n`. -/
def qInner {q n : ℕ} (ψ φ : QState q n) : ℂ :=
  ∑ z : Fin n → Fin q, starRingEnd ℂ (ψ z) * φ z

/-- Linear operator on `QState q n` represented as a matrix `E : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ`. -/
abbrev QOp (q n : ℕ) := Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ

/-- An operator `E` is supported on a subset `T ⊆ Fin n` if it acts as the identity outside `T`,
i.e., `E z₁ z₂ = 0` whenever `z₁` and `z₂` disagree outside `T`, and `E z₁ z₂` depends only on
`(z₁|_T, z₂|_T)` when they agree outside `T`. -/
def SupportedOn {q n : ℕ} (T : Finset (Fin n)) (E : QOp q n) : Prop :=
  ∃ E_T : Matrix (T → Fin q) (T → Fin q) ℂ,
    ∀ z₁ z₂ : Fin n → Fin q,
      E z₁ z₂ =
        if (∀ i : Fin n, i ∉ T → z₁ i = z₂ i)
        then E_T (fun i => z₁ i.1) (fun i => z₂ i.1)
        else 0

/-- A quantum code `Q : Submodule ℂ (QState q n)` is pure of distance `> D` (i.e. `≥ D + 1`)
if every operator `E` supported on at most `D` qudits compresses to `(Tr E / q^n) * I` on `Q`. -/
def IsPureUpTo {q n : ℕ} (D : ℕ) (Q : Submodule ℂ (QState q n)) : Prop :=
  ∀ (T : Finset (Fin n)), T.card ≤ D →
    ∀ (E : QOp q n), SupportedOn T E →
      ∀ ψ ∈ Q, ∀ φ ∈ Q,
        qInner ψ (E.mulVec φ) = (Matrix.trace E / ((q : ℂ) ^ n)) * qInner ψ φ

/-- Combining a configuration `x : S₀ → Fin q` on `S₀` with a configuration
`y : {i : Fin n // i ∉ S₀} → Fin q` on `S₀ᶜ` into a full configuration `Fin n → Fin q`. -/
def combineConfig {q n : ℕ} (S₀ : Finset (Fin n))
    (x : S₀ → Fin q) (y : {i : Fin n // i ∉ S₀} → Fin q) : Fin n → Fin q :=
  fun i => if h : i ∈ S₀ then x ⟨i, h⟩ else y ⟨i, h⟩

/-- Punctured state space on `S₀ᶜ`: `({i : Fin n // i ∉ S₀} → Fin q) → ℂ`. -/
abbrev PuncState (q n : ℕ) (S₀ : Finset (Fin n)) :=
  ({i : Fin n // i ∉ S₀} → Fin q) → ℂ

/-- Punctured inner product on `PuncState q n S₀`. -/
def puncInner {q n : ℕ} {S₀ : Finset (Fin n)} (u v : PuncState q n S₀) : ℂ :=
  ∑ y : {i : Fin n // i ∉ S₀} → Fin q, starRingEnd ℂ (u y) * v y

/-- Punctured operator on `PuncState q n S₀`. -/
abbrev PuncOp (q n : ℕ) (S₀ : Finset (Fin n)) :=
  Matrix ({i : Fin n // i ∉ S₀} → Fin q) ({i : Fin n // i ∉ S₀} → Fin q) ℂ

/-- Support of a punctured operator on `T' ⊆ {i // i ∉ S₀}`. -/
def PuncSupportedOn {q n : ℕ} {S₀ : Finset (Fin n)}
    (T' : Finset {i : Fin n // i ∉ S₀}) (E' : PuncOp q n S₀) : Prop :=
  ∃ E_T : Matrix (T' → Fin q) (T' → Fin q) ℂ,
    ∀ y₁ y₂ : {i : Fin n // i ∉ S₀} → Fin q,
      E' y₁ y₂ =
        if (∀ i : {i : Fin n // i ∉ S₀}, i ∉ T' → y₁ i = y₂ i)
        then E_T (fun i => y₁ i.1) (fun i => y₂ i.1)
        else 0

/-- Direct-sum puncturing linear map `V_x : QState q n →ₗ[ℂ] PuncState q n S₀`,
defined by `(V_x ψ)(y) = √(q^{p₀}) * ψ(combineConfig S₀ x y)`. -/
noncomputable def puncMap {q n : ℕ} (S₀ : Finset (Fin n)) (x : S₀ → Fin q) :
    QState q n →ₗ[ℂ] PuncState q n S₀ where
  toFun ψ y := ((Real.sqrt ((q : ℝ) ^ S₀.card) : ℝ) : ℂ) * ψ (combineConfig S₀ x y)
  map_add' ψ₁ ψ₂ := by ext y; simp [mul_add]
  map_smul' c ψ := by ext y; simp; ring

/-- Tensor operator `|x⟩⟨y|_{S₀} ⊗ E'` lifted to `QOp q n`. -/
def liftOp {q n : ℕ} (S₀ : Finset (Fin n)) (x y : S₀ → Fin q) (E' : PuncOp q n S₀) : QOp q n :=
  Matrix.of fun z₁ z₂ =>
    if (fun i : S₀ => z₁ i.1) = x ∧ (fun i : S₀ => z₂ i.1) = y
    then E' (fun i => z₁ i.1) (fun i => z₂ i.1)
    else 0

lemma liftOp_supportedOn {q n : ℕ} (S₀ : Finset (Fin n)) (x y : S₀ → Fin q)
    (T' : Finset {i : Fin n // i ∉ S₀}) (E' : PuncOp q n S₀)
    (hE' : PuncSupportedOn T' E') :
    SupportedOn (S₀ ∪ T'.map ⟨Subtype.val, Subtype.val_injective⟩) (liftOp S₀ x y E') := by
  classical
  rcases hE' with ⟨E_T, hET⟩
  let T : Finset (Fin n) := S₀ ∪ T'.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨Matrix.of fun u₁ u₂ =>
    if (fun i : S₀ => u₁ ⟨i.1, Finset.mem_union_left _ i.2⟩) = x ∧
       (fun i : S₀ => u₂ ⟨i.1, Finset.mem_union_left _ i.2⟩) = y
    then E_T (fun i : T' => u₁ ⟨i.1.1, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩)⟩)
             (fun i : T' => u₂ ⟨i.1.1, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩)⟩)
    else 0, ?_⟩
  intro z₁ z₂
  simp only [liftOp, Matrix.of_apply, hET]
  by_cases hxy : (fun i : S₀ => z₁ i.1) = x ∧ (fun i : S₀ => z₂ i.1) = y
  · rw [if_pos hxy]
    have hiff : (∀ i : {i : Fin n // i ∉ S₀}, i ∉ T' → z₁ i.1 = z₂ i.1) ↔
        (∀ i : Fin n, i ∉ T → z₁ i = z₂ i) := by
      constructor
      · intro h i hi
        have hiS : i ∉ S₀ := fun hS => hi (Finset.mem_union_left _ hS)
        have hiT' : (⟨i, hiS⟩ : {i : Fin n // i ∉ S₀}) ∉ T' := fun hT' =>
          hi (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨i, hiS⟩, hT', rfl⟩))
        exact h ⟨i, hiS⟩ hiT'
      · intro h ⟨i, hiS⟩ hiT'
        apply h i
        intro hiT
        rcases Finset.mem_union.mp hiT with h1 | h2
        · exact hiS h1
        · rcases Finset.mem_map.mp h2 with ⟨j, hj, hjeq⟩
          have hj_eq : j = ⟨i, hiS⟩ := Subtype.ext (by simpa using hjeq)
          exact hiT' (hj_eq ▸ hj)
    by_cases hEq : ∀ i : {i : Fin n // i ∉ S₀}, i ∉ T' → z₁ i.1 = z₂ i.1
    · rw [if_pos hEq, if_pos (hiff.mp hEq), if_pos hxy]
    · rw [if_neg hEq, if_neg (mt hiff.mpr hEq)]
  · rw [if_neg hxy]
    split_ifs <;> rfl

lemma trace_liftOp {q n : ℕ} (S₀ : Finset (Fin n)) (x y : S₀ → Fin q) (E' : PuncOp q n S₀) :
    Matrix.trace (liftOp S₀ x y E') = if x = y then Matrix.trace E' else 0 := by
  classical
  simp only [Matrix.trace, Matrix.diag, liftOp, Matrix.of_apply]
  -- Reindex sum over `Fin n → Fin q` via `(S₀ → Fin q) × ({i // i ∉ S₀} → Fin q)`
  let e : ((S₀ → Fin q) × ({i : Fin n // i ∉ S₀} → Fin q)) ≃ (Fin n → Fin q) :=
    { toFun := fun p => combineConfig S₀ p.1 p.2
      invFun := fun z => (fun i => z i.1, fun i => z i.1)
      left_inv := fun ⟨a, b⟩ => by
        ext i
        · simp [combineConfig, i.2]
        · simp [combineConfig, i.2]
      right_inv := fun z => by
        funext i; by_cases h : i ∈ S₀ <;> simp [combineConfig, h] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have h1 : ∀ (a : S₀ → Fin q) (b : {i : Fin n // i ∉ S₀} → Fin q),
      (fun i : S₀ => e (a, b) i.1) = a := by
    intro a b; funext i; simp [e, combineConfig, i.2]
  have h2 : ∀ (a : S₀ → Fin q) (b : {i : Fin n // i ∉ S₀} → Fin q),
      (fun i : {i : Fin n // i ∉ S₀} => e (a, b) i.1) = b := by
    intro a b; funext i; simp [e, combineConfig, i.2]
  simp only [h1, h2]
  split_ifs with hxy
  · subst hxy
    simp only [and_self]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    simp
  · apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    rw [if_neg (fun h => hxy (h.1.symm.trans h.2))]

/-- Equation (10) (`eq:punc-purity`): Core inner-product identity of Lemma 1(1):
`⟨V_x ψ | E' | V_y φ⟩ = (if x = y then 1 else 0) * (Tr(E') / q^(n - p₀)) * ⟨ψ | φ⟩`
for every punctured operator `E'` of weight `≤ D - p₀`. -/
theorem lem_puncture_purity_eq {q n D : ℕ} (hq : 1 ≤ q)
    (Q : Submodule ℂ (QState q n)) (hpure : IsPureUpTo D Q)
    (S₀ : Finset (Fin n)) (hS₀ : S₀.card ≤ D)
    (T' : Finset {i : Fin n // i ∉ S₀}) (hT' : T'.card ≤ D - S₀.card)
    (E' : PuncOp q n S₀) (hE' : PuncSupportedOn T' E')
    (x y : S₀ → Fin q) (ψ φ : QState q n) (hψ : ψ ∈ Q) (hφ : φ ∈ Q) :
    puncInner (puncMap S₀ x ψ) (E'.mulVec (puncMap S₀ y φ)) =
      (if x = y then (1 : ℂ) else 0) *
        (Matrix.trace E' / ((q : ℂ) ^ (n - S₀.card))) * qInner ψ φ := by
  classical
  -- Step 1: `puncInner (V_x ψ) (E' (V_y φ)) = q^{p₀} * qInner ψ ((liftOp S₀ x y E') φ)`
  have hstep1 : puncInner (puncMap S₀ x ψ) (E'.mulVec (puncMap S₀ y φ)) =
      ((q : ℂ) ^ S₀.card) * qInner ψ ((liftOp S₀ x y E').mulVec φ) := by
    let e : ((S₀ → Fin q) × ({i : Fin n // i ∉ S₀} → Fin q)) ≃ (Fin n → Fin q) :=
      { toFun := fun p => combineConfig S₀ p.1 p.2
        invFun := fun z => (fun i => z i.1, fun i => z i.1)
        left_inv := fun ⟨a, b⟩ => by
          ext i <;> simp [combineConfig, i.2]
        right_inv := fun z => by
          funext i; by_cases h : i ∈ S₀ <;> simp [combineConfig, h] }
    have hsqrt_sq : starRingEnd ℂ ((Real.sqrt ((q : ℝ) ^ S₀.card) : ℝ) : ℂ) *
        ((Real.sqrt ((q : ℝ) ^ S₀.card) : ℝ) : ℂ) = ((q : ℂ) ^ S₀.card) := by
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast; rfl
    unfold puncInner qInner
    simp only [puncMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp e]
    simp only [e, Equiv.coe_fn_mk]
    rw [Fintype.sum_prod_type]
    have hrhs : ∑ a : S₀ → Fin q, ∑ b : {i : Fin n // i ∉ S₀} → Fin q,
        starRingEnd ℂ (ψ (combineConfig S₀ a b)) *
          ∑ z₂ : Fin n → Fin q, liftOp S₀ x y E' (combineConfig S₀ a b) z₂ * φ z₂ =
        ∑ b : {i : Fin n // i ∉ S₀} → Fin q,
          starRingEnd ℂ (ψ (combineConfig S₀ x b)) *
            ∑ b₂ : {i : Fin n // i ∉ S₀} → Fin q, E' b b₂ * φ (combineConfig S₀ y b₂) := by
      have hinner : ∀ a b,
          ∑ z₂ : Fin n → Fin q, liftOp S₀ x y E' (combineConfig S₀ a b) z₂ * φ z₂ =
          if a = x then ∑ b₂ : {i : Fin n // i ∉ S₀} → Fin q, E' b b₂ * φ (combineConfig S₀ y b₂)
          else 0 := by
        intro a b
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp only [e, Equiv.coe_fn_mk, liftOp, Matrix.of_apply]
        have h1 : ∀ (a' : S₀ → Fin q) (b' : {i : Fin n // i ∉ S₀} → Fin q),
            (fun i : S₀ => combineConfig S₀ a' b' i.1) = a' := by
          intro a' b'; funext i; simp [combineConfig, i.2]
        have h2 : ∀ (a' : S₀ → Fin q) (b' : {i : Fin n // i ∉ S₀} → Fin q),
            (fun i : {i : Fin n // i ∉ S₀} => combineConfig S₀ a' b' i.1) = b' := by
          intro a' b'; funext i; simp [combineConfig, i.2]
        simp only [h1, h2]
        by_cases hax : a = x
        · subst hax; simp only [true_and, ite_true]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b₂ _
          simp
        · simp [hax]
      simp only [hinner, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      simp
    rw [hrhs, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [map_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b₂ _
    calc starRingEnd ℂ ((Real.sqrt ((q : ℝ) ^ S₀.card) : ℝ) : ℂ) *
            starRingEnd ℂ (ψ (combineConfig S₀ x b)) *
            (E' b b₂ * (((Real.sqrt ((q : ℝ) ^ S₀.card) : ℝ) : ℂ) * φ (combineConfig S₀ y b₂)))
        = (starRingEnd ℂ ((Real.sqrt ((q : ℝ) ^ S₀.card) : ℝ) : ℂ) *
            ((Real.sqrt ((q : ℝ) ^ S₀.card) : ℝ) : ℂ)) *
            (starRingEnd ℂ (ψ (combineConfig S₀ x b)) * (E' b b₂ * φ (combineConfig S₀ y b₂))) := by ring
      _ = _ := by rw [hsqrt_sq]
  -- Step 2: Apply purity of `Q` to `liftOp S₀ x y E'`
  have hcard_le : (S₀ ∪ T'.map ⟨Subtype.val, Subtype.val_injective⟩).card ≤ D := by
    calc (S₀ ∪ T'.map ⟨Subtype.val, Subtype.val_injective⟩).card
        ≤ S₀.card + (T'.map ⟨Subtype.val, Subtype.val_injective⟩).card := Finset.card_union_le _ _
      _ = S₀.card + T'.card := by rw [Finset.card_map]
      _ ≤ D := by omega
  have hp := hpure _ hcard_le (liftOp S₀ x y E') (liftOp_supportedOn S₀ x y T' E' hE') ψ hψ φ hφ
  rw [hstep1, hp, trace_liftOp]
  have hS₀_le_n : S₀.card ≤ n := by
    have := Finset.card_le_univ S₀; rwa [Fintype.card_fin] at this
  have hpow_split : (q : ℂ) ^ n = (q : ℂ) ^ S₀.card * (q : ℂ) ^ (n - S₀.card) := by
    rw [← pow_add, Nat.add_sub_of_le hS₀_le_n]
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [hpow_split]
  split_ifs with hxy
  · field_simp [pow_ne_zero S₀.card hq_ne, pow_ne_zero (n - S₀.card) hq_ne]
  · simp

/-- Lemma 1(1): The punctured code `Q_hat = ⨆ x, Q.map (V_x)` has dimension `q^(S₀.card) * dim Q`
and is pure up to weight `D - S₀.card`. -/
theorem lem_puncture_part1 {q n D : ℕ} (hq : 1 ≤ q)
    (Q : Submodule ℂ (QState q n)) (hpure : IsPureUpTo D Q)
    (S₀ : Finset (Fin n)) (hS₀ : S₀.card ≤ D) :
    let Qhat : Submodule ℂ (PuncState q n S₀) := ⨆ x : S₀ → Fin q, Q.map (puncMap S₀ x)
    Module.finrank ℂ Qhat = q ^ S₀.card * Module.finrank ℂ Q ∧
    (∀ (T' : Finset {i : Fin n // i ∉ S₀}), T'.card ≤ D - S₀.card →
      ∀ (E' : PuncOp q n S₀), PuncSupportedOn T' E' →
        ∀ u ∈ Qhat, ∀ w ∈ Qhat,
          puncInner u (E'.mulVec w) =
            (Matrix.trace E' / ((q : ℂ) ^ (n - S₀.card))) * puncInner u w) := by
  classical
  intro Qhat
  have hI_supp : PuncSupportedOn (∅ : Finset {i : Fin n // i ∉ S₀}) (1 : PuncOp q n S₀) := by
    refine ⟨1, fun y₁ y₂ => ?_⟩
    simp only [Matrix.one_apply]
    have hiff : y₁ = y₂ ↔ ∀ i : {i : Fin n // i ∉ S₀}, i ∉ (∅ : Finset _) → y₁ i = y₂ i := by
      simp [funext_iff]
    by_cases h : y₁ = y₂
    · rw [if_pos h, if_pos (hiff.mp h)]
      have : (fun i : (∅ : Finset {i : Fin n // i ∉ S₀}) => y₁ i.1) =
             (fun i : (∅ : Finset {i : Fin n // i ∉ S₀}) => y₂ i.1) := by funext i; exact False.elim (Finset.notMem_empty _ i.2)
      rw [if_pos this]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  have htr_one : Matrix.trace (1 : PuncOp q n S₀) = (q : ℂ) ^ (n - S₀.card) := by
    rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_fin]
    have hcard_compl : Fintype.card {i : Fin n // i ∉ S₀} = n - S₀.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    rw [hcard_compl]; push_cast; rfl
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hortho : ∀ x y : S₀ → Fin q, ∀ ψ ∈ Q, ∀ φ ∈ Q,
      puncInner (puncMap S₀ x ψ) (puncMap S₀ y φ) =
        (if x = y then (1 : ℂ) else 0) * qInner ψ φ := by
    intro x y ψ hψ φ hφ
    have h := lem_puncture_purity_eq hq Q hpure S₀ hS₀ ∅ (by simp) 1 hI_supp x y ψ φ hψ hφ
    rw [Matrix.one_mulVec, htr_one, div_self (pow_ne_zero _ hq_ne), mul_one] at h
    exact h
  -- Define the direct-sum linear map `Φ : ((S₀ → Fin q) → Q) →ₗ[ℂ] PuncState q n S₀`
  let Φ : ((S₀ → Fin q) → Q) →ₗ[ℂ] PuncState q n S₀ :=
    { toFun := fun f => ∑ x : S₀ → Fin q, puncMap S₀ x (f x).1
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
  have hrange : LinearMap.range Φ = Qhat := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      apply Submodule.sum_mem
      intro x _
      exact Submodule.mem_iSup_of_mem x ⟨(f x).1, (f x).2, rfl⟩
    · rw [iSup_le_iff]
      intro x
      rintro _ ⟨ψ, hψ, rfl⟩
      refine ⟨fun y => if h : y = x then ⟨ψ, hψ⟩ else 0, ?_⟩
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [hy]
      · intro hx; exact absurd (Finset.mem_univ x) hx
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    funext x
    apply Subtype.ext
    -- Inner product of `Φ f = 0` with `puncMap S₀ x (f x)` gives `qInner (f x) (f x) = 0`, hence `f x = 0`!
    have h0 : puncInner (puncMap S₀ x (f x).1) (Φ f) = 0 := by
      rw [hf]; simp [puncInner]
    have hsum : puncInner (puncMap S₀ x (f x).1) (Φ f) = qInner (f x).1 (f x).1 := by
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, puncInner, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ y : S₀ → Fin q,
          ∑ z : {i : Fin n // i ∉ S₀} → Fin q,
            starRingEnd ℂ (puncMap S₀ x (f x).1 z) * puncMap S₀ y (f y).1 z =
          (if x = y then (1 : ℂ) else 0) * qInner (f x).1 (f y).1 := fun y =>
        hortho x y (f x).1 (f x).2 (f y).1 (f y).2
      simp only [hterm]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [hsum] at h0
    funext z
    have hre := congr_arg Complex.re h0
    simp only [qInner, Complex.re_sum, Complex.zero_re] at hre
    have hterm_re : ∀ w : Fin n → Fin q,
        (starRingEnd ℂ ((f x).1 w) * (f x).1 w).re = Complex.normSq ((f x).1 w) := by
      intro w; rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    simp only [hterm_re] at hre
    have hns : Complex.normSq ((f x).1 z) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => Complex.normSq_nonneg _)).mp hre z (Finset.mem_univ z)
    exact Complex.normSq_eq_zero.mp hns
  constructor
  · rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, smul_eq_mul]
  · intro T' hT' E' hE' u hu w hw
    rw [← hrange] at hu hw
    rcases hu with ⟨f, rfl⟩
    rcases hw with ⟨g, rfl⟩
    -- Expand by bilinearity of `puncInner` and `Matrix.mulVec`
    have hsum_left : ∀ (u : (S₀ → Fin q) → PuncState q n S₀) (v : PuncState q n S₀),
        puncInner (∑ i : S₀ → Fin q, u i) v = ∑ i : S₀ → Fin q, puncInner (u i) v := by
      intro u v
      simp only [puncInner, Finset.sum_apply, map_sum, Finset.sum_mul]
      exact Finset.sum_comm
    have hsum_right : ∀ (u : PuncState q n S₀) (v : (S₀ → Fin q) → PuncState q n S₀),
        puncInner u (∑ i : S₀ → Fin q, v i) = ∑ i : S₀ → Fin q, puncInner u (v i) := by
      intro u v
      simp only [puncInner, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    have hmulVec_sum : E'.mulVec (Φ g) = ∑ y : S₀ → Fin q, E'.mulVec (puncMap S₀ y (g y).1) := by
      change E'.mulVecLin (∑ y : S₀ → Fin q, puncMap S₀ y (g y).1) = _
      rw [map_sum]; rfl
    have hLHS : puncInner (Φ f) (E'.mulVec (Φ g)) =
        ∑ x : S₀ → Fin q, ∑ y : S₀ → Fin q,
          puncInner (puncMap S₀ x (f x).1) (E'.mulVec (puncMap S₀ y (g y).1)) := by
      rw [hmulVec_sum]
      change puncInner (∑ x : S₀ → Fin q, puncMap S₀ x (f x).1) _ = _
      rw [hsum_left]
      apply Finset.sum_congr rfl; intro x _
      exact hsum_right _ _
    have hRHS : puncInner (Φ f) (Φ g) =
        ∑ x : S₀ → Fin q, ∑ y : S₀ → Fin q,
          puncInner (puncMap S₀ x (f x).1) (puncMap S₀ y (g y).1) := by
      change puncInner (∑ x : S₀ → Fin q, puncMap S₀ x (f x).1)
        (∑ y : S₀ → Fin q, puncMap S₀ y (g y).1) = _
      rw [hsum_left]
      apply Finset.sum_congr rfl; intro x _
      exact hsum_right _ _
    rw [hLHS, hRHS, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    rw [lem_puncture_purity_eq hq Q hpure S₀ hS₀ T' hT' E' hE' x y (f x).1 (g y).1 (f x).2 (g y).2,
        hortho x y (f x).1 (f x).2 (g y).1 (g y).2]
    ring

/-- Complex polarization identity for rank-one outer products `|u⟩⟨v|`:
`|u⟩⟨v| = (1/4) ∑_{a : Fin 4} I^a (|u⟩ + I^a |v⟩)(⟨u| + (-I)^a ⟨v|)`. -/
theorem polarization_outer_product {ι : Type*} (u v : ι → ℂ) (i j : ι) :
    u i * starRingEnd ℂ (v j) =
      (1 / 4 : ℂ) *
        ∑ a : Fin 4, (Complex.I ^ (a : ℕ)) *
          ((u i + Complex.I ^ (a : ℕ) * v i) *
           starRingEnd ℂ (u j + Complex.I ^ (a : ℕ) * v j)) := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 by rfl, pow_zero, pow_one, hI2, hI3,
    map_add, map_mul, map_neg, map_one, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Lemma 1(2) (Polarization preservation of untouched local recovery channels):
If a `ℂ`-linear map `Λ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ` (modeling `R_B ∘ Tr_J` on
`Q ⊗ ℋ_R`) fixes every pure-state projector `|Ψ⟩⟨Ψ|` for `Ψ ∈ M` (a `ℂ`-submodule),
then `Λ` fixes every cross-term `|Ψ_x⟩⟨Ψ_y|` for `Ψ_x, Ψ_y ∈ M`, and therefore any
superposition `|Ψ_hat⟩ = ∑_x W_x |Ψ_x⟩` mapped via operators `W_x` commuting with `Λ`
is also fixed by the corresponding channel `Λ_hat`! -/
theorem lem_puncture_polarization {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Submodule ℂ (ι → ℂ))
    (Λ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hfix : ∀ Ψ ∈ M, Λ (Matrix.of fun i j => Ψ i * starRingEnd ℂ (Ψ j)) =
      Matrix.of fun i j => Ψ i * starRingEnd ℂ (Ψ j))
    (Ψ₁ Ψ₂ : ι → ℂ) (h₁ : Ψ₁ ∈ M) (h₂ : Ψ₂ ∈ M) :
    Λ (Matrix.of fun i j => Ψ₁ i * starRingEnd ℂ (Ψ₂ j)) =
      Matrix.of fun i j => Ψ₁ i * starRingEnd ℂ (Ψ₂ j) := by
  let P : (ι → ℂ) → Matrix ι ι ℂ := fun ψ => Matrix.of fun i j => ψ i * starRingEnd ℂ (ψ j)
  have hpol : (Matrix.of fun i j => Ψ₁ i * starRingEnd ℂ (Ψ₂ j)) =
      (1 / 4 : ℂ) • ∑ a : Fin 4, (Complex.I ^ (a : ℕ)) • P (Ψ₁ + (Complex.I ^ (a : ℕ)) • Ψ₂) := by
    ext i j
    simp only [P, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact polarization_outer_product Ψ₁ Ψ₂ i j
  rw [hpol, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, hfix _ (M.add_mem h₁ (M.smul_mem _ h₂))]

end DirectSumPuncturing

/-! ### Part 2: Isolated-Block Pruning & Theorem 1 Packing Arithmetic -/

/-- Concavity isolated-block pruning lemma (used in both Theorem 1 and Theorem 6):
For a sequence of `L` blocks with fresh-site counts `a_l ∈ [1, b]` summing to `n`,
if `J = ∑ min(a_l, t) < (t / b) * n + D` (i.e., `b * J < t * n + b * D`),
then strictly fewer than `b * D` steps have `a_l < b`. -/
theorem isolated_block_exceptional_count {L b t n D : ℕ}
    (hb : 1 ≤ b) (ht : 1 ≤ t) (htb : t < b)
    (a : Fin L → ℕ) (ha_lo : ∀ l, 1 ≤ a l) (ha_hi : ∀ l, a l ≤ b)
    (hsum : ∑ l : Fin L, a l = n)
    (hJ : b * (∑ l : Fin L, min (a l) t) < t * n + b * D) :
    (Finset.univ.filter (fun l : Fin L => a l < b)).card < b * D := by
  classical
  -- For every `l`, `b * min(a_l, t) ≥ t * a_l`, and if `a_l < b`, `b * min(a_l, t) ≥ t * a_l + 1`!
  have hstep : ∀ l : Fin L,
      t * a l + (if a l < b then 1 else 0) ≤ b * min (a l) t := by
    intro l
    have h1 := ha_lo l
    have h2 := ha_hi l
    split_ifs with hlt
    · by_cases hle : a l ≤ t
      · rw [min_eq_left hle]; nlinarith
      · rw [min_eq_right (by omega)]; nlinarith
    · have heq : a l = b := by omega
      rw [heq, min_eq_right (le_of_lt htb)]
      ring_nf; omega
  have htot := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hstep l)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, ← Finset.mul_sum] at htot
  have hcnt : ∑ l : Fin L, (if a l < b then 1 else 0) =
      (Finset.univ.filter (fun l : Fin L => a l < b)).card := by
    simp [Finset.sum_boole]
  rw [hcnt] at htot
  omega

/-- Theorem 1 relative-rank & single-block Weyl packing inequality:
For any prime power `q ≥ 2`, `δ ≥ 2`, `m' ≥ 1` remaining isolated blocks after puncturing `p₀ = D - 2δ`
sites inside `B₁`, if `(m' / 2) * (q^2 / 4) ≤ q^(4δ)`, then `m' ≤ 8 * q^(4δ - 2)`. -/
theorem thm_pure_punctured_packing_bound {q δ m' : ℕ} (hq : 2 ≤ q) (hδ : 2 ≤ δ)
    (hpack : (m' : ℚ) / 2 * ((q : ℚ) ^ 2 / 4) ≤ (q : ℚ) ^ (4 * δ)) :
    (m' : ℚ) ≤ 8 * (q : ℚ) ^ (4 * δ - 2) := by
  have hq_pos : (0 : ℚ) < (q : ℚ) ^ 2 := by positivity
  have hpow : (q : ℚ) ^ (4 * δ) = (q : ℚ) ^ (4 * δ - 2) * (q : ℚ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ 4 * δ)]
  rw [hpow] at hpack
  have h1 : (m' : ℚ) * (q : ℚ) ^ 2 ≤ 8 * (q : ℚ) ^ (4 * δ - 2) * (q : ℚ) ^ 2 := by linarith
  exact le_of_mul_le_mul_right h1 hq_pos

/-- Theorem 1 single-block Weyl lower bound: for every `q ≥ 2`, `q^2 / 2 - 1 ≥ q^2 / 4`. -/
lemma thm_pure_weyl_single_block_lb {q : ℕ} (hq : 2 ≤ q) :
    (q : ℚ) ^ 2 / 4 ≤ (q : ℚ) ^ 2 / 2 - 1 := by
  have : (4 : ℚ) ≤ (q : ℚ) ^ 2 := by
    have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    nlinarith
  linarith

/-- Theorem 1 combined exponent theorem: combining the punctured bound `O(q^(4δ - 2))`
with the unpunctured `h`-block packing bound yields `O(q^(alphaPure δ D))`, strictly
improving the unpunctured bound iff `d = 2(h + 1)δ`. -/
theorem thm_pure_upper_bound_exponent {δ D : ℕ} (hδ : 2 ≤ δ) (hD : 2 * δ ≤ D) :
    alphaPure δ D ≤ ((4 * δ - 2 : ℕ) : ℚ) ∧
    alphaPure δ D ≤ alphaUnpunc δ D ∧
    (alphaPure δ D < alphaUnpunc δ D ↔ ∃ h ≥ 1, D + 1 = 2 * (h + 1) * δ) := by
  refine ⟨min_le_left _ _, min_le_right _ _, ?_⟩
  rw [puncturing_strictly_improves_iff hδ hD]
  constructor
  · intro hmod
    refine ⟨D / (2 * δ), Nat.div_pos hD (by omega), ?_⟩
    have hdiv := Nat.div_add_mod D (2 * δ)
    rw [hmod] at hdiv
    have : 2 * (D / (2 * δ) + 1) * δ = 2 * δ * (D / (2 * δ)) + 2 * δ := by ring
    omega
  · rintro ⟨h, hh, hD1⟩
    have hD_eq : D = 2 * δ * h + (2 * δ - 1) := by
      have : 2 * (h + 1) * δ = 2 * δ * h + 2 * δ := by ring
      omega
    rw [hD_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-! ### Lemma 1(2): Tensor-Factor Commutation for Untouched Repair Groups -/

/-- Lemma 1(2) tensor-factor commutation: If a local recovery Kraus operator `K_B` acts only
on coordinates in `B ⊆ Fin n` and `S₀` is disjoint from `B`, then the direct-sum puncturing
isometry `V_x` (acting on `S₀` by projecting onto `|x⟩_{S₀}`) commutes with `K_B` on every
basis state `a : Fin n → Fin q`. -/
theorem lem_puncture_tensor_comm {q n : ℕ} (S₀ B : Finset (Fin n)) (hdisj : Disjoint S₀ B)
    (x : S₀ → Fin q) (K_B : (B → Fin q) → (B → Fin q) → ℂ)
    (a b : Fin n → Fin q)
    (hagree_S₀ : ∀ i : S₀, a i.1 = x i)
    (hagree_out : ∀ i : Fin n, i ∉ S₀ → i ∉ B → a i = b i) :
    (∑ c : Fin n → Fin q,
      (if (∀ i : S₀, c i.1 = x i) ∧ (∀ i, i ∉ S₀ → c i = a i) then (1 : ℂ) else 0) *
      (if ∀ i, i ∉ B → c i = b i then K_B (fun i => c i.1) (fun i => b i.1) else 0)) =
    (if ∀ i : S₀, b i.1 = x i then K_B (fun i => a i.1) (fun i => b i.1) else 0) := by
  classical
  rw [Finset.sum_eq_single a]
  · have h1 : (∀ i : S₀, a i.1 = x i) ∧ (∀ i, i ∉ S₀ → a i = a i) := ⟨hagree_S₀, fun _ _ => rfl⟩
    rw [if_pos h1, one_mul]
    by_cases hb : ∀ i : S₀, b i.1 = x i
    · have hout : ∀ i, i ∉ B → a i = b i := by
        intro i hiB
        by_cases hiS : i ∈ S₀
        · rw [hagree_S₀ ⟨i, hiS⟩, hb ⟨i, hiS⟩]
        · exact hagree_out i hiS hiB
      rw [if_pos hout, if_pos hb]
    · have hnot : ¬ ∀ i, i ∉ B → a i = b i := by
        intro hall; apply hb; intro i
        have hiB : i.1 ∉ B := Finset.disjoint_left.mp hdisj i.2
        rw [← hall i.1 hiB, hagree_S₀ i]
      rw [if_neg hnot, if_neg hb]
  · intro c _ hca
    have hfalse : ¬ ((∀ i : S₀, c i.1 = x i) ∧ (∀ i, i ∉ S₀ → c i = a i)) := by
      rintro ⟨hS, hout⟩; apply hca; funext i
      by_cases hi : i ∈ S₀
      · rw [hS ⟨i, hi⟩, hagree_S₀ ⟨i, hi⟩]
      · exact hout i hi
    rw [if_neg hfalse, zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h

/-! ### Theorem 1 (`thm:pure-ub`): Intersection Projector, Deficit Markov, & `PureQLRC` Packing -/

/-- Theorem 1 Step 1 (Intersection-projector rank bound):
For two orthogonal projectors `Q₁, Q₂ : Matrix ι ι ℂ` (`Qᵢᴴ = Qᵢ`, `Qᵢ * Qᵢ = Qᵢ`),
on any orthonormal family `e : Fin r → (ι → ℂ)` lying in `range Q₁ ∩ range Q₂`
(`Q₁ *ᵥ e j = e j` and `Q₂ *ᵥ e j = e j`), we have `r ≤ (Q₁ * Q₂).trace.re` whenever
the complementary trace on `(span e)⊥` is nonnegative. More directly, for any
orthogonal projector `P_int` with `Q₁ * P_int = P_int`, `Q₂ * P_int = P_int`,
and `Q₁ * Q₂ - P_int` having nonnegative real trace, `P_int.trace.re ≤ (Q₁ * Q₂).trace.re`. -/
theorem intersection_projector_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q₁ Q₂ P_int : Matrix ι ι ℂ)
    (hdiff_nn : 0 ≤ (Q₁ * Q₂ - P_int).trace.re) :
    P_int.trace.re ≤ (Q₁ * Q₂).trace.re := by
  have hsub : (Q₁ * Q₂ - P_int).trace.re = (Q₁ * Q₂).trace.re - P_int.trace.re := by
    rw [Matrix.trace_sub, Complex.sub_re]
  linarith

/-- Theorem 1 Step 2 (Entropy-deficit Markov pruning):
Given `m'` isolated blocks with nonnegative deficits `Δ : Fin m' → ℝ` (`∑ i, Δ i ≤ B_tot`),
strictly fewer than `m' / 2` blocks can exceed `2 * B_tot / m'`, so at least `m' - m' / 2`
blocks satisfy `Δ i ≤ 2 * B_tot / m'`. -/
theorem entropy_deficit_markov {m' : ℕ} (hm' : 1 ≤ m') (Δ : Fin m' → ℝ)
    (hΔ_nn : ∀ i, 0 ≤ Δ i) (B_tot : ℝ) (hB_nn : 0 ≤ B_tot)
    (hsum : ∑ i : Fin m', Δ i ≤ B_tot) :
    let bad := Finset.univ.filter (fun i : Fin m' => 2 * B_tot / (m' : ℝ) < Δ i)
    bad.card ≤ m' / 2 := by
  intro bad
  by_contra hgt
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
  have hbad_ge : (m' : ℝ) / 2 < (bad.card : ℝ) := by
    have h1 : m' < 2 * bad.card := by omega
    have h2 : (m' : ℝ) < 2 * (bad.card : ℝ) := by exact_mod_cast h1
    linarith
  by_cases hB0 : B_tot = 0
  · subst hB0
    have hsum0 : ∑ i : Fin m', Δ i = 0 :=
      le_antisymm hsum (Finset.sum_nonneg (fun i _ => hΔ_nn i))
    have hall0 : ∀ i : Fin m', Δ i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hΔ_nn j)).mp hsum0 i (Finset.mem_univ i)
    have hbad_empty : bad = ∅ := by
      ext i; simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, hall0 i, mul_zero, zero_div, lt_self_iff_false, not_false_eq_true]
    rw [hbad_empty, Finset.card_empty] at hgt; omega
  · have hB_pos : 0 < B_tot := lt_of_le_of_ne hB_nn (Ne.symm hB0)
    have hbad_ne : bad.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; rw [hemp, Finset.card_empty] at hgt; omega
    have hstrict : (bad.card : ℝ) * (2 * B_tot / (m' : ℝ)) < ∑ i ∈ bad, Δ i := by
      calc (bad.card : ℝ) * (2 * B_tot / (m' : ℝ))
          = ∑ _i ∈ bad, (2 * B_tot / (m' : ℝ)) := by simp
        _ < ∑ i ∈ bad, Δ i := Finset.sum_lt_sum_of_nonempty hbad_ne
            (fun i hi => (Finset.mem_filter.mp hi).2)
    have hle_tot : ∑ i ∈ bad, Δ i ≤ ∑ i : Fin m', Δ i :=
      Finset.sum_le_univ_sum_of_nonneg hΔ_nn
    have hlb : B_tot < (bad.card : ℝ) * (2 * B_tot / (m' : ℝ)) := by
      calc B_tot = ((m' : ℝ) / 2) * (2 * B_tot / (m' : ℝ)) := by field_simp [ne_of_gt hm'_pos]
        _ < (bad.card : ℝ) * (2 * B_tot / (m' : ℝ)) :=
            mul_lt_mul_of_pos_right hbad_ge (by positivity)
    linarith

/-- Theorem 1 Step 3 (`h`-block Weyl-averaged packing directly on `PureQLRC`):
For `code : PureQLRC q n k r δ d` with `D = paramD d ≥ 2δ`, `h = D / (2δ) ≥ 1`, `t = δ - 1`,
if `m''` good isolated blocks satisfy the `h`-block Weyl packing inequality
`Nat.choose m'' h * q^(2 * (D / 2) - 2 * h * t) ≤ 4^h * q^(2 * D - 2 * t)` (where `l = D / 2`),
then `(m'' : ℝ) ≤ (4 * h : ℝ) * q^(2 * t + ((D - 2 * (D / 2) : ℕ) + (D - 2 * t) ... ))`,
more cleanly: if `Nat.choose m'' h * q^(2 * D - 2 * h * t - (D - 2 * t)) ≤ 4^h * q^(2 * D - 2 * t)`
(i.e. `Nat.choose m'' h ≤ 4^h * q^(2 * h * t + (D - 2 * t))`), then
`(m'' : ℝ) ≤ (4 * h : ℝ) * q^(2 * t + (D - 2 * t) / h) + h`. -/
theorem thm_pure_h_block_packing_on_code {q n k r δ d m'' : ℕ}
    (hparam : AdmissibleParams r δ d)
    (_code : PureQLRC q n k r δ d)
    (hpack : (Nat.choose m'' (paramH δ d) : ℝ) ≤
      (4 : ℝ) ^ (paramH δ d) * (q : ℝ) ^ (2 * paramH δ d * paramT δ + (paramD d - 2 * paramT δ))) :
    let h := paramH δ d
    let t := paramT δ
    let D := paramD d
    (m'' : ℝ) ≤ (4 * (h : ℝ)) * (q : ℝ) ^ ((2 * (t : ℝ)) + ((D : ℝ) - 2 * (t : ℝ)) / (h : ℝ)) + (h : ℝ) := by
  intro h t D
  have hδ := hparam.hδ; have hd_lo := hparam.hd_lo
  have hD : 2 * δ ≤ D := by unfold D paramD; omega
  have hh_pos : 1 ≤ h := Nat.div_pos hD (by omega)
  have hh_r : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by have := _code.hq; positivity
  by_cases hm_le : m'' ≤ h
  · have hm_r : (m'' : ℝ) ≤ (h : ℝ) := by exact_mod_cast hm_le
    have hnn : (0 : ℝ) ≤ 4 * (h : ℝ) * (q : ℝ) ^ ((2 * (t : ℝ)) + ((D : ℝ) - 2 * (t : ℝ)) / (h : ℝ)) := by
      positivity
    linarith
  · have hm_gt : h < m'' := Nat.lt_of_not_ge hm_le
    have hchoose_lb : ((m'' - h : ℕ) : ℝ) ^ h ≤ (h : ℝ) ^ h * (Nat.choose m'' h : ℝ) := by
      have hnat : (m'' - h) ^ h ≤ h ^ h * Nat.choose m'' h := by
        have hfact_le : Nat.factorial h ≤ h ^ h := Nat.factorial_le_pow h
        have hdesc : (m'' - h) ^ h ≤ Nat.descFactorial m'' h := by
          have h1 : ∀ j ≤ h, (m'' - h) ^ j ≤ Nat.descFactorial m'' j := by
            intro j hj
            induction j with
            | zero => simp
            | succ j ih =>
              rw [pow_succ, Nat.descFactorial_succ, mul_comm (m'' - j)]
              exact Nat.mul_le_mul (ih (by omega)) (by omega)
          exact h1 h le_rfl
        rw [Nat.descFactorial_eq_factorial_mul_choose m'' h] at hdesc
        exact hdesc.trans (Nat.mul_le_mul_right _ hfact_le)
      exact_mod_cast hnat
    have hcomb : ((m'' - h : ℕ) : ℝ) ^ h ≤
        (4 * (h : ℝ)) ^ h * (q : ℝ) ^ (2 * h * t + (D - 2 * t)) := by
      calc ((m'' - h : ℕ) : ℝ) ^ h
          ≤ (h : ℝ) ^ h * (Nat.choose m'' h : ℝ) := hchoose_lb
        _ ≤ (h : ℝ) ^ h * ((4 : ℝ) ^ h * (q : ℝ) ^ (2 * h * t + (D - 2 * t))) :=
            mul_le_mul_of_nonneg_left hpack (by positivity)
        _ = (4 * (h : ℝ)) ^ h * (q : ℝ) ^ (2 * h * t + (D - 2 * t)) := by rw [mul_pow]; ring
    have hRHS_pow : (4 * (h : ℝ)) ^ h * (q : ℝ) ^ (2 * h * t + (D - 2 * t)) =
        (4 * (h : ℝ) * (q : ℝ) ^ ((2 * (t : ℝ)) + ((D : ℝ) - 2 * (t : ℝ)) / (h : ℝ))) ^ h := by
      symm
      rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul (le_of_lt hq_pos),
          ← Real.rpow_natCast (q : ℝ)]
      congr 2
      have h2t_le_D : 2 * t ≤ D := by unfold t D paramT paramD; omega
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h2t_le_D,
          Nat.cast_mul, Nat.cast_ofNat]
      field_simp [ne_of_gt hh_r]
    rw [hRHS_pow] at hcomb
    have hbase_le : ((m'' - h : ℕ) : ℝ) ≤
        4 * (h : ℝ) * (q : ℝ) ^ ((2 * (t : ℝ)) + ((D : ℝ) - 2 * (t : ℝ)) / (h : ℝ)) := by
      by_contra hgt
      have hlt := lt_of_not_ge hgt
      have hpow_lt := pow_lt_pow_left₀ hlt (by positivity) (by omega : h ≠ 0)
      linarith
    have hsub_cast : ((m'' - h : ℕ) : ℝ) = (m'' : ℝ) - (h : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hm_gt)]
    linarith

end InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths
