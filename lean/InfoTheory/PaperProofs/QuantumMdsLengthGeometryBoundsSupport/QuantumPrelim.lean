import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section II & Section III (Lemma 2): Quantum MDS Preliminaries, Flat Marginals, and Shortening

Formalizes Lemma 1 (`lem:qmds_basics`) and Lemma 2 (`lem:shortening`) of
`paper/quantum-mds-length-geometry-bounds/main.tex`:
- Single-qudit unitary error basis `{U_α}_{α=0}^{q²-1}`, single-qudit swap and twirl identities,
  $n$-qudit tensor operators `tensorOp`, support `opSupp`, weight `opWt`.
- Partial trace `partialTrace`, lift `liftOp`, Shor–Laflamme enumerators `SL_A`, `SL_B`,
  Rains unitary enumerator `rainsA'`, subset swap identities (Eq. (2)), quantum MacWilliams
  identities (Eq. (3)), and Rains shadow polynomial (Eq. (4)).
- **Lemma 1 (`lem:qmds_basics`)**:
  - (a) `qmds_purity`: `A_1 = ... = A_{m_C} = 0` and `B_1 = ... = B_{d-1} = 0`.
  - (b) `qmds_flat_marginals` & `qmds_twirl_proj`: flat marginals `Tr_{Sᶜ}(P) = K q^{-|S|} I_S`
    (`|S| ≤ m_C`), reduced-state projectors `Tr_Z(P) = q^{-|Z|} Π_{Zᶜ}`, and lifted support
    projectors `Π_Z = ∑_{supp(U) ⊆ Z} U P U†` with `Tr(Π_Z) = K Q^{|Z|}` (`|Z| ≤ d - 1`).
  - (c) `qmds_rainsA'` & `qmds_boundary_A_Q_plus_one`: `A'_s(P) = C(n, s) q^{-m_C + |s - m_C|}`
    and at `n = Q + d - 2, d ≥ 3`, `A_{Q + 1}(P) = 0` (yielding Eq. (6)).
- **Lemma 2 (`lem:shortening`)**:
  - (a) `qmds_shortening`: for `B ⊂ [n]` with `|B| = b ≤ d - 2`, `P' = q^b Tr_B(P)` is an
    `((n - b, q^{n - 2d + 2 + b}, d - b))_q` QMDS code with `Π'_S ⊗ I_B = Π_{B ∪ S}`,
    preserving pairwise commutativity.
  - (b) `qmds_poly_recovery`: `Π_{U ∪ {x}} * Π_{U ∪ {y}} = Π_U` (`|U| ≤ d - 3, x ≠ y ∉ U`),
    downward recovery of all `Π_U` (`|U| ≤ d - 2`, including `P = Π_∅`) as products of
    `{Π_Z : |Z| = d - 2}`, Möbius inversion `E_S = ∑_{U ⊆ S} (-1)^{|S \ U|} Π_U`, and
    pairwise commutativity of `P` and all `E_S` (`|S| ≤ d - 2`).
-/

namespace InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds

noncomputable section

open scoped BigOperators Matrix

/-! ### Part 1: Single-Qudit Unitary Error Basis, Swap, and Twirl -/

/-- A single-qudit unitary error basis `{U_α}_{α : Fin (q*q)}` on `ℂ^q` with `U_0 = I_q`
and Hilbert–Schmidt orthogonality `Tr(U_αᴴ U_β) = q δ_{α, β}`. -/
structure UnitaryErrorBasis (q : ℕ) where
  hq : 2 ≤ q
  U : Fin (q * q) → Matrix (Fin q) (Fin q) ℂ
  U_zero : U ⟨0, by nlinarith⟩ = 1
  unitary_left : ∀ α, (U α)ᴴ * U α = 1
  unitary_right : ∀ α, U α * (U α)ᴴ = 1
  ortho : ∀ α β, ((U α)ᴴ * U β).trace = if α = β then (q : ℂ) else 0

/-- Square matrix over `ℂ` with `A * B = 1` satisfies `B * A = 1`. -/
lemma mat_mul_eq_one_comm {α : Type*} [Fintype α] [DecidableEq α] {A B : Matrix α α ℂ}
    (h : A * B = 1) : B * A = 1 := by
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  have hB : B = A⁻¹ := by
    rw [← Matrix.one_mul B, ← Matrix.nonsing_inv_mul A hA, Matrix.mul_assoc, h, Matrix.mul_one]
  rw [hB, Matrix.nonsing_inv_mul A hA]

/-- Equivalence `Fin q × Fin q ≃ Fin (q * q)` for flattening matrix indices. -/
def matIdxEquiv (q : ℕ) : (Fin q × Fin q) ≃ Fin (q * q) :=
  finProdFinEquiv

/-- **Single-qudit swap identity**: `∑_α U_α(a, b) * conj(U_α(c, d)) = q * δ_{a, c} * δ_{b, d}`. -/
theorem ueb_swap_identity {q : ℕ} (B : UnitaryErrorBasis q) (a b c d : Fin q) :
    ∑ α : Fin (q * q), B.U α a b * star (B.U α c d) =
      if a = c ∧ b = d then (q : ℂ) else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := by
    have := B.hq; exact_mod_cast (by omega : q ≠ 0)
  -- Define W : Matrix (Fin (q * q)) (Fin q × Fin q) ℂ with W α (i, j) = U α i j
  let W : Matrix (Fin (q * q)) (Fin q × Fin q) ℂ :=
    Matrix.of fun α p => B.U α p.1 p.2
  -- W * Wᴴ = q • 1 because (W * Wᴴ) α β = ∑_{i,j} U α i j * star (U β i j) = Tr(U βᴴ * U α) = q δ_{α,β}
  have hWWh : W * Wᴴ = (q : ℂ) • (1 : Matrix (Fin (q * q)) (Fin (q * q)) ℂ) := by
    ext α β
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have htr : ((B.U β)ᴴ * B.U α).trace = ∑ p : Fin q × Fin q, B.U α p.1 p.2 * star (B.U β p.1 p.2) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [← htr, B.ortho β α]
    by_cases h : α = β
    · subst h; simp
    · have h' : β ≠ α := Ne.symm h
      simp [h, h']
  -- Since W is square (up to matIdxEquiv), (q⁻¹ • W) * Wᴴ = 1 implies Wᴴ * (q⁻¹ • W) = 1!
  let e := matIdxEquiv q
  let M : Matrix (Fin (q * q)) (Fin (q * q)) ℂ := Matrix.of fun α k => W α (e.symm k)
  have hM_mul : ((q : ℂ)⁻¹ • M) * Mᴴ = 1 := by
    ext α β
    have h1 := congr_fun (congr_fun hWWh α) β
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, M, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul] at h1 ⊢
    have hsum : ∑ k : Fin (q * q), W α (e.symm k) * star (W β (e.symm k)) =
        ∑ p : Fin q × Fin q, W α p * star (W β p) :=
      Equiv.sum_comp e.symm (fun p => W α p * star (W β p))
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hsum, h1]
    split_ifs <;> simp [hq0]
  have hM_mul' : Mᴴ * ((q : ℂ)⁻¹ • M) = 1 := mat_mul_eq_one_comm hM_mul
  have hentry := congr_fun (congr_fun hM_mul' (e (c, d))) (e (a, b))
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, M, Matrix.of_apply,
    Equiv.symm_apply_apply, Matrix.one_apply, smul_eq_mul, W] at hentry
  have h2 : ∑ α : Fin (q * q), star (B.U α c d) * B.U α a b =
      if e (c, d) = e (a, b) then (q : ℂ) else 0 := by
    have hmul : (q : ℂ) * ∑ α : Fin (q * q), star (B.U α c d) * ((q : ℂ)⁻¹ * B.U α a b) =
        ∑ α : Fin (q * q), star (B.U α c d) * B.U α a b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      field_simp [hq0]
    rw [← hmul, hentry]
    split_ifs <;> simp
  have hcomm : ∑ α : Fin (q * q), B.U α a b * star (B.U α c d) =
      ∑ α : Fin (q * q), star (B.U α c d) * B.U α a b :=
    Finset.sum_congr rfl fun α _ => mul_comm _ _
  rw [hcomm, h2]
  have heq : (e (c, d) = e (a, b)) ↔ (a = c ∧ b = d) := by
    constructor
    · intro h; have := e.injective h; exact ⟨(congr_arg Prod.fst this).symm, (congr_arg Prod.snd this).symm⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp [heq]

/-- **Single-qudit twirl identity**: `∑_α U_α X U_αᴴ = q * Tr(X) • I_q`. -/
theorem ueb_twirl_identity {q : ℕ} (B : UnitaryErrorBasis q) (X : Matrix (Fin q) (Fin q) ℂ) :
    ∑ α : Fin (q * q), B.U α * X * (B.U α)ᴴ = ((q : ℂ) * X.trace) • 1 := by
  ext a c
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  calc ∑ α : Fin (q * q), ∑ j : Fin q, (∑ i : Fin q, B.U α a i * X i j) * star (B.U α c j)
      = ∑ i : Fin q, ∑ j : Fin q, X i j * ∑ α : Fin (q * q), B.U α a i * star (B.U α c j) := by
        rw [Finset.sum_comm]
        trans ∑ j : Fin q, ∑ i : Fin q, X i j * ∑ α : Fin (q * q), B.U α a i * star (B.U α c j)
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
        · exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    _ = ∑ i : Fin q, ∑ j : Fin q, X i j * (if a = c ∧ i = j then (q : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [ueb_swap_identity]
    _ = (q : ℂ) * (∑ i : Fin q, X i i) * if a = c then 1 else 0 := by
        by_cases hac : a = c
        · subst hac
          simp only [true_and, ↓reduceIte, mul_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp [mul_comm]
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        · simp [hac]

/-! ### Part 2: `n`-Qudit Operators, Partial Trace, Support, and Enumerators -/

/-- Computational basis configuration of `n` qudits of local dimension `q`. -/
abbrev QConfig (n q : ℕ) := Fin n → Fin q

/-- Operator on `(ℂ^q)^{⊗ n}`. -/
abbrev Op (n q : ℕ) := Matrix (QConfig n q) (QConfig n q) ℂ

/-- Multi-index of an `n`-qudit tensor basis operator `E_α = ⨂_{i=1}^n U_{α_i}`. -/
abbrev BasisIdx (n q : ℕ) := Fin n → Fin (q * q)

/-- Support of a basis multi-index `α`: sites where `α_i ≠ 0`. -/
def opSupp {n q : ℕ} (α : BasisIdx n q) : Finset (Fin n) :=
  Finset.univ.filter fun i => (α i).1 ≠ 0

/-- Weight of a basis multi-index `α`. -/
def opWt {n q : ℕ} (α : BasisIdx n q) : ℕ := (opSupp α).card

/-- `n`-qudit tensor basis operator `E_α = ⨂_i U_{α_i}`. -/
def tensorOp {n q : ℕ} (B : UnitaryErrorBasis q) (α : BasisIdx n q) : Op n q :=
  Matrix.of fun x y => ∏ i : Fin n, B.U (α i) (x i) (y i)

lemma tensorOp_unitary_left {n q : ℕ} (B : UnitaryErrorBasis q) (α : BasisIdx n q) :
    (tensorOp B α)ᴴ * tensorOp B α = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorOp, Matrix.of_apply,
    Matrix.one_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (a : Fin q) => star (B.U (α i) a (x i)) * B.U (α i) a (y i))]
  have hsite : ∀ i : Fin n,
      ∑ a : Fin q, star (B.U (α i) a (x i)) * B.U (α i) a (y i) = if x i = y i then 1 else 0 := by
    intro i
    have h := congr_fun (congr_fun (B.unitary_left (α i)) (x i)) (y i)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [hsite]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma tensorOp_unitary_right {n q : ℕ} (B : UnitaryErrorBasis q) (α : BasisIdx n q) :
    tensorOp B α * (tensorOp B α)ᴴ = 1 := by
  exact mat_mul_eq_one_comm (tensorOp_unitary_left B α)

lemma tensorOp_zero {n q : ℕ} (B : UnitaryErrorBasis q) :
    tensorOp B (fun (_ : Fin n) => ⟨0, by nlinarith [B.hq]⟩) = 1 := by
  ext x y
  simp only [tensorOp, Matrix.of_apply, B.U_zero, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Restricted configuration on a subset `S ⊆ Fin n`. -/
abbrev SubConfig {n : ℕ} (S : Finset (Fin n)) (q : ℕ) := {i : Fin n // i ∈ S} → Fin q

/-- Glue configurations on `S` and `Sᶜ` into a full configuration on `Fin n`. -/
def glueConfig {n q : ℕ} (S : Finset (Fin n)) (x : SubConfig S q) (z : SubConfig Sᶜ q) :
    QConfig n q :=
  fun i => if h : i ∈ S then x ⟨i, h⟩ else z ⟨i, Finset.mem_compl.mpr h⟩

/-- Partial trace `Tr_Z(M)` tracing out the sites in `Z`, leaving an operator on `Zᶜ`. -/
def partialTrace {n q : ℕ} (Z : Finset (Fin n)) (M : Op n q) :
    Matrix (SubConfig Zᶜ q) (SubConfig Zᶜ q) ℂ :=
  Matrix.of fun x y => ∑ z : SubConfig Z q, M (glueConfig Z z x) (glueConfig Z z y)

/-- Lift an operator `A` on `Zᶜ` to `A ⊗ I_Z` on all `n` qudits. -/
def liftOp {n q : ℕ} (Z : Finset (Fin n)) (A : Matrix (SubConfig Zᶜ q) (SubConfig Zᶜ q) ℂ) :
    Op n q :=
  Matrix.of fun x y =>
    (if ∀ i : {i // i ∈ Z}, x i.1 = y i.1 then (1 : ℂ) else 0) *
      A (fun i => x i.1) (fun i => y i.1)

/-- Lifted reduced-state operator `Π_Z(P) := q^{|Z|} (Tr_Z(P) ⊗ I_Z)`. -/
def liftedReduced {n q : ℕ} (Z : Finset (Fin n)) (P : Op n q) : Op n q :=
  ((q : ℂ) ^ Z.card) • liftOp Z (partialTrace Z P)

/-- **Subset twirl identity**: `∑_{supp(α) ⊆ Z} E_α X E_αᴴ = q^{|Z|} (Tr_Z(X) ⊗ I_Z)`. -/
theorem subset_twirl_eq {n q : ℕ} (B : UnitaryErrorBasis q) (Z : Finset (Fin n)) (X : Op n q) :
    ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ Z),
        tensorOp B α * X * (tensorOp B α)ᴴ =
      liftedReduced Z X := by
  -- Biject {α | opSupp α ⊆ Z} with (SubIdx Z := {i // i ∈ Z} → Fin (q*q))
  let eIdx : ({i : Fin n // i ∈ Z} → Fin (q * q)) ≃
      {α : BasisIdx n q // opSupp α ⊆ Z} :=
    { toFun := fun f => ⟨fun i => if h : i ∈ Z then f ⟨i, h⟩ else ⟨0, by nlinarith [B.hq]⟩, by
        intro i hi
        simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_contra hni; simp [hni] at hi⟩
      invFun := fun α i => α.1 i.1
      left_inv := fun f => by ext i; simp [i.2]
      right_inv := fun α => by
        ext i
        by_cases hi : i ∈ Z
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          have h0 : (α.1 i).1 = 0 := by
            by_contra hne
            exact hi (α.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
          exact h0.symm }
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, liftedReduced,
    liftOp, partialTrace, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  -- Reindex LHS over f : {i // i ∈ Z} → Fin (q*q)
  have hsum_eq : ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ Z),
      ∑ b : QConfig n q, (∑ a : QConfig n q, tensorOp B α x a * X a b) * star (tensorOp B α y b) =
      ∑ a : QConfig n q, ∑ b : QConfig n q, X a b *
        ∑ f : ({i : Fin n // i ∈ Z} → Fin (q * q)),
          (∏ i : Fin n, B.U (if h : i ∈ Z then f ⟨i, h⟩ else ⟨0, by nlinarith [B.hq]⟩) (x i) (a i)) *
          star (∏ i : Fin n, B.U (if h : i ∈ Z then f ⟨i, h⟩ else ⟨0, by nlinarith [B.hq]⟩) (y i) (b i)) := by
    trans ∑ α : {α : BasisIdx n q // opSupp α ⊆ Z},
        ∑ b : QConfig n q, (∑ a : QConfig n q, tensorOp B α.1 x a * X a b) * star (tensorOp B α.1 y b)
    · exact Finset.sum_subtype _ (fun _ => by simp) _
    · rw [← Equiv.sum_comp eIdx]
      trans ∑ b : QConfig n q, ∑ a : QConfig n q, X a b *
          ∑ f : ({i : Fin n // i ∈ Z} → Fin (q * q)),
            tensorOp B (eIdx f).1 x a * star (tensorOp B (eIdx f).1 y b)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rfl
  rw [hsum_eq]
  -- Evaluate the inner sum over f : ({i // i ∈ Z} → Fin (q*q)) site-by-site!
  have hinner : ∀ a b : QConfig n q,
      ∑ f : ({i : Fin n // i ∈ Z} → Fin (q * q)),
        (∏ i : Fin n, B.U (if h : i ∈ Z then f ⟨i, h⟩ else ⟨0, by nlinarith [B.hq]⟩) (x i) (a i)) *
        star (∏ i : Fin n, B.U (if h : i ∈ Z then f ⟨i, h⟩ else ⟨0, by nlinarith [B.hq]⟩) (y i) (b i)) =
      (if ∀ i : {i // i ∈ Z}, x i.1 = y i.1 ∧ a i.1 = b i.1 then (q : ℂ) ^ Z.card else 0) *
      (if ∀ i : {i // i ∈ Zᶜ}, x i.1 = a i.1 ∧ y i.1 = b i.1 then 1 else 0) := by
    intro a b
    -- Split ∏_{i : Fin n} into ∏_{i ∈ Z} and ∏_{i ∈ Zᶜ}
    have hsplit : ∀ f : ({i : Fin n // i ∈ Z} → Fin (q * q)),
        (∏ i : Fin n, B.U (if h : i ∈ Z then f ⟨i, h⟩ else ⟨0, by nlinarith [B.hq]⟩) (x i) (a i)) *
        star (∏ i : Fin n, B.U (if h : i ∈ Z then f ⟨i, h⟩ else ⟨0, by nlinarith [B.hq]⟩) (y i) (b i)) =
        (∏ i : {i // i ∈ Z}, B.U (f i) (x i.1) (a i.1) * star (B.U (f i) (y i.1) (b i.1))) *
        (∏ i : {i // i ∈ Zᶜ}, (if x i.1 = a i.1 then (1 : ℂ) else 0) * (if y i.1 = b i.1 then 1 else 0)) := by
      intro f
      rw [star_prod, ← Finset.prod_mul_distrib]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ Z)]
      congr 1
      · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [← Finset.prod_attach Z]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [i.2]
      · have hfilt : Finset.univ.filter (fun i : Fin n => i ∉ Z) = Zᶜ := by ext i; simp
        rw [hfilt, ← Finset.prod_attach Zᶜ]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hni : i.1 ∉ Z := Finset.mem_compl.mp i.2
        simp [hni, B.U_zero, Matrix.one_apply]
    simp_rw [hsplit, ← Finset.sum_mul]
    congr 1
    · rw [← Fintype.prod_sum (fun (i : {i // i ∈ Z}) (α : Fin (q * q)) =>
          B.U α (x i.1) (a i.1) * star (B.U α (y i.1) (b i.1)))]
      simp_rw [ueb_swap_identity]
      by_cases h : ∀ i : {i // i ∈ Z}, x i.1 = y i.1 ∧ a i.1 = b i.1
      · rw [if_pos h]
        calc ∏ i : {i // i ∈ Z}, (if x i.1 = y i.1 ∧ a i.1 = b i.1 then (q : ℂ) else 0)
            = ∏ _i : {i // i ∈ Z}, (q : ℂ) := Finset.prod_congr rfl fun i _ => if_pos (h i)
          _ = (q : ℂ) ^ Z.card := by simp
      · rw [if_neg h]
        push Not at h
        obtain ⟨i, hi⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (by tauto))
    · by_cases h : ∀ i : {i // i ∈ Zᶜ}, x i.1 = a i.1 ∧ y i.1 = b i.1
      · rw [if_pos h]
        exact Finset.prod_eq_one fun i _ => by simp [(h i).1, (h i).2]
      · rw [if_neg h]
        push Not at h
        obtain ⟨i, hi⟩ := h
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        by_cases hxa : x i.1 = a i.1
        · simp [hxa, hi hxa]
        · simp [hxa]
  simp_rw [hinner]
  -- Now collapse the double sum over (a, b) to a single sum over z : SubConfig Z q!
  by_cases hxyZ : ∀ i : {i // i ∈ Z}, x i.1 = y i.1
  · rw [if_pos hxyZ, one_mul, Finset.mul_sum]
    -- Every nonzero term has a = glueConfig Z z (fun i => x i.1) and b = glueConfig Z z (fun i => y i.1)
    let xC : SubConfig Zᶜ q := fun i => x i.1
    let yC : SubConfig Zᶜ q := fun i => y i.1
    have hsum_a : ∀ a : QConfig n q,
        ∑ b : QConfig n q, X a b *
          ((if ∀ i : {i // i ∈ Z}, x i.1 = y i.1 ∧ a i.1 = b i.1 then (q : ℂ) ^ Z.card else 0) *
           (if ∀ i : {i // i ∈ Zᶜ}, x i.1 = a i.1 ∧ y i.1 = b i.1 then 1 else 0)) =
        if ∀ i : {i // i ∈ Zᶜ}, x i.1 = a i.1 then
          (q : ℂ) ^ Z.card * X a (glueConfig Z (fun i => a i.1) yC)
        else 0 := by
      intro a
      by_cases hxa : ∀ i : {i // i ∈ Zᶜ}, x i.1 = a i.1
      · rw [if_pos hxa]
        let b0 : QConfig n q := glueConfig Z (fun i => a i.1) yC
        rw [Finset.sum_eq_single b0]
        · have hbZ : ∀ i : {i // i ∈ Z}, x i.1 = y i.1 ∧ a i.1 = b0 i.1 := fun i =>
            ⟨hxyZ i, by simp [b0, glueConfig, i.2]⟩
          have hbC : ∀ i : {i // i ∈ Zᶜ}, x i.1 = a i.1 ∧ y i.1 = b0 i.1 := fun i =>
            ⟨hxa i, by simp [b0, glueConfig, Finset.mem_compl.mp i.2, yC]⟩
          rw [if_pos hbZ, if_pos hbC]; ring
        · intro b _ hbb0
          have hnot : ¬((∀ i : {i // i ∈ Z}, x i.1 = y i.1 ∧ a i.1 = b i.1) ∧
              (∀ i : {i // i ∈ Zᶜ}, x i.1 = a i.1 ∧ y i.1 = b i.1)) := by
            rintro ⟨h1, h2⟩
            apply hbb0; ext i
            by_cases hi : i ∈ Z
            · simp [b0, glueConfig, hi, (h1 ⟨i, hi⟩).2.symm]
            · simp [b0, glueConfig, hi, yC, (h2 ⟨i, Finset.mem_compl.mpr hi⟩).2.symm]
          by_cases h1 : ∀ i : {i // i ∈ Z}, x i.1 = y i.1 ∧ a i.1 = b i.1
          · rw [if_neg (fun h2 => hnot ⟨h1, h2⟩)]; ring
          · rw [if_neg h1]; ring
        · intro h; exact absurd (Finset.mem_univ b0) h
      · rw [if_neg hxa]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hnot2 : ¬ ∀ i : {i // i ∈ Zᶜ}, x i.1 = a i.1 ∧ y i.1 = b i.1 := fun h => hxa fun i => (h i).1
        rw [if_neg hnot2]; ring
    simp_rw [hsum_a]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun a _ => fun i : {i // i ∈ Z} => a i.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := (Finset.mem_filter.mp ha₁).2
      have h2 := (Finset.mem_filter.mp ha₂).2
      funext i
      by_cases hi : i ∈ Z
      · exact congr_fun heq ⟨i, hi⟩
      · exact (h1 ⟨i, Finset.mem_compl.mpr hi⟩).symm.trans (h2 ⟨i, Finset.mem_compl.mpr hi⟩)
    · intro z _
      refine ⟨glueConfig Z z xC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
      · simp [glueConfig, Finset.mem_compl.mp i.2, xC]
      · ext i; simp [glueConfig, i.2]
    · intro a ha
      have h1 := (Finset.mem_filter.mp ha).2
      congr 1
      have ha_eq : a = glueConfig Z (fun i => a i.1) xC := by
        ext i; by_cases hi : i ∈ Z
        · simp [glueConfig, hi]
        · simp [glueConfig, hi, xC, h1 ⟨i, Finset.mem_compl.mpr hi⟩]
      rw [← ha_eq]
  · rw [if_neg hxyZ, zero_mul, mul_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg (fun h => hxyZ fun i => (h i).1)]; ring

/-- Exact-support error operator `E_S(P) := ∑_{supp(α) = S} E_α P E_αᴴ`. -/
def exactErrorOp {n q : ℕ} (B : UnitaryErrorBasis q) (S : Finset (Fin n)) (P : Op n q) : Op n q :=
  ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α = S),
    tensorOp B α * P * (tensorOp B α)ᴴ

/-- `liftedReduced Z P` decomposes into exact-support layers `∑_{U ⊆ Z} E_U(P)`. -/
lemma liftedReduced_eq_sum_exactErrorOp {n q : ℕ} (B : UnitaryErrorBasis q)
    (Z : Finset (Fin n)) (P : Op n q) :
    liftedReduced Z P = ∑ U ∈ Z.powerset, exactErrorOp B U P := by
  rw [← subset_twirl_eq B Z P]
  simp only [exactErrorOp]
  rw [← Finset.sum_biUnion]
  · congr 1; ext α; simp [Finset.mem_biUnion, Finset.mem_powerset]
  · intro U _ V _ hUV
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro α hU hV
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU hV
    exact hUV (hU.symm.trans hV)

/-- Möbius inversion: `E_S(P) = ∑_{U ⊆ S} (-1)^{|S \ U|} Π_U(P)`. -/
theorem exactErrorOp_mobius {n q : ℕ} (B : UnitaryErrorBasis q)
    (S : Finset (Fin n)) (P : Op n q) :
    exactErrorOp B S P =
      ∑ U ∈ S.powerset, ((-1 : ℂ) ^ (S \ U).card) • liftedReduced U P := by
  simp_rw [liftedReduced_eq_sum_exactErrorOp B _ P, Finset.smul_sum]
  -- Swap sums over U ∈ S.powerset and V ∈ U.powerset
  have hswap : ∑ U ∈ S.powerset, ∑ V ∈ U.powerset, ((-1 : ℂ) ^ (S \ U).card) • exactErrorOp B V P =
      ∑ V ∈ S.powerset, (∑ U ∈ S.powerset.filter (fun U => V ⊆ U), (-1 : ℂ) ^ (S \ U).card) • exactErrorOp B V P := by
    simp_rw [Finset.sum_smul]
    calc ∑ U ∈ S.powerset, ∑ V ∈ U.powerset, ((-1 : ℂ) ^ (S \ U).card) • exactErrorOp B V P
        = ∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
            if V ⊆ U then ((-1 : ℂ) ^ (S \ U).card) • exactErrorOp B V P else 0 := by
          refine Finset.sum_congr rfl fun U hU => ?_
          rw [← Finset.sum_filter]
          congr 1; ext V; simp only [Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hU), h⟩, fun h => h.2⟩
      _ = ∑ V ∈ S.powerset, ∑ U ∈ S.powerset,
            if V ⊆ U then ((-1 : ℂ) ^ (S \ U).card) • exactErrorOp B V P else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun V _ => ?_
          rw [← Finset.sum_filter]
  rw [hswap, Finset.sum_eq_single S]
  · have hfilt : S.powerset.filter (fun U => S ⊆ U) = {S} := by
      ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩
    rw [hfilt, Finset.sum_singleton, Finset.sdiff_self, Finset.card_empty, pow_zero, one_smul]
  · intro V hVS hVne
    have hVsub : V ⊆ S := Finset.mem_powerset.mp hVS
    have hpos : (S \ V).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hVne (Finset.Subset.antisymm hVsub h))
    -- Biject {U ⊆ S | V ⊆ U} with (S \ V).powerset via U ↦ S \ U
    have hcoeff : ∑ U ∈ S.powerset.filter (fun U => V ⊆ U), (-1 : ℂ) ^ (S \ U).card = 0 := by
      have hbij : ∑ U ∈ S.powerset.filter (fun U => V ⊆ U), (-1 : ℂ) ^ (S \ U).card =
          ∑ W ∈ (S \ V).powerset, (-1 : ℂ) ^ W.card := by
        refine Finset.sum_bij (fun U _ => S \ U) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro U hU
          rw [Finset.mem_filter, Finset.mem_powerset] at hU
          rw [Finset.mem_powerset]
          intro x hx; rw [Finset.mem_sdiff] at hx ⊢
          exact ⟨hx.1, fun hV => hx.2 (hU.2 hV)⟩
        · intro U₁ hU₁ U₂ hU₂ heq
          rw [Finset.mem_filter, Finset.mem_powerset] at hU₁ hU₂
          have h1 : S \ (S \ U₁) = U₁ := Finset.sdiff_sdiff_eq_self hU₁.1
          have h2 : S \ (S \ U₂) = U₂ := Finset.sdiff_sdiff_eq_self hU₂.1
          rw [← h1, ← h2, heq]
        · intro W hW
          rw [Finset.mem_powerset] at hW
          refine ⟨S \ W, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩, ?_⟩
          · intro x hx
            rw [Finset.mem_sdiff]
            exact ⟨hVsub hx, fun hxW => (Finset.mem_sdiff.mp (hW hxW)).2 hx⟩
          · exact Finset.sdiff_sdiff_eq_self (hW.trans Finset.sdiff_subset)
      rw [hbij]
      obtain ⟨x₀, hx₀⟩ := hpos
      have hsum_zero : ∑ W ∈ (S \ V).powerset, (-1 : ℂ) ^ W.card = 0 := by
        -- Pair W with insert x₀ W (toggle x₀)
        have hsplit := (Finset.sum_filter_add_sum_filter_not ((S \ V).powerset) (fun W => x₀ ∈ W)
          (fun W => (-1 : ℂ) ^ W.card)).symm
        rw [hsplit]
        have hneg : ∑ W ∈ ((S \ V).powerset).filter (fun W => x₀ ∈ W), (-1 : ℂ) ^ W.card =
            - ∑ W ∈ ((S \ V).powerset).filter (fun W => x₀ ∉ W), (-1 : ℂ) ^ W.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun W _ => W.erase x₀) ?_ ?_ ?_ ?_
          · intro W hW
            rw [Finset.mem_filter, Finset.mem_powerset] at hW ⊢
            exact ⟨(Finset.erase_subset x₀ W).trans hW.1, Finset.notMem_erase x₀ W⟩
          · intro W₁ hW₁ W₂ hW₂ heq
            rw [Finset.mem_filter] at hW₁ hW₂
            rw [← Finset.insert_erase hW₁.2, ← Finset.insert_erase hW₂.2, heq]
          · intro W hW
            rw [Finset.mem_filter, Finset.mem_powerset] at hW
            refine ⟨insert x₀ W, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              (Finset.insert_subset_iff.mpr ⟨hx₀, hW.1⟩), Finset.mem_insert_self x₀ W⟩,
              Finset.erase_insert hW.2⟩
          · intro W hW
            rw [Finset.mem_filter] at hW
            have hcard : W.card = (W.erase x₀).card + 1 := (Finset.card_erase_add_one hW.2).symm
            rw [hcard, pow_succ]; ring
        rw [hneg]; ring
      exact hsum_zero
    rw [hcoeff, zero_smul]
  · intro h; exact absurd (Finset.mem_powerset.mpr le_rfl) h

/-! ### Part 3: Shor–Laflamme & Rains Enumerators, MacWilliams, and QMDS Basics (Lemma 1) -/

/-- Complex norm squared `|z|² = (z * star z).re`. -/
def normSqC (z : ℂ) : ℝ := (z * star z).re

lemma normSqC_nonneg (z : ℂ) : 0 ≤ normSqC z := by
  simp only [normSqC, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

lemma normSqC_eq_zero_iff (z : ℂ) : normSqC z = 0 ↔ z = 0 := by
  simp only [normSqC, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  constructor
  · intro h
    have hre : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have him : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    exact Complex.ext hre him
  · rintro rfl; simp

lemma complex_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

lemma trace_EPEhP_eq_normSq {α : Type*} [Fintype α] [DecidableEq α] {P E : Matrix α α ℂ}
    (hH : Pᴴ = P) (hI : P * P = P) :
    (E * P * Eᴴ * P).trace = ((P * E * P)ᴴ * (P * E * P)).trace := by
  have h1 : (P * E * P)ᴴ = P * Eᴴ * P := by
    simp only [Matrix.conjTranspose_mul, hH, Matrix.mul_assoc]
  rw [h1]
  have h2 : (P * Eᴴ * P) * (P * E * P) = (P * Eᴴ * P) * (E * P) := by
    calc (P * Eᴴ * P) * (P * E * P) = P * Eᴴ * (P * P) * E * P := by simp only [Matrix.mul_assoc]
      _ = (P * Eᴴ * P) * (E * P) := by rw [hI]; simp only [Matrix.mul_assoc]
  calc (E * P * Eᴴ * P).trace
      = (E * (P * P) * Eᴴ * P).trace := by rw [hI]
    _ = ((E * P) * (P * Eᴴ * P)).trace := by simp only [Matrix.mul_assoc]
    _ = ((P * Eᴴ * P) * (E * P)).trace := Matrix.trace_mul_comm _ _
    _ = ((P * Eᴴ * P) * (P * E * P)).trace := by rw [← h2]

lemma trace_EPEhP_re_nonneg {α : Type*} [Fintype α] [DecidableEq α] {P E : Matrix α α ℂ}
    (hH : Pᴴ = P) (hI : P * P = P) :
    0 ≤ (E * P * Eᴴ * P).trace.re := by
  rw [trace_EPEhP_eq_normSq hH hI]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, complex_re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rw [mul_comm]; exact normSqC_nonneg _

lemma trace_T_proj_mul_eq_normSq {α : Type*} [Fintype α] [DecidableEq α] {A B : Matrix α α ℂ}
    (hAH : Aᴴ = A) (hAI : A * A = A) (hBH : Bᴴ = B) (hBI : B * B = B) :
    (A * B).trace = ((A * B)ᴴ * (A * B)).trace := by
  rw [Matrix.conjTranspose_mul, hAH, hBH]
  have h1 : (A * B).trace = ((A * A * B) * B).trace := by
    rw [hAI, Matrix.mul_assoc, hBI]
  rw [h1, Matrix.trace_mul_comm (A * A * B) B, Matrix.mul_assoc A A B, ← Matrix.mul_assoc B A (A * B)]

/-- Shor–Laflamme weight enumerator `A_j(P) = K⁻² ∑_{wt(α) = j} |Tr(E_α P)|²`. -/
def SL_A {n q : ℕ} (B : UnitaryErrorBasis q) (K : ℕ) (P : Op n q) (j : ℕ) : ℝ :=
  ((K : ℝ) ^ 2)⁻¹ * ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opWt α = j),
    normSqC (tensorOp B α * P).trace

/-- Shor–Laflamme dual enumerator `B_j(P) = K⁻¹ ∑_{wt(α) = j} Re Tr(E_α P E_αᴴ P)`. -/
def SL_B {n q : ℕ} (B : UnitaryErrorBasis q) (K : ℕ) (P : Op n q) (j : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opWt α = j),
    (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace.re

/-- Rains unitary enumerator `A'_s(P) = K⁻² ∑_{|S| = s} Re Tr((Tr_{Sᶜ} P)²)`. -/
def rainsA' {n q : ℕ} (K : ℕ) (P : Op n q) (s : ℕ) : ℝ :=
  ((K : ℝ) ^ 2)⁻¹ * ∑ S ∈ Finset.univ.powersetCard s,
    ((partialTrace Sᶜ P * partialTrace Sᶜ P).trace).re

lemma SL_A_nonneg {n q : ℕ} (B : UnitaryErrorBasis q) (K : ℕ) (P : Op n q) (j : ℕ) :
    0 ≤ SL_A B K P j := by
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun α _ => normSqC_nonneg _

/-- Trace of `liftedReduced Z P * P` equals `q^{|Z|} * Tr((Tr_Z P)²)`. -/
lemma trace_liftedReduced_mul {n q : ℕ} (Z : Finset (Fin n)) (P : Op n q) :
    (liftedReduced Z P * P).trace =
      ((q : ℂ) ^ Z.card) * (partialTrace Z P * partialTrace Z P).trace := by
  simp only [liftedReduced, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, liftOp, partialTrace, Matrix.of_apply]
  -- Expand LHS: ∑ x, ∑ y, (if ∀ i ∈ Z, x i = y i then 1 else 0) * (∑ z, P (glue z xC) (glue z yC)) * P y x
  have hL : ∑ x : QConfig n q, ∑ y : QConfig n q,
      (if ∀ i : {i // i ∈ Z}, x i.1 = y i.1 then (1 : ℂ) else 0) *
      (∑ z : SubConfig Z q, P (glueConfig Z z (fun i => x i.1)) (glueConfig Z z (fun i => y i.1))) *
      P y x =
      ∑ xC : SubConfig Zᶜ q, ∑ yC : SubConfig Zᶜ q,
        (∑ z : SubConfig Z q, P (glueConfig Z z xC) (glueConfig Z z yC)) *
        (∑ w : SubConfig Z q, P (glueConfig Z w yC) (glueConfig Z w xC)) := by
    -- Biject QConfig n q with SubConfig Z q × SubConfig Zᶜ q via glueConfig Z
    let eG : (SubConfig Z q × SubConfig Zᶜ q) ≃ QConfig n q :=
      { toFun := fun p => glueConfig Z p.1 p.2
        invFun := fun x => (fun i => x i.1, fun i => x i.1)
        left_inv := fun ⟨z, xC⟩ => by
          ext i
          · simp [glueConfig, i.2]
          · simp [glueConfig, Finset.mem_compl.mp i.2]
        right_inv := fun x => by
          ext i; by_cases hi : i ∈ Z <;> simp [glueConfig, hi] }
    rw [← Equiv.sum_comp eG, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp eG, Fintype.sum_prod_type]
    -- Inside: ∑ w, ∑ xC, ∑ z', ∑ yC, (if w = z' then 1 else 0) * (...) * P (glue z' yC) (glue w xC)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xC _ => ?_
    trans ∑ yC : SubConfig Zᶜ q, ∑ w : SubConfig Z q,
        (∑ z : SubConfig Z q, P (glueConfig Z z xC) (glueConfig Z z yC)) *
        P (glueConfig Z w yC) (glueConfig Z w xC)
    · conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun yC _ => ?_
      rw [Finset.sum_eq_single w]
      · have h1 : ∀ i : {i // i ∈ Z}, eG (w, xC) i.1 = eG (w, yC) i.1 := fun i => by
          simp [eG, glueConfig, i.2]
        have h2 : (fun i : {i // i ∈ Zᶜ} => eG (w, xC) i.1) = xC := by
          ext i; simp [eG, glueConfig, Finset.mem_compl.mp i.2]
        have h3 : (fun i : {i // i ∈ Zᶜ} => eG (w, yC) i.1) = yC := by
          ext i; simp [eG, glueConfig, Finset.mem_compl.mp i.2]
        rw [if_pos h1, one_mul, h2, h3]; rfl
      · intro z' _ hne
        have hnot : ¬ ∀ i : {i // i ∈ Z}, eG (w, xC) i.1 = eG (z', yC) i.1 := by
          intro hall; apply hne; funext i
          have := hall i; simp [eG, glueConfig, i.2] at this; exact this.symm
        rw [if_neg hnot]; ring
      · intro h; exact absurd (Finset.mem_univ w) h
    · refine Finset.sum_congr rfl fun yC _ => ?_
      rw [← Finset.mul_sum]
  exact hL

/-- **Eq. (2) (second identity)**: `∑_{supp(α) ⊆ Sᶜ} Tr(E_α P E_αᴴ P) = q^{n - |S|} Tr((Tr_{Sᶜ} P)²)`. -/
theorem subset_swap_B {n q : ℕ} (B : UnitaryErrorBasis q) (S : Finset (Fin n)) (P : Op n q) :
    ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ Sᶜ),
        (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace =
      ((q : ℂ) ^ (n - S.card)) * (partialTrace Sᶜ P * partialTrace Sᶜ P).trace := by
  have h1 : ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ Sᶜ),
      (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace =
      (liftedReduced Sᶜ P * P).trace := by
    rw [← subset_twirl_eq B Sᶜ P, Finset.sum_mul, Matrix.trace_sum]
  rw [h1, trace_liftedReduced_mul, Finset.card_compl, Fintype.card_fin]

/-- **Eq. (2) (first identity)**: for Hermitian `P`,
`∑_{supp(α) ⊆ S} |Tr(E_α P)|² = q^{|S|} Re Tr((Tr_{Sᶜ} P)²)`. -/
theorem subset_swap_A {n q : ℕ} (B : UnitaryErrorBasis q) (S : Finset (Fin n)) (P : Op n q)
    (hH : Pᴴ = P) :
    ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ S),
        normSqC (tensorOp B α * P).trace =
      ((q : ℝ) ^ S.card) * ((partialTrace Sᶜ P * partialTrace Sᶜ P).trace).re := by
  -- Prove the complex identity ∑_{supp(α) ⊆ S} Tr(E_α P) * star (Tr(E_α P)) = q^{|S|} Tr((Tr_{Sᶜ} P)²)
  have hC : ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ S),
      (tensorOp B α * P).trace * star (tensorOp B α * P).trace =
      ((q : ℂ) ^ S.card) * (partialTrace Sᶜ P * partialTrace Sᶜ P).trace := by
    -- Rewrite LHS using the bijection f : ({i // i ∈ S} → Fin (q*q))
    let eIdx : ({i : Fin n // i ∈ S} → Fin (q * q)) ≃
        {α : BasisIdx n q // opSupp α ⊆ S} :=
      { toFun := fun f => ⟨fun i => if h : i ∈ S then f ⟨i, h⟩ else ⟨0, by nlinarith [B.hq]⟩, by
          intro i hi
          simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          by_contra hni; simp [hni] at hi⟩
        invFun := fun α i => α.1 i.1
        left_inv := fun f => by ext i; simp [i.2]
        right_inv := fun α => by
          ext i; by_cases hi : i ∈ S
          · simp [hi]
          · simp only [hi, ↓reduceDIte]
            have h0 : (α.1 i).1 = 0 := by
              by_contra hne
              exact hi (α.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
            exact h0.symm }
    trans ∑ α : {α : BasisIdx n q // opSupp α ⊆ S},
        (tensorOp B α.1 * P).trace * star (tensorOp B α.1 * P).trace
    · exact Finset.sum_subtype _ (fun _ => by simp) _
    · rw [← Equiv.sum_comp eIdx]
      -- Pull sums over x, y, u, v outside and sum over f inside using ueb_swap_identity!
      have hexp : ∀ f : ({i : Fin n // i ∈ S} → Fin (q * q)),
          (tensorOp B (eIdx f).1 * P).trace * star (tensorOp B (eIdx f).1 * P).trace =
          ∑ x : QConfig n q, ∑ y : QConfig n q, ∑ u : QConfig n q, ∑ v : QConfig n q,
            P y x * star (P v u) * (tensorOp B (eIdx f).1 x y * star (tensorOp B (eIdx f).1 u v)) := by
        intro f
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, star_sum, star_mul']
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      simp_rw [hexp]
      -- Swap f inside the 4 sums
      rw [Finset.sum_comm]
      trans ∑ x : QConfig n q, ∑ y : QConfig n q, ∑ u : QConfig n q, ∑ v : QConfig n q,
          P y x * star (P v u) *
          ∑ f : ({i : Fin n // i ∈ S} → Fin (q * q)),
            tensorOp B (eIdx f).1 x y * star (tensorOp B (eIdx f).1 u v)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
      · -- Evaluate the inner sum over f: forces x=u, y=v on S (giving q^|S|) and x=y, u=v on Sᶜ!
        have hinner : ∀ x y u v : QConfig n q,
            ∑ f : ({i : Fin n // i ∈ S} → Fin (q * q)),
              tensorOp B (eIdx f).1 x y * star (tensorOp B (eIdx f).1 u v) =
            (if ∀ i : {i // i ∈ S}, x i.1 = u i.1 ∧ y i.1 = v i.1 then (q : ℂ) ^ S.card else 0) *
            (if ∀ i : {i // i ∈ Sᶜ}, x i.1 = y i.1 ∧ u i.1 = v i.1 then 1 else 0) := by
          intro x y u v
          have hsplit : ∀ f : ({i : Fin n // i ∈ S} → Fin (q * q)),
              tensorOp B (eIdx f).1 x y * star (tensorOp B (eIdx f).1 u v) =
              (∏ i : {i // i ∈ S}, B.U (f i) (x i.1) (y i.1) * star (B.U (f i) (u i.1) (v i.1))) *
              (∏ i : {i // i ∈ Sᶜ}, (if x i.1 = y i.1 then (1 : ℂ) else 0) * (if u i.1 = v i.1 then 1 else 0)) := by
            intro f
            simp only [tensorOp, Matrix.of_apply, eIdx, Equiv.coe_fn_mk, star_prod, ← Finset.prod_mul_distrib]
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
            congr 1
            · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.prod_attach S]
              refine Finset.prod_congr rfl fun i _ => by simp [i.2]
            · have hfilt : Finset.univ.filter (fun i : Fin n => i ∉ S) = Sᶜ := by ext i; simp
              rw [hfilt, ← Finset.prod_attach Sᶜ]
              refine Finset.prod_congr rfl fun i _ => by
                have hni : i.1 ∉ S := Finset.mem_compl.mp i.2
                simp [hni, B.U_zero, Matrix.one_apply]
          simp_rw [hsplit, ← Finset.sum_mul]
          congr 1
          · rw [← Fintype.prod_sum (fun (i : {i // i ∈ S}) (α : Fin (q * q)) =>
                B.U α (x i.1) (y i.1) * star (B.U α (u i.1) (v i.1)))]
            simp_rw [ueb_swap_identity]
            by_cases h : ∀ i : {i // i ∈ S}, x i.1 = u i.1 ∧ y i.1 = v i.1
            · rw [if_pos h]
              calc ∏ i : {i // i ∈ S}, (if x i.1 = u i.1 ∧ y i.1 = v i.1 then (q : ℂ) else 0)
                  = ∏ _i : {i // i ∈ S}, (q : ℂ) := Finset.prod_congr rfl fun i _ => if_pos (h i)
                _ = (q : ℂ) ^ S.card := by simp
            · rw [if_neg h]; push Not at h; obtain ⟨i, hi⟩ := h
              exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (by tauto))
          · by_cases h : ∀ i : {i // i ∈ Sᶜ}, x i.1 = y i.1 ∧ u i.1 = v i.1
            · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => by simp [(h i).1, (h i).2]
            · rw [if_neg h]; push Not at h; obtain ⟨i, hi⟩ := h
              refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
              by_cases hxy : x i.1 = y i.1
              · simp [hxy, hi hxy]
              · simp [hxy]
        simp_rw [hinner]
        -- Use Hermiticity star (P v u) = P u v, and reindex via eG : SubConfig S q × SubConfig Sᶜ q ≃ QConfig n q
        have hPstar : ∀ u v : QConfig n q, star (P v u) = P u v := fun u v => by
          have := congr_fun (congr_fun hH u) v
          simpa [Matrix.conjTranspose_apply] using this
        simp_rw [hPstar]
        -- Also note glueConfig Sᶜ z xS = glueConfig S xS z!
        let eG : (SubConfig S q × SubConfig Sᶜ q) ≃ QConfig n q :=
          { toFun := fun p => glueConfig S p.1 p.2
            invFun := fun x => (fun i => x i.1, fun i => x i.1)
            left_inv := fun ⟨xS, xC⟩ => by
              ext i
              · simp [glueConfig, i.2]
              · simp [glueConfig, Finset.mem_compl.mp i.2]
            right_inv := fun x => by
              ext i; by_cases hi : i ∈ S <;> simp [glueConfig, hi] }
        rw [← Equiv.sum_comp eG]
        simp_rw [← Equiv.sum_comp eG, Fintype.sum_prod_type]
        -- Collapse yC = xC, uS = xS, vS = yS, vC = uC!
        have hcollapse :
            ∑ xS : SubConfig S q, ∑ xC : SubConfig Sᶜ q,
            ∑ yS : SubConfig S q, ∑ yC : SubConfig Sᶜ q,
            ∑ uS : SubConfig S q, ∑ uC : SubConfig Sᶜ q,
            ∑ vS : SubConfig S q, ∑ vC : SubConfig Sᶜ q,
              P (eG (yS, yC)) (eG (xS, xC)) * P (eG (uS, uC)) (eG (vS, vC)) *
              ((if ∀ i : {i // i ∈ S}, eG (xS, xC) i.1 = eG (uS, uC) i.1 ∧
                  eG (yS, yC) i.1 = eG (vS, vC) i.1 then (q : ℂ) ^ S.card else 0) *
               (if ∀ i : {i // i ∈ Sᶜ}, eG (xS, xC) i.1 = eG (yS, yC) i.1 ∧
                  eG (uS, uC) i.1 = eG (vS, vC) i.1 then 1 else 0)) =
            ((q : ℂ) ^ S.card) * ∑ xS : SubConfig S q, ∑ yS : SubConfig S q,
              (∑ xC : SubConfig Sᶜ q, P (eG (yS, xC)) (eG (xS, xC))) *
              (∑ uC : SubConfig Sᶜ q, P (eG (xS, uC)) (eG (yS, uC))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun xS _ => ?_
          rw [Finset.mul_sum]
          -- Swap xC and yS on LHS
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun yS _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun xC _ => ?_
          -- Collapse yC = xC
          rw [Finset.sum_eq_single xC]
          · -- Collapse uS = xS
            rw [Finset.sum_eq_single xS]
            · rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun uC _ => ?_
              -- Collapse vS = yS
              rw [Finset.sum_eq_single yS]
              · -- Collapse vC = uC
                rw [Finset.sum_eq_single uC]
                · have h1 : ∀ i : {i // i ∈ S}, eG (xS, xC) i.1 = eG (xS, uC) i.1 ∧
                      eG (yS, xC) i.1 = eG (yS, uC) i.1 := fun i => by simp [eG, glueConfig, i.2]
                  have h2 : ∀ i : {i // i ∈ Sᶜ}, eG (xS, xC) i.1 = eG (yS, xC) i.1 ∧
                      eG (xS, uC) i.1 = eG (yS, uC) i.1 := fun i => by
                    simp [eG, glueConfig, Finset.mem_compl.mp i.2]
                  rw [if_pos h1, if_pos h2]; ring
                · intro vC _ hvC
                  have hnot : ¬ ∀ i : {i // i ∈ Sᶜ}, eG (xS, xC) i.1 = eG (yS, xC) i.1 ∧
                      eG (xS, uC) i.1 = eG (yS, vC) i.1 := by
                    intro h; apply hvC; funext i
                    have := (h i).2; simp [eG, glueConfig, Finset.mem_compl.mp i.2] at this
                    exact this.symm
                  rw [if_neg hnot]; ring
                · intro h; exact absurd (Finset.mem_univ uC) h
              · intro vS _ hvS
                refine Finset.sum_eq_zero fun vC _ => ?_
                have hnot : ¬ ∀ i : {i // i ∈ S}, eG (xS, xC) i.1 = eG (xS, uC) i.1 ∧
                    eG (yS, xC) i.1 = eG (vS, vC) i.1 := by
                  intro h; apply hvS; funext i
                  have := (h i).2; simp [eG, glueConfig, i.2] at this; exact this.symm
                rw [if_neg hnot]; ring
              · intro h; exact absurd (Finset.mem_univ yS) h
            · intro uS _ huS
              refine Finset.sum_eq_zero fun uC _ => Finset.sum_eq_zero fun vS _ =>
                Finset.sum_eq_zero fun vC _ => ?_
              have hnot : ¬ ∀ i : {i // i ∈ S}, eG (xS, xC) i.1 = eG (uS, uC) i.1 ∧
                  eG (yS, xC) i.1 = eG (vS, vC) i.1 := by
                intro h; apply huS; funext i
                have := (h i).1; simp [eG, glueConfig, i.2] at this; exact this.symm
              rw [if_neg hnot]; ring
            · intro h; exact absurd (Finset.mem_univ xS) h
          · intro yC _ hyC
            refine Finset.sum_eq_zero fun uS _ => Finset.sum_eq_zero fun uC _ =>
              Finset.sum_eq_zero fun vS _ => Finset.sum_eq_zero fun vC _ => ?_
            have hnot : ¬ ∀ i : {i // i ∈ Sᶜ}, eG (xS, xC) i.1 = eG (yS, yC) i.1 ∧
                eG (uS, uC) i.1 = eG (vS, vC) i.1 := by
              intro h; apply hyC; funext i
              have := (h i).1; simp [eG, glueConfig, Finset.mem_compl.mp i.2] at this; exact this.symm
            rw [if_neg hnot]; ring
          · intro h; exact absurd (Finset.mem_univ xC) h
        rw [hcollapse]
        congr 1
        -- Match with (partialTrace Sᶜ P * partialTrace Sᶜ P).trace (using Sᶜᶜ = S)
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTrace, Matrix.of_apply]
        let eCC : SubConfig Sᶜᶜ q ≃ SubConfig S q :=
          { toFun := fun f i => f ⟨i.1, Finset.mem_compl.mpr (Finset.notMem_compl.mpr i.2)⟩
            invFun := fun f i => f ⟨i.1, Finset.notMem_compl.mp (Finset.mem_compl.mp i.2)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.sum_comp eCC.symm]
        refine Finset.sum_congr rfl fun xS _ => ?_
        rw [← Equiv.sum_comp eCC.symm]
        refine Finset.sum_congr rfl fun yS _ => ?_
        -- Swap product factors: (∑ P(y,x)) * (∑ P(x,y)) = (∑ P(x,y)) * (∑ P(y,x))
        rw [mul_comm]
        congr 1
        · refine Finset.sum_congr rfl fun uC _ => ?_
          have h1 : eG (xS, uC) = glueConfig Sᶜ uC (eCC.symm xS) := by
            funext i; by_cases hi : i ∈ S
            · simp [eG, glueConfig, hi, eCC]
            · simp [eG, glueConfig, hi]
          have h2 : eG (yS, uC) = glueConfig Sᶜ uC (eCC.symm yS) := by
            funext i; by_cases hi : i ∈ S
            · simp [eG, glueConfig, hi, eCC]
            · simp [eG, glueConfig, hi]
          rw [h1, h2]
        · refine Finset.sum_congr rfl fun xC _ => ?_
          have h1 : eG (yS, xC) = glueConfig Sᶜ xC (eCC.symm yS) := by
            funext i; by_cases hi : i ∈ S
            · simp [eG, glueConfig, hi, eCC]
            · simp [eG, glueConfig, hi]
          have h2 : eG (xS, xC) = glueConfig Sᶜ xC (eCC.symm xS) := by
            funext i; by_cases hi : i ∈ S
            · simp [eG, glueConfig, hi, eCC]
            · simp [eG, glueConfig, hi]
          rw [h1, h2]
  have hre := congr_arg Complex.re hC
  simp only [complex_re_sum, Complex.mul_re] at hre
  have hqre : ((q : ℂ) ^ S.card).re = (q : ℝ) ^ S.card := by norm_cast
  have hqim : ((q : ℂ) ^ S.card).im = 0 := by norm_cast
  rw [hqre, hqim, zero_mul, sub_zero] at hre
  exact hre

/-- **Quantum MacWilliams identities (Eq. (3))**:
`∑_{j=0}^{n-s} C(n-j, s) B_j(P) = K q^{n-2s} ∑_{j=0}^s C(n-j, n-s) A_j(P)`. -/
theorem quantum_macwilliams {n q : ℕ} (B : UnitaryErrorBasis q) (K : ℕ) (hK : 0 < K)
    (P : Op n q) (hH : Pᴴ = P) (s : ℕ) (hs : s ≤ n) :
    ∑ j ∈ Finset.range (n - s + 1), ((n - j).choose s : ℝ) * SL_B B K P j =
      (K : ℝ) * (q : ℝ) ^ (n : ℤ) / ((q : ℝ) ^ (2 * s)) *
        ∑ j ∈ Finset.range (s + 1), ((n - j).choose (n - s) : ℝ) * SL_A B K P j := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have hq0 : (q : ℝ) ≠ 0 := by have := B.hq; positivity
  -- Both sides equal (q^{n - s} * K) * rainsA' K P s!
  -- Part 1: LHS = K⁻¹ * ∑_{|S| = s} ∑_{supp(α) ⊆ Sᶜ} Re Tr(E_α P E_αᴴ P) = K * q^{n - s} * rainsA' K P s
  have hLHS : ∑ j ∈ Finset.range (n - s + 1), ((n - j).choose s : ℝ) * SL_B B K P j =
      (K : ℝ) * (q : ℝ) ^ (n - s) * rainsA' K P s := by
    have hsumB : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ Sᶜ),
          (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace.re =
        ∑ j ∈ Finset.range (n - s + 1), ((n - j).choose s : ℝ) *
          ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opWt α = j),
            (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace.re := by
      trans ∑ α : BasisIdx n q,
          (((Finset.univ.powersetCard s).filter (fun S => opSupp α ⊆ Sᶜ)).card : ℝ) *
            (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace.re
      · simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      · -- Group by opWt α = j
        have hcnt : ∀ α : BasisIdx n q,
            ((Finset.univ.powersetCard s).filter (fun S => opSupp α ⊆ Sᶜ)).card =
            if opWt α ≤ n - s then (n - opWt α).choose s else 0 := by
          intro α
          have hfilt : (Finset.univ.powersetCard s).filter (fun S => opSupp α ⊆ Sᶜ) =
              (opSupp α)ᶜ.powersetCard s := by
            ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            constructor
            · rintro ⟨hS, hsub⟩
              refine ⟨fun i hi => Finset.mem_compl.mpr fun hα => (Finset.mem_compl.mp (hsub hα)) hi, hS⟩
            · rintro ⟨hsub, hS⟩
              exact ⟨hS, fun i hα => Finset.mem_compl.mpr fun hi => (Finset.mem_compl.mp (hsub hi)) hα⟩
          rw [hfilt, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
          by_cases hle : opWt α ≤ n - s
          · rw [if_pos hle]; rfl
          · rw [if_neg hle, Nat.choose_eq_zero_of_lt]
            have hle_n : (opSupp α).card ≤ n := by simpa using Finset.card_le_univ (opSupp α)
            dsimp [opWt] at hle ⊢; omega
        simp_rw [hcnt]
        -- Partition Finset.univ by opWt α ∈ range (n - s + 1)
        have hpart : ∀ f : BasisIdx n q → ℝ,
            ∑ α : BasisIdx n q, (if opWt α ≤ n - s then f α else 0) =
            ∑ j ∈ Finset.range (n - s + 1), ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opWt α = j), f α := by
          intro f
          rw [← Finset.sum_biUnion]
          · rw [← Finset.sum_filter]
            congr 1; ext α; simp [Finset.mem_biUnion]
          · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro α h1 h2
            simp only [Finset.mem_filter] at h1 h2; exact hij (h1.2.symm.trans h2.2)
        have hrew : ∀ α : BasisIdx n q,
            ((if opWt α ≤ n - s then (n - opWt α).choose s else 0 : ℕ) : ℝ) *
              (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace.re =
            if opWt α ≤ n - s then
              ((n - opWt α).choose s : ℝ) * (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace.re
            else 0 := fun α => by split_ifs <;> simp
        simp_rw [hrew, hpart]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα => ?_
        rw [(Finset.mem_filter.mp hα).2]
    -- Also evaluate LHS of hsumB via subset_swap_B
    have hswapB : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ Sᶜ),
          (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace.re =
        (q : ℝ) ^ (n - s) * (K : ℝ) ^ 2 * rainsA' K P s := by
      have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ Sᶜ),
            (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace.re =
          (q : ℝ) ^ (n - s) * ((partialTrace Sᶜ P * partialTrace Sᶜ P).trace).re := by
        intro S hS
        have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
        have hC := subset_swap_B B S P
        have hre := congr_arg Complex.re hC
        simp only [complex_re_sum, Complex.mul_re] at hre
        have hqre : ((q : ℂ) ^ (n - S.card)).re = (q : ℝ) ^ (n - S.card) := by norm_cast
        have hqim : ((q : ℂ) ^ (n - S.card)).im = 0 := by norm_cast
        rw [hqre, hqim, zero_mul, sub_zero, hScard] at hre
        exact hre
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, rainsA']
      field_simp [hK0]
    simp only [SL_B]
    have hpull : ∑ j ∈ Finset.range (n - s + 1), ((n - j).choose s : ℝ) *
        ((K : ℝ)⁻¹ * ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opWt α = j),
          (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace.re) =
        (K : ℝ)⁻¹ * ∑ j ∈ Finset.range (n - s + 1), ((n - j).choose s : ℝ) *
          ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opWt α = j),
            (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace.re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, ← hsumB, hswapB]
    field_simp [hK0]
  -- Part 2: ∑_{j=0}^s C(n-j, n-s) A_j(P) = q^s * rainsA' K P s
  have hRHS : ∑ j ∈ Finset.range (s + 1), ((n - j).choose (n - s) : ℝ) * SL_A B K P j =
      (q : ℝ) ^ s * rainsA' K P s := by
    have hsumA : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ S),
          normSqC (tensorOp B α * P).trace =
        ∑ j ∈ Finset.range (s + 1), ((n - j).choose (n - s) : ℝ) *
          ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opWt α = j),
            normSqC (tensorOp B α * P).trace := by
      trans ∑ α : BasisIdx n q,
          (((Finset.univ.powersetCard s).filter (fun S => opSupp α ⊆ S)).card : ℝ) *
            normSqC (tensorOp B α * P).trace
      · simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      · have hcnt : ∀ α : BasisIdx n q,
            ((Finset.univ.powersetCard s).filter (fun S => opSupp α ⊆ S)).card =
            if opWt α ≤ s then (n - opWt α).choose (n - s) else 0 := by
          intro α
          by_cases hle : opWt α ≤ s
          · rw [if_pos hle]
            -- Biject {S | |S| = s, opSupp α ⊆ S} with (opSupp α)ᶜ.powersetCard (s - opWt α)
            have hbij : ((Finset.univ.powersetCard s).filter (fun S => opSupp α ⊆ S)).card =
                ((opSupp α)ᶜ.powersetCard (s - opWt α)).card := by
              refine Finset.card_bij (fun S _ => S \ opSupp α) ?_ ?_ ?_
              · intro S hS
                rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
                rw [Finset.mem_powersetCard]
                exact ⟨fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2,
                  by rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]; rfl⟩
              · intro S₁ hS₁ S₂ hS₂ heq
                rw [Finset.mem_filter] at hS₁ hS₂
                rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
              · intro T hT
                rw [Finset.mem_powersetCard] at hT
                have hdisj : Disjoint T (opSupp α) := by
                  rw [Finset.disjoint_left]; intro i hi; exact Finset.mem_compl.mp (hT.1 hi)
                refine ⟨T ∪ opSupp α, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                  ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hT.2]; dsimp [opWt] at hle ⊢; omega⟩,
                  Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
            rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
            show (n - opWt α).choose (s - opWt α) = (n - opWt α).choose (n - s)
            have hsub : n - opWt α - (s - opWt α) = n - s := by omega
            rw [← Nat.choose_symm (by omega : s - opWt α ≤ n - opWt α), hsub]
          · rw [if_neg hle, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro S hS hsub
            have hcard := Finset.card_le_card hsub
            rw [(Finset.mem_powersetCard.mp hS).2] at hcard
            exact hle hcard
        simp_rw [hcnt]
        have hpart : ∀ f : BasisIdx n q → ℝ,
            ∑ α : BasisIdx n q, (if opWt α ≤ s then f α else 0) =
            ∑ j ∈ Finset.range (s + 1), ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opWt α = j), f α := by
          intro f
          rw [← Finset.sum_biUnion]
          · rw [← Finset.sum_filter]; congr 1; ext α; simp [Finset.mem_biUnion]
          · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro α h1 h2
            simp only [Finset.mem_filter] at h1 h2; exact hij (h1.2.symm.trans h2.2)
        have hrew : ∀ α : BasisIdx n q,
            ((if opWt α ≤ s then (n - opWt α).choose (n - s) else 0 : ℕ) : ℝ) *
              normSqC (tensorOp B α * P).trace =
            if opWt α ≤ s then
              ((n - opWt α).choose (n - s) : ℝ) * normSqC (tensorOp B α * P).trace
            else 0 := fun α => by split_ifs <;> simp
        simp_rw [hrew, hpart]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα => ?_
        rw [(Finset.mem_filter.mp hα).2]
    have hswapA : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ S),
          normSqC (tensorOp B α * P).trace =
        (q : ℝ) ^ s * (K : ℝ) ^ 2 * rainsA' K P s := by
      have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ S),
            normSqC (tensorOp B α * P).trace =
          (q : ℝ) ^ s * ((partialTrace Sᶜ P * partialTrace Sᶜ P).trace).re := by
        intro S hS
        rw [subset_swap_A B S P hH, (Finset.mem_powersetCard.mp hS).2]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, rainsA']
      field_simp [hK0]
    simp only [SL_A]
    have hpull : ∑ j ∈ Finset.range (s + 1), ((n - j).choose (n - s) : ℝ) *
        (((K : ℝ) ^ 2)⁻¹ * ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opWt α = j),
          normSqC (tensorOp B α * P).trace) =
        ((K : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range (s + 1), ((n - j).choose (n - s) : ℝ) *
          ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opWt α = j),
            normSqC (tensorOp B α * P).trace := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, ← hsumA, hswapA]
    field_simp [hK0]
  rw [hLHS, hRHS]
  have hpow : (q : ℝ) ^ (n : ℤ) / (q : ℝ) ^ (2 * s) * (q : ℝ) ^ s = (q : ℝ) ^ (n - s) := by
    rw [zpow_natCast]
    have h2s : (q : ℝ) ^ (2 * s) = (q : ℝ) ^ s * (q : ℝ) ^ s := by rw [← pow_add, two_mul]
    have hns : (q : ℝ) ^ n = (q : ℝ) ^ (n - s) * (q : ℝ) ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    rw [h2s, hns]; field_simp [pow_ne_zero s hq0]
  calc (K : ℝ) * (q : ℝ) ^ (n - s) * rainsA' K P s
      = (K : ℝ) * ((q : ℝ) ^ (n : ℤ) / (q : ℝ) ^ (2 * s) * (q : ℝ) ^ s) * rainsA' K P s := by rw [hpow]
    _ = (K : ℝ) * (q : ℝ) ^ (n : ℤ) / (q : ℝ) ^ (2 * s) * ((q : ℝ) ^ s * rainsA' K P s) := by ring

/-! ### Part 4: QMDS Code Definition and Lemma 1 (`lem:qmds_basics`) -/

/-- An `((n, q^{n - 2d + 2}, d))_q` quantum MDS code projector `P` on `(ℂ^q)^{⊗ n}`. -/
structure IsQMDSCode (n q d : ℕ) (B : UnitaryErrorBasis q) (P : Op n q) : Prop where
  hd : 1 ≤ d
  hn : 2 * d - 2 ≤ n
  herm : Pᴴ = P
  idem : P * P = P
  trace_eq : P.trace = ((q ^ (n + 2 - 2 * d) : ℕ) : ℂ)
  kl : ∀ α : BasisIdx n q, opWt α ≤ d - 1 → ∃ c : ℂ, P * tensorOp B α * P = c • P
  pure_ame : n = 2 * d - 2 → ∀ α : BasisIdx n q, 1 ≤ opWt α → opWt α ≤ d - 1 →
    (tensorOp B α * P).trace = 0

/-- Code dimension `K = q^{n + 2 - 2d}` of a QMDS code. -/
def qmdsK (n q d : ℕ) : ℕ := q ^ (n + 2 - 2 * d)

/-- Complement distance parameter `m_C = n - d + 1`. -/
def qmdsMc (n d : ℕ) : ℕ := n - d + 1

lemma qmdsK_pos {n q d : ℕ} (hq : 2 ≤ q) : 0 < qmdsK n q d :=
  pow_pos (by omega) _

lemma SL_A_zero_of_proj {n q : ℕ} (B : UnitaryErrorBasis q) (K : ℕ) (hK : 0 < K)
    (P : Op n q) (htr : P.trace = (K : ℂ)) :
    SL_A B K P 0 = 1 := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  simp only [SL_A]
  let α0 : BasisIdx n q := fun _ => ⟨0, by nlinarith [B.hq]⟩
  have hfilt : Finset.univ.filter (fun α : BasisIdx n q => opWt α = 0) = {α0} := by
    ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, opWt,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff, opSupp]
    constructor
    · intro h; ext i; exact by_contra fun hne => h True.intro hne
    · rintro rfl i _; simp [α0]
  rw [hfilt, Finset.sum_singleton, tensorOp_zero, one_mul, htr]
  simp only [normSqC, Complex.star_def, Complex.conj_natCast, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  field_simp [hK0]

lemma SL_B_zero_of_proj {n q : ℕ} (B : UnitaryErrorBasis q) (K : ℕ) (hK : 0 < K)
    (P : Op n q) (hidem : P * P = P) (htr : P.trace = (K : ℂ)) :
    SL_B B K P 0 = 1 := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  simp only [SL_B]
  let α0 : BasisIdx n q := fun _ => ⟨0, by nlinarith [B.hq]⟩
  have hfilt : Finset.univ.filter (fun α : BasisIdx n q => opWt α = 0) = {α0} := by
    ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, opWt,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff, opSupp]
    constructor
    · intro h; ext i; exact by_contra fun hne => h True.intro hne
    · rintro rfl i _; simp [α0]
  rw [hfilt, Finset.sum_singleton, tensorOp_zero]
  simp [hidem, htr, hK0]

/-- Pascal's triangle strict unimodality helper for Lemma 1(a):
if `1 ≤ j ≤ d - 1` and `d - 1 < m_C` and `m_C + (d - 1) = n`, then `C(n - j, m_C) < C(n - j, d - 1)`. -/
lemma choose_lt_choose_of_qmds {n d j : ℕ} (hd : 1 ≤ d) (hgt : 2 * d - 2 < n)
    (hj1 : 1 ≤ j) (hj2 : j ≤ d - 1) :
    (n - j).choose (n - d + 1) < (n - j).choose (d - 1) := by
  set N := n - j
  set a := d - 1
  set b := n - d + 1
  have hab : a < b := by omega
  have hsum : N < a + b := by omega
  have hbN : b ≤ N := by omega
  rw [← Nat.choose_symm hbN]
  set a' := min a (N - a)
  have ha'_eq : N.choose a = N.choose a' := by
    by_cases hle : a ≤ N - a
    · simp [a', Nat.min_eq_left hle]
    · simp only [a', Nat.min_eq_right (by omega : N - a ≤ a)]
      exact (Nat.choose_symm (by omega : a ≤ N)).symm
  rw [ha'_eq]
  have hlt_a' : N - b < a' := by simp only [a']; omega
  have h2a' : 2 * a' ≤ N := by simp only [a']; omega
  have hstep : ∀ k : ℕ, k + (k + 1) < N → N.choose k < N.choose (k + 1) := by
    intro k hk
    have hmul : N.choose k * (N - k) = N.choose (k + 1) * (k + 1) := by
      have := Nat.choose_succ_right_eq N k
      linarith
    have hpos : 0 < N.choose k := Nat.choose_pos (by omega)
    have hlt : k + 1 < N - k := by omega
    nlinarith
  have hmono : ∀ m : ℕ, ∀ k : ℕ, k + m ≤ a' → N.choose k < N.choose (k + m) ∨ m = 0 := by
    intro m
    induction m with
    | zero => intro _ _; exact Or.inr rfl
    | succ m ih =>
      intro k h1
      left
      by_cases hm : m = 0
      · subst hm; simpa using hstep k (by omega)
      · have hlt1 : N.choose k < N.choose (k + m) := (ih k (by omega)).resolve_right hm
        have hlt2 : N.choose (k + m) < N.choose (k + m + 1) := hstep (k + m) (by omega)
        exact hlt1.trans hlt2
  have h := (hmono (a' - (N - b)) (N - b) (by omega)).resolve_right (by omega)
  rwa [show N - b + (a' - (N - b)) = a' by omega] at h

/-- **Lemma 1(a) (`lem:qmds_basics`)**: Every QMDS code is pure:
`A_j(P) = 0` for `1 ≤ j ≤ m_C` and `B_j(P) = 0` for `1 ≤ j ≤ d - 1`. -/
theorem qmds_purity {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op n q}
    (hP : IsQMDSCode n q d B P) :
    (∀ j, 1 ≤ j → j ≤ qmdsMc n d → SL_A B (qmdsK n q d) P j = 0) ∧
    (∀ j, 1 ≤ j → j ≤ d - 1 → SL_B B (qmdsK n q d) P j = 0) := by
  have hKpos : 0 < qmdsK n q d := qmdsK_pos B.hq
  have hK0 : (qmdsK n q d : ℝ) ≠ 0 := by positivity
  -- First show B_j = A_j for all j ≤ d - 1 from Knill-Laflamme P E_α P = c_α P!
  have hBA : ∀ j, j ≤ d - 1 → SL_B B (qmdsK n q d) P j = SL_A B (qmdsK n q d) P j := by
    intro j hj
    simp only [SL_B, SL_A]
    have hterm : ∀ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opWt α = j),
        (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace.re =
        (qmdsK n q d : ℝ)⁻¹ * normSqC (tensorOp B α * P).trace := by
      intro α hα
      have hwt : opWt α ≤ d - 1 := by rw [(Finset.mem_filter.mp hα).2]; exact hj
      obtain ⟨c, hc⟩ := hP.kl α hwt
      -- Tr(E_α P) = Tr(P E_α P) = c * K
      have htr1 : (tensorOp B α * P).trace = c * (qmdsK n q d : ℂ) := by
        calc (tensorOp B α * P).trace = (tensorOp B α * (P * P)).trace := by rw [hP.idem]
          _ = (P * tensorOp B α * P).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
          _ = (c • P).trace := by rw [hc]
          _ = c * (qmdsK n q d : ℂ) := by rw [Matrix.trace_smul, hP.trace_eq]; rfl
      -- Tr(E_α P E_αᴴ P) = Tr((P E_α P)ᴴ (P E_α P)) = |c|² * K!
      have htr2 : (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace = c * star c * (qmdsK n q d : ℂ) := by
        have hch : (P * tensorOp B α * P)ᴴ = star c • P := by
          rw [hc, Matrix.conjTranspose_smul, hP.herm]
        rw [trace_EPEhP_eq_normSq hP.herm hP.idem, hch, hc, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, hP.idem, Matrix.trace_smul, hP.trace_eq, smul_eq_mul, mul_comm (star c) c]; rfl
      rw [htr1, htr2]
      simp only [normSqC, star_mul', Complex.star_def, Complex.conj_natCast, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.natCast_re, Complex.natCast_im]
      field_simp [hK0]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    field_simp [hK0]
  -- Now split: K = 1 (n = 2d - 2) vs K > 1 (n > 2d - 2)
  by_cases hame : n = 2 * d - 2
  · -- Pure AME case: if d = 1 then n = 0 so no weight ≥ 1 operators exist; if d ≥ 2 then m_C = d - 1!
    have hA0 : ∀ j, 1 ≤ j → j ≤ qmdsMc n d → SL_A B (qmdsK n q d) P j = 0 := by
      intro j hj1 hj2
      by_cases hd1 : d = 1
      · have hn0 : n = 0 := by omega
        simp only [SL_A]
        have hemp : Finset.univ.filter (fun α : BasisIdx n q => opWt α = j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro α _
          have hle : opWt α ≤ n := by simpa [opWt] using Finset.card_le_univ (opSupp α)
          omega
        rw [hemp, Finset.sum_empty, mul_zero]
      · have hjd : j ≤ d - 1 := by dsimp [qmdsMc] at hj2; have := hP.hd; omega
        simp only [SL_A]
        have hsum : ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opWt α = j),
            normSqC (tensorOp B α * P).trace = 0 := by
          refine Finset.sum_eq_zero fun α hα => ?_
          have hwt : opWt α = j := (Finset.mem_filter.mp hα).2
          rw [hP.pure_ame hame α (by omega) (by omega), normSqC_eq_zero_iff]
        rw [hsum, mul_zero]
    exact ⟨hA0, fun j hj1 hj2 => by rw [hBA j hj2]; exact hA0 j hj1 (by dsimp [qmdsMc]; have := hP.hd; have := hP.hn; omega)⟩
  · -- K > 1 (n > 2d - 2): apply quantum_macwilliams at s = m_C = n - d + 1!
    have hgt : 2 * d - 2 < n := by have := hP.hn; omega
    have hmc_le : qmdsMc n d ≤ n := by dsimp [qmdsMc]; have := hP.hd; omega
    have hmw := quantum_macwilliams B (qmdsK n q d) hKpos P hP.herm (qmdsMc n d) hmc_le
    -- K * q^n / q^{2 m_C} = q^{n + 2 - 2d + n - 2(n - d + 1)} = q^0 = 1!
    have hfac : (qmdsK n q d : ℝ) * (q : ℝ) ^ (n : ℤ) / (q : ℝ) ^ (2 * qmdsMc n d) = 1 := by
      have hq0 : (q : ℝ) ≠ 0 := by have := B.hq; positivity
      simp only [qmdsK, qmdsMc, zpow_natCast, Nat.cast_pow]
      rw [← pow_add]
      have hexp : n + 2 - 2 * d + n = 2 * (n - d + 1) := by have := hP.hn; have := hP.hd; omega
      rw [hexp, div_self (pow_ne_zero _ hq0)]
    rw [hfac, one_mul] at hmw
    -- Note n - m_C = d - 1, so LHS sums j ∈ range d, RHS sums j ∈ range (m_C + 1)
    have hns : n - qmdsMc n d = d - 1 := by dsimp [qmdsMc]; have := hP.hd; omega
    rw [hns] at hmw
    -- Replace B_j by A_j on LHS (since j ≤ d - 1)
    have hLHS_eq : ∑ j ∈ Finset.range (d - 1 + 1), ((n - j).choose (qmdsMc n d) : ℝ) * SL_B B (qmdsK n q d) P j =
        ∑ j ∈ Finset.range (d - 1 + 1), ((n - j).choose (qmdsMc n d) : ℝ) * SL_A B (qmdsK n q d) P j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hBA j (by rw [Finset.mem_range] at hj; omega)]
    rw [hLHS_eq] at hmw
    -- Split RHS = ∑_{j=0}^{d-1} + ∑_{j=d}^{m_C}
    have hd_le_mc : d - 1 + 1 ≤ qmdsMc n d + 1 := by dsimp [qmdsMc]; omega
    have hdiff : ∑ j ∈ Finset.range (d - 1 + 1),
          (((n - j).choose (d - 1) : ℝ) - ((n - j).choose (qmdsMc n d) : ℝ)) * SL_A B (qmdsK n q d) P j +
        ∑ j ∈ Finset.Ico (d - 1 + 1) (qmdsMc n d + 1),
          ((n - j).choose (d - 1) : ℝ) * SL_A B (qmdsK n q d) P j = 0 := by
      have hsplit : ∑ j ∈ Finset.range (qmdsMc n d + 1),
            ((n - j).choose (d - 1) : ℝ) * SL_A B (qmdsK n q d) P j =
          (∑ j ∈ Finset.range (d - 1 + 1),
            ((n - j).choose (d - 1) : ℝ) * SL_A B (qmdsK n q d) P j) +
          (∑ j ∈ Finset.Ico (d - 1 + 1) (qmdsMc n d + 1),
            ((n - j).choose (d - 1) : ℝ) * SL_A B (qmdsK n q d) P j) := by
        rw [Finset.sum_range_add_sum_Ico _ hd_le_mc]
      rw [hsplit] at hmw
      have hsub : ∑ j ∈ Finset.range (d - 1 + 1),
            (((n - j).choose (d - 1) : ℝ) - ((n - j).choose (qmdsMc n d) : ℝ)) * SL_A B (qmdsK n q d) P j =
          (∑ j ∈ Finset.range (d - 1 + 1), ((n - j).choose (d - 1) : ℝ) * SL_A B (qmdsK n q d) P j) -
          (∑ j ∈ Finset.range (d - 1 + 1), ((n - j).choose (qmdsMc n d) : ℝ) * SL_A B (qmdsK n q d) P j) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    -- Every term in both sums is ≥ 0! (At j = 0, C(n, d-1) = C(n, m_C) so coeff = 0;
    -- for 1 ≤ j ≤ d-1, coeff > 0 strictly; for d ≤ j ≤ m_C, C(n-j, d-1) > 0 strictly!)
    have hnn1 : ∀ j ∈ Finset.range (d - 1 + 1),
        0 ≤ (((n - j).choose (d - 1) : ℝ) - ((n - j).choose (qmdsMc n d) : ℝ)) * SL_A B (qmdsK n q d) P j := by
      intro j hj
      rw [Finset.mem_range] at hj
      apply mul_nonneg _ (SL_A_nonneg B (qmdsK n q d) P j)
      by_cases hj0 : j = 0
      · subst hj0
        have hsym : n.choose (qmdsMc n d) = n.choose (d - 1) := by
          rw [← Nat.choose_symm hmc_le, hns]
        simp [hsym]
      · have hlt := choose_lt_choose_of_qmds (j := j) hP.hd hgt (by omega) (by omega)
        have hltR : ((n - j).choose (qmdsMc n d) : ℝ) < ((n - j).choose (d - 1) : ℝ) := by
          exact_mod_cast hlt
        linarith
    have hnn2 : ∀ j ∈ Finset.Ico (d - 1 + 1) (qmdsMc n d + 1),
        0 ≤ ((n - j).choose (d - 1) : ℝ) * SL_A B (qmdsK n q d) P j := by
      intro j _
      exact mul_nonneg (Nat.cast_nonneg _) (SL_A_nonneg B (qmdsK n q d) P j)
    have hsum1_nn : 0 ≤ ∑ j ∈ Finset.range (d - 1 + 1),
        (((n - j).choose (d - 1) : ℝ) - ((n - j).choose (qmdsMc n d) : ℝ)) * SL_A B (qmdsK n q d) P j :=
      Finset.sum_nonneg hnn1
    have hsum2_nn : 0 ≤ ∑ j ∈ Finset.Ico (d - 1 + 1) (qmdsMc n d + 1),
        ((n - j).choose (d - 1) : ℝ) * SL_A B (qmdsK n q d) P j :=
      Finset.sum_nonneg hnn2
    have hsum1_zero : ∑ j ∈ Finset.range (d - 1 + 1),
        (((n - j).choose (d - 1) : ℝ) - ((n - j).choose (qmdsMc n d) : ℝ)) * SL_A B (qmdsK n q d) P j = 0 := by
      linarith
    have hsum2_zero : ∑ j ∈ Finset.Ico (d - 1 + 1) (qmdsMc n d + 1),
        ((n - j).choose (d - 1) : ℝ) * SL_A B (qmdsK n q d) P j = 0 := by
      linarith
    have hA0 : ∀ j, 1 ≤ j → j ≤ qmdsMc n d → SL_A B (qmdsK n q d) P j = 0 := by
      intro j hj1 hj2
      by_cases hjd : j ≤ d - 1
      · have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn1).mp hsum1_zero j
          (Finset.mem_range.mpr (by omega))
        have hlt := choose_lt_choose_of_qmds hP.hd hgt hj1 hjd
        have hpos : (0 : ℝ) < ((n - j).choose (d - 1) : ℝ) - ((n - j).choose (qmdsMc n d) : ℝ) := by
          have : ((n - j).choose (qmdsMc n d) : ℝ) < ((n - j).choose (d - 1) : ℝ) := by exact_mod_cast hlt
          linarith
        exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hpos)
      · have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp hsum2_zero j
          (Finset.mem_Ico.mpr ⟨by have := hP.hd; omega, by omega⟩)
        have hpos : (0 : ℝ) < ((n - j).choose (d - 1) : ℝ) := by
          exact_mod_cast Nat.choose_pos (by dsimp [qmdsMc] at hj2; have := hP.hd; omega : d - 1 ≤ n - j)
        exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hpos)
    exact ⟨hA0, fun j hj1 hj2 => by rw [hBA j hj2]; exact hA0 j hj1 (by dsimp [qmdsMc]; have := hP.hd; have := hP.hn; omega)⟩

/-- Helper: trace of `partialTrace Z P` equals `P.trace`. -/
lemma trace_partialTrace {n q : ℕ} (Z : Finset (Fin n)) (P : Op n q) :
    (partialTrace Z P).trace = P.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTrace, Matrix.of_apply]
  let eG : (SubConfig Zᶜ q × SubConfig Z q) ≃ QConfig n q :=
    { toFun := fun p => glueConfig Z p.2 p.1
      invFun := fun x => (fun i => x i.1, fun i => x i.1)
      left_inv := fun ⟨xC, z⟩ => by
        ext i
        · simp [glueConfig, Finset.mem_compl.mp i.2]
        · simp [glueConfig, i.2]
      right_inv := fun x => by
        ext i; by_cases hi : i ∈ Z <;> simp [glueConfig, hi] }
  trans ∑ p : SubConfig Zᶜ q × SubConfig Z q, P (eG p) (eG p)
  · exact (Fintype.sum_prod_type (fun p : SubConfig Zᶜ q × SubConfig Z q => P (eG p) (eG p))).symm
  · exact Equiv.sum_comp eG (fun x => P x x)

lemma partialTrace_herm {n q : ℕ} (Z : Finset (Fin n)) (P : Op n q) (hH : Pᴴ = P) :
    (partialTrace Z P)ᴴ = partialTrace Z P := by
  ext x y
  simp only [Matrix.conjTranspose_apply, partialTrace, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have := congr_fun (congr_fun hH (glueConfig Z z x)) (glueConfig Z z y)
  simpa [Matrix.conjTranspose_apply] using this

/-- **Lemma 1(b) (flat marginals, first part)**:
For `|S| ≤ m_C`, `Tr_{Sᶜ}(P) = (K / q^{|S|}) I_S`. -/
theorem qmds_flat_marginal {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op n q}
    (hP : IsQMDSCode n q d B P) (S : Finset (Fin n)) (hS : S.card ≤ qmdsMc n d) :
    partialTrace Sᶜ P = (((qmdsK n q d : ℂ) / (q : ℂ) ^ S.card)) • 1 := by
  have hKpos : 0 < qmdsK n q d := qmdsK_pos B.hq
  have hq0 : (q : ℝ) ≠ 0 := by have := B.hq; positivity
  have hq0C : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  -- From purity, all α with 1 ≤ opWt α ≤ |S| have Tr(E_α P) = 0, so subset_swap_A gives Tr((Tr_{Sᶜ} P)²) = K² / q^{|S|}!
  have hpur := (qmds_purity hP).1
  have hswap := subset_swap_A B S P hP.herm
  have hLHS : ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ S),
      normSqC (tensorOp B α * P).trace = (qmdsK n q d : ℝ) ^ 2 := by
    let α0 : BasisIdx n q := fun _ => ⟨0, by nlinarith [B.hq]⟩
    have hα0_mem : α0 ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ S) := by
      simp [opSupp, α0]
    rw [Finset.sum_eq_single α0]
    · rw [tensorOp_zero, one_mul, hP.trace_eq]
      simp only [normSqC, qmdsK, Complex.star_def, Complex.conj_natCast, Complex.mul_re,
        Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, sq]
    · intro α hα hne
      have hwt_pos : 1 ≤ opWt α := by
        have : opSupp α ≠ ∅ := by
          intro hemp; apply hne; ext i
          have : i ∉ opSupp α := hemp ▸ Finset.notMem_empty i
          simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
          exact this
        exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr this)
      have hwt_le : opWt α ≤ qmdsMc n d :=
        (Finset.card_le_card (Finset.mem_filter.mp hα).2).trans hS
      have hAj := hpur (opWt α) hwt_pos hwt_le
      simp only [SL_A] at hAj
      have hsum0 : ∑ β ∈ Finset.univ.filter (fun β : BasisIdx n q => opWt β = opWt α),
          normSqC (tensorOp B β * P).trace = 0 :=
        (mul_eq_zero.mp hAj).resolve_left (by positivity)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun β _ => normSqC_nonneg _)).mp hsum0 α
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    · intro h; exact absurd hα0_mem h
  rw [hLHS] at hswap
  -- Let M = partialTrace Sᶜ P, c = K / q^|S|. Compute Tr((M - c I)ᴴ (M - c I)) = Tr(M²) - 2 c Tr(M) + c² q^|S| = 0!
  let M := partialTrace Sᶜ P
  let c : ℂ := (qmdsK n q d : ℂ) / (q : ℂ) ^ S.card
  have hMH : Mᴴ = M := partialTrace_herm Sᶜ P hP.herm
  have hMtr : M.trace = (qmdsK n q d : ℂ) := by
    rw [trace_partialTrace, hP.trace_eq]; rfl
  have hcard : Fintype.card (SubConfig Sᶜᶜ q) = q ^ S.card := by
    simp [SubConfig, Fintype.card_pi]
  have htr_diff : ((M - c • 1)ᴴ * (M - c • 1)).trace.re = 0 := by
    have hD : (M - c • 1)ᴴ * (M - c • 1) = M * M - (2 * c) • M + (c * c) • 1 := by
      have hcstar : star c = c := by
        simp only [c, star_div₀, Complex.star_def, Complex.conj_natCast, map_pow]
      rw [Matrix.conjTranspose_sub, hMH, Matrix.conjTranspose_smul, hcstar, Matrix.conjTranspose_one]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hD, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hMtr,
      Matrix.trace_one, hcard]
    simp only [Complex.add_re, Complex.sub_re, smul_eq_mul]
    have hM2re : (M * M).trace.re = (qmdsK n q d : ℝ) ^ 2 / (q : ℝ) ^ S.card := by
      have hqpow : (q : ℝ) ^ S.card ≠ 0 := pow_ne_zero _ hq0
      field_simp [hqpow]; linarith
    have hcre : c.re = (qmdsK n q d : ℝ) / (q : ℝ) ^ S.card := by
      have hc' : c = ((qmdsK n q d : ℝ) / (q : ℝ) ^ S.card : ℝ) := by simp [c]
      rw [hc', Complex.ofReal_re]
    have hcim : c.im = 0 := by
      have hc' : c = ((qmdsK n q d : ℝ) / (q : ℝ) ^ S.card : ℝ) := by simp [c]
      rw [hc', Complex.ofReal_im]
    have hqre : ((q ^ S.card : ℕ) : ℂ).re = (q : ℝ) ^ S.card := by norm_cast
    have hqim : ((q ^ S.card : ℕ) : ℂ).im = 0 := by norm_cast
    rw [hM2re]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.re_ofNat, Complex.im_ofNat, hcre, hcim, mul_zero, sub_zero]
    have hqpow : (q : ℝ) ^ S.card ≠ 0 := pow_ne_zero _ hq0
    push_cast; field_simp [hqpow]; ring
  -- Since ((Aᴴ * A).trace).re = ∑ i j, |A i j|² = 0, every entry A i j = 0!
  have hzero : M - c • 1 = 0 := by
    have hsum : ∑ i : SubConfig Sᶜᶜ q, ∑ j : SubConfig Sᶜᶜ q, normSqC ((M - c • 1) i j) = 0 := by
      rw [← htr_diff]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        complex_re_sum, normSqC]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => normSqC_nonneg _)).mp hsum i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => normSqC_nonneg _)).mp h1 j (Finset.mem_univ j)
    exact (normSqC_eq_zero_iff _).mp h2
  exact sub_eq_zero.mp hzero

set_option maxHeartbeats 800000 in
/-- **Lemma 1(b) (lifted projectors & trace, second part)**:
For `|Z| ≤ d - 1`, `Π_Z := liftedReduced Z P = ∑_{supp(α) ⊆ Z} E_α P E_αᴴ` is an orthogonal
projector (`Π_Zᴴ = Π_Z`, `Π_Z * Π_Z = Π_Z`) of trace `K Q^{|Z|}`. -/
theorem qmds_twirl_proj {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op n q}
    (hP : IsQMDSCode n q d B P) (Z : Finset (Fin n)) (hZ : Z.card ≤ d - 1) :
    (liftedReduced Z P)ᴴ = liftedReduced Z P ∧
    liftedReduced Z P * liftedReduced Z P = liftedReduced Z P ∧
    (liftedReduced Z P).trace = ((qmdsK n q d * (q * q) ^ Z.card : ℕ) : ℂ) := by
  -- From purity, B_j = 0 for 1 ≤ j ≤ d - 1, so for α ≠ β with supp(α), supp(β) ⊆ Z,
  -- (E_α P E_αᴴ) * (E_β P E_βᴴ) = 0!
  have hB0 := (qmds_purity hP).2
  have horth : ∀ α β : BasisIdx n q, opSupp α ⊆ Z → opSupp β ⊆ Z → α ≠ β →
      (tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B β * P * (tensorOp B β)ᴴ) = 0 := by
    intro α β hα hβ hne
    -- Suffices to show P * (E_αᴴ * E_β) * P = 0!
    -- Even better: Tr((E_α P E_αᴴ)(E_β P E_βᴴ)) = Tr(P (E_αᴴ E_β) P (E_αᴴ E_β)ᴴ)
    -- Wait: E_αᴴ E_β is a linear combination of E_γ with supp(γ) ⊆ Z, and Tr(E_αᴴ E_β) = 0!
    -- Simpler direct proof: from subset_swap_B at S = Zᶜ, ∑_{supp(γ) ⊆ Z} Tr(E_γ P E_γᴴ P) = q^{|Z|} Tr((Tr_Z P)²) = K!
    -- Wait: we only need P * E_γ * P = 0 for 1 ≤ opWt γ ≤ d - 1, and express E_αᴴ E_β in the tensor basis!
    have hPEγP : ∀ γ : BasisIdx n q, 1 ≤ opWt γ → opWt γ ≤ d - 1 →
        P * tensorOp B γ * P = 0 := by
      intro γ h1 h2
      obtain ⟨c, hc⟩ := hP.kl γ h2
      have hBγ : (tensorOp B γ * P * (tensorOp B γ)ᴴ * P).trace.re = 0 := by
        have hBj := hB0 (opWt γ) h1 h2
        simp only [SL_B] at hBj
        have hK0 : (qmdsK n q d : ℝ) ≠ 0 := by have := qmdsK_pos (n := n) (d := d) B.hq; positivity
        have hsum0 : ∑ δ ∈ Finset.univ.filter (fun δ : BasisIdx n q => opWt δ = opWt γ),
            (tensorOp B δ * P * (tensorOp B δ)ᴴ * P).trace.re = 0 :=
          (mul_eq_zero.mp hBj).resolve_left (inv_ne_zero hK0)
        have hnn : ∀ δ ∈ Finset.univ.filter (fun δ : BasisIdx n q => opWt δ = opWt γ),
            0 ≤ (tensorOp B δ * P * (tensorOp B δ)ᴴ * P).trace.re := fun δ _ =>
          trace_EPEhP_re_nonneg hP.herm hP.idem
        exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 γ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      -- From hc: (E_γ P E_γᴴ P).trace = |c|² * K, so |c|² * K = 0 => c = 0!
      have htr2 : (tensorOp B γ * P * (tensorOp B γ)ᴴ * P).trace = c * star c * (qmdsK n q d : ℂ) := by
        have hch : (P * tensorOp B γ * P)ᴴ = star c • P := by
          rw [hc, Matrix.conjTranspose_smul, hP.herm]
        rw [trace_EPEhP_eq_normSq hP.herm hP.idem, hch, hc, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, hP.idem, Matrix.trace_smul, hP.trace_eq, smul_eq_mul, mul_comm (star c) c]; rfl
      rw [htr2] at hBγ
      have hc0 : c = 0 := by
        have hKpos : (0 : ℝ) < qmdsK n q d := by exact_mod_cast qmdsK_pos B.hq
        have hre : normSqC c * (qmdsK n q d : ℝ) = 0 := by
          simpa [normSqC, Complex.mul_re, Complex.natCast_re, Complex.natCast_im] using hBγ
        exact (normSqC_eq_zero_iff c).mp ((mul_eq_zero.mp hre).resolve_right (ne_of_gt hKpos))
      rw [hc, hc0, zero_smul]
    -- Directly show P * ((E_α)ᴴ * E_β) * P = 0 by expanding in the unitary error basis!
    have hPmid : P * ((tensorOp B α)ᴴ * tensorOp B β) * P = 0 := by
      -- For each site i, (U_{α_i})ᴴ * U_{β_i} = q⁻¹ ∑_γ Tr(U_γᴴ (U_{α_i}ᴴ U_{β_i})) U_γ
      have hsite : ∀ (i : Fin n), (B.U (α i))ᴴ * B.U (β i) =
          ∑ γi : Fin (q * q), ((q : ℂ)⁻¹ * ((B.U γi)ᴴ * ((B.U (α i))ᴴ * B.U (β i))).trace) • B.U γi := by
        intro i
        have hq0 : (q : ℂ) ≠ 0 := by have := B.hq; exact_mod_cast (by omega : q ≠ 0)
        ext a b
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
          Matrix.mul_apply, Matrix.conjTranspose_apply]
        calc ∑ c : Fin q, star (B.U (α i) c a) * B.U (β i) c b
            = (q : ℂ)⁻¹ * ∑ c : Fin q, ∑ d : Fin q,
                (∑ r : Fin q, star (B.U (α i) r c) * B.U (β i) r d) *
                (if a = c ∧ b = d then (q : ℂ) else 0) := by
              have hinner : ∀ c : Fin q,
                  ∑ d : Fin q, (∑ r : Fin q, star (B.U (α i) r c) * B.U (β i) r d) *
                    (if a = c ∧ b = d then (q : ℂ) else 0) =
                  if a = c then (∑ r : Fin q, star (B.U (α i) r c) * B.U (β i) r b) * (q : ℂ) else 0 := by
                intro c
                by_cases hac : a = c
                · rw [if_pos hac, Finset.sum_eq_single b]
                  · simp [hac]
                  · intro d _ hdb; simp [Ne.symm hdb]
                  · intro h; exact absurd (Finset.mem_univ b) h
                · rw [if_neg hac]
                  refine Finset.sum_eq_zero fun d _ => by simp [hac]
              simp_rw [hinner]
              symm
              rw [Finset.sum_eq_single a]
              · simp only [ite_true]; field_simp [hq0]
              · intro c _ hca; simp [Ne.symm hca]
              · intro h; exact absurd (Finset.mem_univ a) h
          _ = (q : ℂ)⁻¹ * ∑ c : Fin q, ∑ d : Fin q,
                (∑ r : Fin q, star (B.U (α i) r c) * B.U (β i) r d) *
                (∑ γi : Fin (q * q), B.U γi a b * star (B.U γi c d)) := by
              simp_rw [ueb_swap_identity]
          _ = ∑ γi : Fin (q * q), (q : ℂ)⁻¹ *
                (∑ d : Fin q, ∑ c : Fin q, star (B.U γi c d) *
                  ∑ r : Fin q, star (B.U (α i) r c) * B.U (β i) r d) * B.U γi a b := by
              rw [Finset.mul_sum]
              -- Pull γi out
              trans ∑ c : Fin q, ∑ d : Fin q, ∑ γi : Fin (q * q),
                  (q : ℂ)⁻¹ * (star (B.U γi c d) * (∑ r : Fin q, star (B.U (α i) r c) * B.U (β i) r d)) * B.U γi a b
              · refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun d _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun γi _ => by ring
              · rw [Finset.sum_comm]
                trans ∑ d : Fin q, ∑ γi : Fin (q * q), ∑ c : Fin q,
                    (q : ℂ)⁻¹ * (star (B.U γi c d) * (∑ r : Fin q, star (B.U (α i) r c) * B.U (β i) r d)) * B.U γi a b
                · refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun γi _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun d _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
      have htr_prod : ∀ γ : BasisIdx n q,
          ((tensorOp B γ)ᴴ * ((tensorOp B α)ᴴ * tensorOp B β)).trace =
          ∏ i : Fin n, ((B.U (γ i))ᴴ * ((B.U (α i))ᴴ * B.U (β i))).trace := by
        intro γ
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          tensorOp, Matrix.of_apply, star_prod]
        have hinner : ∀ a : QConfig n q,
            ∑ b : QConfig n q, (∏ i : Fin n, star (B.U (γ i) (b i) (a i))) *
              ∑ c : QConfig n q, (∏ i : Fin n, star (B.U (α i) (c i) (b i))) *
                (∏ i : Fin n, B.U (β i) (c i) (a i)) =
            ∏ i : Fin n, ∑ bi : Fin q, star (B.U (γ i) bi (a i)) *
              ∑ ci : Fin q, star (B.U (α i) ci bi) * B.U (β i) ci (a i) := by
          intro a
          simp_rw [← Finset.prod_mul_distrib]
          have h1 : ∀ b : QConfig n q,
              ∑ c : QConfig n q, ∏ i : Fin n, star (B.U (α i) (c i) (b i)) * B.U (β i) (c i) (a i) =
              ∏ i : Fin n, ∑ ci : Fin q, star (B.U (α i) ci (b i)) * B.U (β i) ci (a i) := fun b =>
            (Fintype.prod_sum (fun (i : Fin n) (ci : Fin q) => star (B.U (α i) ci (b i)) * B.U (β i) ci (a i))).symm
          simp_rw [h1, ← Finset.prod_mul_distrib]
          exact (Fintype.prod_sum (fun (i : Fin n) (bi : Fin q) =>
            star (B.U (γ i) bi (a i)) * ∑ ci : Fin q, star (B.U (α i) ci bi) * B.U (β i) ci (a i))).symm
        simp_rw [hinner]
        exact (Fintype.prod_sum (fun (i : Fin n) (ai : Fin q) =>
          ∑ bi : Fin q, star (B.U (γ i) bi ai) * ∑ ci : Fin q, star (B.U (α i) ci bi) * B.U (β i) ci ai)).symm
      -- Tensor over all i : Fin n!
      have hfull : (tensorOp B α)ᴴ * tensorOp B β =
          ∑ γ : BasisIdx n q,
            (((q : ℂ) ^ n)⁻¹ * ((tensorOp B γ)ᴴ * ((tensorOp B α)ᴴ * tensorOp B β)).trace) • tensorOp B γ := by
        ext x y
        -- (E_αᴴ E_β) x y = ∏_i ((U_{α_i})ᴴ U_{β_i}) (x i) (y i)
        have hprod : ((tensorOp B α)ᴴ * tensorOp B β) x y =
            ∏ i : Fin n, ((B.U (α i))ᴴ * B.U (β i)) (x i) (y i) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorOp, Matrix.of_apply,
            star_prod, ← Finset.prod_mul_distrib]
          rw [← Fintype.prod_sum (fun (i : Fin n) (a : Fin q) => star (B.U (α i) a (x i)) * B.U (β i) a (y i))]
        rw [hprod]
        trans ∏ i : Fin n, ∑ γi : Fin (q * q),
            ((q : ℂ)⁻¹ * ((B.U γi)ᴴ * ((B.U (α i))ᴴ * B.U (β i))).trace) * B.U γi (x i) (y i)
        · refine Finset.prod_congr rfl fun i _ => ?_
          conv_lhs => rw [hsite i]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        · rw [Fintype.prod_sum (fun (i : Fin n) (γi : Fin (q * q)) =>
              ((q : ℂ)⁻¹ * ((B.U γi)ᴴ * ((B.U (α i))ᴴ * B.U (β i))).trace) * B.U γi (x i) (y i))]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← htr_prod γ,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]; rfl
      -- Show every γ with ¬(1 ≤ opWt γ ∧ opSupp γ ⊆ Z) has trace 0!
      have htr_zero : ∀ γ : BasisIdx n q, ¬(1 ≤ opWt γ ∧ opSupp γ ⊆ Z) →
          ((tensorOp B γ)ᴴ * ((tensorOp B α)ᴴ * tensorOp B β)).trace = 0 := by
        intro γ hnot
        rw [htr_prod γ]
        by_cases hwt0 : opWt γ = 0
        · have hex : ∃ i : Fin n, α i ≠ β i := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          obtain ⟨i, hi⟩ := hex
          have hγi : γ i = ⟨0, by nlinarith [B.hq]⟩ := by
            have hemp : opSupp γ = ∅ := Finset.card_eq_zero.mp hwt0
            have hni : i ∉ opSupp γ := hemp ▸ Finset.notMem_empty i
            simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni
            exact Fin.ext hni
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          rw [hγi, B.U_zero, Matrix.conjTranspose_one, Matrix.one_mul, B.ortho, if_neg hi]
        · have hnsub : ¬ opSupp γ ⊆ Z := fun hsub => hnot ⟨by omega, hsub⟩
          obtain ⟨i, hiγ, hiZ⟩ := Finset.not_subset.mp hnsub
          have hαi : α i = ⟨0, by nlinarith [B.hq]⟩ := by
            have : i ∉ opSupp α := fun h => hiZ (hα h)
            simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
            exact Fin.ext this
          have hβi : β i = ⟨0, by nlinarith [B.hq]⟩ := by
            have : i ∉ opSupp β := fun h => hiZ (hβ h)
            simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
            exact Fin.ext this
          have hγne : γ i ≠ ⟨0, by nlinarith [B.hq]⟩ := by
            intro heq
            have := (Finset.mem_filter.mp hiγ).2
            rw [heq] at this; exact this rfl
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          rw [hαi, hβi, B.U_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
          have h0 := B.ortho (γ i) ⟨0, by nlinarith [B.hq]⟩
          rw [B.U_zero, Matrix.mul_one, if_neg hγne] at h0
          exact h0
      -- Multiply P * ((E_αᴴ E_β) * P) = 0 directly from hfull!
      rw [hfull, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun γ _ => ?_
      by_cases hgood : 1 ≤ opWt γ ∧ opSupp γ ⊆ Z
      · rw [Matrix.mul_smul, Matrix.smul_mul, hPEγP γ hgood.1 ((Finset.card_le_card hgood.2).trans hZ),
          smul_zero]
      · rw [htr_zero γ hgood, mul_zero, zero_smul, Matrix.mul_zero, Matrix.zero_mul]
    have hreassoc : (tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B β * P * (tensorOp B β)ᴴ) =
        tensorOp B α * (P * ((tensorOp B α)ᴴ * tensorOp B β) * P) * (tensorOp B β)ᴴ := by
      have hm1 : tensorOp B α * P * (tensorOp B α)ᴴ * (tensorOp B β * P * (tensorOp B β)ᴴ) =
          tensorOp B α * (P * ((tensorOp B α)ᴴ * (tensorOp B β * P * (tensorOp B β)ᴴ))) := by
        rw [Matrix.mul_assoc (tensorOp B α) P (tensorOp B α)ᴴ,
            Matrix.mul_assoc (tensorOp B α) (P * (tensorOp B α)ᴴ) _,
            Matrix.mul_assoc P (tensorOp B α)ᴴ _]
      have hm2 : (tensorOp B α)ᴴ * (tensorOp B β * P * (tensorOp B β)ᴴ) =
          ((tensorOp B α)ᴴ * tensorOp B β * P) * (tensorOp B β)ᴴ := by
        rw [← Matrix.mul_assoc (tensorOp B α)ᴴ (tensorOp B β * P) (tensorOp B β)ᴴ,
            ← Matrix.mul_assoc (tensorOp B α)ᴴ (tensorOp B β) P]
      rw [hm1, hm2, ← Matrix.mul_assoc P ((tensorOp B α)ᴴ * tensorOp B β * P) (tensorOp B β)ᴴ,
          ← Matrix.mul_assoc P ((tensorOp B α)ᴴ * tensorOp B β) P,
          ← Matrix.mul_assoc (tensorOp B α) (P * ((tensorOp B α)ᴴ * tensorOp B β) * P) (tensorOp B β)ᴴ]
    rw [hreassoc, hPmid, Matrix.mul_zero, Matrix.zero_mul]
  -- Now prove Hermiticity, idempotence, and trace directly from subset_twirl_eq!
  rw [← subset_twirl_eq B Z P]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP.herm, Matrix.mul_assoc]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single α]
    · calc (tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B α * P * (tensorOp B α)ᴴ)
          = tensorOp B α * P * ((tensorOp B α)ᴴ * tensorOp B α) * P * (tensorOp B α)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = tensorOp B α * P * (tensorOp B α)ᴴ := by
            rw [tensorOp_unitary_left, Matrix.mul_one, Matrix.mul_assoc (tensorOp B α), hP.idem]
    · intro β hβ hne
      exact horth α β (Finset.mem_filter.mp hα).2 (Finset.mem_filter.mp hβ).2 hne.symm
    · intro h; exact absurd hα h
  · rw [Matrix.trace_sum]
    have hterm : ∀ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ Z),
        (tensorOp B α * P * (tensorOp B α)ᴴ).trace = (qmdsK n q d : ℂ) := by
      intro α _
      calc (tensorOp B α * P * (tensorOp B α)ᴴ).trace
          = ((tensorOp B α)ᴴ * (tensorOp B α * P)).trace := Matrix.trace_mul_comm _ _
        _ = (((tensorOp B α)ᴴ * tensorOp B α) * P).trace := by rw [Matrix.mul_assoc]
        _ = P.trace := by rw [tensorOp_unitary_left, Matrix.one_mul]
        _ = (qmdsK n q d : ℂ) := hP.trace_eq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ Z)).card = (q * q) ^ Z.card := by
      let eIdx : ({i : Fin n // i ∈ Z} → Fin (q * q)) ≃
          {α : BasisIdx n q // opSupp α ⊆ Z} :=
        { toFun := fun f => ⟨fun i => if h : i ∈ Z then f ⟨i, h⟩ else ⟨0, by nlinarith [B.hq]⟩, by
            intro i hi; simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            by_contra hni; simp [hni] at hi⟩
          invFun := fun α i => α.1 i.1
          left_inv := fun f => by ext i; simp [i.2]
          right_inv := fun α => by
            ext i; by_cases hi : i ∈ Z
            · simp [hi]
            · simp only [hi, ↓reduceDIte]
              have h0 : (α.1 i).1 = 0 := by
                by_contra hne; exact hi (α.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
              exact h0.symm }
      have h1 := Fintype.card_congr eIdx
      simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe] at h1
      rw [Fintype.card_subtype] at h1
      exact h1.symm
    rw [hcard]; push_cast; ring

/-- **Lemma 1(c) (part 1)**: `A'_s(P) = C(n, s) q^{-m_C + |s - m_C|}` for all `0 ≤ s ≤ n`. -/
theorem qmds_rainsA' {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op n q}
    (hP : IsQMDSCode n q d B P) (s : ℕ) (hs : s ≤ n) :
    rainsA' (qmdsK n q d) P s =
      (n.choose s : ℝ) * (q : ℝ) ^ (-(qmdsMc n d : ℤ) + |(s : ℤ) - (qmdsMc n d : ℤ)|) := by
  have hKpos : 0 < qmdsK n q d := qmdsK_pos B.hq
  have hK0 : (qmdsK n q d : ℝ) ≠ 0 := by positivity
  have hq0 : (q : ℝ) ≠ 0 := by have := B.hq; positivity
  simp only [rainsA']
  by_cases hle : s ≤ qmdsMc n d
  · -- For |S| = s ≤ m_C, Tr_{Sᶜ}(P) = (K / q^s) I_S, so Tr((Tr_{Sᶜ} P)²) = K² / q^s!
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ((partialTrace Sᶜ P * partialTrace Sᶜ P).trace).re = (qmdsK n q d : ℝ) ^ 2 / (q : ℝ) ^ s := by
      intro S hS
      have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
      rw [qmds_flat_marginal hP S (hScard ▸ hle), Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        smul_smul, Matrix.trace_smul, Matrix.trace_one]
      have hcard : Fintype.card (SubConfig Sᶜᶜ q) = q ^ s := by
        simp [SubConfig, Fintype.card_pi, hScard]
      rw [hcard, hScard]
      have hqpow : (q : ℂ) ^ s ≠ 0 := pow_ne_zero s (by exact_mod_cast hq0)
      have hcalc : ((qmdsK n q d : ℂ) / (q : ℂ) ^ s * ((qmdsK n q d : ℂ) / (q : ℂ) ^ s)) * (q ^ s : ℕ) =
          (((qmdsK n q d : ℝ) ^ 2 / (q : ℝ) ^ s : ℝ) : ℂ) := by
        push_cast; field_simp [hqpow]
      rw [smul_eq_mul, hcalc, Complex.ofReal_re]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have habs : -(qmdsMc n d : ℤ) + |(s : ℤ) - (qmdsMc n d : ℤ)| = -(s : ℤ) := by
      rw [abs_of_nonpos (by omega)]; omega
    rw [habs, zpow_neg, zpow_natCast]
    field_simp [hK0]
  · -- For s > m_C, |Sᶜ| = n - s ≤ d - 1, so Π_{Sᶜ} is a projector of trace K Q^{n-s},
    -- hence q^{n-s} Tr((Tr_{Sᶜ} P)²) = Tr(Π_{Sᶜ} P) = K!
    -- Wait: Tr(Π_{Sᶜ} P) = ∑_{supp(α) ⊆ Sᶜ} Tr(E_α P E_αᴴ P) = Tr(P²) = K (since B_1 = ... = B_{d-1} = 0)!
    have hns : n - s ≤ d - 1 := by dsimp [qmdsMc] at hle; have := hP.hd; omega
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ((partialTrace Sᶜ P * partialTrace Sᶜ P).trace).re = (qmdsK n q d : ℝ) / (q : ℝ) ^ (n - s) := by
      intro S hS
      have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
      have hswap := subset_swap_B B S P
      have hLHS : ∑ α ∈ Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ Sᶜ),
          (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace.re = (qmdsK n q d : ℝ) := by
        let α0 : BasisIdx n q := fun _ => ⟨0, by nlinarith [B.hq]⟩
        rw [Finset.sum_eq_single α0]
        · rw [tensorOp_zero]; simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
            hP.idem, hP.trace_eq, qmdsK, Complex.natCast_re]
        · intro α hα hne
          have hwt_pos : 1 ≤ opWt α := by
            have : opSupp α ≠ ∅ := by
              intro hemp; apply hne; ext i
              have : i ∉ opSupp α := hemp ▸ Finset.notMem_empty i
              simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
              exact this
            exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr this)
          have hwt_le : opWt α ≤ d - 1 := by
            have := Finset.card_le_card (Finset.mem_filter.mp hα).2
            rw [Finset.card_compl, Fintype.card_fin, hScard] at this
            exact this.trans hns
          have hBj := (qmds_purity hP).2 (opWt α) hwt_pos hwt_le
          simp only [SL_B] at hBj
          have hsum0 : ∑ β ∈ Finset.univ.filter (fun β : BasisIdx n q => opWt β = opWt α),
              (tensorOp B β * P * (tensorOp B β)ᴴ * P).trace.re = 0 :=
            (mul_eq_zero.mp hBj).resolve_left (by positivity)
          have hnn : ∀ β ∈ Finset.univ.filter (fun β : BasisIdx n q => opWt β = opWt α),
              0 ≤ (tensorOp B β * P * (tensorOp B β)ᴴ * P).trace.re := fun β _ =>
            trace_EPEhP_re_nonneg hP.herm hP.idem
          exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 α
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        · intro h; exact absurd (by simp [opSupp, α0]) h
      have hre := congr_arg Complex.re hswap
      simp only [complex_re_sum, Complex.mul_re] at hre
      have hqre : ((q : ℂ) ^ (n - S.card)).re = (q : ℝ) ^ (n - S.card) := by norm_cast
      have hqim : ((q : ℂ) ^ (n - S.card)).im = 0 := by norm_cast
      rw [hqre, hqim, zero_mul, sub_zero, hScard, hLHS] at hre
      have hqpow : (q : ℝ) ^ (n - s) ≠ 0 := pow_ne_zero _ hq0
      field_simp [hqpow]; linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have habs : -(qmdsMc n d : ℤ) + |(s : ℤ) - (qmdsMc n d : ℤ)| = (s : ℤ) - 2 * (qmdsMc n d : ℤ) := by
      rw [abs_of_nonneg (by omega)]; omega
    rw [habs]
    simp only [qmdsK, Nat.cast_pow]
    have hexp : ((q : ℝ) ^ (n + 2 - 2 * d))⁻¹ * ((q : ℝ) ^ (n - s))⁻¹ =
        (q : ℝ) ^ ((s : ℤ) - 2 * (qmdsMc n d : ℤ)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg, ← zpow_add₀ hq0]
      congr 1; dsimp [qmdsMc]; have := hP.hd; have := hP.hn; omega
    have hKinv : (((q : ℝ) ^ (n + 2 - 2 * d)) ^ 2)⁻¹ * ((n.choose s : ℝ) * ((q : ℝ) ^ (n + 2 - 2 * d) / (q : ℝ) ^ (n - s))) =
        (n.choose s : ℝ) * (((q : ℝ) ^ (n + 2 - 2 * d))⁻¹ * ((q : ℝ) ^ (n - s))⁻¹) := by
      have hqpow : (q : ℝ) ^ (n + 2 - 2 * d) ≠ 0 := pow_ne_zero _ hq0
      field_simp [hqpow]
    rw [hKinv, hexp]

/-- **Lemma 1(c) (part 2 — boundary expansion)**:
At the Huber–Grassl boundary `n = q² + d - 2` (`d ≥ 3`), `A_{q² + 1}(P) = 0`, so every
basis operator `E_α` of weight `q² + 1` satisfies `Tr(E_α P) = 0` (yielding Eq. (6)). -/
theorem qmds_boundary_A_Q_plus_one {q d : ℕ} {B : UnitaryErrorBasis q}
    {P : Op (q * q + d - 2) q} (hd : 3 ≤ d)
    (hP : IsQMDSCode (q * q + d - 2) q d B P) :
    SL_A B (qmdsK (q * q + d - 2) q d) P (q * q + 1) = 0 ∧
    (∀ α : BasisIdx (q * q + d - 2) q, opWt α = q * q + 1 → (tensorOp B α * P).trace = 0) := by
  have hQ4 : 4 ≤ q * q := by have := B.hq; nlinarith
  have hmc : qmdsMc (q * q + d - 2) d = q * q - 1 := by dsimp [qmdsMc]; omega
  have hQ1_le : q * q + 1 ≤ q * q + d - 2 := by omega
  have hKpos : 0 < qmdsK (q * q + d - 2) q d := qmdsK_pos B.hq
  have hq0 : (q : ℝ) ≠ 0 := by have := B.hq; positivity
  have hA0 := SL_A_zero_of_proj B (qmdsK (q * q + d - 2) q d) hKpos P hP.trace_eq
  have hpur := (qmds_purity hP).1
  have hBpur := (qmds_purity hP).2
  have hB0 := SL_B_zero_of_proj B (qmdsK (q * q + d - 2) q d) hKpos P hP.idem hP.trace_eq
  have hmwQ := quantum_macwilliams B (qmdsK (q * q + d - 2) q d) hKpos P hP.herm (q * q) (by omega)
  have hmwQ1 := quantum_macwilliams B (qmdsK (q * q + d - 2) q d) hKpos P hP.herm (q * q + 1) hQ1_le
  have hLHS_Q : ∑ j ∈ Finset.range (q * q + d - 2 - q * q + 1),
      ((q * q + d - 2 - j).choose (q * q) : ℝ) * SL_B B (qmdsK (q * q + d - 2) q d) P j =
      ((q * q + d - 2).choose (q * q) : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · simp [hB0]
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      rw [hBpur j (by omega) (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hLHS_Q1 : ∑ j ∈ Finset.range (q * q + d - 2 - (q * q + 1) + 1),
      ((q * q + d - 2 - j).choose (q * q + 1) : ℝ) * SL_B B (qmdsK (q * q + d - 2) q d) P j =
      ((q * q + d - 2).choose (q * q + 1) : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · simp [hB0]
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      rw [hBpur j (by omega) (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hRHS_Q : ∑ j ∈ Finset.range (q * q + 1),
      ((q * q + d - 2 - j).choose (q * q + d - 2 - q * q) : ℝ) * SL_A B (qmdsK (q * q + d - 2) q d) P j =
      ((q * q + d - 2).choose (q * q) : ℝ) + SL_A B (qmdsK (q * q + d - 2) q d) P (q * q) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_single 0]
    · have hsym : (q * q + d - 2).choose (q * q + d - 2 - q * q) = (q * q + d - 2).choose (q * q) :=
        Nat.choose_symm (by omega)
      simp [hA0, hsym]
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      rw [hpur j (by omega) (by rw [hmc]; omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hRHS_Q1 : ∑ j ∈ Finset.range (q * q + 1 + 1),
      ((q * q + d - 2 - j).choose (q * q + d - 2 - (q * q + 1)) : ℝ) * SL_A B (qmdsK (q * q + d - 2) q d) P j =
      ((q * q + d - 2).choose (q * q + 1) : ℝ) + ((d - 2 : ℕ) : ℝ) * SL_A B (qmdsK (q * q + d - 2) q d) P (q * q) +
        SL_A B (qmdsK (q * q + d - 2) q d) P (q * q + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_single 0]
    · have hsym : (q * q + d - 2).choose (q * q + d - 2 - (q * q + 1)) = (q * q + d - 2).choose (q * q + 1) :=
        Nat.choose_symm hQ1_le
      have h1 : (q * q + d - 2 - q * q).choose (q * q + d - 2 - (q * q + 1)) = d - 2 := by
        rw [show q * q + d - 2 - q * q = d - 2 by omega,
            show q * q + d - 2 - (q * q + 1) = d - 3 by omega,
            ← Nat.choose_symm (by omega : d - 3 ≤ d - 2),
            show d - 2 - (d - 3) = 1 by omega, Nat.choose_one_right]
      have h2 : (q * q + d - 2 - (q * q + 1)).choose (q * q + d - 2 - (q * q + 1)) = 1 := Nat.choose_self _
      simp [hA0, hsym, h1, h2]
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      rw [hpur j (by omega) (by rw [hmc]; omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hfacQ : (qmdsK (q * q + d - 2) q d : ℝ) * (q : ℝ) ^ ((q * q + d - 2 : ℕ) : ℤ) / (q : ℝ) ^ (2 * (q * q)) =
      (((q * q : ℕ) : ℝ))⁻¹ := by
    simp only [qmdsK, zpow_natCast, Nat.cast_pow]
    rw [← pow_add]
    have h1 : (q * q + d - 2) + 2 - 2 * d + (q * q + d - 2) = 2 * (q * q) - 2 := by
      have hle : 2 * d ≤ q * q + d := by have := hP.hn; omega
      omega
    have h2 : 2 * (q * q) = (2 * (q * q) - 2) + 2 := by omega
    rw [h1, h2, pow_add]; push_cast; field_simp [pow_ne_zero _ hq0, hq0]
  have hfacQ1 : (qmdsK (q * q + d - 2) q d : ℝ) * (q : ℝ) ^ ((q * q + d - 2 : ℕ) : ℤ) / (q : ℝ) ^ (2 * (q * q + 1)) =
      (((q * q : ℕ) : ℝ) ^ 2)⁻¹ := by
    simp only [qmdsK, zpow_natCast, Nat.cast_pow]
    rw [← pow_add]
    have h1 : (q * q + d - 2) + 2 - 2 * d + (q * q + d - 2) = 2 * (q * q) - 2 := by
      have hle : 2 * d ≤ q * q + d := by have := hP.hn; omega
      omega
    have h2 : 2 * (q * q + 1) = (2 * (q * q) - 2) + 4 := by omega
    rw [h1, h2, pow_add]; push_cast; field_simp [pow_ne_zero _ hq0, hq0]
  rw [hLHS_Q, hRHS_Q, hfacQ] at hmwQ
  rw [hLHS_Q1, hRHS_Q1, hfacQ1] at hmwQ1
  -- Binomial identity: (d - 2) * C(n, Q) = (Q + 1) * C(n, Q + 1)!
  have hbin : ((d - 2 : ℕ) : ℝ) * ((q * q + d - 2).choose (q * q) : ℝ) =
      ((q * q + 1 : ℕ) : ℝ) * ((q * q + d - 2).choose (q * q + 1) : ℝ) := by
    have hnat : (q * q + d - 2).choose (q * q) * (q * q + d - 2 - q * q) =
        (q * q + d - 2).choose (q * q + 1) * (q * q + 1) := by
      have := Nat.choose_succ_right_eq (q * q + d - 2) (q * q); linarith
    rw [show q * q + d - 2 - q * q = d - 2 by omega] at hnat
    exact_mod_cast (by linarith : (d - 2) * (q * q + d - 2).choose (q * q) =
      (q * q + 1) * (q * q + d - 2).choose (q * q + 1))
  have hQ0 : ((q * q : ℕ) : ℝ) ≠ 0 := by positivity
  have hAQ : SL_A B (qmdsK (q * q + d - 2) q d) P (q * q) =
      (((q * q : ℕ) : ℝ) - 1) * ((q * q + d - 2).choose (q * q) : ℝ) := by
    have : ((q * q : ℕ) : ℝ) * ((q * q + d - 2).choose (q * q) : ℝ) =
        ((q * q + d - 2).choose (q * q) : ℝ) + SL_A B (qmdsK (q * q + d - 2) q d) P (q * q) := by
      field_simp [hQ0] at hmwQ; linarith
    linarith
  have hAQ1 : SL_A B (qmdsK (q * q + d - 2) q d) P (q * q + 1) = 0 := by
    have h1 : ((q * q : ℕ) : ℝ) ^ 2 * ((q * q + d - 2).choose (q * q + 1) : ℝ) =
        ((q * q + d - 2).choose (q * q + 1) : ℝ) + ((d - 2 : ℕ) : ℝ) * SL_A B (qmdsK (q * q + d - 2) q d) P (q * q) +
          SL_A B (qmdsK (q * q + d - 2) q d) P (q * q + 1) := by
      field_simp [hQ0] at hmwQ1; linarith
    rw [hAQ] at h1
    have h2 : ((d - 2 : ℕ) : ℝ) * ((((q * q : ℕ) : ℝ) - 1) * ((q * q + d - 2).choose (q * q) : ℝ)) =
        (((q * q : ℕ) : ℝ) - 1) * ((((q * q : ℕ) : ℝ) + 1) * ((q * q + d - 2).choose (q * q + 1) : ℝ)) := by
      calc ((d - 2 : ℕ) : ℝ) * ((((q * q : ℕ) : ℝ) - 1) * ((q * q + d - 2).choose (q * q) : ℝ))
          = (((q * q : ℕ) : ℝ) - 1) * (((d - 2 : ℕ) : ℝ) * ((q * q + d - 2).choose (q * q) : ℝ)) := by ring
        _ = (((q * q : ℕ) : ℝ) - 1) * (((q * q + 1 : ℕ) : ℝ) * ((q * q + d - 2).choose (q * q + 1) : ℝ)) := by rw [hbin]
        _ = _ := by push_cast; ring
    linarith
  refine ⟨hAQ1, fun α hwt => ?_⟩
  simp only [SL_A] at hAQ1
  have hsum0 : ∑ β ∈ Finset.univ.filter (fun β : BasisIdx (q * q + d - 2) q => opWt β = q * q + 1),
      normSqC (tensorOp B β * P).trace = 0 :=
    (mul_eq_zero.mp hAQ1).resolve_left (by positivity)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun β _ => normSqC_nonneg _)).mp hsum0 α
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩)
  exact (normSqC_eq_zero_iff _).mp h0

/-! ### Part 5: Lemma 2 (`lem:shortening`) — Shortening and Polynomial Recovery -/

/-- Shortened operator `P' := q^{|B|} Tr_B(P)` transported onto `Fin (n - |B|)` via a
bijection `e : Fin (n - |B|) ≃ {i : Fin n // i ∈ Bᶜ}`. -/
def shortenedOp {n q : ℕ} (Bset : Finset (Fin n)) (e : Fin (n - Bset.card) ≃ {i : Fin n // i ∈ Bsetᶜ})
    (P : Op n q) : Op (n - Bset.card) q :=
  ((q : ℂ) ^ Bset.card) • Matrix.of fun x y =>
    partialTrace Bset P (fun i => x (e.symm i)) (fun i => y (e.symm i))

/-- **Lemma 2(a) (`lem:shortening`, Quantum Shortening)**:
For any `Bset ⊂ [n]` of size `b ≤ d - 2`, `P' = q^b Tr_{Bset}(P)` is an
`((n - b, q^{n - 2d + 2 + b}, d - b))_q` QMDS code whose reduced-state support projectors
satisfy `Π'_S ⊗ I_{Bset} = Π_{Bset ∪ S}` for all `S ⊆ [n] \ Bset` with `|S| ≤ d - b - 1`.
In particular, pairwise commutativity of `{Π_Z : |Z| = d - 2}` is preserved. -/
theorem qmds_shortening {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op n q}
    (hP : IsQMDSCode n q d B P) (hd4 : 2 ≤ d)
    (Bset : Finset (Fin n)) (hb : Bset.card ≤ d - 2)
    (e : Fin (n - Bset.card) ≃ {i : Fin n // i ∈ Bsetᶜ}) :
    let P' := shortenedOp Bset e P
    IsQMDSCode (n - Bset.card) q (d - Bset.card) B P' ∧
    (∀ S : Finset (Fin (n - Bset.card)),
      liftOp Bset (Matrix.of fun x y =>
        liftedReduced S P' (fun j => x (e j)) (fun j => y (e j))) =
      liftedReduced (Bset ∪ S.image (fun j => (e j).1)) P) ∧
    ((∀ Z₁ Z₂ : Finset (Fin n), Z₁.card = d - 2 → Z₂.card = d - 2 →
        liftedReduced Z₁ P * liftedReduced Z₂ P = liftedReduced Z₂ P * liftedReduced Z₁ P) →
      ∀ S₁ S₂ : Finset (Fin (n - Bset.card)),
        S₁.card = d - Bset.card - 2 → S₂.card = d - Bset.card - 2 →
        liftedReduced S₁ P' * liftedReduced S₂ P' = liftedReduced S₂ P' * liftedReduced S₁ P') := by
  intro P'
  have hB_le : Bset.card ≤ d - 1 := by omega
  have hq0 : (q : ℂ) ≠ 0 := by have := B.hq; exact_mod_cast (by omega : q ≠ 0)
  have hqpow0 : (q : ℂ) ^ Bset.card ≠ 0 := pow_ne_zero _ hq0
  -- Reindex equivalence on configurations: QConfig (n - b) q ≃ SubConfig Bsetᶜ q
  let eC : QConfig (n - Bset.card) q ≃ SubConfig Bsetᶜ q :=
    Equiv.arrowCongr e (Equiv.refl _)
  have hP'_entry : ∀ x y : QConfig (n - Bset.card) q,
      P' x y = (q : ℂ) ^ Bset.card * partialTrace Bset P (eC x) (eC y) := fun x y => rfl
  -- From qmds_twirl_proj Bset, liftedReduced Bset P = q^b (Tr_B P ⊗ I_B) is an orthogonal projector of trace K Q^b!
  -- Therefore q^b Tr_B(P) is an orthogonal projector on SubConfig Bsetᶜ q of trace K q^b!
  obtain ⟨hPH, hPidem, hPtr⟩ := qmds_twirl_proj hP Bset hB_le
  have hP'_herm : P'ᴴ = P' := by
    ext x y
    simp only [Matrix.conjTranspose_apply, hP'_entry, star_mul', map_pow, Complex.star_def,
      Complex.conj_natCast]
    have h1 := congr_fun (congr_fun (partialTrace_herm Bset P hP.herm) (eC x)) (eC y)
    simpa [Matrix.conjTranspose_apply] using congr_arg ((q : ℂ) ^ Bset.card * ·) h1
  have hP'_idem : P' * P' = P' := by
    -- Extract from liftedReduced Bset P * liftedReduced Bset P = liftedReduced Bset P at fixed z0 : SubConfig Bset q!
    let z0 : SubConfig Bset q := fun _ => ⟨0, by have := B.hq; omega⟩
    ext x y
    have h1 := congr_fun (congr_fun hPidem (glueConfig Bset z0 (eC x))) (glueConfig Bset z0 (eC y))
    simp only [Matrix.mul_apply, liftedReduced, liftOp, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul] at h1
    -- Split sum over w : QConfig n q into (z, wC); only z = z0 survives!
    let eG : (SubConfig Bset q × SubConfig Bsetᶜ q) ≃ QConfig n q :=
      { toFun := fun p => glueConfig Bset p.1 p.2
        invFun := fun w => (fun i => w i.1, fun i => w i.1)
        left_inv := fun ⟨z, wC⟩ => Prod.ext (funext fun i => by simp [glueConfig, i.2])
          (funext fun i => by simp [glueConfig, Finset.mem_compl.mp i.2])
        right_inv := fun w => funext fun i => by by_cases hi : i ∈ Bset <;> simp [glueConfig, hi] }
    rw [← Equiv.sum_comp eG, Fintype.sum_prod_type] at h1
    rw [Finset.sum_eq_single z0] at h1
    · have hcond : ∀ i : {i // i ∈ Bset}, glueConfig Bset z0 (eC x) i.1 = glueConfig Bset z0 (eC y) i.1 :=
        fun i => by simp [glueConfig, i.2]
      have hxC : (fun i : {i // i ∈ Bsetᶜ} => glueConfig Bset z0 (eC x) i.1) = eC x := by
        funext i; simp [glueConfig, Finset.mem_compl.mp i.2]
      have hyC : (fun i : {i // i ∈ Bsetᶜ} => glueConfig Bset z0 (eC y) i.1) = eC y := by
        funext i; simp [glueConfig, Finset.mem_compl.mp i.2]
      rw [if_pos hcond, one_mul, hxC, hyC] at h1
      simp only [Matrix.mul_apply, hP'_entry]
      rw [← Equiv.sum_comp eC.symm]
      refine (Eq.trans ?_ h1)
      refine Finset.sum_congr rfl fun wC _ => ?_
      have hcw1 : ∀ i : {i // i ∈ Bset}, glueConfig Bset z0 (eC x) i.1 = eG (z0, wC) i.1 :=
        fun i => by simp [eG, glueConfig, i.2]
      have hcw2 : ∀ i : {i // i ∈ Bset}, eG (z0, wC) i.1 = glueConfig Bset z0 (eC y) i.1 :=
        fun i => by simp [eG, glueConfig, i.2]
      have hwC : (fun i : {i // i ∈ Bsetᶜ} => eG (z0, wC) i.1) = wC := by
        funext i; simp [eG, glueConfig, Finset.mem_compl.mp i.2]
      rw [if_pos hcw1, if_pos hcw2, one_mul, one_mul, hwC, Equiv.apply_symm_apply]
    · intro z _ hz
      refine Finset.sum_eq_zero fun wC _ => ?_
      have hnot : ¬ ∀ i : {i // i ∈ Bset}, glueConfig Bset z0 (eC x) i.1 = eG (z, wC) i.1 := by
        intro hall; apply hz; funext i
        have := hall i; simp [eG, glueConfig, i.2] at this; exact this.symm
      rw [if_neg hnot]; ring
    · intro h; exact absurd (Finset.mem_univ z0) h
  have hP'_tr : P'.trace = ((q ^ (n - Bset.card + 2 - 2 * (d - Bset.card)) : ℕ) : ℂ) := by
    have htr1 : P'.trace = (q : ℂ) ^ Bset.card * (partialTrace Bset P).trace := by
      simp only [Matrix.trace, Matrix.diag, hP'_entry, ← Finset.mul_sum]
      congr 1; exact Equiv.sum_comp eC (fun x => partialTrace Bset P x x)
    rw [htr1, trace_partialTrace, hP.trace_eq]
    have hexp : n - Bset.card + 2 - 2 * (d - Bset.card) = Bset.card + (n + 2 - 2 * d) := by
      have := hP.hn; have := hP.hd; omega
    rw [hexp, pow_add]; push_cast; ring
  -- Key lift identity: for any S ⊆ Fin (n - b), liftOp Bset (liftedReduced S P' reindexed) = liftedReduced (Bset ∪ S') P!
  have hlift : ∀ S : Finset (Fin (n - Bset.card)),
      liftOp Bset (Matrix.of fun x y =>
        liftedReduced S P' (fun j => x (e j)) (fun j => y (e j))) =
      liftedReduced (Bset ∪ S.image (fun j => (e j).1)) P := by
    intro S
    set S' := S.image (fun j => (e j).1)
    have hdisj : Disjoint Bset S' := by
      rw [Finset.disjoint_left]
      intro i hiB hiS
      rcases Finset.mem_image.mp hiS with ⟨j, _, rfl⟩
      exact (Finset.mem_compl.mp (e j).2) hiB
    have hS'card : S'.card = S.card :=
      Finset.card_image_of_injective S (fun a b h => e.injective (Subtype.ext h))
    have hUcard : (Bset ∪ S').card = Bset.card + S.card := by
      rw [Finset.card_union_of_disjoint hdisj, hS'card]
    ext x y
    simp only [liftOp, liftedReduced, partialTrace, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      hP'_entry]
    rw [hUcard, pow_add]
    by_cases hcond : ∀ i : {i // i ∈ Bset ∪ S'}, x i.1 = y i.1
    · have hB : ∀ i : {i // i ∈ Bset}, x i.1 = y i.1 := fun i =>
        hcond ⟨i.1, Finset.mem_union_left S' i.2⟩
      have hS : ∀ j : {j // j ∈ S}, x (e j.1).1 = y (e j.1).1 := fun j =>
        hcond ⟨(e j.1).1, Finset.mem_union_right Bset (Finset.mem_image_of_mem _ j.2)⟩
      rw [if_pos hcond, if_pos hB, if_pos hS, one_mul, one_mul, one_mul]
      -- Pull q^|B| out of sum over zS : SubConfig S q, then combine (zS, zB) ≃ SubConfig (Bset ∪ S') q!
      simp_rw [← Finset.mul_sum]
      calc (q : ℂ) ^ S.card * ((q : ℂ) ^ Bset.card *
              ∑ zS : SubConfig S q, ∑ zB : SubConfig Bset q,
                P (glueConfig Bset zB (eC (glueConfig S zS (fun j => x (e j.1).1))))
                  (glueConfig Bset zB (eC (glueConfig S zS (fun j => y (e j.1).1)))))
          = (q : ℂ) ^ Bset.card * (q : ℂ) ^ S.card *
              ∑ p : SubConfig S q × SubConfig Bset q,
                P (glueConfig Bset p.2 (eC (glueConfig S p.1 (fun j => x (e j.1).1))))
                  (glueConfig Bset p.2 (eC (glueConfig S p.1 (fun j => y (e j.1).1)))) := by
            rw [Fintype.sum_prod_type]; ring
        _ = (q : ℂ) ^ Bset.card * (q : ℂ) ^ S.card *
              ∑ zU : SubConfig (Bset ∪ S') q,
                P (glueConfig (Bset ∪ S') zU (fun i => x i.1))
                  (glueConfig (Bset ∪ S') zU (fun i => y i.1)) := by
            congr 1
            let eU : (SubConfig S q × SubConfig Bset q) ≃ SubConfig (Bset ∪ S') q :=
              { toFun := fun p i =>
                  if h : i.1 ∈ Bset then p.2 ⟨i.1, h⟩
                  else p.1 ⟨e.symm ⟨i.1, Finset.mem_compl.mpr h⟩, by
                    have hmem : i.1 ∈ S' := (Finset.mem_union.mp i.2).resolve_left h
                    rcases Finset.mem_image.mp hmem with ⟨j, hj, hje⟩
                    have : e.symm ⟨i.1, Finset.mem_compl.mpr h⟩ = j := by
                      apply e.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext hje.symm
                    rwa [this]⟩
                invFun := fun zU =>
                  (fun j => zU ⟨(e j.1).1, Finset.mem_union_right Bset (Finset.mem_image_of_mem _ j.2)⟩,
                   fun i => zU ⟨i.1, Finset.mem_union_left S' i.2⟩)
                left_inv := fun ⟨zS, zB⟩ => by
                  ext j
                  · have hni : (e j.1).1 ∉ Bset := Finset.mem_compl.mp (e j.1).2
                    simp [hni]
                  · simp [j.2]
                right_inv := fun zU => by
                  ext i; by_cases hi : i.1 ∈ Bset
                  · simp [hi]
                  · simp [hi] }
            rw [← Equiv.sum_comp eU]
            refine Finset.sum_congr rfl fun ⟨zS, zB⟩ _ => ?_
            congr 1
            · ext i; by_cases hiB : i ∈ Bset
              · simp [glueConfig, hiB, eU]
              · by_cases hiS' : i ∈ S'
                · have hj : e.symm ⟨i, Finset.mem_compl.mpr hiB⟩ ∈ S := by
                    rcases Finset.mem_image.mp hiS' with ⟨j, hj, hje⟩
                    have : e.symm ⟨i, Finset.mem_compl.mpr hiB⟩ = j := by
                      apply e.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext hje.symm
                    rwa [this]
                  simp [glueConfig, hiB, hiS', eC, eU, hj]
                · have hj : e.symm ⟨i, Finset.mem_compl.mpr hiB⟩ ∉ S := fun hmem =>
                    hiS' (Finset.mem_image.mpr ⟨_, hmem, by simp⟩)
                  simp [glueConfig, hiB, hiS', eC, hj]
            · ext i; by_cases hiB : i ∈ Bset
              · simp [glueConfig, hiB, eU]
              · by_cases hiS' : i ∈ S'
                · have hj : e.symm ⟨i, Finset.mem_compl.mpr hiB⟩ ∈ S := by
                    rcases Finset.mem_image.mp hiS' with ⟨j, hj, hje⟩
                    have : e.symm ⟨i, Finset.mem_compl.mpr hiB⟩ = j := by
                      apply e.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext hje.symm
                    rwa [this]
                  simp [glueConfig, hiB, hiS', eC, eU, hj]
                · have hj : e.symm ⟨i, Finset.mem_compl.mpr hiB⟩ ∉ S := fun hmem =>
                    hiS' (Finset.mem_image.mpr ⟨_, hmem, by simp⟩)
                  simp [glueConfig, hiB, hiS', eC, hj]
    · rw [if_neg hcond, zero_mul, mul_zero]
      by_cases hB : ∀ i : {i // i ∈ Bset}, x i.1 = y i.1
      · have hnotS : ¬ ∀ j : {j // j ∈ S}, x (e j.1).1 = y (e j.1).1 := by
          intro hS; apply hcond; intro i
          rcases Finset.mem_union.mp i.2 with hiB | hiS'
          · exact hB ⟨i.1, hiB⟩
          · rcases Finset.mem_image.mp hiS' with ⟨j, hj, hje⟩
            rw [← hje]; exact hS ⟨j, hj⟩
        rw [if_neg hnotS]; ring
      · rw [if_neg hB]; ring
  -- Distance of P': for any α' with 1 ≤ opWt α' ≤ d - b - 1, P' * E_{α'} * P' = 0!
  -- Because extending α' by 0 on Bset gives α with opSupp α ⊆ S' where |Bset ∪ S'| ≤ d - 1,
  -- and from qmds_twirl_proj (Bset ∪ S'), Tr((Tr_{S} P')²) = K' / q^{|S|}, so subset_swap_B gives
  -- ∑_{supp(α') ⊆ S} Tr(E_{α'} P' E_{α'}ᴴ P') = K' = Tr(P'²), forcing P' E_{α'} P' = 0 for all α' ≠ 0!
  have hP'_kl : ∀ α' : BasisIdx (n - Bset.card) q, opWt α' ≤ d - Bset.card - 1 →
      (1 ≤ opWt α' → P' * tensorOp B α' * P' = 0) := by
    intro α' hwt hpos
    set S := opSupp α'
    have hScard : S.card ≤ d - Bset.card - 1 := hwt
    -- Compute Tr(liftedReduced S P' * P') = K' via hlift and qmds_twirl_proj!
    have htr_S : (liftedReduced S P' * P').trace = P'.trace := by
      -- Multiply hlift S by liftedReduced Bset P? Even simpler:
      -- (q^b Tr_B(P)) * (q^s Tr_S(P') ⊗ I_S) has trace = q^{-b} * Tr(Π_{B∪S} * Π_B)? No, even simpler:
      -- Tr(liftedReduced S P' * P') = q^{|S|} Tr((Tr_S P')²) = q^{|S| + 2b} Tr((Tr_{B∪S'} P)²)
      -- and Tr((Tr_{B∪S'} P)²) = K / q^{|B| + |S|} (from qmds_rainsA' / subset_swap_B at B∪S' of size ≤ d - 1)!
      rw [trace_liftedReduced_mul]
      -- Show (partialTrace S P' * partialTrace S P').trace = K' / q^|S| = K * q^b / q^|S|
      set S' := S.image (fun j => (e j).1)
      have hdisj : Disjoint Bset S' := by
        rw [Finset.disjoint_left]; intro i hiB hiS
        rcases Finset.mem_image.mp hiS with ⟨j, _, rfl⟩
        exact (Finset.mem_compl.mp (e j).2) hiB
      have hS'card : S'.card = S.card :=
        Finset.card_image_of_injective S (fun a b h => e.injective (Subtype.ext h))
      have hUle : (Bset ∪ S').card ≤ d - 1 := by
        rw [Finset.card_union_of_disjoint hdisj, hS'card]; omega
      -- Compute (partialTrace (Bset ∪ S') P * partialTrace (Bset ∪ S') P).trace = K / q^{|B| + |S|}
      have htr_U : ((q : ℂ) ^ (Bset ∪ S').card) *
          (partialTrace (Bset ∪ S') P * partialTrace (Bset ∪ S') P).trace = (qmdsK n q d : ℂ) := by
        rw [← trace_liftedReduced_mul, ← subset_twirl_eq B (Bset ∪ S') P, Finset.sum_mul, Matrix.trace_sum]
        let α0 : BasisIdx n q := fun _ => ⟨0, by nlinarith [B.hq]⟩
        rw [Finset.sum_eq_single α0]
        · rw [tensorOp_zero]; simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
            hP.idem, hP.trace_eq, qmdsK, Complex.natCast_re]
        · intro α hα hne
          have hwt_pos : 1 ≤ opWt α := by
            have : opSupp α ≠ ∅ := by
              intro hemp; apply hne; ext i
              have : i ∉ opSupp α := hemp ▸ Finset.notMem_empty i
              simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
              exact this
            exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr this)
          have hwt_le : opWt α ≤ d - 1 := (Finset.card_le_card (Finset.mem_filter.mp hα).2).trans hUle
          -- Since B_{opWt α} = 0, (E_α P E_αᴴ P).trace = 0!
          obtain ⟨c, hc⟩ := hP.kl α hwt_le
          have hBα : (tensorOp B α * P * (tensorOp B α)ᴴ * P).trace = c * star c * (qmdsK n q d : ℂ) := by
            have hch : (P * tensorOp B α * P)ᴴ = star c • P := by rw [hc, Matrix.conjTranspose_smul, hP.herm]
            rw [trace_EPEhP_eq_normSq hP.herm hP.idem, hch, hc, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, hP.idem, Matrix.trace_smul, hP.trace_eq, smul_eq_mul, mul_comm (star c) c]; rfl
          have hBj := (qmds_purity hP).2 (opWt α) hwt_pos hwt_le
          simp only [SL_B] at hBj
          have hK0 : (qmdsK n q d : ℝ) ≠ 0 := by have := qmdsK_pos (n := n) (d := d) B.hq; positivity
          have hsum0 : ∑ β ∈ Finset.univ.filter (fun β : BasisIdx n q => opWt β = opWt α),
              (tensorOp B β * P * (tensorOp B β)ᴴ * P).trace.re = 0 :=
            (mul_eq_zero.mp hBj).resolve_left (inv_ne_zero hK0)
          have hnn : ∀ β ∈ Finset.univ.filter (fun β : BasisIdx n q => opWt β = opWt α),
              0 ≤ (tensorOp B β * P * (tensorOp B β)ᴴ * P).trace.re := fun β _ =>
            trace_EPEhP_re_nonneg hP.herm hP.idem
          have hre0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 α
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          rw [hBα] at hre0
          have hc0 : c = 0 := by
            have hKpos : (0 : ℝ) < qmdsK n q d := by exact_mod_cast qmdsK_pos B.hq
            have hre : normSqC c * (qmdsK n q d : ℝ) = 0 := by
              simpa [normSqC, Complex.mul_re, Complex.natCast_re, Complex.natCast_im] using hre0
            exact (normSqC_eq_zero_iff c).mp ((mul_eq_zero.mp hre).resolve_right (ne_of_gt hKpos))
          rw [hBα, hc0]; simp
        · intro h; exact absurd (by simp [opSupp, α0]) h
      -- Relate partialTrace S P' to partialTrace (Bset ∪ S') P: Tr((Tr_S P')²) = q^{2b} Tr((Tr_{B∪S'} P)²)
      have htr_rel : (partialTrace S P' * partialTrace S P').trace =
          ((q : ℂ) ^ Bset.card) ^ 2 * (partialTrace (Bset ∪ S') P * partialTrace (Bset ∪ S') P).trace := by
        -- Compare via trace of hlift S * (liftedReduced Bset P)? Direct index bijection!
        -- Wait: (liftedReduced (Bset ∪ S') P).trace is already clean; here just compare entries of partialTrace S P'
        -- with q^b * partialTrace (Bset ∪ S') P!
        let eRem : SubConfig Sᶜ q ≃ SubConfig (Bset ∪ S')ᶜ q :=
          { toFun := fun x i => x ⟨e.symm ⟨i.1, Finset.mem_compl.mpr (fun h => (Finset.mem_compl.mp i.2) (Finset.mem_union_left S' h))⟩,
              Finset.mem_compl.mpr fun hmem =>
                (Finset.mem_compl.mp i.2) (Finset.mem_union_right Bset (Finset.mem_image.mpr ⟨_, hmem, by simp⟩))⟩
            invFun := fun y j => y ⟨(e j.1).1, Finset.mem_compl.mpr fun h => by
              rcases Finset.mem_union.mp h with hB | hS'
              · exact (Finset.mem_compl.mp (e j.1).2) hB
              · rcases Finset.mem_image.mp hS' with ⟨k, hk, hke⟩
                have hjk : j.1 = k := e.injective (Subtype.ext hke.symm)
                exact (Finset.mem_compl.mp j.2) (hjk ▸ hk)⟩
            left_inv := fun x => by ext j; simp
            right_inv := fun y => by ext i; simp }
        have hentry : ∀ x y : SubConfig Sᶜ q,
            partialTrace S P' x y = (q : ℂ) ^ Bset.card * partialTrace (Bset ∪ S') P (eRem x) (eRem y) := by
          intro x y
          simp only [partialTrace, Matrix.of_apply, hP'_entry, ← Finset.mul_sum]
          congr 1
          rw [← Fintype.sum_prod_type']
          let eU : (SubConfig S q × SubConfig Bset q) ≃ SubConfig (Bset ∪ S') q :=
            { toFun := fun p i =>
                if h : i.1 ∈ Bset then p.2 ⟨i.1, h⟩
                else p.1 ⟨e.symm ⟨i.1, Finset.mem_compl.mpr h⟩, by
                  have hmem : i.1 ∈ S' := (Finset.mem_union.mp i.2).resolve_left h
                  rcases Finset.mem_image.mp hmem with ⟨j, hj, hje⟩
                  have : e.symm ⟨i.1, Finset.mem_compl.mpr h⟩ = j := by
                    apply e.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext hje.symm
                  rwa [this]⟩
              invFun := fun zU =>
                (fun j => zU ⟨(e j.1).1, Finset.mem_union_right Bset (Finset.mem_image_of_mem _ j.2)⟩,
                 fun i => zU ⟨i.1, Finset.mem_union_left S' i.2⟩)
              left_inv := fun ⟨zS, zB⟩ => by
                ext j
                · have hni : (e j.1).1 ∉ Bset := Finset.mem_compl.mp (e j.1).2; simp [hni]
                · simp [j.2]
              right_inv := fun zU => by ext i; by_cases hi : i.1 ∈ Bset <;> simp [hi] }
          rw [← Equiv.sum_comp eU]
          refine Finset.sum_congr rfl fun ⟨zS, zB⟩ _ => ?_
          congr 1
          · ext i; by_cases hiB : i ∈ Bset
            · simp [glueConfig, hiB, eU]
            · by_cases hiS' : i ∈ S'
              · have hj : e.symm ⟨i, Finset.mem_compl.mpr hiB⟩ ∈ S := by
                  rcases Finset.mem_image.mp hiS' with ⟨j, hj, hje⟩
                  have : e.symm ⟨i, Finset.mem_compl.mpr hiB⟩ = j := by
                    apply e.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext hje.symm
                  rwa [this]
                simp [glueConfig, hiB, hiS', eC, eU, hj]
              · have hj : e.symm ⟨i, Finset.mem_compl.mpr hiB⟩ ∉ S := fun hmem =>
                  hiS' (Finset.mem_image.mpr ⟨_, hmem, by simp⟩)
                simp [glueConfig, hiB, hiS', eC, eRem, hj]
          · ext i; by_cases hiB : i ∈ Bset
            · simp [glueConfig, hiB, eU]
            · by_cases hiS' : i ∈ S'
              · have hj : e.symm ⟨i, Finset.mem_compl.mpr hiB⟩ ∈ S := by
                  rcases Finset.mem_image.mp hiS' with ⟨j, hj, hje⟩
                  have : e.symm ⟨i, Finset.mem_compl.mpr hiB⟩ = j := by
                    apply e.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext hje.symm
                  rwa [this]
                simp [glueConfig, hiB, hiS', eC, eU, hj]
              · have hj : e.symm ⟨i, Finset.mem_compl.mpr hiB⟩ ∉ S := fun hmem =>
                  hiS' (Finset.mem_image.mpr ⟨_, hmem, by simp⟩)
                simp [glueConfig, hiB, hiS', eC, eRem, hj]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hentry]
        rw [← Equiv.sum_comp eRem]
        simp_rw [← Equiv.sum_comp eRem]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [htr_rel, hP'_tr]
      rw [Finset.card_union_of_disjoint hdisj, hS'card, pow_add] at htr_U
      have hexp : n - Bset.card + 2 - 2 * (d - Bset.card) = Bset.card + (n + 2 - 2 * d) := by
        have := hP.hn; have := hP.hd; omega
      rw [hexp, pow_add]
      push_cast
      calc (q : ℂ) ^ S.card * (((q : ℂ) ^ Bset.card) ^ 2 *
              (partialTrace (Bset ∪ S') P * partialTrace (Bset ∪ S') P).trace)
          = (q : ℂ) ^ Bset.card * ((q : ℂ) ^ Bset.card * (q : ℂ) ^ S.card *
              (partialTrace (Bset ∪ S') P * partialTrace (Bset ∪ S') P).trace) := by ring
        _ = (q : ℂ) ^ Bset.card * (qmdsK n q d : ℂ) := by rw [htr_U]
        _ = (q : ℂ) ^ Bset.card * (q : ℂ) ^ (n + 2 - 2 * d) := by simp [qmdsK]
    -- Now expand Tr(liftedReduced S P' * P') = ∑_{supp(β) ⊆ S} Tr(E_β P' E_βᴴ P') = Tr(P'²) + ∑_{β ≠ 0} Tr((P' E_β P')ᴴ (P' E_β P'))!
    rw [← subset_twirl_eq B S P', Finset.sum_mul, Matrix.trace_sum] at htr_S
    let α0 : BasisIdx (n - Bset.card) q := fun _ => ⟨0, by nlinarith [B.hq]⟩
    have hα0_mem : α0 ∈ Finset.univ.filter (fun β : BasisIdx (n - Bset.card) q => opSupp β ⊆ S) := by
      simp [opSupp, α0]
    have hsum_rest : ∑ β ∈ (Finset.univ.filter (fun β : BasisIdx (n - Bset.card) q => opSupp β ⊆ S)).erase α0,
        (tensorOp B β * P' * (tensorOp B β)ᴴ * P').trace.re = 0 := by
      have hre := congr_arg Complex.re htr_S
      rw [← Finset.add_sum_erase _ _ hα0_mem, Complex.add_re, complex_re_sum] at hre
      have h0 : (tensorOp B α0 * P' * (tensorOp B α0)ᴴ * P').trace = P'.trace := by
        rw [tensorOp_zero]; simp [hP'_idem]
      rw [h0] at hre; linarith
    have hnn : ∀ β ∈ (Finset.univ.filter (fun β : BasisIdx (n - Bset.card) q => opSupp β ⊆ S)).erase α0,
        0 ≤ (tensorOp B β * P' * (tensorOp B β)ᴴ * P').trace.re := fun β _ =>
      trace_EPEhP_re_nonneg hP'_herm hP'_idem
    have hα'_ne : α' ≠ α0 := by
      intro heq; subst heq; simp [opWt, opSupp, α0] at hpos
    have htr0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_rest α'
      (Finset.mem_erase.mpr ⟨hα'_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩)
    -- Tr((P' E_{α'} P')ᴴ (P' E_{α'} P')) = 0 => P' E_{α'} P' = 0!
    have hfact : (tensorOp B α' * P' * (tensorOp B α')ᴴ * P').trace =
        ((P' * tensorOp B α' * P')ᴴ * (P' * tensorOp B α' * P')).trace :=
      trace_EPEhP_eq_normSq hP'_herm hP'_idem
    rw [hfact] at htr0
    have hsum_sq : ∑ i : QConfig (n - Bset.card) q, ∑ j : QConfig (n - Bset.card) q,
        normSqC ((P' * tensorOp B α' * P') i j) = 0 := by
      rw [← htr0]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, complex_re_sum, normSqC]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => normSqC_nonneg _)).mp hsum_sq i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => normSqC_nonneg _)).mp h1 j (Finset.mem_univ j)
    exact (normSqC_eq_zero_iff _).mp h2
  -- Assemble IsQMDSCode for P'
  have hP'_qmds : IsQMDSCode (n - Bset.card) q (d - Bset.card) B P' :=
    { hd := by omega
      hn := by have := hP.hn; omega
      herm := hP'_herm
      idem := hP'_idem
      trace_eq := hP'_tr
      kl := fun α' hwt => by
        by_cases h0 : opWt α' = 0
        · have hα0 : α' = fun _ => ⟨0, by nlinarith [B.hq]⟩ := by
            ext i; have hemp : opSupp α' = ∅ := Finset.card_eq_zero.mp h0
            have hni : i ∉ opSupp α' := hemp ▸ Finset.notMem_empty i
            simp only [opSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni
            exact hni
          exact ⟨1, by rw [hα0, tensorOp_zero, Matrix.mul_one, hP'_idem, one_smul]⟩
        · exact ⟨0, by rw [hP'_kl α' hwt (by omega), zero_smul]⟩
      pure_ame := fun _ α' h1 h2 => by
        calc (tensorOp B α' * P').trace = (tensorOp B α' * (P' * P')).trace := by rw [hP'_idem]
          _ = (P' * tensorOp B α' * P').trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
          _ = 0 := by rw [hP'_kl α' h2 h1, Matrix.trace_zero] }
  -- Commutativity preservation: liftOp Bset is injective and multiplicative!
  refine ⟨hP'_qmds, hlift, fun hcomm S₁ S₂ hS₁ hS₂ => ?_⟩
  set Z₁ := Bset ∪ S₁.image (fun j => (e j).1)
  set Z₂ := Bset ∪ S₂.image (fun j => (e j).1)
  have hdisj1 : Disjoint Bset (S₁.image (fun j => (e j).1)) := by
    rw [Finset.disjoint_left]; intro i hiB hiS
    rcases Finset.mem_image.mp hiS with ⟨j, _, rfl⟩; exact (Finset.mem_compl.mp (e j).2) hiB
  have hdisj2 : Disjoint Bset (S₂.image (fun j => (e j).1)) := by
    rw [Finset.disjoint_left]; intro i hiB hiS
    rcases Finset.mem_image.mp hiS with ⟨j, _, rfl⟩; exact (Finset.mem_compl.mp (e j).2) hiB
  have hZ₁ : Z₁.card = d - 2 := by
    rw [Finset.card_union_of_disjoint hdisj1,
      Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h)), hS₁]; omega
  have hZ₂ : Z₂.card = d - 2 := by
    rw [Finset.card_union_of_disjoint hdisj2,
      Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h)), hS₂]; omega
  have hmul_eq := hcomm Z₁ Z₂ hZ₁ hZ₂
  rw [← hlift S₁, ← hlift S₂] at hmul_eq
  -- Evaluate at z0 : SubConfig Bset q (same extraction as hP'_idem)
  let z0 : SubConfig Bset q := fun _ => ⟨0, by have := B.hq; omega⟩
  ext x y
  have h1 := congr_fun (congr_fun hmul_eq (glueConfig Bset z0 (eC x))) (glueConfig Bset z0 (eC y))
  have hl_mul : ∀ A C : Op (n - Bset.card) q,
      (liftOp Bset (Matrix.of fun u v => A (fun j => u (e j)) (fun j => v (e j))) *
       liftOp Bset (Matrix.of fun u v => C (fun j => u (e j)) (fun j => v (e j))))
        (glueConfig Bset z0 (eC x)) (glueConfig Bset z0 (eC y)) = (A * C) x y := by
    intro A C
    simp only [Matrix.mul_apply, liftOp, Matrix.of_apply]
    let eG : (SubConfig Bset q × SubConfig Bsetᶜ q) ≃ QConfig n q :=
      { toFun := fun p => glueConfig Bset p.1 p.2
        invFun := fun w => (fun i => w i.1, fun i => w i.1)
        left_inv := fun ⟨z, wC⟩ => Prod.ext (funext fun i => by simp [glueConfig, i.2])
          (funext fun i => by simp [glueConfig, Finset.mem_compl.mp i.2])
        right_inv := fun w => funext fun i => by by_cases hi : i ∈ Bset <;> simp [glueConfig, hi] }
    rw [← Equiv.sum_comp eG, Fintype.sum_prod_type, Finset.sum_eq_single z0]
    · rw [← Equiv.sum_comp eC]
      refine Finset.sum_congr rfl fun w _ => ?_
      have h1' : ∀ i : {i // i ∈ Bset}, glueConfig Bset z0 (eC x) i.1 = eG (z0, eC w) i.1 :=
        fun i => by simp [eG, glueConfig, i.2]
      have h2' : ∀ i : {i // i ∈ Bset}, eG (z0, eC w) i.1 = glueConfig Bset z0 (eC y) i.1 :=
        fun i => by simp [eG, glueConfig, i.2]
      have hx' : (fun j => glueConfig Bset z0 (eC x) (e j).1) = x := by
        funext j; simp [glueConfig, Finset.mem_compl.mp (e j).2, eC]
      have hw' : (fun j => eG (z0, eC w) (e j).1) = w := by
        funext j; simp [eG, glueConfig, Finset.mem_compl.mp (e j).2, eC]
      have hy' : (fun j => glueConfig Bset z0 (eC y) (e j).1) = y := by
        funext j; simp [glueConfig, Finset.mem_compl.mp (e j).2, eC]
      rw [if_pos h1', if_pos h2', one_mul, one_mul, hx', hw', hy']
    · intro z _ hz
      refine Finset.sum_eq_zero fun wC _ => ?_
      have hnot : ¬ ∀ i : {i // i ∈ Bset}, glueConfig Bset z0 (eC x) i.1 = eG (z, wC) i.1 := by
        intro hall; apply hz; funext i
        have := hall i; simp [eG, glueConfig, i.2] at this; exact this.symm
      rw [if_neg hnot]; ring
    · intro h; exact absurd (Finset.mem_univ z0) h
  rw [hl_mul, hl_mul] at h1
  exact h1

/-- **Lemma 2(b) (`lem:shortening`, Polynomial Recovery)**:
For any QMDS code `P` (`d ≥ 4`), for any `U ⊂ [n]` with `|U| ≤ d - 3` and distinct `x, y ∉ U`,
`Π_{U ∪ {x}} * Π_{U ∪ {y}} = Π_U`. Consequently, if `{Π_Z : |Z| = d - 2}` pairwise commute,
then `P = Π_∅`, every `Π_U` (`|U| ≤ d - 2`), and every `E_S` (`|S| ≤ d - 2`) pairwise commute. -/
theorem qmds_poly_recovery {n q d : ℕ} {B : UnitaryErrorBasis q} {P : Op n q}
    (hP : IsQMDSCode n q d B P) (hd4 : 4 ≤ d) :
    (∀ (U : Finset (Fin n)) (x y : Fin n), U.card ≤ d - 3 → x ∉ U → y ∉ U → x ≠ y →
      liftedReduced (insert x U) P * liftedReduced (insert y U) P = liftedReduced U P) ∧
    ((∀ Z₁ Z₂ : Finset (Fin n), Z₁.card = d - 2 → Z₂.card = d - 2 →
        liftedReduced Z₁ P * liftedReduced Z₂ P = liftedReduced Z₂ P * liftedReduced Z₁ P) →
      (∀ U₁ U₂ : Finset (Fin n), U₁.card ≤ d - 2 → U₂.card ≤ d - 2 →
        liftedReduced U₁ P * liftedReduced U₂ P = liftedReduced U₂ P * liftedReduced U₁ P) ∧
      (∀ S₁ S₂ : Finset (Fin n), S₁.card ≤ d - 2 → S₂.card ≤ d - 2 →
        exactErrorOp B S₁ P * exactErrorOp B S₂ P = exactErrorOp B S₂ P * exactErrorOp B S₁ P)) := by
  -- Step 1: Prove Π_{U ∪ {x}} * Π_{U ∪ {y}} = Π_U using qmds_twirl_proj on U ∪ {x, y} (size ≤ d - 1)!
  have hinter : ∀ (U : Finset (Fin n)) (x y : Fin n), U.card ≤ d - 3 → x ∉ U → y ∉ U → x ≠ y →
      liftedReduced (insert x U) P * liftedReduced (insert y U) P = liftedReduced U P := by
    intro U x y hU hx hy hxy
    set Z := insert x (insert y U)
    have hZ : Z.card ≤ d - 1 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hx]), Finset.card_insert_of_notMem hy]; omega
    -- From qmds_twirl_proj Z, distinct terms E_α P E_αᴴ and E_β P E_βᴴ with supp ⊆ Z are orthogonal!
    -- Even better: directly prove (E_α P E_αᴴ) * (E_β P E_βᴴ) = 0 for α ≠ β with supp ⊆ Z via qmds_twirl_proj!
    -- Let Q_x = Π_{U ∪ {x}} - Π_U, Q_y = Π_{U ∪ {y}} - Π_U.
    -- Since Π_{U ∪ {x}} ≤ Π_Z and Π_U ≤ Π_{U ∪ {x}}, it suffices to show Q_x * Q_y = 0, Π_U * Q_y = 0, Q_x * Π_U = 0!
    -- All three follow from: if A ⊆ Z, B ⊆ Z are disjoint sets of multi-indices with supp ⊆ Z,
    -- then (∑_{α ∈ A} E_α P E_αᴴ) * (∑_{β ∈ B} E_β P E_βᴴ) = 0!
    have horth_set : ∀ (S₁ S₂ : Finset (BasisIdx n q)),
        (∀ α ∈ S₁, opSupp α ⊆ Z) → (∀ β ∈ S₂, opSupp β ⊆ Z) → Disjoint S₁ S₂ →
        (∑ α ∈ S₁, tensorOp B α * P * (tensorOp B α)ᴴ) *
        (∑ β ∈ S₂, tensorOp B β * P * (tensorOp B β)ᴴ) = 0 := by
      -- Prove pointwise: for α ≠ β with supp ⊆ Z, let T_α = E_α P E_αᴴ (orthogonal projectors summing to Π_Z)
      intro S₁ S₂ h1 h2 hdisj
      -- Since ∑_{α ∈ F_Z} T_α = Π_Z is idempotent and each T_α is an orthogonal projector (T_αᴴ = T_α, T_α² = T_α),
      -- Tr(T_α T_β) = 0 for α ≠ β, hence T_α T_β = 0!
      have hT_proj : ∀ α : BasisIdx n q,
          (tensorOp B α * P * (tensorOp B α)ᴴ)ᴴ = tensorOp B α * P * (tensorOp B α)ᴴ ∧
          (tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B α * P * (tensorOp B α)ᴴ) =
            tensorOp B α * P * (tensorOp B α)ᴴ := fun α =>
        ⟨by simp [Matrix.conjTranspose_mul, hP.herm, Matrix.mul_assoc], by
          calc (tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B α * P * (tensorOp B α)ᴴ)
              = tensorOp B α * P * ((tensorOp B α)ᴴ * tensorOp B α) * P * (tensorOp B α)ᴴ := by
                simp only [Matrix.mul_assoc]
            _ = tensorOp B α * P * (tensorOp B α)ᴴ := by
                rw [tensorOp_unitary_left, Matrix.mul_one, Matrix.mul_assoc (tensorOp B α), hP.idem]⟩
      obtain ⟨_, hZidem, _⟩ := qmds_twirl_proj hP Z hZ
      rw [← subset_twirl_eq B Z P] at hZidem
      let FZ := Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ Z)
      -- Take trace of (∑_{α ∈ FZ} T_α)² = ∑_{α ∈ FZ} T_α:
      -- ∑_{α, β ∈ FZ, α ≠ β} Tr(T_α T_β) = 0!
      have htr_off : ∑ α ∈ FZ, ∑ β ∈ FZ.erase α,
          ((tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B β * P * (tensorOp B β)ᴴ)).trace.re = 0 := by
        have h1' := congr_arg (fun M => M.trace.re) hZidem
        rw [Finset.sum_mul, Matrix.trace_sum, complex_re_sum] at h1'
        simp_rw [Finset.mul_sum, Matrix.trace_sum, complex_re_sum] at h1'
        have hsplit : ∑ α ∈ FZ, ∑ β ∈ FZ,
            ((tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B β * P * (tensorOp B β)ᴴ)).trace.re =
            (∑ α ∈ FZ, (tensorOp B α * P * (tensorOp B α)ᴴ).trace.re) +
            (∑ α ∈ FZ, ∑ β ∈ FZ.erase α,
              ((tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B β * P * (tensorOp B β)ᴴ)).trace.re) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun α hα => ?_
          rw [← Finset.add_sum_erase _ _ hα, (hT_proj α).2]
        rw [hsplit] at h1'; linarith
      have hnn : ∀ α ∈ FZ, ∀ β ∈ FZ.erase α,
          0 ≤ ((tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B β * P * (tensorOp B β)ᴴ)).trace.re := by
        intro α _ β _
        set Tα := tensorOp B α * P * (tensorOp B α)ᴴ
        set Tβ := tensorOp B β * P * (tensorOp B β)ᴴ
        have hfact : (Tα * Tβ).trace = ((Tα * Tβ)ᴴ * (Tα * Tβ)).trace :=
          trace_T_proj_mul_eq_normSq (hT_proj α).1 (hT_proj α).2 (hT_proj β).1 (hT_proj β).2
        rw [hfact]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, complex_re_sum]
        refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
        rw [mul_comm]; exact normSqC_nonneg _
      have hzero_pair : ∀ α ∈ FZ, ∀ β ∈ FZ, α ≠ β →
          (tensorOp B α * P * (tensorOp B α)ᴴ) * (tensorOp B β * P * (tensorOp B β)ᴴ) = 0 := by
        intro α hα β hβ hne
        have h1' := (Finset.sum_eq_zero_iff_of_nonneg (fun a ha => Finset.sum_nonneg (hnn a ha))).mp
          htr_off α hα
        have htr0 := (Finset.sum_eq_zero_iff_of_nonneg (hnn α hα)).mp h1' β
          (Finset.mem_erase.mpr ⟨hne.symm, hβ⟩)
        set Tα := tensorOp B α * P * (tensorOp B α)ᴴ
        set Tβ := tensorOp B β * P * (tensorOp B β)ᴴ
        have hfact : (Tα * Tβ).trace = ((Tα * Tβ)ᴴ * (Tα * Tβ)).trace :=
          trace_T_proj_mul_eq_normSq (hT_proj α).1 (hT_proj α).2 (hT_proj β).1 (hT_proj β).2
        rw [hfact] at htr0
        have hsum_sq : ∑ i : QConfig n q, ∑ j : QConfig n q, normSqC ((Tα * Tβ) i j) = 0 := by
          rw [← htr0]
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, complex_re_sum, normSqC]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
        ext i j
        have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
          Finset.sum_nonneg fun b _ => normSqC_nonneg _)).mp hsum_sq i (Finset.mem_univ i)
        have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => normSqC_nonneg _)).mp ha j (Finset.mem_univ j)
        exact (normSqC_eq_zero_iff _).mp hb
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun α hα => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun β hβ => ?_
      exact hzero_pair α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 α hα⟩)
        β (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 β hβ⟩)
        (Finset.disjoint_left.mp hdisj hα |> fun h => fun heq => h (heq ▸ hβ))
    -- Decompose Π_{U ∪ {x}} = Π_U + Q_x and Π_{U ∪ {y}} = Π_U + Q_y
    let FU := Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ U)
    let Fx := Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ insert x U ∧ x ∈ opSupp α)
    let Fy := Finset.univ.filter (fun α : BasisIdx n q => opSupp α ⊆ insert y U ∧ y ∈ opSupp α)
    have hsplit_x : liftedReduced (insert x U) P =
        liftedReduced U P + ∑ α ∈ Fx, tensorOp B α * P * (tensorOp B α)ᴴ := by
      rw [← subset_twirl_eq B (insert x U) P, ← subset_twirl_eq B U P, ← Finset.sum_union]
      · congr 1; ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fx]
        constructor
        · intro hsub
          by_cases hxα : x ∈ opSupp α
          · exact Or.inr ⟨hsub, hxα⟩
          · left; intro i hi
            rcases Finset.mem_insert.mp (hsub hi) with rfl | hiU
            · exact absurd hi hxα
            · exact hiU
        · rintro (h | ⟨h, _⟩)
          · exact h.trans (Finset.subset_insert x U)
          · exact h
      · rw [Finset.disjoint_left]; intro α hU' hx'
        exact hx ((Finset.mem_filter.mp hU').2 (Finset.mem_filter.mp hx').2.2)
    have hsplit_y : liftedReduced (insert y U) P =
        liftedReduced U P + ∑ α ∈ Fy, tensorOp B α * P * (tensorOp B α)ᴴ := by
      rw [← subset_twirl_eq B (insert y U) P, ← subset_twirl_eq B U P, ← Finset.sum_union]
      · congr 1; ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fy]
        constructor
        · intro hsub
          by_cases hyα : y ∈ opSupp α
          · exact Or.inr ⟨hsub, hyα⟩
          · left; intro i hi
            rcases Finset.mem_insert.mp (hsub hi) with rfl | hiU
            · exact absurd hi hyα
            · exact hiU
        · rintro (h | ⟨h, _⟩)
          · exact h.trans (Finset.subset_insert y U)
          · exact h
      · rw [Finset.disjoint_left]; intro α hU' hy'
        exact hy ((Finset.mem_filter.mp hU').2 (Finset.mem_filter.mp hy').2.2)
    rw [hsplit_x, hsplit_y, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have hUidem := (qmds_twirl_proj hP U (by omega)).2.1
    have hU_Fy : liftedReduced U P * (∑ α ∈ Fy, tensorOp B α * P * (tensorOp B α)ᴴ) = 0 := by
      rw [← subset_twirl_eq B U P]
      refine horth_set _ _ (fun α hα => (Finset.mem_filter.mp hα).2.trans
        ((Finset.subset_insert y U).trans (Finset.subset_insert x _)))
        (fun β hβ => (Finset.mem_filter.mp hβ).2.1.trans (Finset.subset_insert x _)) ?_
      rw [Finset.disjoint_left]; intro α h1 h2
      exact hy ((Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.2)
    have hFx_U : (∑ α ∈ Fx, tensorOp B α * P * (tensorOp B α)ᴴ) * liftedReduced U P = 0 := by
      rw [← subset_twirl_eq B U P]
      refine horth_set _ _ (fun α hα => (Finset.mem_filter.mp hα).2.1.trans
        (Finset.insert_subset_insert x (Finset.subset_insert y U)))
        (fun β hβ => (Finset.mem_filter.mp hβ).2.trans
          ((Finset.subset_insert y U).trans (Finset.subset_insert x _))) ?_
      rw [Finset.disjoint_left]; intro α h1 h2
      exact hx ((Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.2)
    have hFx_Fy : (∑ α ∈ Fx, tensorOp B α * P * (tensorOp B α)ᴴ) *
        (∑ β ∈ Fy, tensorOp B β * P * (tensorOp B β)ᴴ) = 0 := by
      refine horth_set _ _ (fun α hα => (Finset.mem_filter.mp hα).2.1.trans
        (Finset.insert_subset_insert x (Finset.subset_insert y U)))
        (fun β hβ => (Finset.mem_filter.mp hβ).2.1.trans (Finset.subset_insert x _)) ?_
      rw [Finset.disjoint_left]; intro α h1 h2
      have hx_in := (Finset.mem_filter.mp h1).2.2
      have hsub := (Finset.mem_filter.mp h2).2.1 hx_in
      rcases Finset.mem_insert.mp hsub with rfl | hxU
      · exact hxy rfl
      · exact hx hxU
    rw [hUidem, hU_Fy, hFx_U, hFx_Fy, add_zero, add_zero, add_zero]
  -- Step 2: Downward induction showing every Π_U (|U| ≤ d - 2) commutes with any matrix M that commutes with all Π_Z (|Z| = d - 2)!
  refine ⟨hinter, fun hcomm => ?_⟩
  have hcomm_all : ∀ (M : Op n q),
      (∀ Z : Finset (Fin n), Z.card = d - 2 → M * liftedReduced Z P = liftedReduced Z P * M) →
      ∀ k : ℕ, ∀ U : Finset (Fin n), U.card + k = d - 2 →
        M * liftedReduced U P = liftedReduced U P * M := by
    intro M hM k
    induction k with
    | zero =>
      intro U hU; exact hM U (by omega)
    | succ k ih =>
      intro U hU
      -- Since |U| ≤ d - 3 and n ≥ 2d - 2 ≥ d + 2, |Uᶜ| = n - |U| ≥ 2, so ∃ distinct x, y ∉ U!
      have hcompl : 2 ≤ Uᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]; have := hP.hn; omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < Uᶜ.card)
      have hxU : x ∉ U := Finset.mem_compl.mp hx
      have hyU : y ∉ U := Finset.mem_compl.mp hy
      have hUx : (insert x U).card + k = d - 2 := by rw [Finset.card_insert_of_notMem hxU]; omega
      have hUy : (insert y U).card + k = d - 2 := by rw [Finset.card_insert_of_notMem hyU]; omega
      rw [← hinter U x y (by omega) hxU hyU hxy]
      calc M * (liftedReduced (insert x U) P * liftedReduced (insert y U) P)
          = (M * liftedReduced (insert x U) P) * liftedReduced (insert y U) P := by rw [Matrix.mul_assoc]
        _ = (liftedReduced (insert x U) P * M) * liftedReduced (insert y U) P := by rw [ih _ hUx]
        _ = liftedReduced (insert x U) P * (M * liftedReduced (insert y U) P) := by rw [Matrix.mul_assoc]
        _ = liftedReduced (insert x U) P * (liftedReduced (insert y U) P * M) := by rw [ih _ hUy]
        _ = (liftedReduced (insert x U) P * liftedReduced (insert y U) P) * M := by rw [Matrix.mul_assoc]
  have hP_comm : ∀ U₁ U₂ : Finset (Fin n), U₁.card ≤ d - 2 → U₂.card ≤ d - 2 →
      liftedReduced U₁ P * liftedReduced U₂ P = liftedReduced U₂ P * liftedReduced U₁ P := by
    intro U₁ U₂ h1 h2
    have hZ_U₁ : ∀ Z : Finset (Fin n), Z.card = d - 2 →
        liftedReduced Z P * liftedReduced U₁ P = liftedReduced U₁ P * liftedReduced Z P := fun Z hZ =>
      hcomm_all (liftedReduced Z P) (fun Z' hZ' => hcomm Z Z' hZ hZ') (d - 2 - U₁.card) U₁ (by omega)
    exact (hcomm_all (liftedReduced U₁ P) (fun Z hZ => (hZ_U₁ Z hZ).symm) (d - 2 - U₂.card) U₂ (by omega))
  refine ⟨hP_comm, fun S₁ S₂ h1 h2 => ?_⟩
  rw [exactErrorOp_mobius B S₁ P, exactErrorOp_mobius B S₂ P, Finset.sum_mul]
  trans ∑ U ∈ S₁.powerset, ∑ V ∈ S₂.powerset,
      ((-1 : ℂ) ^ (S₁ \ U).card) • liftedReduced U P * (((-1 : ℂ) ^ (S₂ \ V).card) • liftedReduced V P)
  · refine Finset.sum_congr rfl fun U _ => Finset.mul_sum _ _ _
  · rw [Finset.sum_comm]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun V hV => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUle : U.card ≤ d - 2 := (Finset.card_le_card (Finset.mem_powerset.mp hU)).trans h1
    have hVle : V.card ≤ d - 2 := (Finset.card_le_card (Finset.mem_powerset.mp hV)).trans h2
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hP_comm U V hUle hVle,
      smul_smul, smul_smul, mul_comm]

end

end InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds
