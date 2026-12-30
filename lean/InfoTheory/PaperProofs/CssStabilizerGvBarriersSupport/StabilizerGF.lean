import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-!
# Finite-Length Coset-Leader Generating-Function Bounds for Stabilizer Codes

Formalizes Theorem 1 (Parts 1–3) of `css-stabilizer-gv-barriers`:
- Pauli symplectic space `(ZMod 2 × ZMod 2)^n`, stabilizer codes `S ≤ S^⊥ = D`,
  weight enumerators `W_S(z)`, `W_D(z)`, Pauli MacWilliams identity, and
  coset-leader generating function `L(z)`.
- **Theorem 1(1)** (`thm:stab-gf` Part 1): Pauli Cauchy–Schwarz ratio bound
  `L(z) ≥ 2^(k-n) (1 + 3 z)^n W_S(t) / W_S(b)`, crossover `t ≥ b ↔ z ≤ 1/9`,
  and exact equality when `S = ⊥`.
- **Theorem 1(2)** (`thm:stab-gf` Part 2): Full Pivot-Fourier bound with double-pivot
  bonus `((1 + 3 z) / (1 + z)^2)^a W_S(t)`, plus existence of a coordinate pivot set
  for every stabilizer code `S`.
- **Theorem 1(3)** (`thm:stab-gf` Part 3): Isotropic MacWilliams perfect-square bound
  `W_S(b) ≤ 2^(k-n) ((1 + 3 √z)^2 / (1 + 3 z))^n W_S(s_1)` with `s_1 = (1-b)/(1+3b) < t`.
-/

open scoped BigOperators Classical
open Real Finset

namespace InfoTheory.PaperProofs.CssStabilizerGvBarriers

lemma sum_zmod2 {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide
lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide
lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

/-- Single-qubit Pauli vector `𝔽₂²`. -/
abbrev Pauli1 := ZMod 2 × ZMod 2

lemma pauli1_cases (a : Pauli1) :
    a = (0, 0) ∨ a = (0, 1) ∨ a = (1, 0) ∨ a = (1, 1) := by
  rcases a with ⟨a1, a2⟩
  rcases zmod2_cases a1 with rfl | rfl <;> rcases zmod2_cases a2 with rfl | rfl <;> simp

lemma sum_pauli1 {α : Type*} [AddCommMonoid α] (f : Pauli1 → α) :
    ∑ x : Pauli1, f x = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_zmod2]
  abel

/-- `n`-qubit Pauli vector `(𝔽₂²)ⁿ`. -/
abbrev PauliVec (n : ℕ) := Fin n → Pauli1

/-- `n`-qubit Pauli subspace over `𝔽₂`. -/
abbrev PauliSubspace (n : ℕ) := Submodule (ZMod 2) (PauliVec n)

/-- Single-qubit symplectic inner product `[(x₁,z₁), (x₂,z₂)] = x₁ z₂ + z₁ x₂`. -/
def symp1 (a b : Pauli1) : ZMod 2 := a.1 * b.2 + a.2 * b.1

lemma symp1_comm (a b : Pauli1) : symp1 a b = symp1 b a := by
  unfold symp1; ring

lemma symp1_self (a : Pauli1) : symp1 a a = 0 := by
  unfold symp1
  have h : a.1 * a.2 + a.2 * a.1 = (2 : ZMod 2) * (a.1 * a.2) := by ring
  rw [h]; simp [show (2 : ZMod 2) = 0 by decide]

/-- `n`-qubit symplectic inner product. -/
def symp {n : ℕ} (x y : PauliVec n) : ZMod 2 := ∑ j : Fin n, symp1 (x j) (y j)

lemma symp_comm {n : ℕ} (x y : PauliVec n) : symp x y = symp y x := by
  unfold symp; exact Finset.sum_congr rfl fun j _ => symp1_comm _ _

lemma symp_self {n : ℕ} (x : PauliVec n) : symp x x = 0 := by
  unfold symp; simp [symp1_self]

lemma symp_add_left {n : ℕ} (x y w : PauliVec n) : symp (x + y) w = symp x w + symp y w := by
  unfold symp symp1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring

lemma symp_add_right {n : ℕ} (x y w : PauliVec n) : symp x (y + w) = symp x y + symp x w := by
  rw [symp_comm, symp_add_left, symp_comm y, symp_comm w]

lemma symp_smul_left {n : ℕ} (c : ZMod 2) (x y : PauliVec n) : symp (c • x) y = c * symp x y := by
  unfold symp symp1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Symplectic bilinear form on `PauliVec n`. -/
def sympForm (n : ℕ) : LinearMap.BilinForm (ZMod 2) (PauliVec n) :=
  LinearMap.mk₂ (ZMod 2) symp
    (fun x y w => symp_add_left x y w)
    (fun c x y => symp_smul_left c x y)
    (fun x y w => symp_add_right x y w)
    (fun c x y => by rw [symp_comm, symp_smul_left, symp_comm]; rfl)

lemma sympForm_apply {n : ℕ} (x y : PauliVec n) : sympForm n x y = symp x y := rfl

lemma sympForm_nondegenerate (n : ℕ) : (sympForm n).Nondegenerate := by
  constructor
  · intro x hx
    ext j
    · have h := hx (Pi.single j ((0, 1) : Pauli1))
      rw [sympForm_apply, symp] at h
      have hs : ∑ i : Fin n, symp1 (x i) ((Pi.single j ((0, 1) : Pauli1) : PauliVec n) i) = (x j).1 := by
        rw [Finset.sum_eq_single j]
        · simp [symp1]
        · intro i _ hij; rw [Pi.single_eq_of_ne hij]; simp [symp1]
        · intro h; exact absurd (Finset.mem_univ j) h
      rwa [hs] at h
    · have h := hx (Pi.single j ((1, 0) : Pauli1))
      rw [sympForm_apply, symp] at h
      have hs : ∑ i : Fin n, symp1 (x i) ((Pi.single j ((1, 0) : Pauli1) : PauliVec n) i) = (x j).2 := by
        rw [Finset.sum_eq_single j]
        · simp [symp1]
        · intro i _ hij; rw [Pi.single_eq_of_ne hij]; simp [symp1]
        · intro h; exact absurd (Finset.mem_univ j) h
      rwa [hs] at h
  · intro x hx
    ext j
    · have h := hx (Pi.single j ((0, 1) : Pauli1))
      rw [sympForm_apply, symp_comm, symp] at h
      have hs : ∑ i : Fin n, symp1 (x i) ((Pi.single j ((0, 1) : Pauli1) : PauliVec n) i) = (x j).1 := by
        rw [Finset.sum_eq_single j]
        · simp [symp1]
        · intro i _ hij; rw [Pi.single_eq_of_ne hij]; simp [symp1]
        · intro h; exact absurd (Finset.mem_univ j) h
      rwa [hs] at h
    · have h := hx (Pi.single j ((1, 0) : Pauli1))
      rw [sympForm_apply, symp_comm, symp] at h
      have hs : ∑ i : Fin n, symp1 (x i) ((Pi.single j ((1, 0) : Pauli1) : PauliVec n) i) = (x j).2 := by
        rw [Finset.sum_eq_single j]
        · simp [symp1]
        · intro i _ hij; rw [Pi.single_eq_of_ne hij]; simp [symp1]
        · intro h; exact absurd (Finset.mem_univ j) h
      rwa [hs] at h

lemma sympForm_refl (n : ℕ) : (sympForm n).IsRefl := by
  intro x y h
  rw [sympForm_apply, symp_comm]; exact h

/-- Symplectic dual `S^⊥` of a Pauli subspace `S ⊆ (𝔽₂²)ⁿ`. -/
def sympDual {n : ℕ} (S : PauliSubspace n) : PauliSubspace n :=
  (sympForm n).orthogonal S

lemma mem_sympDual_iff {n : ℕ} {S : PauliSubspace n} {x : PauliVec n} :
    x ∈ sympDual S ↔ ∀ u ∈ S, symp u x = 0 := Iff.rfl

lemma finrank_pauliVec (n : ℕ) : Module.finrank (ZMod 2) (PauliVec n) = 2 * n := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_prod, Module.finrank_self]; ring

lemma sympDual_dim {n : ℕ} (S : PauliSubspace n) :
    Module.finrank (ZMod 2) (sympDual S) = 2 * n - Module.finrank (ZMod 2) S := by
  rw [sympDual, LinearMap.BilinForm.finrank_orthogonal (sympForm_nondegenerate n), finrank_pauliVec]

lemma sympDual_sympDual {n : ℕ} (S : PauliSubspace n) : sympDual (sympDual S) = S :=
  LinearMap.BilinForm.orthogonal_orthogonal (sympForm_nondegenerate n) (sympForm_refl n) S

lemma pauliSubspace_card {n : ℕ} (U : PauliSubspace n) :
    Nat.card U = 2 ^ Module.finrank (ZMod 2) U := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- Single-qubit Pauli weight `|a| ∈ {0, 1}`. -/
def wt1 (a : Pauli1) : ℕ := if a = 0 then 0 else 1

/-- `n`-qubit Pauli weight `|x| = ∑_j |x_j|`. -/
def pauliWeight {n : ℕ} (x : PauliVec n) : ℕ := ∑ j : Fin n, wt1 (x j)

lemma pauliWeight_zero {n : ℕ} : pauliWeight (0 : PauliVec n) = 0 := by
  simp [pauliWeight, wt1]

lemma pauliWeight_le {n : ℕ} (x : PauliVec n) : pauliWeight x ≤ n := by
  calc pauliWeight x = ∑ j : Fin n, wt1 (x j) := rfl
    _ ≤ ∑ _j : Fin n, 1 := Finset.sum_le_sum fun j _ => by unfold wt1; split_ifs <;> omega
    _ = n := by simp

/-- Real sign character `(-1)^c` for `c : ZMod 2`. -/
def signChar (c : ZMod 2) : ℝ := if c = 0 then 1 else -1

lemma signChar_zero : signChar 0 = 1 := rfl
lemma signChar_one : signChar 1 = -1 := by unfold signChar; simp [show (1 : ZMod 2) ≠ 0 by decide]
lemma signChar_add (a b : ZMod 2) : signChar (a + b) = signChar a * signChar b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [signChar, zmod2_one_add_one, zmod2_one_ne_zero]

/-- Character indicator of the symplectic dual `S^⊥`. -/
lemma sum_signChar_symp {n : ℕ} (S : PauliSubspace n) (x : PauliVec n) :
    ∑ u : S, signChar (symp u.1 x) = if x ∈ sympDual S then (Fintype.card S : ℝ) else 0 := by
  classical
  split_ifs with hx
  · have h1 : ∀ u : S, signChar (symp u.1 x) = 1 := fun u => by
      rw [mem_sympDual_iff] at hx; rw [hx u.1 u.2, signChar_zero]
    simp [h1]
  · rw [mem_sympDual_iff] at hx
    push_neg at hx
    obtain ⟨u0, hu0, hne⟩ := hx
    have h1 : symp u0 x = 1 := by
      rcases zmod2_cases (symp u0 x) with h | h
      · exact absurd h hne
      · exact h
    let e : S ≃ S := Equiv.addLeft ⟨u0, hu0⟩
    have hneg : ∑ u : S, signChar (symp u.1 x) = - ∑ u : S, signChar (symp u.1 x) := by
      conv_lhs => rw [← Equiv.sum_comp e]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      change signChar (symp (u0 + u.1) x) = - signChar (symp u.1 x)
      rw [symp_add_left, h1, signChar_add, signChar_one]; ring
    linarith

/-- Pauli weight enumerator `W_U(z) = ∑_{x ∈ U} z^{|x|}` of a subspace `U`. -/
noncomputable def weightEnum {n : ℕ} (U : PauliSubspace n) (z : ℝ) : ℝ :=
  ∑ x : U, z ^ pauliWeight x.1

lemma weightEnum_ge_one {n : ℕ} (U : PauliSubspace n) {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ weightEnum U z := by
  classical
  unfold weightEnum
  have h0 : (⟨0, U.zero_mem⟩ : U) ∈ (Finset.univ : Finset U) := Finset.mem_univ _
  calc (1 : ℝ) = z ^ pauliWeight (0 : PauliVec n) := by simp [pauliWeight_zero]
    _ ≤ ∑ x : U, z ^ pauliWeight x.1 :=
      Finset.single_le_sum (f := fun x : U => z ^ pauliWeight x.1)
        (fun x _ => pow_nonneg hz _) h0

lemma weightEnum_mono_z {n : ℕ} (U : PauliSubspace n) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hle : z₁ ≤ z₂) :
    weightEnum U z₁ ≤ weightEnum U z₂ := by
  unfold weightEnum
  exact Finset.sum_le_sum fun x _ => pow_le_pow_left₀ hz₁ hle _

lemma weightEnum_mono_sub {n : ℕ} {U V : PauliSubspace n} (hUV : U ≤ V) {z : ℝ} (hz : 0 ≤ z) :
    weightEnum U z ≤ weightEnum V z := by
  classical
  unfold weightEnum
  let f : U ↪ V := ⟨fun x => ⟨x.1, hUV x.2⟩, fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  calc ∑ x : U, z ^ pauliWeight x.1
      = ∑ y ∈ Finset.univ.map f, z ^ pauliWeight y.1 := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ y : V, z ^ pauliWeight y.1 :=
        Finset.sum_le_univ_sum_of_nonneg fun y => pow_nonneg hz _

/-- Single-qubit Pauli-Fourier transform: `∑_ξ (-1)^{[ω, ξ]} z^{|ξ|} = (1 + 3 z) t^{|ω|}`. -/
lemma singleQubit_fourier (ω : Pauli1) {z : ℝ} (hz : 0 < z) :
    ∑ ξ : Pauli1, signChar (symp1 ω ξ) * z ^ wt1 ξ =
      (1 + 3 * z) * ((1 - z) / (1 + 3 * z)) ^ wt1 ω := by
  have h13 : 1 + 3 * z ≠ 0 := by linarith
  rcases pauli1_cases ω with rfl | rfl | rfl | rfl <;>
  · rw [sum_pauli1]
    simp [symp1, signChar, wt1, zmod2_one_add_one, zmod2_two_eq_zero, zmod2_one_ne_zero, Prod.mk_eq_zero]
    try field_simp [h13]
    try ring

/-- Product factorization of `∑_{x : PauliVec n} ∏_j f j (x j) = ∏_j ∑_ξ f j ξ`. -/
lemma sum_pauliVec_prod {n : ℕ} (f : Fin n → Pauli1 → ℝ) :
    ∑ x : PauliVec n, ∏ j : Fin n, f j (x j) = ∏ j : Fin n, ∑ ξ : Pauli1, f j ξ :=
  (Fintype.prod_sum f).symm

/-- **Pauli MacWilliams Identity (`eq:macwilliams-pauli`):**
for any subspace `S ⊆ (𝔽₂²)ⁿ` of dimension `n - k` and `z > 0`,
`W_{S^⊥}(z) = 2^{k - n} (1 + 3 z)^n W_S((1 - z)/(1 + 3 z))`. -/
theorem macwilliams_pauli {n k : ℕ} (S : PauliSubspace n)
    (hdim : Module.finrank (ZMod 2) S = n - k) (hk : k ≤ n) {z : ℝ} (hz : 0 < z) :
    weightEnum (sympDual S) z =
      ((2 : ℝ) ^ (n - k))⁻¹ * (1 + 3 * z) ^ n * weightEnum S ((1 - z) / (1 + 3 * z)) := by
  classical
  have hcardS : (Fintype.card S : ℝ) = (2 : ℝ) ^ (n - k) := by
    have hc : Fintype.card S = 2 ^ (n - k) := by
      rw [← Nat.card_eq_fintype_card, pauliSubspace_card, hdim]
    exact_mod_cast hc
  have hcard_pos : (0 : ℝ) < (Fintype.card S : ℝ) := by rw [hcardS]; positivity
  -- Express `|S| * W_{S^⊥}(z)` as a double sum over `x ∈ PauliVec n` and `u ∈ S`:
  have h1 : (Fintype.card S : ℝ) * weightEnum (sympDual S) z =
      ∑ x : PauliVec n, (∑ u : S, signChar (symp u.1 x)) * z ^ pauliWeight x := by
    simp_rw [sum_signChar_symp, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    unfold weightEnum
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => x.1) (fun x _ => by simp [x.2])
      (fun a b _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ => rfl)
  have h2 : ∑ x : PauliVec n, (∑ u : S, signChar (symp u.1 x)) * z ^ pauliWeight x =
      ∑ u : S, ∑ x : PauliVec n, signChar (symp u.1 x) * z ^ pauliWeight x := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  have h3 : ∀ u : PauliVec n,
      ∑ x : PauliVec n, signChar (symp u x) * z ^ pauliWeight x =
      (1 + 3 * z) ^ n * ((1 - z) / (1 + 3 * z)) ^ pauliWeight u := by
    intro u
    have hprod : ∀ x : PauliVec n,
        signChar (symp u x) * z ^ pauliWeight x =
        ∏ j : Fin n, (signChar (symp1 (u j) (x j)) * z ^ wt1 (x j)) := by
      intro x
      unfold pauliWeight
      rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
      congr 1
      unfold symp
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp [signChar_zero]
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.prod_insert has, signChar_add, ih]
    simp_rw [hprod]
    rw [show (∑ x : PauliVec n, ∏ j : Fin n, (signChar (symp1 (u j) (x j)) * z ^ wt1 (x j))) =
        ∏ j : Fin n, ∑ ξ : Pauli1, (signChar (symp1 (u j) ξ) * z ^ wt1 ξ) from
      (Fintype.prod_sum (fun j ξ => signChar (symp1 (u j) ξ) * z ^ wt1 ξ)).symm]
    simp_rw [singleQubit_fourier _ hz]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum]
    rfl
  rw [h2] at h1
  simp_rw [h3] at h1
  rw [← Finset.mul_sum] at h1
  have heq : (2 : ℝ) ^ (n - k) * weightEnum (sympDual S) z =
      (1 + 3 * z) ^ n * weightEnum S ((1 - z) / (1 + 3 * z)) := by
    rw [← hcardS]; exact h1
  have h2ne : ((2 : ℝ) ^ (n - k)) ≠ 0 := by positivity
  calc weightEnum (sympDual S) z
      = ((2 : ℝ) ^ (n - k))⁻¹ * ((2 : ℝ) ^ (n - k) * weightEnum (sympDual S) z) := by
          field_simp [h2ne]
    _ = ((2 : ℝ) ^ (n - k))⁻¹ * ((1 + 3 * z) ^ n * weightEnum S ((1 - z) / (1 + 3 * z))) := by rw [heq]
    _ = ((2 : ℝ) ^ (n - k))⁻¹ * (1 + 3 * z) ^ n * weightEnum S ((1 - z) / (1 + 3 * z)) := by ring

/-- Submodule `S` viewed inside `D = sympDual S` when `S ≤ sympDual S`. -/
def stabInDual {n : ℕ} (S : PauliSubspace n) : Submodule (ZMod 2) (sympDual S) :=
  S.comap (sympDual S).subtype

/-- Coset space `D / S` for a stabilizer code `S ≤ sympDual S`. -/
abbrev PauliCoset {n : ℕ} (S : PauliSubspace n) := (sympDual S) ⧸ stabInDual S

/-- Nonempty finset of Pauli representatives in a coset `C ∈ D / S`. -/
noncomputable def cosetElems {n : ℕ} (S : PauliSubspace n) (C : PauliCoset S) :
    Finset (sympDual S) := by
  classical
  exact Finset.univ.filter fun x => Submodule.Quotient.mk x = C

lemma cosetElems_nonempty {n : ℕ} (S : PauliSubspace n) (C : PauliCoset S) :
    (cosetElems S C).Nonempty := by
  classical
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ C
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Coset-leader weight `w(C) = min_{x ∈ C} |x|`. -/
noncomputable def cosetWeight {n : ℕ} (S : PauliSubspace n) (C : PauliCoset S) : ℕ :=
  (cosetElems S C).inf' (cosetElems_nonempty S C) (fun x => pauliWeight x.1)

lemma cosetWeight_le {n : ℕ} (S : PauliSubspace n) (x : sympDual S) :
    cosetWeight S (Submodule.Quotient.mk x) ≤ pauliWeight x.1 := by
  classical
  exact Finset.inf'_le (s := cosetElems S (Submodule.Quotient.mk x))
    (f := fun y : sympDual S => pauliWeight y.1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)

lemma exists_coset_leader {n : ℕ} (S : PauliSubspace n) (C : PauliCoset S) :
    ∃ x ∈ cosetElems S C, pauliWeight x.1 = cosetWeight S C := by
  classical
  obtain ⟨x, hx, h⟩ := Finset.exists_mem_eq_inf' (cosetElems_nonempty S C) (fun y : sympDual S => pauliWeight y.1)
  exact ⟨x, hx, h.symm⟩

lemma cosetWeight_zero {n : ℕ} (S : PauliSubspace n) :
    cosetWeight S (0 : PauliCoset S) = 0 := by
  apply Nat.eq_zero_of_le_zero
  have h := cosetWeight_le S (0 : sympDual S)
  simpa [pauliWeight_zero] using h

/-- Coset-leader generating function `L(z) = ∑_{C ∈ D / S} z^{w(C)}`. -/
noncomputable def cosetGF {n : ℕ} (S : PauliSubspace n) (z : ℝ) : ℝ :=
  ∑ C : PauliCoset S, z ^ cosetWeight S C

lemma cosetGF_ge_one {n : ℕ} (S : PauliSubspace n) {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ cosetGF S z := by
  classical
  unfold cosetGF
  calc (1 : ℝ) = z ^ cosetWeight S (0 : PauliCoset S) := by simp [cosetWeight_zero]
    _ ≤ ∑ C : PauliCoset S, z ^ cosetWeight S C :=
      Finset.single_le_sum (f := fun C : PauliCoset S => z ^ cosetWeight S C)
        (fun C _ => pow_nonneg hz _) (Finset.mem_univ _)

lemma cosetGF_mono {n : ℕ} (S : PauliSubspace n) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hle : z₁ ≤ z₂) :
    cosetGF S z₁ ≤ cosetGF S z₂ := by
  unfold cosetGF
  exact Finset.sum_le_sum fun C _ => pow_le_pow_left₀ hz₁ hle _

/-- Parameters `t, b, s₁` of Theorem 1 (`eq:t-b-s1`). -/
noncomputable def stabT (z : ℝ) : ℝ := (1 - z) / (1 + 3 * z)
noncomputable def stabB (z : ℝ) : ℝ := (2 * sqrt z + 2 * z) / (1 + 3 * z)
noncomputable def stabS1 (z : ℝ) : ℝ := ((1 - sqrt z) / (1 + 3 * sqrt z)) ^ 2

/-- Crossover `t ≥ b ↔ z ≤ 1/9` on `(0, 1]`. -/
lemma stabT_ge_stabB_iff {z : ℝ} (hz0 : 0 < z) :
    stabB z ≤ stabT z ↔ z ≤ 1 / 9 := by
  unfold stabT stabB
  have h13 : 0 < 1 + 3 * z := by linarith
  rw [div_le_div_iff_of_pos_right h13]
  have hsq : sqrt z ^ 2 = z := sq_sqrt hz0.le
  have hs0 : 0 < sqrt z := sqrt_pos.mpr hz0
  constructor
  · intro h
    have h1 : (3 * sqrt z - 1) * (sqrt z + 1) ≤ 0 := by nlinarith
    have h2 : 3 * sqrt z ≤ 1 := by nlinarith
    nlinarith
  · intro h
    have h1 : sqrt z ≤ 1 / 3 := by nlinarith
    nlinarith

/-- Single-qubit shifted Pauli-Fourier kernel `ψ(σ, ω) = ∑_ξ (-1)^{[ω, ξ]} z^{(|ξ| + |ξ + σ|)/2}`. -/
noncomputable def shiftedKernel1 (z : ℝ) (σ ω : Pauli1) : ℝ :=
  ∑ ξ : Pauli1, signChar (symp1 ω ξ) * (sqrt z) ^ (wt1 ξ + wt1 (ξ + σ))

/-- Exact pointwise bound `0 ≤ ψ(σ, ω) ≤ (1 + 3 z) b^{|σ|} t^{|ω|}` (Table 1). -/
lemma shiftedKernel1_bounds (σ ω : Pauli1) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ shiftedKernel1 z σ ω ∧
    shiftedKernel1 z σ ω ≤ (1 + 3 * z) * (stabB z) ^ wt1 σ * (stabT z) ^ wt1 ω := by
  have h13 : 0 < 1 + 3 * z := by linarith
  have hs0 : 0 < sqrt z := sqrt_pos.mpr hz0
  have hs1 : sqrt z ≤ 1 := by
    have : sqrt z ≤ sqrt 1 := sqrt_le_sqrt hz1
    simpa using this
  have hsq : sqrt z ^ 2 = z := sq_sqrt hz0.le
  unfold shiftedKernel1 stabB stabT
  rcases pauli1_cases σ with rfl | rfl | rfl | rfl <;>
    rcases pauli1_cases ω with rfl | rfl | rfl | rfl <;>
  · constructor <;>
    · rw [sum_pauli1]
      simp [symp1, signChar, wt1, zmod2_one_add_one, zmod2_two_eq_zero, zmod2_one_ne_zero,
        Prod.mk_eq_zero, Prod.mk_add_mk, abs_of_pos hs0]
      try field_simp [h13.ne']
      try nlinarith [sq_nonneg (sqrt z - 1), hsq]

set_option maxHeartbeats 400000 in
/-- **Theorem 1(1) (`thm:stab-gf` Part 1) — Pauli Cauchy–Schwarz Ratio Bound:**
for every binary `[[n, k]]` stabilizer code `S ≤ S^⊥` (`dim S = n - k`) and `z ∈ (0, 1]`,
`2^{k-n} (1 + 3 z)^n W_S(t) / W_S(b) ≤ L(z)`, with exact equality when `S = ⊥`. -/
theorem stab_cauchy_schwarz_ratio {n k : ℕ} (S : PauliSubspace n) (hiso : S ≤ sympDual S)
    (hdim : Module.finrank (ZMod 2) S = n - k) (hk : k ≤ n)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    ((2 : ℝ) ^ (n - k))⁻¹ * (1 + 3 * z) ^ n * (weightEnum S (stabT z) / weightEnum S (stabB z)) ≤
      cosetGF S z := by
  classical
  have hD_ge1 : 1 ≤ weightEnum (sympDual S) z := weightEnum_ge_one _ hz0.le
  have hS_b_ge1 : 1 ≤ weightEnum S (stabB z) := by
    apply weightEnum_ge_one
    unfold stabB; positivity
  -- Step 1: Cauchy-Schwarz across cosets: `W_D(z)^2 ≤ L(z) * ∑_C (∑_{x ∈ C} √(z^{|x|}))^2`:
  have hcs : weightEnum (sympDual S) z ^ 2 ≤
      cosetGF S z * ∑ C : PauliCoset S, (∑ x ∈ cosetElems S C, (sqrt z) ^ pauliWeight x.1) ^ 2 := by
    have hsplit : weightEnum (sympDual S) z =
        ∑ C : PauliCoset S, ∑ x ∈ cosetElems S C, z ^ pauliWeight x.1 := by
      unfold weightEnum cosetElems
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : sympDual S => (Submodule.Quotient.mk x : PauliCoset S))
        (fun _ _ => Finset.mem_univ _)]
    have hbound_C : ∀ C : PauliCoset S,
        ∑ x ∈ cosetElems S C, z ^ pauliWeight x.1 ≤
          sqrt (z ^ cosetWeight S C) * ∑ x ∈ cosetElems S C, (sqrt z) ^ pauliWeight x.1 := by
      intro C
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have hwx : cosetWeight S C ≤ pauliWeight x.1 := by
        have hmk : Submodule.Quotient.mk x = C := (Finset.mem_filter.mp hx).2
        rw [← hmk]; exact cosetWeight_le S x
      have hpow : z ^ pauliWeight x.1 ≤ z ^ cosetWeight S C :=
        pow_le_pow_of_le_one hz0.le hz1 hwx
      have hsqx : (sqrt z) ^ pauliWeight x.1 = sqrt (z ^ pauliWeight x.1) := by
        induction pauliWeight x.1 with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ, ih, Real.sqrt_mul (pow_nonneg hz0.le m)]
      rw [hsqx]
      have hle : sqrt (z ^ pauliWeight x.1) ≤ sqrt (z ^ cosetWeight S C) := sqrt_le_sqrt hpow
      have hmul := mul_le_mul_of_nonneg_right hle (sqrt_nonneg (z ^ pauliWeight x.1))
      rwa [mul_self_sqrt (pow_nonneg hz0.le _)] at hmul
    have hWD_le : weightEnum (sympDual S) z ≤
        ∑ C : PauliCoset S, sqrt (z ^ cosetWeight S C) * ∑ x ∈ cosetElems S C, (sqrt z) ^ pauliWeight x.1 := by
      rw [hsplit]; exact Finset.sum_le_sum fun C _ => hbound_C C
    have hsq_le : weightEnum (sympDual S) z ^ 2 ≤
        (∑ C : PauliCoset S, sqrt (z ^ cosetWeight S C) * ∑ x ∈ cosetElems S C, (sqrt z) ^ pauliWeight x.1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hWD_le 2
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (PauliCoset S))
      (fun C => sqrt (z ^ cosetWeight S C))
      (fun C => ∑ x ∈ cosetElems S C, (sqrt z) ^ pauliWeight x.1)
    have hsq_z : ∑ C : PauliCoset S, sqrt (z ^ cosetWeight S C) ^ 2 = cosetGF S z := by
      unfold cosetGF
      exact Finset.sum_congr rfl fun C _ => sq_sqrt (pow_nonneg hz0.le _)
    rw [hsq_z] at hCS
    exact hsq_le.trans hCS
  -- Step 2: Expand `∑_C (∑_{x ∈ C} √(z^{|x|}))^2 = ∑_{s ∈ S} ∑_{x ∈ D} (√z)^{|x| + |x + s|}`:
  have hexpand : ∑ C : PauliCoset S, (∑ x ∈ cosetElems S C, (sqrt z) ^ pauliWeight x.1) ^ 2 =
      ∑ s : S, ∑ x : sympDual S, (sqrt z) ^ (pauliWeight x.1 + pauliWeight (x.1 + s.1)) := by
    -- For each `C`, `(∑_{x ∈ C} f x)^2 = ∑_{x ∈ C} ∑_{s ∈ S} f x * f (x + s)`:
    have hcoset_sq : ∀ C : PauliCoset S,
        (∑ x ∈ cosetElems S C, (sqrt z) ^ pauliWeight x.1) ^ 2 =
        ∑ x ∈ cosetElems S C, ∑ s : S, (sqrt z) ^ (pauliWeight x.1 + pauliWeight (x.1 + s.1)) := by
      intro C
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mul_sum]
      have hmkx : Submodule.Quotient.mk x = C := (Finset.mem_filter.mp hx).2
      refine Finset.sum_bij (fun y hy => ⟨y.1 - x.1, by
        have hmky : Submodule.Quotient.mk y = C := (Finset.mem_filter.mp hy).2
        have heq : (Submodule.Quotient.mk (y - x) : PauliCoset S) = 0 := by
          change Submodule.mkQ (stabInDual S) (y - x) = 0
          rw [map_sub]; exact sub_eq_zero.mpr (hmky.trans hmkx.symm)
        exact (Submodule.Quotient.mk_eq_zero (stabInDual S)).mp heq⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by
          have hval : a.1 - x.1 = b.1 - x.1 := congrArg Subtype.val h
          exact Subtype.ext (sub_left_inj.mp hval))
        (fun s _ => ⟨⟨x.1 + s.1, (sympDual S).add_mem x.2 (hiso s.2)⟩, by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hs0 : (Submodule.Quotient.mk (⟨s.1, hiso s.2⟩ : sympDual S) : PauliCoset S) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr s.2
          have hadd : (⟨x.1 + s.1, (sympDual S).add_mem x.2 (hiso s.2)⟩ : sympDual S) =
              x + ⟨s.1, hiso s.2⟩ := rfl
          rw [hadd, Submodule.Quotient.mk_add, hmkx, hs0, add_zero],
          Subtype.ext (add_sub_cancel_left x.1 s.1)⟩)
        (fun y _ => by
          simp only [← pow_add, add_sub_cancel])
    simp_rw [hcoset_sq]
    unfold cosetElems
    rw [Finset.sum_fiberwise_of_maps_to (g := fun x : sympDual S => (Submodule.Quotient.mk x : PauliCoset S))
      (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_comm
  -- Step 3: Bound each shift sum `∑_{x ∈ D} (√z)^{|x| + |x + s|} ≤ b^{|s|} W_D(z)`:
  have hshift_le : ∀ s : S,
      ∑ x : sympDual S, (sqrt z) ^ (pauliWeight x.1 + pauliWeight (x.1 + s.1)) ≤
      (stabB z) ^ pauliWeight s.1 * weightEnum (sympDual S) z := by
    intro s
    have hcardS : (Fintype.card S : ℝ) = (2 : ℝ) ^ (n - k) := by
      have hc : Fintype.card S = 2 ^ (n - k) := by
        rw [← Nat.card_eq_fintype_card, pauliSubspace_card, hdim]
      exact_mod_cast hc
    have hcard_pos : (0 : ℝ) < (Fintype.card S : ℝ) := by rw [hcardS]; positivity
    have h1 : (Fintype.card S : ℝ) *
        ∑ x : sympDual S, (sqrt z) ^ (pauliWeight x.1 + pauliWeight (x.1 + s.1)) =
        ∑ u : S, ∏ j : Fin n, shiftedKernel1 z (s.1 j) (u.1 j) := by
      have hA : (Fintype.card S : ℝ) *
          ∑ x : sympDual S, (sqrt z) ^ (pauliWeight x.1 + pauliWeight (x.1 + s.1)) =
          ∑ x : PauliVec n, (∑ u : S, signChar (symp u.1 x)) *
            (sqrt z) ^ (pauliWeight x + pauliWeight (x + s.1)) := by
        simp_rw [sum_signChar_symp, ite_mul, zero_mul]
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun x _ => x.1) (fun x _ => by simp [x.2])
          (fun a b _ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
          (fun x _ => rfl)
      rw [hA]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hprod : ∀ x : PauliVec n,
          signChar (symp u.1 x) * (sqrt z) ^ (pauliWeight x + pauliWeight (x + s.1)) =
          ∏ j : Fin n, (signChar (symp1 (u.1 j) (x j)) * (sqrt z) ^ (wt1 (x j) + wt1 (x j + s.1 j))) := by
        intro x
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        congr 1
        · unfold symp
          induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
          | empty => simp [signChar_zero]
          | @insert a t hat ih =>
            rw [Finset.sum_insert hat, Finset.prod_insert hat, signChar_add, ih]
        · unfold pauliWeight
          rw [← Finset.sum_add_distrib]
          rfl
      simp_rw [hprod]
      exact (Fintype.prod_sum (fun j ξ => signChar (symp1 (u.1 j) ξ) * (sqrt z) ^ (wt1 ξ + wt1 (ξ + s.1 j)))).symm
    have h2 : ∑ u : S, ∏ j : Fin n, shiftedKernel1 z (s.1 j) (u.1 j) ≤
        (1 + 3 * z) ^ n * (stabB z) ^ pauliWeight s.1 * weightEnum S (stabT z) := by
      calc ∑ u : S, ∏ j : Fin n, shiftedKernel1 z (s.1 j) (u.1 j)
          ≤ ∑ u : S, ∏ j : Fin n, ((1 + 3 * z) * (stabB z) ^ wt1 (s.1 j) * (stabT z) ^ wt1 (u.1 j)) := by
            refine Finset.sum_le_sum fun u _ => ?_
            gcongr with j _
            · intro j _; exact (shiftedKernel1_bounds _ _ hz0 hz1).1
            · exact (shiftedKernel1_bounds _ _ hz0 hz1).2
        _ = (1 + 3 * z) ^ n * (stabB z) ^ pauliWeight s.1 * weightEnum S (stabT z) := by
            unfold weightEnum pauliWeight
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    have hmac := macwilliams_pauli S hdim hk hz0
    have hmac' : (1 + 3 * z) ^ n * weightEnum S (stabT z) = (2 : ℝ) ^ (n - k) * weightEnum (sympDual S) z := by
      unfold stabT
      rw [hmac]
      have h2ne : ((2 : ℝ) ^ (n - k)) ≠ 0 := by positivity
      field_simp [h2ne]
    have hmul : (2 : ℝ) ^ (n - k) * ∑ x : sympDual S, (sqrt z) ^ (pauliWeight x.1 + pauliWeight (x.1 + s.1)) ≤
        (2 : ℝ) ^ (n - k) * ((stabB z) ^ pauliWeight s.1 * weightEnum (sympDual S) z) := by
      calc (2 : ℝ) ^ (n - k) * ∑ x : sympDual S, (sqrt z) ^ (pauliWeight x.1 + pauliWeight (x.1 + s.1))
          = (Fintype.card S : ℝ) * ∑ x : sympDual S, (sqrt z) ^ (pauliWeight x.1 + pauliWeight (x.1 + s.1)) := by rw [hcardS]
        _ = ∑ u : S, ∏ j : Fin n, shiftedKernel1 z (s.1 j) (u.1 j) := h1
        _ ≤ (1 + 3 * z) ^ n * (stabB z) ^ pauliWeight s.1 * weightEnum S (stabT z) := h2
        _ = (stabB z) ^ pauliWeight s.1 * ((1 + 3 * z) ^ n * weightEnum S (stabT z)) := by ring
        _ = (stabB z) ^ pauliWeight s.1 * ((2 : ℝ) ^ (n - k) * weightEnum (sympDual S) z) := by rw [hmac']
        _ = (2 : ℝ) ^ (n - k) * ((stabB z) ^ pauliWeight s.1 * weightEnum (sympDual S) z) := by ring
    exact le_of_mul_le_mul_left hmul (by positivity)
  -- Step 4: Combine Steps 1–3 and divide by `W_D(z) ≥ 1`:
  have hsum_shift : ∑ s : S, ∑ x : sympDual S, (sqrt z) ^ (pauliWeight x.1 + pauliWeight (x.1 + s.1)) ≤
      weightEnum S (stabB z) * weightEnum (sympDual S) z := by
    calc ∑ s : S, ∑ x : sympDual S, (sqrt z) ^ (pauliWeight x.1 + pauliWeight (x.1 + s.1))
        ≤ ∑ s : S, (stabB z) ^ pauliWeight s.1 * weightEnum (sympDual S) z :=
          Finset.sum_le_sum fun s _ => hshift_le s
      _ = weightEnum S (stabB z) * weightEnum (sympDual S) z := by
          unfold weightEnum; rw [Finset.sum_mul]
  rw [hexpand] at hcs
  have hcs2 : weightEnum (sympDual S) z ^ 2 ≤ cosetGF S z * (weightEnum S (stabB z) * weightEnum (sympDual S) z) :=
    hcs.trans (mul_le_mul_of_nonneg_left hsum_shift (by linarith [cosetGF_ge_one S hz0.le]))
  have hWD_le : weightEnum (sympDual S) z ≤ cosetGF S z * weightEnum S (stabB z) := by
    nlinarith
  have hmac := macwilliams_pauli S hdim hk hz0
  rw [hmac] at hWD_le
  have hS_b_pos : 0 < weightEnum S (stabB z) := by linarith
  calc ((2 : ℝ) ^ (n - k))⁻¹ * (1 + 3 * z) ^ n * (weightEnum S (stabT z) / weightEnum S (stabB z))
      = (((2 : ℝ) ^ (n - k))⁻¹ * (1 + 3 * z) ^ n * weightEnum S (stabT z)) / weightEnum S (stabB z) := by ring
    _ ≤ (cosetGF S z * weightEnum S (stabB z)) / weightEnum S (stabB z) :=
        div_le_div_of_nonneg_right hWD_le hS_b_pos.le
    _ = cosetGF S z := mul_div_cancel_right₀ _ hS_b_pos.ne'

/-- **Theorem 1(1) equality case:** when `S = ⊥` (`k = n`), both sides equal `(1 + 3 z)^n`. -/
theorem stab_cauchy_schwarz_eq_bot {n : ℕ} {z : ℝ} (hz0 : 0 < z) :
    cosetGF (⊥ : PauliSubspace n) z = (1 + 3 * z) ^ n := by
  classical
  -- Every coset of `⊥` in `⊤` is a singleton, so `cosetGF ⊥ z = weightEnum ⊤ z = (1 + 3 z)^n`.
  have hdual : sympDual (⊥ : PauliSubspace n) = ⊤ := by
    ext x; simp [sympDual]
  have hsum : cosetGF (⊥ : PauliSubspace n) z = ∑ x : PauliVec n, z ^ pauliWeight x := by
    unfold cosetGF
    symm
    refine Finset.sum_bij (fun (x : PauliVec n) _ =>
        (Submodule.Quotient.mk (⟨x, hdual.symm ▸ Submodule.mem_top⟩ : sympDual (⊥ : PauliSubspace n)) :
          PauliCoset (⊥ : PauliSubspace n)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ _ x₂ _ h
      let y₁ : sympDual (⊥ : PauliSubspace n) := ⟨x₁, hdual.symm ▸ Submodule.mem_top⟩
      let y₂ : sympDual (⊥ : PauliSubspace n) := ⟨x₂, hdual.symm ▸ Submodule.mem_top⟩
      have hsub : y₁ - y₂ ∈ stabInDual (⊥ : PauliSubspace n) :=
        (Submodule.Quotient.mk_eq_zero (stabInDual (⊥ : PauliSubspace n))).mp (by
          change Submodule.mkQ (stabInDual (⊥ : PauliSubspace n)) (y₁ - y₂) = 0
          rw [map_sub]; exact sub_eq_zero.mpr h)
      have hsub' : x₁ - x₂ ∈ (⊥ : PauliSubspace n) := hsub
      exact sub_eq_zero.mp ((Submodule.mem_bot (ZMod 2)).mp hsub')
    · intro C _
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ C
      exact ⟨x.1, Finset.mem_univ _, rfl⟩
    · intro x _
      congr 1
      apply le_antisymm _ (cosetWeight_le (⊥ : PauliSubspace n) ⟨x, hdual.symm ▸ Submodule.mem_top⟩)
      apply Finset.le_inf'
      intro y hy
      have hmk := (Finset.mem_filter.mp hy).2
      let xD : sympDual (⊥ : PauliSubspace n) := ⟨x, hdual.symm ▸ Submodule.mem_top⟩
      have hsub : y - xD ∈ stabInDual (⊥ : PauliSubspace n) :=
        (Submodule.Quotient.mk_eq_zero (stabInDual (⊥ : PauliSubspace n))).mp (by
          change Submodule.mkQ (stabInDual (⊥ : PauliSubspace n)) (y - xD) = 0
          rw [map_sub]; exact sub_eq_zero.mpr hmk)
      have hsub' : y.1 - x ∈ (⊥ : PauliSubspace n) := hsub
      rw [sub_eq_zero.mp ((Submodule.mem_bot (ZMod 2)).mp hsub')]
  rw [hsum]
  have hprod : ∀ x : PauliVec n, z ^ pauliWeight x = ∏ j : Fin n, z ^ wt1 (x j) := by
    intro x; unfold pauliWeight; rw [Finset.prod_pow_eq_pow_sum]
  simp_rw [hprod]
  rw [show (∑ x : PauliVec n, ∏ j : Fin n, z ^ wt1 (x j)) =
      ∏ _j : Fin n, ∑ ξ : Pauli1, z ^ wt1 ξ from
    (Fintype.prod_sum (fun (_j : Fin n) (ξ : Pauli1) => z ^ wt1 ξ)).symm]
  have h1 : ∑ ξ : Pauli1, z ^ wt1 ξ = 1 + 3 * z := by
    rw [sum_pauli1]; simp [wt1, Prod.mk_eq_zero, zmod2_one_ne_zero]; ring
  simp_rw [h1]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Coordinate subspace `V(P) = {x : ∀ j, (j, 0) ∈ P → (x j).1 = 0 ∧ (j, 1) ∈ P → (x j).2 = 0}`
associated with a pivot bit set `P ⊆ Fin n × Fin 2`. -/
def pivotSubspace {n : ℕ} (P : Finset (Fin n × Fin 2)) : PauliSubspace n where
  carrier := {x | ∀ j : Fin n, ((j, 0) ∈ P → (x j).1 = 0) ∧ ((j, 1) ∈ P → (x j).2 = 0)}
  add_mem' {x y} hx hy j := ⟨fun h => by simp [(hx j).1 h, (hy j).1 h],
    fun h => by simp [(hx j).2 h, (hy j).2 h]⟩
  zero_mem' j := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' c {x} hx j := ⟨fun h => by simp [(hx j).1 h], fun h => by simp [(hx j).2 h]⟩

/-- Number of pivot bits at qubit `j` (`0, 1`, or `2`). -/
def qubitPivotCount {n : ℕ} (P : Finset (Fin n × Fin 2)) (j : Fin n) : ℕ :=
  (if (j, 0) ∈ P then 1 else 0) + (if (j, 1) ∈ P then 1 else 0)

/-- Number of double-pivot qubits `a` (qubits with both coordinates in `P`). -/
def doublePivotCount {n : ℕ} (P : Finset (Fin n × Fin 2)) : ℕ :=
  (Finset.univ.filter fun j : Fin n => (j, 0) ∈ P ∧ (j, 1) ∈ P).card

lemma sum_qubitPivotCount {n : ℕ} (P : Finset (Fin n × Fin 2)) :
    ∑ j : Fin n, qubitPivotCount P j = P.card := by
  unfold qubitPivotCount
  rw [Finset.sum_add_distrib]
  have h0 : ∑ j : Fin n, (if (j, (0 : Fin 2)) ∈ P then 1 else 0) =
      (P.filter fun p => p.2 = 0).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun j _ => (j, 0)) (fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩)
      (fun a b _ _ h => congrArg Prod.fst h)
      (fun p hp => by
        obtain ⟨hpP, hp2⟩ := Finset.mem_filter.mp hp
        exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hp2]⟩, Prod.ext rfl hp2.symm⟩)
  have h1 : ∑ j : Fin n, (if (j, (1 : Fin 2)) ∈ P then 1 else 0) =
      (P.filter fun p => p.2 = 1).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun j _ => (j, 1)) (fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩)
      (fun a b _ _ h => congrArg Prod.fst h)
      (fun p hp => by
        obtain ⟨hpP, hp2⟩ := Finset.mem_filter.mp hp
        exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hp2]⟩, Prod.ext rfl hp2.symm⟩)
  rw [h0, h1]
  have hdisj : Disjoint (P.filter fun p => p.2 = 0) (P.filter fun p => p.2 = 1) :=
    Finset.disjoint_filter.mpr fun p _ h0 h1 => by rw [h0] at h1; exact absurd h1 (by decide)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext p
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h; rcases p with ⟨j, b⟩; fin_cases b
    · left; exact ⟨h, rfl⟩
    · right; exact ⟨h, rfl⟩

/-- **Theorem 1(2) (`thm:stab-gf` Part 2) — Full Pivot-Fourier Bound:**
for any binary `[[n, k]]` stabilizer code `S ≤ S^⊥` (`dim S = n - k`), any pivot bit set
`P ⊆ Fin n × Fin 2` of size `|P| = n - k` complementary to `S` (`S ⊓ pivotSubspace P = ⊥`),
and any `z ∈ (0, 1]`, with `a = doublePivotCount P`:
`L(z) ≥ 2^{k-n} (1+z)^{n-k} (1+3z)^k ((1+3z)/(1+z)^2)^a W_S(t) ≥ 2^{k-n} (1+z)^{n-k} (1+3z)^k W_S(t)`. -/
theorem stab_full_pivot_fourier {n k : ℕ} (S : PauliSubspace n) (hiso : S ≤ sympDual S)
    (hdim : Module.finrank (ZMod 2) S = n - k) (hk : k ≤ n)
    (P : Finset (Fin n × Fin 2)) (hPcard : P.card = n - k)
    (hcompl : S ⊓ pivotSubspace P = ⊥)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (n - k) * (1 + 3 * z) ^ k *
        ((1 + 3 * z) / (1 + z) ^ 2) ^ (doublePivotCount P) * weightEnum S (stabT z) ≤
      cosetGF S z ∧
    ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (n - k) * (1 + 3 * z) ^ k * weightEnum S (stabT z) ≤
      ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (n - k) * (1 + 3 * z) ^ k *
        ((1 + 3 * z) / (1 + z) ^ 2) ^ (doublePivotCount P) * weightEnum S (stabT z) := by
  classical
  set V := pivotSubspace P
  -- First, `L(z) ≥ W_{D ⊓ V}(z)` because `D ⊓ V → D / S` is injective:
  have hL_ge_DV : weightEnum (sympDual S ⊓ V) z ≤ cosetGF S z := by
    unfold weightEnum cosetGF
    let f : (sympDual S ⊓ V : PauliSubspace n) ↪ PauliCoset S :=
      ⟨fun x => Submodule.Quotient.mk ⟨x.1, x.2.1⟩, fun x y hxy => by
        dsimp at hxy
        have hsub : (⟨x.1, x.2.1⟩ - ⟨y.1, y.2.1⟩ : sympDual S) ∈ stabInDual S :=
          (Submodule.Quotient.mk_eq_zero (stabInDual S)).mp (by
            change Submodule.mkQ (stabInDual S) (⟨x.1, x.2.1⟩ - ⟨y.1, y.2.1⟩) = 0
            rw [map_sub]; exact sub_eq_zero.mpr hxy)
        have hsubV : x.1 - y.1 ∈ V := V.sub_mem x.2.2 y.2.2
        have hbot : x.1 - y.1 ∈ (⊥ : PauliSubspace n) := hcompl ▸ ⟨hsub, hsubV⟩
        exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot _).mp hbot))⟩
    calc ∑ x : (sympDual S ⊓ V : PauliSubspace n), z ^ pauliWeight x.1
        ≤ ∑ x : (sympDual S ⊓ V : PauliSubspace n), z ^ cosetWeight S (f x) := by
          refine Finset.sum_le_sum fun x _ => pow_le_pow_of_le_one hz0.le hz1 (cosetWeight_le S ⟨x.1, x.2.1⟩)
      _ = ∑ C ∈ Finset.univ.map f, z ^ cosetWeight S C := by rw [Finset.sum_map]
      _ ≤ ∑ C : PauliCoset S, z ^ cosetWeight S C :=
          Finset.sum_le_univ_sum_of_nonneg fun C => pow_nonneg hz0.le _
  -- Expand `|S| * W_{D ⊓ V}(z) = ∑_{u ∈ S} ∏_j φ_j(u_j)`:
  let localV (j : Fin n) : Finset Pauli1 :=
    Finset.univ.filter fun ξ : Pauli1 => ((j, 0) ∈ P → ξ.1 = 0) ∧ ((j, 1) ∈ P → ξ.2 = 0)
  let phi (j : Fin n) (u : Pauli1) : ℝ :=
    ∑ ξ ∈ localV j, signChar (symp1 u ξ) * z ^ wt1 ξ
  have hcardS : (Fintype.card S : ℝ) = (2 : ℝ) ^ (n - k) := by
    have hc : Fintype.card S = 2 ^ (n - k) := by
      rw [← Nat.card_eq_fintype_card, pauliSubspace_card, hdim]
    exact_mod_cast hc
  have hDV_expand : (2 : ℝ) ^ (n - k) * weightEnum (sympDual S ⊓ V) z =
      ∑ u : S, ∏ j : Fin n, phi j (u.1 j) := by
    rw [← hcardS]
    have h1 : (Fintype.card S : ℝ) * weightEnum (sympDual S ⊓ V) z =
        ∑ x : PauliVec n, (if x ∈ V then (∑ u : S, signChar (symp u.1 x)) * z ^ pauliWeight x else 0) := by
      simp_rw [sum_signChar_symp, ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      unfold weightEnum
      rw [Finset.mul_sum]
      -- Simplify the nested `if` into membership in `sympDual S ⊓ V`:
      have hfilt : ∑ x ∈ Finset.univ.filter (fun x : PauliVec n => x ∈ V),
            (if x ∈ sympDual S then (Fintype.card S : ℝ) * z ^ pauliWeight x else 0) =
          ∑ x ∈ Finset.univ.filter (fun x : PauliVec n => x ∈ sympDual S ⊓ V),
            (Fintype.card S : ℝ) * z ^ pauliWeight x := by
        rw [← Finset.sum_filter, Finset.filter_filter]
        congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_inf]
        exact and_comm
      rw [hfilt]
      refine Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun a b _ _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ => rfl)
    rw [h1]
    have hswap : ∑ x : PauliVec n, (if x ∈ V then (∑ u : S, signChar (symp u.1 x)) * z ^ pauliWeight x else 0) =
        ∑ u : S, ∑ x : PauliVec n,
          ∏ j : Fin n, (if x j ∈ localV j then signChar (symp1 (u.1 j) (x j)) * z ^ wt1 (x j) else 0) := by
      have hmul : ∀ x : PauliVec n,
          (if x ∈ V then (∑ u : S, signChar (symp u.1 x)) * z ^ pauliWeight x else 0) =
          ∑ u : S, ∏ j : Fin n, (if x j ∈ localV j then signChar (symp1 (u.1 j) (x j)) * z ^ wt1 (x j) else 0) := by
        intro x
        by_cases hxV : x ∈ V
        · rw [if_pos hxV, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hmem : ∀ j, x j ∈ localV j := fun j =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxV j⟩
          simp_rw [hmem, ite_true]
          unfold pauliWeight
          rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
          congr 1
          unfold symp
          induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
          | empty => simp [signChar_zero]
          | @insert a t hat ih =>
            rw [Finset.sum_insert hat, Finset.prod_insert hat, signChar_add, ih]
        · rw [if_neg hxV]
          have hex : ∃ j, x j ∉ localV j := by
            by_contra hall; push_neg at hall
            exact hxV fun j => (Finset.mem_filter.mp (hall j)).2
          obtain ⟨j0, hj0⟩ := hex
          symm; refine Finset.sum_eq_zero fun u _ => ?_
          exact Finset.prod_eq_zero (Finset.mem_univ j0) (if_neg hj0)
      simp_rw [hmul]; exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show (∑ x : PauliVec n, ∏ j : Fin n,
          (if x j ∈ localV j then signChar (symp1 (u.1 j) (x j)) * z ^ wt1 (x j) else 0)) =
        ∏ j : Fin n, ∑ ξ : Pauli1,
          (if ξ ∈ localV j then signChar (symp1 (u.1 j) ξ) * z ^ wt1 ξ else 0) from
      (Fintype.prod_sum (fun j ξ => if ξ ∈ localV j then signChar (symp1 (u.1 j) ξ) * z ^ wt1 ξ else 0)).symm]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [phi, Finset.sum_filter]
  -- Local lower bound on `phi j u` depending on `qubitPivotCount P j ∈ {0, 1, 2}`:
  have hlocal : ∀ (j : Fin n) (u : Pauli1),
      (if qubitPivotCount P j = 2 then (1 : ℝ)
       else if qubitPivotCount P j = 1 then 1 + z
       else 1 + 3 * z) * (stabT z) ^ wt1 u ≤ phi j u := by
    intro j u
    have h13 : 0 < 1 + 3 * z := by linarith
    have ht_ge0 : 0 ≤ stabT z := div_nonneg (by linarith) h13.le
    have ht_le1 : stabT z ≤ 1 := (div_le_one h13).mpr (by linarith)
    unfold phi localV qubitPivotCount stabT
    by_cases h0 : (j, (0 : Fin 2)) ∈ P <;> by_cases h1 : (j, (1 : Fin 2)) ∈ P <;>
    · simp only [h0, h1, ite_true, ite_false, Nat.add_zero, Nat.zero_add,
        true_implies, false_implies, true_and, and_true, Finset.sum_filter]
      rcases pauli1_cases u with rfl | rfl | rfl | rfl <;>
      · rw [sum_pauli1]
        simp [symp1, signChar, wt1, zmod2_one_add_one, zmod2_two_eq_zero, zmod2_one_ne_zero, Prod.mk_eq_zero]
        try field_simp [h13.ne']
        try nlinarith
  have hlocal_nn : ∀ (j : Fin n) (u : Pauli1),
      0 ≤ (if qubitPivotCount P j = 2 then (1 : ℝ)
           else if qubitPivotCount P j = 1 then 1 + z
           else 1 + 3 * z) * (stabT z) ^ wt1 u := by
    intro j u
    have ht_ge0 : 0 ≤ stabT z := div_nonneg (by linarith) (by linarith)
    split_ifs <;> positivity
  -- Count qubits with `p_j = 2` (`a`), `p_j = 1` (`n - k - 2a`), `p_j = 0` (`k + a`):
  set S2 := Finset.univ.filter fun j : Fin n => qubitPivotCount P j = 2
  set S1 := Finset.univ.filter fun j : Fin n => qubitPivotCount P j = 1
  set S0 := Finset.univ.filter fun j : Fin n => qubitPivotCount P j = 0
  have hS2_eq : S2.card = doublePivotCount P := by
    unfold doublePivotCount S2 qubitPivotCount
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : (j, (0 : Fin 2)) ∈ P <;> by_cases h1 : (j, (1 : Fin 2)) ∈ P <;> simp [h0, h1]
  have hdisj01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
  have hdisj012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun j hj h2 => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S0, S1, S2] at hj h2
    omega
  have hunion : S0 ∪ S1 ∪ S2 = Finset.univ := by
    ext j
    have hc : qubitPivotCount P j = 0 ∨ qubitPivotCount P j = 1 ∨ qubitPivotCount P j = 2 := by
      unfold qubitPivotCount
      by_cases h0 : (j, (0 : Fin 2)) ∈ P <;> by_cases h1 : (j, (1 : Fin 2)) ∈ P <;> simp [h0, h1]
    simpa [S0, S1, S2, or_assoc] using hc
  have hpart : S0.card + S1.card + S2.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj012, hunion]
    simp
  have hsum_counts : S1.card + 2 * S2.card = n - k := by
    have hs := sum_qubitPivotCount P
    rw [hPcard] at hs
    have hsplit : ∑ j : Fin n, qubitPivotCount P j =
        (∑ j ∈ S0, qubitPivotCount P j) + (∑ j ∈ S1, qubitPivotCount P j) + (∑ j ∈ S2, qubitPivotCount P j) := by
      rw [← Finset.sum_union hdisj01, ← Finset.sum_union hdisj012, hunion]
    have h0 : ∑ j ∈ S0, qubitPivotCount P j = 0 :=
      Finset.sum_eq_zero fun j hj => (Finset.mem_filter.mp hj).2
    have h1 : ∑ j ∈ S1, qubitPivotCount P j = S1.card := by
      calc ∑ j ∈ S1, qubitPivotCount P j = ∑ _j ∈ S1, 1 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
        _ = S1.card := by simp
    have h2 : ∑ j ∈ S2, qubitPivotCount P j = 2 * S2.card := by
      calc ∑ j ∈ S2, qubitPivotCount P j = ∑ _j ∈ S2, 2 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
        _ = 2 * S2.card := by simp [mul_comm]
    omega
  have hS0_eq : S0.card = k + S2.card := by omega
  have hprod_factor : ∏ j : Fin n,
      (if qubitPivotCount P j = 2 then (1 : ℝ)
       else if qubitPivotCount P j = 1 then 1 + z
       else 1 + 3 * z) =
      (1 + z) ^ S1.card * (1 + 3 * z) ^ S0.card := by
    rw [← hunion, Finset.prod_union hdisj012, Finset.prod_union hdisj01]
    have hp2 : ∏ j ∈ S2, (if qubitPivotCount P j = 2 then (1 : ℝ) else if qubitPivotCount P j = 1 then 1 + z else 1 + 3 * z) = 1 := by
      refine Finset.prod_eq_one fun j hj => by rw [if_pos (Finset.mem_filter.mp hj).2]
    have hp1 : ∏ j ∈ S1, (if qubitPivotCount P j = 2 then (1 : ℝ) else if qubitPivotCount P j = 1 then 1 + z else 1 + 3 * z) = (1 + z) ^ S1.card := by
      calc _ = ∏ _j ∈ S1, (1 + z) := Finset.prod_congr rfl fun j hj => by
            have h := (Finset.mem_filter.mp hj).2; simp [h]
        _ = (1 + z) ^ S1.card := Finset.prod_const _
    have hp0 : ∏ j ∈ S0, (if qubitPivotCount P j = 2 then (1 : ℝ) else if qubitPivotCount P j = 1 then 1 + z else 1 + 3 * z) = (1 + 3 * z) ^ S0.card := by
      calc _ = ∏ _j ∈ S0, (1 + 3 * z) := Finset.prod_congr rfl fun j hj => by
            have h := (Finset.mem_filter.mp hj).2; simp [h]
        _ = (1 + 3 * z) ^ S0.card := Finset.prod_const _
    rw [hp2, hp1, hp0]; ring
  have halg : (1 + z) ^ S1.card * (1 + 3 * z) ^ S0.card =
      (1 + z) ^ (n - k) * (1 + 3 * z) ^ k * ((1 + 3 * z) / (1 + z) ^ 2) ^ (doublePivotCount P) := by
    rw [← hS2_eq, hS0_eq, pow_add, div_pow, ← pow_mul]
    have hnk : n - k = S1.card + 2 * S2.card := hsum_counts.symm
    rw [hnk, pow_add]
    have h1z : (1 + z) ^ (2 * S2.card) ≠ 0 := by positivity
    field_simp [h1z]
  have hmain : (1 + z) ^ (n - k) * (1 + 3 * z) ^ k * ((1 + 3 * z) / (1 + z) ^ 2) ^ (doublePivotCount P) *
      weightEnum S (stabT z) ≤ (2 : ℝ) ^ (n - k) * weightEnum (sympDual S ⊓ V) z := by
    rw [hDV_expand, ← halg]
    unfold weightEnum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    calc (1 + z) ^ S1.card * (1 + 3 * z) ^ S0.card * (stabT z) ^ pauliWeight u.1
        = ∏ j : Fin n, ((if qubitPivotCount P j = 2 then (1 : ℝ)
            else if qubitPivotCount P j = 1 then 1 + z
            else 1 + 3 * z) * (stabT z) ^ wt1 (u.1 j)) := by
          unfold pauliWeight
          rw [Finset.prod_mul_distrib, hprod_factor, ← Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ j : Fin n, phi j (u.1 j) := by
          gcongr with j _
          · intro j _; exact hlocal_nn j (u.1 j)
          · exact hlocal j (u.1 j)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - k) := by positivity
  have hbound1 : ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (n - k) * (1 + 3 * z) ^ k *
      ((1 + 3 * z) / (1 + z) ^ 2) ^ (doublePivotCount P) * weightEnum S (stabT z) ≤ cosetGF S z := by
    have hstep := (inv_mul_le_iff₀ h2pos).mpr hmain
    have hstep' : ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (n - k) * (1 + 3 * z) ^ k *
        ((1 + 3 * z) / (1 + z) ^ 2) ^ (doublePivotCount P) * weightEnum S (stabT z) ≤
        weightEnum (sympDual S ⊓ V) z := by linarith
    exact hstep'.trans hL_ge_DV
  have hbonus_ge1 : (1 : ℝ) ≤ ((1 + 3 * z) / (1 + z) ^ 2) ^ (doublePivotCount P) := by
    apply one_le_pow₀
    rw [one_le_div (by positivity)]
    nlinarith
  have hWS_nn : 0 ≤ weightEnum S (stabT z) := by
    have ht0 : 0 ≤ stabT z := div_nonneg (by linarith) (by linarith)
    linarith [weightEnum_ge_one S ht0]
  have hbound2 : ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (n - k) * (1 + 3 * z) ^ k * weightEnum S (stabT z) ≤
      ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (n - k) * (1 + 3 * z) ^ k *
        ((1 + 3 * z) / (1 + z) ^ 2) ^ (doublePivotCount P) * weightEnum S (stabT z) := by
    have hpref_nn : 0 ≤ ((2 : ℝ) ^ (n - k))⁻¹ * (1 + z) ^ (n - k) * (1 + 3 * z) ^ k * weightEnum S (stabT z) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left hbonus_ge1 hpref_nn
    linarith
  exact ⟨hbound1, hbound2⟩

/-- Existence of a complementary coordinate pivot set `P` of size `dim S` for every subspace `S`. -/
theorem exists_pivot_set {n : ℕ} (S : PauliSubspace n) :
    ∃ P : Finset (Fin n × Fin 2), P.card = Module.finrank (ZMod 2) S ∧ S ⊓ pivotSubspace P = ⊥ := by
  classical
  -- Coordinate evaluation functionals `e(j, 0)(x) = (x j).1`, `e(j, 1)(x) = (x j).2` on `S`:
  let eval (p : Fin n × Fin 2) : Module.Dual (ZMod 2) S :=
    if p.2 = 0 then
      { toFun := fun x => (x.1 p.1).1
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl }
    else
      { toFun := fun x => (x.1 p.1).2
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl }
  -- The coordinate functionals span `Dual S` (their common kernel is `0`):
  have hspan : Submodule.span (ZMod 2) (Set.range eval) = ⊤ := by
    rw [eq_top_iff]
    have hker : ∀ x : S, (∀ p : Fin n × Fin 2, eval p x = 0) → x = 0 := by
      intro x hx
      apply Subtype.ext; ext j
      · exact hx (j, 0)
      · exact hx (j, 1)
    let evMap : S →ₗ[ZMod 2] (Fin n × Fin 2 → ZMod 2) :=
      { toFun := fun x p => eval p x
        map_add' := fun x y => by ext p; exact map_add (eval p) x y
        map_smul' := fun c x => by ext p; exact map_smul (eval p) c x }
    have hev_inj : Function.Injective evMap := by
      intro x y hxy
      have h0 : x - y = 0 := hker (x - y) fun p => by
        have := congrFun hxy p
        simp only [evMap, LinearMap.coe_mk, AddHom.coe_mk] at this
        rw [map_sub, this, sub_self]
      exact sub_eq_zero.mp h0
    have hdual_surj : Function.Surjective evMap.dualMap :=
      LinearMap.dualMap_surjective_iff.mpr hev_inj
    intro f _
    obtain ⟨g, rfl⟩ := hdual_surj f
    have hg_eq : evMap.dualMap g = ∑ p : Fin n × Fin 2, g (Pi.single p 1) • eval p := by
      ext x
      simp only [LinearMap.dualMap_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      have hx_eq : evMap x = ∑ p : Fin n × Fin 2, eval p x • Pi.single p (1 : ZMod 2) := by
        ext q; simp [Finset.sum_apply, Pi.single_apply, evMap]
      conv_lhs => rw [hx_eq, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hg_eq]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  -- Extract a basis of `Dual S` from `Set.range eval`:
  obtain ⟨I, hI_sub, hI_span, hI_ind⟩ := exists_linearIndependent (ZMod 2) (Set.range eval)
  have hI_fin : I.Finite := (Set.finite_range eval).subset hI_sub
  let pick : I → Fin n × Fin 2 := fun i => Classical.choose (hI_sub i.2)
  have hpick : ∀ i : I, eval (pick i) = i.1 := fun i => Classical.choose_spec (hI_sub i.2)
  have hpick_inj : Function.Injective pick := fun a b hab => Subtype.ext (by rw [← hpick a, ← hpick b, hab])
  let P : Finset (Fin n × Fin 2) := hI_fin.toFinset.attach.image (fun i => pick ⟨i.1, hI_fin.mem_toFinset.mp i.2⟩)
  refine ⟨P, ?_, ?_⟩
  · have hcard_P : P.card = hI_fin.toFinset.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro a b hab
        exact Subtype.ext (congrArg (Subtype.val : I → Module.Dual (ZMod 2) S) (hpick_inj hab))
    have hbasis : Module.Basis I (ZMod 2) (Module.Dual (ZMod 2) S) :=
      Module.Basis.mk hI_ind (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hI_span, hspan])
    have hfin : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) S) = Nat.card I := by
      rw [Module.finrank_eq_nat_card_basis hbasis]
    have hdual_dim : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) S) = Module.finrank (ZMod 2) S :=
      Subspace.dual_finrank_eq
    rw [hcard_P, ← hdual_dim, hfin]
    have hnc : I.ncard = hI_fin.toFinset.card := Set.ncard_eq_toFinset_card I hI_fin
    rw [← hnc, Nat.card_coe_set_eq]
  · -- `S ⊓ pivotSubspace P = ⊥`:
    rw [eq_bot_iff]
    intro x hx
    have hxS : x ∈ S := hx.1
    have hxV : x ∈ pivotSubspace P := hx.2
    -- Every basis functional `i ∈ I` vanishes on `⟨x, hxS⟩`:
    have hkill : ∀ i : I, i.1 ⟨x, hxS⟩ = 0 := by
      intro i
      rw [← hpick i]
      have hpP : pick i ∈ P := Finset.mem_image.mpr
        ⟨⟨i.1, hI_fin.mem_toFinset.mpr i.2⟩, Finset.mem_attach _ _, rfl⟩
      dsimp only [eval]
      split_ifs with h0
      · exact (hxV (pick i).1).1 (by rwa [← h0])
      · have h1 : (pick i).2 = 1 := by
          have hlt := (pick i).2.isLt
          have hne : ((pick i).2 : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
          exact Fin.ext (by omega)
        exact (hxV (pick i).1).2 (by rwa [← h1])
    -- Therefore EVERY functional `f : Dual S` vanishes on `⟨x, hxS⟩`, so `x = 0`:
    have hall : ∀ f : Module.Dual (ZMod 2) S, f ⟨x, hxS⟩ = 0 := by
      intro f
      have hf : f ∈ Submodule.span (ZMod 2) I := by rw [hI_span, hspan]; trivial
      induction hf using Submodule.span_induction with
      | mem y hy => exact hkill ⟨y, hy⟩
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul c a _ ha => simp [ha]
    have hx0 : (⟨x, hxS⟩ : S) = 0 := by
      apply Subtype.ext; ext j
      · exact hall (eval (j, 0))
      · exact hall (eval (j, 1))
    exact congrArg Subtype.val hx0

/-- **Theorem 1(3) (`thm:stab-gf` Part 3) — Isotropic MacWilliams Perfect-Square Bound:**
for every binary `[[n, k]]` stabilizer code `S ≤ S^⊥` (`dim S = n - k`) and `z ∈ (0, 1]`,
`W_S(b) ≤ 2^{k-n} ((1 + 3 √z)^2 / (1 + 3 z))^n W_S(s_1)`,
with `s_1 = (1 - b)/(1 + 3 b)` and `s_1 < t` for `z ∈ (0, 1)`. -/
theorem stab_isotropic_perfect_square {n k : ℕ} (S : PauliSubspace n) (hiso : S ≤ sympDual S)
    (hdim : Module.finrank (ZMod 2) S = n - k) (hk : k ≤ n)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    weightEnum S (stabB z) ≤
      ((2 : ℝ) ^ (n - k))⁻¹ * ((1 + 3 * sqrt z) ^ 2 / (1 + 3 * z)) ^ n * weightEnum S (stabS1 z) ∧
    stabS1 z = (1 - stabB z) / (1 + 3 * stabB z) ∧
    (z < 1 → stabS1 z < stabT z) := by
  have h13 : 0 < 1 + 3 * z := by linarith
  have hs0 : 0 < sqrt z := sqrt_pos.mpr hz0
  have hsq : sqrt z ^ 2 = z := sq_sqrt hz0.le
  have hb0 : 0 < stabB z := by unfold stabB; positivity
  have h1mb : 1 - stabB z = (1 - sqrt z) ^ 2 / (1 + 3 * z) := by
    unfold stabB; field_simp [h13.ne']; nlinarith
  have h1p3b : 1 + 3 * stabB z = (1 + 3 * sqrt z) ^ 2 / (1 + 3 * z) := by
    unfold stabB; field_simp [h13.ne']; nlinarith
  have hs1_eq : stabS1 z = (1 - stabB z) / (1 + 3 * stabB z) := by
    rw [h1mb, h1p3b]; unfold stabS1
    have h13s : 1 + 3 * sqrt z ≠ 0 := by positivity
    field_simp [h13.ne', h13s]
  refine ⟨?_, hs1_eq, ?_⟩
  · calc weightEnum S (stabB z)
        ≤ weightEnum (sympDual S) (stabB z) := weightEnum_mono_sub hiso hb0.le
      _ = ((2 : ℝ) ^ (n - k))⁻¹ * (1 + 3 * stabB z) ^ n * weightEnum S ((1 - stabB z) / (1 + 3 * stabB z)) :=
          macwilliams_pauli S hdim hk hb0
      _ = ((2 : ℝ) ^ (n - k))⁻¹ * ((1 + 3 * sqrt z) ^ 2 / (1 + 3 * z)) ^ n * weightEnum S (stabS1 z) := by
          rw [← hs1_eq, h1p3b]
  · intro hzlt
    have hs1 : sqrt z < 1 := by
      have : sqrt z < sqrt 1 := sqrt_lt_sqrt hz0.le hzlt
      simpa using this
    unfold stabS1 stabT
    have h13s : 0 < (1 + 3 * sqrt z) ^ 2 := by positivity
    rw [div_pow, div_lt_div_iff₀ h13s h13]
    nlinarith [sq_nonneg (sqrt z)]

end InfoTheory.PaperProofs.CssStabilizerGvBarriers
