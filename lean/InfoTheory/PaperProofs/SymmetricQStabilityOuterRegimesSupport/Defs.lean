import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Core Definitions and Fourier Preliminaries for Symmetric q-Stability

Defines the Boolean cube `BoolCube n = Fin n → Bool`, uniform expectation, balanced Boolean
indicators and sign functions, Walsh characters, Bonami–Beckner noise operator `noiseOp`,
symmetric `q`-stability `symQStab`, normalized objective `Zq`, odd majorities `majSign`,
binary symmetric relative entropy `binEntI`, and basic Fourier identities (orthogonality,
Parseval, noise-operator diagonalization, antipodal symmetry, and `E[cosh L] = ∏ cosh(c a_i)`).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes

noncomputable section

/-- The `n`-dimensional Boolean cube `{-1, 1}^n` represented as `Fin n → Bool`. -/
abbrev BoolCube (n : ℕ) := Fin n → Bool

/-- Sign map `Bool → ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def bitSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma bitSign_true : bitSign true = 1 := rfl
@[simp] lemma bitSign_false : bitSign false = -1 := rfl

lemma bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> simp [bitSign]

lemma bitSign_sq (b : Bool) : (bitSign b) ^ 2 = 1 := by
  cases b <;> simp [bitSign]

lemma bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> simp [bitSign]

lemma abs_bitSign (b : Bool) : |bitSign b| = 1 := by
  cases b <;> simp [bitSign]

/-- Uniform expectation on `BoolCube n`. -/
def expect {n : ℕ} (f : BoolCube n → ℝ) : ℝ :=
  (2 ^ n : ℝ)⁻¹ * ∑ x : BoolCube n, f x

lemma expect_const {n : ℕ} (c : ℝ) : expect (fun _ : BoolCube n => c) = c := by
  simp only [expect, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

lemma expect_add {n : ℕ} (f g : BoolCube n → ℝ) :
    expect (fun x => f x + g x) = expect f + expect g := by
  simp only [expect, Finset.sum_add_distrib, mul_add]

lemma expect_sub {n : ℕ} (f g : BoolCube n → ℝ) :
    expect (fun x => f x - g x) = expect f - expect g := by
  simp only [expect, Finset.sum_sub_distrib, mul_sub]

lemma expect_mul_left {n : ℕ} (c : ℝ) (f : BoolCube n → ℝ) :
    expect (fun x => c * f x) = c * expect f := by
  simp only [expect, ← Finset.mul_sum]
  ring

lemma expect_mul_right {n : ℕ} (f : BoolCube n → ℝ) (c : ℝ) :
    expect (fun x => f x * c) = expect f * c := by
  simp only [expect, ← Finset.sum_mul]
  ring

lemma expect_neg {n : ℕ} (f : BoolCube n → ℝ) :
    expect (fun x => -f x) = -expect f := by
  simp only [expect, Finset.sum_neg_distrib, mul_neg]

lemma expect_nonneg {n : ℕ} {f : BoolCube n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ expect f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hf x)

lemma expect_mono {n : ℕ} {f g : BoolCube n → ℝ} (h : ∀ x, f x ≤ g x) :
    expect f ≤ expect g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

lemma abs_expect_le {n : ℕ} (f : BoolCube n → ℝ) :
    |expect f| ≤ expect (fun x => |f x|) := by
  unfold expect
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

lemma expect_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BoolCube n → ℝ) :
    expect (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expect (f i) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma expect_antipodal {n : ℕ} (f : BoolCube n → ℝ) :
    expect (fun x => f (fun i => !(x i))) = expect f := by
  unfold expect
  congr 1
  let e : BoolCube n ≃ BoolCube n :=
    { toFun := fun x i => !(x i)
      invFun := fun x i => !(x i)
      left_inv := fun x => funext fun i => Bool.not_not (x i)
      right_inv := fun x => funext fun i => Bool.not_not (x i) }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma expect_flip_coord {n : ℕ} (j : Fin n) (f : BoolCube n → ℝ) :
    expect (fun x => f (Function.update x j (!(x j)))) = expect f := by
  unfold expect
  congr 1
  let e : BoolCube n ≃ BoolCube n :=
    { toFun := fun x => Function.update x j (!(x j))
      invFun := fun x => Function.update x j (!(x j))
      left_inv := fun x => by
        funext i
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      right_inv := fun x => by
        funext i
        by_cases h : i = j
        · subst h; simp
        · simp [h] }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Product expectation for independent coordinates on `BoolCube n`. -/
lemma expect_prod_indep {n : ℕ} (g : Fin n → Bool → ℝ) :
    expect (fun x : BoolCube n => ∏ i : Fin n, g i (x i)) =
      ∏ i : Fin n, ((g i true + g i false) / 2) := by
  unfold expect
  have hprod : ∑ x : BoolCube n, ∏ i : Fin n, g i (x i) =
      ∏ i : Fin n, ∑ b : Bool, g i b :=
    (Fintype.prod_sum g).symm
  rw [hprod]
  have hcard : (2 ^ n : ℝ)⁻¹ = ∏ _i : Fin n, (2 : ℝ)⁻¹ := by
    simp [Finset.prod_const]
  rw [hcard, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp
  ring

/-- Balanced Boolean indicator `g : {-1, 1}^n → {0, 1}` with `E[g] = 1/2`. -/
def IsBalancedIndicator {n : ℕ} (g : BoolCube n → ℝ) : Prop :=
  (∀ x, g x = 0 ∨ g x = 1) ∧ expect g = 1 / 2

/-- Balanced sign function `f : {-1, 1}^n → {-1, 1}` with `E[f] = 0`. -/
def IsBalancedSign {n : ℕ} (f : BoolCube n → ℝ) : Prop :=
  (∀ x, f x = -1 ∨ f x = 1) ∧ expect f = 0

/-- Pairing `f = 2g - 1`. -/
def signOfIndicator {n : ℕ} (g : BoolCube n → ℝ) : BoolCube n → ℝ :=
  fun x => 2 * g x - 1

/-- Inverse pairing `g = (1 + f) / 2`. -/
def indicatorOfSign {n : ℕ} (f : BoolCube n → ℝ) : BoolCube n → ℝ :=
  fun x => (1 + f x) / 2

lemma isBalancedSign_of_indicator {n : ℕ} {g : BoolCube n → ℝ} (hg : IsBalancedIndicator g) :
    IsBalancedSign (signOfIndicator g) := by
  refine ⟨fun x => ?_, ?_⟩
  · rcases hg.1 x with h | h
    · left; simp [signOfIndicator, h]
    · right; simp [signOfIndicator, h]; norm_num
  · unfold signOfIndicator
    simp only [expect_sub, expect_mul_left, expect_const, hg.2]
    ring

lemma isBalancedIndicator_of_sign {n : ℕ} {f : BoolCube n → ℝ} (hf : IsBalancedSign f) :
    IsBalancedIndicator (indicatorOfSign f) := by
  refine ⟨fun x => ?_, ?_⟩
  · rcases hf.1 x with h | h <;> simp [indicatorOfSign, h]
  · unfold indicatorOfSign
    simp only [div_eq_mul_inv, expect_mul_right, expect_add, expect_const, hf.2]
    ring

lemma abs_eq_one_of_isBalancedSign {n : ℕ} {f : BoolCube n → ℝ} (hf : IsBalancedSign f) (x : BoolCube n) :
    |f x| = 1 := by
  rcases hf.1 x with h | h <;> simp [h]

lemma sq_eq_one_of_isBalancedSign {n : ℕ} {f : BoolCube n → ℝ} (hf : IsBalancedSign f) (x : BoolCube n) :
    (f x) ^ 2 = 1 := by
  rcases hf.1 x with h | h <;> simp [h]

/-- Walsh character `χ_S(x) = ∏_{i ∈ S} x_i`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : BoolCube n) : ℝ :=
  ∏ i ∈ S, bitSign (x i)

@[simp] lemma chi_empty {n : ℕ} (x : BoolCube n) : chi (∅ : Finset (Fin n)) x = 1 := by
  simp [chi]

@[simp] lemma chi_singleton {n : ℕ} (i : Fin n) (x : BoolCube n) :
    chi ({i} : Finset (Fin n)) x = bitSign (x i) := by
  simp [chi]

lemma chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) (x : BoolCube n) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have hdisjS : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hdisjT : Disjoint (T \ S) (S ∩ T) := by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S
  have hdisjST : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
  have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  have hprodS : ∏ i ∈ S, bitSign (x i) =
      (∏ i ∈ S \ T, bitSign (x i)) * (∏ i ∈ S ∩ T, bitSign (x i)) := by
    conv_lhs => rw [hS]
    exact Finset.prod_union hdisjS
  have hprodT : ∏ i ∈ T, bitSign (x i) =
      (∏ i ∈ T \ S, bitSign (x i)) * (∏ i ∈ S ∩ T, bitSign (x i)) := by
    conv_lhs => rw [hT]
    exact Finset.prod_union hdisjT
  have hprodSD : ∏ i ∈ symmDiff S T, bitSign (x i) =
      (∏ i ∈ S \ T, bitSign (x i)) * (∏ i ∈ T \ S, bitSign (x i)) := by
    rw [hsd]; exact Finset.prod_union hdisjST
  rw [hprodS, hprodT, hprodSD]
  have hsq : (∏ i ∈ S ∩ T, bitSign (x i)) * (∏ i ∈ S ∩ T, bitSign (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => bitSign_mul_self (x i)
  calc
    (∏ i ∈ S \ T, bitSign (x i)) * (∏ i ∈ S ∩ T, bitSign (x i)) *
        ((∏ i ∈ T \ S, bitSign (x i)) * (∏ i ∈ S ∩ T, bitSign (x i)))
      = (∏ i ∈ S \ T, bitSign (x i)) * (∏ i ∈ T \ S, bitSign (x i)) *
        ((∏ i ∈ S ∩ T, bitSign (x i)) * (∏ i ∈ S ∩ T, bitSign (x i))) := by ring
    _ = (∏ i ∈ S \ T, bitSign (x i)) * (∏ i ∈ T \ S, bitSign (x i)) := by rw [hsq, mul_one]

lemma chi_sq {n : ℕ} (S : Finset (Fin n)) (x : BoolCube n) : (chi S x) ^ 2 = 1 := by
  rw [sq, chi_mul_chi, symmDiff_self, Finset.bot_eq_empty, chi_empty]

lemma chi_antipodal {n : ℕ} (S : Finset (Fin n)) (x : BoolCube n) :
    chi S (fun i => !(x i)) = (-1 : ℝ) ^ S.card * chi S x := by
  unfold chi
  calc
    ∏ i ∈ S, bitSign (!(x i)) = ∏ i ∈ S, ((-1 : ℝ) * bitSign (x i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [bitSign_not]; ring
    _ = (-1 : ℝ) ^ S.card * ∏ i ∈ S, bitSign (x i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]

lemma expect_chi {n : ℕ} (S : Finset (Fin n)) :
    expect (chi S) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte]
    have : chi (∅ : Finset (Fin n)) = fun _ => (1 : ℝ) := funext chi_empty
    rw [this, expect_const]
  · simp only [hS, ↓reduceIte]
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    rcases hne with ⟨j, hj⟩
    have hflip : expect (chi S) = -expect (chi S) := by
      conv_lhs => rw [← expect_flip_coord j (chi S)]
      rw [← expect_neg]
      congr 1; funext x
      unfold chi
      rw [← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ _ hj]
      simp only [Function.update_self, bitSign_not, neg_mul]
      congr 2
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      simp [hij]
    linarith

lemma expect_chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) :
    expect (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  simp_rw [chi_mul_chi, expect_chi]
  by_cases h : S = T
  · subst h; simp
  · have hne : symmDiff S T ≠ ∅ := by
      intro h0
      exact h (symmDiff_eq_bot.mp h0)
    simp [h, hne]

/-- Fourier–Walsh coefficient `f̂(S) = E[f χ_S]`. -/
def fourierCoeff {n : ℕ} (f : BoolCube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  expect (fun x => f x * chi S x)

/-- Fourier–Walsh inversion formula `f(x) = ∑_S f̂(S) χ_S(x)`. -/
lemma fourier_expansion {n : ℕ} (f : BoolCube n → ℝ) (x : BoolCube n) :
    f x = ∑ S : Finset (Fin n), fourierCoeff f S * chi S x := by
  unfold fourierCoeff expect
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : BoolCube n,
      ∑ S : Finset (Fin n), (2 ^ n : ℝ)⁻¹ * (f y * chi S y) * chi S x =
        if y = x then f y else 0 := by
    intro y
    have h1 : ∑ S : Finset (Fin n), (2 ^ n : ℝ)⁻¹ * (f y * chi S y) * chi S x =
        (2 ^ n : ℝ)⁻¹ * f y * ∑ S : Finset (Fin n), chi S y * chi S x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [h1]
    have hprod : ∑ S : Finset (Fin n), chi S y * chi S x =
        ∏ i : Fin n, (1 + bitSign (y i) * bitSign (x i)) := by
      have hterm : ∀ S : Finset (Fin n),
          chi S y * chi S x = ∏ i ∈ S, (bitSign (y i) * bitSign (x i)) := by
        intro S; unfold chi; rw [Finset.prod_mul_distrib]
      simp_rw [hterm]
      simp_rw [add_comm (1 : ℝ)]
      rw [Finset.prod_add (fun i => bitSign (y i) * bitSign (x i)) (fun _ => (1 : ℝ)) Finset.univ]
      simp only [Finset.prod_const_one, mul_one, Finset.powerset_univ]
    rw [hprod]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, bitSign_mul_self]
      have h2 : (∏ _i : Fin n, (1 + 1 : ℝ)) = (2 : ℝ) ^ n := by
        norm_num [Finset.prod_const]
      rw [h2]
      field_simp
    · simp only [hyx, ↓reduceIte]
      have hex : ∃ i : Fin n, y i ≠ x i := Function.ne_iff.mp hyx
      rcases hex with ⟨i, hi⟩
      have hzero : 1 + bitSign (y i) * bitSign (x i) = 0 := by
        cases h1 : y i <;> cases h2 : x i <;> simp_all [bitSign]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
  simp_rw [hinner]
  simp

/-- Plancherel's identity `E[f g] = ∑_S f̂(S) ĝ(S)`. -/
lemma plancherel {n : ℕ} (f g : BoolCube n → ℝ) :
    expect (fun x => f x * g x) = ∑ S : Finset (Fin n), fourierCoeff f S * fourierCoeff g S := by
  conv_lhs =>
    arg 1; ext x
    rw [fourier_expansion f x, Finset.sum_mul]
  rw [expect_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have : expect (fun x => fourierCoeff f S * chi S x * g x) =
      fourierCoeff f S * expect (fun x => g x * chi S x) := by
    rw [← expect_mul_left]
    congr 1; funext x; ring
  exact this

/-- Parseval's identity `E[f^2] = ∑_S f̂(S)^2`. -/
lemma parseval {n : ℕ} (f : BoolCube n → ℝ) :
    expect (fun x => (f x) ^ 2) = ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 := by
  simpa only [sq] using plancherel f f

/-- Degree-`k` homogeneous part of `f`. -/
def degPart {n : ℕ} (f : BoolCube n → ℝ) (k : ℕ) (x : BoolCube n) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
    fourierCoeff f S * chi S x

/-- Degree-`≥ 2` part of `f`. -/
def degGeTwo {n : ℕ} (f : BoolCube n → ℝ) (x : BoolCube n) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => 2 ≤ S.card),
    fourierCoeff f S * chi S x

/-- Degree-`1` Fourier coefficient `a_i = f̂({i})`. -/
def deg1Coeff {n : ℕ} (f : BoolCube n → ℝ) (i : Fin n) : ℝ :=
  fourierCoeff f {i}

lemma deg1Coeff_eq {n : ℕ} (f : BoolCube n → ℝ) (i : Fin n) :
    deg1Coeff f i = expect (fun x => f x * bitSign (x i)) := by
  simp [deg1Coeff, fourierCoeff]

/-- Level-1 Fourier weight `W_1[f] = ∑_i a_i^2`. -/
def W1 {n : ℕ} (f : BoolCube n → ℝ) : ℝ :=
  ∑ i : Fin n, (deg1Coeff f i) ^ 2

/-- Level-`k` Fourier weight `W_k[f] = ∑_{|S|=k} f̂(S)^2`. -/
def Wk {n : ℕ} (f : BoolCube n → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
    (fourierCoeff f S) ^ 2

lemma W1_eq_Wk_one {n : ℕ} (f : BoolCube n → ℝ) : W1 f = Wk f 1 := by
  unfold W1 Wk deg1Coeff
  refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin n))) ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro i₁ _ i₂ _ h; exact Finset.singleton_injective h
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one] at hS
    rcases hS with ⟨i, rfl⟩
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro i _; rfl

lemma W1_le_one {n : ℕ} {f : BoolCube n → ℝ} (hf : IsBalancedSign f) : W1 f ≤ 1 := by
  rw [W1_eq_Wk_one]
  have hp : ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
    rw [← parseval]
    simp_rw [sq_eq_one_of_isBalancedSign hf]
    exact expect_const 1
  rw [← hp]
  exact Finset.sum_le_univ_sum_of_nonneg (fun S => sq_nonneg _)

/-- Degree-1 linear part `L = c ∑_i a_i X_i`. -/
def linPart {n : ℕ} (f : BoolCube n → ℝ) (c : ℝ) (x : BoolCube n) : ℝ :=
  c * ∑ i : Fin n, deg1Coeff f i * bitSign (x i)

lemma degPart_one_eq {n : ℕ} (f : BoolCube n → ℝ) (x : BoolCube n) :
    degPart f 1 x = ∑ i : Fin n, deg1Coeff f i * bitSign (x i) := by
  unfold degPart deg1Coeff
  refine (Finset.sum_bij (fun i _ => ({i} : Finset (Fin n))) ?_ ?_ ?_ ?_).symm
  · intro i _; simp
  · intro i₁ _ i₂ _ h; exact Finset.singleton_injective h
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one] at hS
    rcases hS with ⟨i, rfl⟩
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro i _; simp

/-- Bonami–Beckner noise operator `(T_ρ f)(x)`. -/
def noiseOp {n : ℕ} (ρ : ℝ) (f : BoolCube n → ℝ) (x : BoolCube n) : ℝ :=
  expect (fun y => (∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (y i))) * f y)

lemma noiseOp_chi {n : ℕ} (ρ : ℝ) (S : Finset (Fin n)) (x : BoolCube n) :
    noiseOp ρ (chi S) x = ρ ^ S.card * chi S x := by
  unfold noiseOp chi
  have hprod : ∀ y : BoolCube n,
      (∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (y i))) * (∏ i ∈ S, bitSign (y i)) =
        ∏ i : Fin n, ((1 + ρ * bitSign (x i) * bitSign (y i)) *
          (if i ∈ S then bitSign (y i) else 1)) := by
    intro y
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hprod]
  rw [expect_prod_indep (fun i b => (1 + ρ * bitSign (x i) * bitSign b) *
    (if i ∈ S then bitSign b else 1))]
  have hcoord : ∀ i : Fin n,
      ((1 + ρ * bitSign (x i) * bitSign true) * (if i ∈ S then bitSign true else 1) +
       (1 + ρ * bitSign (x i) * bitSign false) * (if i ∈ S then bitSign false else 1)) / 2 =
        if i ∈ S then ρ * bitSign (x i) else 1 := by
    intro i
    by_cases hi : i ∈ S <;> simp [hi, bitSign] <;> ring
  simp_rw [hcoord, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib,
    Finset.prod_const]

lemma noiseOp_add {n : ℕ} (ρ : ℝ) (f g : BoolCube n → ℝ) (x : BoolCube n) :
    noiseOp ρ (fun y => f y + g y) x = noiseOp ρ f x + noiseOp ρ g x := by
  simp only [noiseOp, mul_add, expect_add]

lemma noiseOp_mul_left {n : ℕ} (ρ c : ℝ) (f : BoolCube n → ℝ) (x : BoolCube n) :
    noiseOp ρ (fun y => c * f y) x = c * noiseOp ρ f x := by
  simp only [noiseOp, ← expect_mul_left]
  congr 1; funext y; ring

lemma noiseOp_const {n : ℕ} (ρ c : ℝ) (x : BoolCube n) :
    noiseOp ρ (fun _ => c) x = c := by
  have h1 : noiseOp ρ (fun _ => (1 : ℝ)) x = 1 := by
    have hchi : chi (∅ : Finset (Fin n)) = fun _ => (1 : ℝ) := funext chi_empty
    have h0 := noiseOp_chi ρ (∅ : Finset (Fin n)) x
    rw [hchi] at h0
    simpa using h0
  have h2 := noiseOp_mul_left ρ c (fun _ => (1 : ℝ)) x
  simpa only [mul_one, h1] using h2

lemma noiseOp_sum {n : ℕ} {ι : Type*} (s : Finset ι) (ρ : ℝ) (f : ι → BoolCube n → ℝ)
    (x : BoolCube n) :
    noiseOp ρ (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, noiseOp ρ (f i) x := by
  simp only [noiseOp, Finset.mul_sum, expect_sum]

/-- Fourier expansion of `T_ρ f`. -/
lemma noiseOp_fourier {n : ℕ} (ρ : ℝ) (f : BoolCube n → ℝ) (x : BoolCube n) :
    noiseOp ρ f x = ∑ S : Finset (Fin n), ρ ^ S.card * fourierCoeff f S * chi S x := by
  conv_lhs =>
    arg 2; ext y
    rw [fourier_expansion f y]
  rw [noiseOp_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [noiseOp_mul_left, noiseOp_chi]
  ring

lemma fourierCoeff_noiseOp {n : ℕ} (ρ : ℝ) (f : BoolCube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (noiseOp ρ f) S = ρ ^ S.card * fourierCoeff f S := by
  change expect (fun x => noiseOp ρ f x * chi S x) = ρ ^ S.card * fourierCoeff f S
  simp_rw [noiseOp_fourier, Finset.sum_mul]
  rw [expect_sum]
  have hterm : ∀ T : Finset (Fin n),
      expect (fun x => ρ ^ T.card * fourierCoeff f T * chi T x * chi S x) =
        if T = S then ρ ^ T.card * fourierCoeff f T else 0 := by
    intro T
    have : expect (fun x => ρ ^ T.card * fourierCoeff f T * chi T x * chi S x) =
        (ρ ^ T.card * fourierCoeff f T) * expect (fun x => chi T x * chi S x) := by
      rw [← expect_mul_left]; congr 1; funext x; ring
    rw [this, expect_chi_mul_chi]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

/-- Self-adjointness of `T_ρ`. -/
lemma noiseOp_selfAdjoint {n : ℕ} (ρ : ℝ) (f g : BoolCube n → ℝ) :
    expect (fun x => f x * noiseOp ρ g x) = expect (fun x => noiseOp ρ f x * g x) := by
  rw [plancherel, plancherel]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_noiseOp, fourierCoeff_noiseOp]
  ring

/-- Semigroup property `T_ρ (T_τ f) = T_{ρ τ} f`. -/
lemma noiseOp_comp {n : ℕ} (ρ τ : ℝ) (f : BoolCube n → ℝ) (x : BoolCube n) :
    noiseOp ρ (noiseOp τ f) x = noiseOp (ρ * τ) f x := by
  rw [noiseOp_fourier, noiseOp_fourier]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_noiseOp, mul_pow]
  ring

/-- Pointwise bound `|T_ρ f(x)| ≤ 1` when `|ρ| ≤ 1` and `|f| ≤ 1`. -/
lemma abs_noiseOp_le_one {n : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : BoolCube n → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (x : BoolCube n) : |noiseOp ρ f x| ≤ 1 := by
  have hker_nonneg : ∀ y : BoolCube n,
      0 ≤ ∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (y i)) := by
    intro y
    refine Finset.prod_nonneg fun i _ => ?_
    have h1 : |ρ * bitSign (x i) * bitSign (y i)| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_bitSign, abs_bitSign, mul_one, mul_one]; exact hρ
    linarith [neg_abs_le (ρ * bitSign (x i) * bitSign (y i))]
  calc
    |noiseOp ρ f x|
      ≤ expect (fun y => |(∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (y i))) * f y|) :=
        abs_expect_le _
    _ ≤ expect (fun y => (∏ i : Fin n, (1 + ρ * bitSign (x i) * bitSign (y i))) * 1) := by
        refine expect_mono fun y => ?_
        rw [abs_mul, abs_of_nonneg (hker_nonneg y)]
        exact mul_le_mul_of_nonneg_left (hf y) (hker_nonneg y)
    _ = noiseOp ρ (fun _ => 1) x := rfl
    _ = 1 := noiseOp_const ρ 1 x

/-- `E[cosh (c ∑_i a_i X_i)] = ∏_i cosh (c a_i)`. -/
lemma expect_cosh_linear {n : ℕ} (a : Fin n → ℝ) :
    expect (fun x : BoolCube n => Real.cosh (∑ i : Fin n, a i * bitSign (x i))) =
      ∏ i : Fin n, Real.cosh (a i) := by
  have hexp : ∀ x : BoolCube n,
      Real.cosh (∑ i : Fin n, a i * bitSign (x i)) =
        (∏ i : Fin n, Real.exp (a i * bitSign (x i)) +
         ∏ i : Fin n, Real.exp ((-a i) * bitSign (x i))) / 2 := by
    intro x
    rw [Real.cosh_eq, ← Real.exp_sum, ← Real.exp_sum]
    congr 2
    simp [Finset.sum_neg_distrib]
  simp_rw [hexp, div_eq_mul_inv, expect_mul_right, expect_add]
  rw [expect_prod_indep (fun i b => Real.exp (a i * bitSign b)),
      expect_prod_indep (fun i b => Real.exp ((-a i) * bitSign b))]
  have h1 : ∀ i : Fin n, (Real.exp (a i * bitSign true) + Real.exp (a i * bitSign false)) / 2 =
      Real.cosh (a i) := fun i => by simp [bitSign, Real.cosh_eq]
  have h2 : ∀ i : Fin n, (Real.exp ((-a i) * bitSign true) + Real.exp ((-a i) * bitSign false)) / 2 =
      Real.cosh (a i) := fun i => by simp [bitSign, Real.cosh_eq]; ring
  simp_rw [h1, h2]
  ring

/-- `E[exp (t ∑_i a_i X_i)] = ∏_i cosh (t a_i)`. -/
lemma expect_exp_linear {n : ℕ} (a : Fin n → ℝ) :
    expect (fun x : BoolCube n => Real.exp (∑ i : Fin n, a i * bitSign (x i))) =
      ∏ i : Fin n, Real.cosh (a i) := by
  simp_rw [Real.exp_sum]
  rw [expect_prod_indep (fun i b => Real.exp (a i * bitSign b))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [bitSign, Real.cosh_eq]

/-- Symmetric `q`-stability `S_q(g, ρ) = E[(T_ρ g)^q + (1 - T_ρ g)^q]`. -/
def symQStab {n : ℕ} (g : BoolCube n → ℝ) (ρ q : ℝ) : ℝ :=
  expect (fun x => (noiseOp ρ g x) ^ q + (1 - noiseOp ρ g x) ^ q)

/-- Normalized kernel `Φ_q(u) = ((1 + u/q)^q + (1 - u/q)^q) / 2`. -/
def PhiQ (q u : ℝ) : ℝ :=
  ((1 + u / q) ^ q + (1 - u / q) ^ q) / 2

/-- Normalized functional `Z_q(f, c) = E[Φ_q(q T_{c/q} f)]`. -/
def Zq {n : ℕ} (f : BoolCube n → ℝ) (c q : ℝ) : ℝ :=
  expect (fun x => PhiQ q (q * noiseOp (c / q) f x))

/-- Exact sign-indicator identity `2^(q-1) S_q(g, c/q) = Z_q(2g - 1, c)` for `q > 0`, `|c/q| ≤ 1`. -/
lemma two_rpow_mul_symQStab_eq_Zq {n : ℕ} {g : BoolCube n → ℝ} (hg : IsBalancedIndicator g)
    {c q : ℝ} (hq : 0 < q) (hcq : |c / q| ≤ 1) :
    (2 : ℝ) ^ (q - 1) * symQStab g (c / q) q = Zq (signOfIndicator g) c q := by
  have hf := isBalancedSign_of_indicator hg
  unfold symQStab Zq PhiQ
  rw [← expect_mul_left]
  congr 1; funext x
  have hlin : noiseOp (c / q) (signOfIndicator g) x = 2 * noiseOp (c / q) g x - 1 := by
    have hsub : signOfIndicator g = fun y => 2 * g y + (-1) := by
      funext y; simp [signOfIndicator]; ring
    rw [hsub, noiseOp_add, noiseOp_mul_left, noiseOp_const]
    ring
  have hbd : |noiseOp (c / q) (signOfIndicator g) x| ≤ 1 :=
    abs_noiseOp_le_one hcq (fun y => le_of_eq (abs_eq_one_of_isBalancedSign hf y)) x
  have h1 : 0 ≤ 1 + noiseOp (c / q) (signOfIndicator g) x := by linarith [neg_abs_le (noiseOp (c / q) (signOfIndicator g) x)]
  have h2 : 0 ≤ 1 - noiseOp (c / q) (signOfIndicator g) x := by linarith [le_abs_self (noiseOp (c / q) (signOfIndicator g) x)]
  have hq0 : q ≠ 0 := hq.ne'
  rw [mul_div_cancel_left₀ _ hq0]
  have hg1 : noiseOp (c / q) g x = (1 + noiseOp (c / q) (signOfIndicator g) x) / 2 := by linarith
  have hg2 : 1 - noiseOp (c / q) g x = (1 - noiseOp (c / q) (signOfIndicator g) x) / 2 := by linarith
  rw [hg2, hg1, Real.div_rpow h1 (by positivity), Real.div_rpow h2 (by positivity)]
  have hpow : (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ q / 2 := by
    rw [Real.rpow_sub (by positivity : (0 : ℝ) < 2), Real.rpow_one]
  rw [hpow]
  have h2q : (2 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by positivity) q).ne'
  field_simp [h2q]

/-- Dictator / anti-dictator sign function `f(x) = ± x_i`. -/
def dictatorSign {n : ℕ} (i : Fin n) (ε : Bool) : BoolCube n → ℝ :=
  fun x => bitSign ε * bitSign (x i)

lemma isBalancedSign_dictatorSign {n : ℕ} (i : Fin n) (ε : Bool) :
    IsBalancedSign (dictatorSign i ε) := by
  refine ⟨fun x => ?_, ?_⟩
  · cases ε <;> cases hx : x i <;> simp [dictatorSign, bitSign, hx]
  · unfold dictatorSign
    rw [expect_mul_left]
    have : expect (fun x : BoolCube n => bitSign (x i)) = expect (chi ({i} : Finset (Fin n))) := by
      congr 1; funext x; simp
    rw [this, expect_chi]
    simp

lemma Zq_dictatorSign {n : ℕ} (i : Fin n) (ε : Bool) (c q : ℝ) (hq : q ≠ 0) :
    Zq (dictatorSign i ε) c q = PhiQ q c := by
  unfold Zq
  have hnoise : ∀ x : BoolCube n,
      noiseOp (c / q) (dictatorSign i ε) x = (c / q) * bitSign ε * bitSign (x i) := by
    intro x
    have : dictatorSign i ε = fun y => bitSign ε * chi {i} y := by
      funext y; simp [dictatorSign]
    rw [this, noiseOp_mul_left, noiseOp_chi]
    simp only [Finset.card_singleton, pow_one, chi_singleton]
    ring
  simp_rw [hnoise]
  have hphi : ∀ x : BoolCube n,
      PhiQ q (q * ((c / q) * bitSign ε * bitSign (x i))) = PhiQ q c := by
    intro x
    have hqmul : q * ((c / q) * bitSign ε * bitSign (x i)) = c * (bitSign ε * bitSign (x i)) := by
      field_simp [hq]
    rw [hqmul]
    cases ε <;> cases hx : x i <;> simp [PhiQ, bitSign] <;> ring_nf
  simp_rw [hphi]
  exact expect_const _

/-- Predicate: `f` is a dictator or anti-dictator sign function. -/
def IsDictatorOrAnti {n : ℕ} (f : BoolCube n → ℝ) : Prop :=
  ∃ (i : Fin n) (ε : Bool), f = dictatorSign i ε

/-- Predicate: `g` is a dictator or anti-dictator indicator. -/
def IsDictatorOrAntiIndicator {n : ℕ} (g : BoolCube n → ℝ) : Prop :=
  IsDictatorOrAnti (signOfIndicator g)

/-- Majority sign function `Maj_m(x) = sgn(x_1 + ... + x_m)` (odd `m`). -/
def majSign (m : ℕ) : BoolCube m → ℝ :=
  fun x => if (0 : ℝ) ≤ ∑ i : Fin m, bitSign (x i) then 1 else -1

/-- Degree-1 Fourier coefficient of odd majority: `b_m = 2^{-(m-1)} C(m-1, (m-1)/2)`. -/
def majCoeff (m : ℕ) : ℝ :=
  ((2 : ℝ) ^ (m - 1))⁻¹ * (Nat.choose (m - 1) ((m - 1) / 2) : ℝ)

/-- Limiting log-objective of odd majority: `h_m(c) = m log cosh(c b_m)`. -/
def hm (m : ℕ) (c : ℝ) : ℝ :=
  (m : ℝ) * Real.log (Real.cosh (c * majCoeff m))

/-- Gaussian limit `h_∞(c) = c^2 / π`. -/
def hInf (c : ℝ) : ℝ :=
  c ^ 2 / Real.pi

/-- Unrestricted supremum `U_q(c)`. -/
def Uq (c q : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ), IsBalancedSign f ∧ v = Zq f c q}

/-- Odd-majority supremum `B_q(c)`. -/
def Bq (c q : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (m : ℕ), Odd m ∧ v = Zq (majSign m) c q}

/-- Binary symmetric relative entropy `I(s) = ((1+s)/2) log(1+s) + ((1-s)/2) log(1-s)`. -/
def binEntI (s : ℝ) : ℝ :=
  ((1 + s) / 2) * Real.log (1 + s) + ((1 - s) / 2) * Real.log (1 - s)

/-- Gaussian first absolute moment `μ = √(2/π)`. -/
def mu : ℝ := Real.sqrt (2 / Real.pi)

/-- `L^p` norm on `BoolCube n`: `‖f‖_p = (E[|f|^p])^{1/p}`. -/
def lpNorm {n : ℕ} (p : ℝ) (f : BoolCube n → ℝ) : ℝ :=
  (expect (fun x => |f x| ^ p)) ^ (1 / p)

/-- Hamming distance `δ(f) = (1 - max_i |a_i|) / 2` to dictators / anti-dictators. -/
def deltaDist {n : ℕ} (hn : 0 < n) (f : BoolCube n → ℝ) : ℝ :=
  (1 - Finset.univ.sup' (by rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hn⟩⟩)
    (fun i => |deg1Coeff f i|)) / 2

lemma lpNorm_nonneg {n : ℕ} (p : ℝ) (f : BoolCube n → ℝ) : 0 ≤ lpNorm p f :=
  Real.rpow_nonneg (expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _

end

end InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes
