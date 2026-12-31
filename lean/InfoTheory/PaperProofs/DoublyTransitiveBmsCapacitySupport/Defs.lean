import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Core Definitions for Doubly Transitive Codes on BMS Channels

Operational definitions of binary linear codes, permutation automorphism groups, double
transitivity, `p`-biased Boolean analysis (expectation, variance, influences, inner sensitivity,
Russo's formula), erased subcode dimension, bit-EXIT functions, BMS channels (component-BSC
mixture representation), exact block-MAP error probability with uniform tie-breaking, subcode
monotonicity, and the analytic threshold functions `C_LS`, `Γ`, `ε_blk`, `α_dist`, and `Φ`.
-/

namespace InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity

open scoped BigOperators Classical
open Finset

/-! ## 1. Binary Linear Codes and Permutation Symmetry -/

/-- A binary linear code of blocklength `n` is an `𝔽₂`-subspace of `𝔽₂ⁿ`. -/
abbrev BinaryLinearCode (n : ℕ) := Submodule (ZMod 2) (Fin n → ZMod 2)

/-- Support of a binary vector `c : Fin n → ZMod 2`. -/
noncomputable def supp {n : ℕ} (c : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i => c i ≠ 0

/-- Hamming weight of a binary vector. -/
noncomputable def wt {n : ℕ} (c : Fin n → ZMod 2) : ℕ :=
  (supp c).card

/-- Minimum Hamming distance of a binary linear code (defined as `0` if `C = {0}`). -/
noncomputable def minDist {n : ℕ} (C : BinaryLinearCode n) : ℕ :=
  sInf { d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ wt c = d }

/-- Standard dot product over `𝔽₂`. -/
def dotF2 {n : ℕ} (x y : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, x i * y i

/-- Dual (orthogonal complement) code `C⊥`. -/
def dualCode {n : ℕ} (C : BinaryLinearCode n) : BinaryLinearCode n where
  carrier := { u | ∀ c ∈ C, dotF2 u c = 0 }
  add_mem' {a b} hu hv c hc := by
    have ha : dotF2 a c = 0 := hu c hc
    have hb : dotF2 b c = 0 := hv c hc
    unfold dotF2 at ha hb ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' c _ := by simp [dotF2]
  smul_mem' a u hu c hc := by
    have huc : dotF2 u c = 0 := hu c hc
    unfold dotF2 at huc ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, huc, mul_zero]

/-- All-ones vector in `𝔽₂ⁿ`. -/
def allOnes (n : ℕ) : Fin n → ZMod 2 := fun _ => 1

/-- Repetition code `⟨1⟩`. -/
def repCode (n : ℕ) : BinaryLinearCode n :=
  Submodule.span (ZMod 2) {allOnes n}

/-- Even-weight code `1⊥`. -/
def evenWeightCode (n : ℕ) : BinaryLinearCode n :=
  dualCode (repCode n)

/-- A binary linear code is trivial if it is `{0}`, `⟨1⟩`, `1⊥`, or `𝔽₂ⁿ`. -/
def IsTrivialCode {n : ℕ} (C : BinaryLinearCode n) : Prop :=
  C = ⊥ ∨ C = repCode n ∨ C = evenWeightCode n ∨ C = ⊤

/-- Coordinate permutation action on `𝔽₂ⁿ`: `(permAct π x) i = x (π⁻¹ i)`. -/
def permAct {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i => x (π.symm i)

lemma permAct_one {n : ℕ} (x : Fin n → ZMod 2) : permAct 1 x = x := rfl

lemma permAct_mul {n : ℕ} (π σ : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) :
    permAct (π * σ) x = permAct π (permAct σ x) := by
  funext i; rfl

/-- Permutation automorphism group `Aut(C) ≤ S_n`. -/
def AutCode {n : ℕ} (C : BinaryLinearCode n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := { π | ∀ c ∈ C, permAct π c ∈ C }
  mul_mem' hπ hσ c hc := by
    rw [permAct_mul]
    exact hπ _ (hσ c hc)
  one_mem' c hc := hc
  inv_mem' {π} hπ c hc := by
    -- Finite group: `π⁻¹ = π ^ (orderOf π - 1)` or via finiteness of `C`
    have hbij : Function.Bijective (fun x : C => (⟨permAct π x.1, hπ x.1 x.2⟩ : C)) := by
      refine (Finite.injective_iff_bijective).mp ?_
      intro x y hxy
      ext i
      have h' := congr_fun (congr_arg Subtype.val hxy) (π i)
      simpa [permAct] using h'
    obtain ⟨⟨x, hx⟩, hxeq⟩ := hbij.2 ⟨c, hc⟩
    have hx' : permAct π⁻¹ c = x := by
      funext i
      have h'' := congr_fun (congr_arg Subtype.val hxeq) (π i)
      simpa [permAct, Equiv.Perm.inv_def] using h''.symm
    rw [hx']; exact hx

/-- A subgroup `G ≤ S_n` is transitive on `Fin n`. -/
def IsTransitivePerm {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ i j : Fin n, ∃ π ∈ G, π i = j

/-- A subgroup `G ≤ S_n` is doubly transitive (`2`-transitive) on `Fin n`. -/
def IsDoublyTransitivePerm {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ i₁ j₁ i₂ j₂ : Fin n, i₁ ≠ j₁ → i₂ ≠ j₂ → ∃ π ∈ G, π i₁ = i₂ ∧ π j₁ = j₂

/-- A binary linear code is doubly transitive if `Aut(C)` is `2`-transitive. -/
def IsDoublyTransitiveCode {n : ℕ} (C : BinaryLinearCode n) : Prop :=
  IsDoublyTransitivePerm (AutCode C)

/-- `𝔽₂`-dimension (finrank) of a binary linear code. -/
noncomputable def codeDim {n : ℕ} (C : BinaryLinearCode n) : ℕ :=
  Module.finrank (ZMod 2) C

/-- Rate of a binary linear code `dim(C) / n`. -/
noncomputable def codeRate {n : ℕ} (C : BinaryLinearCode n) : ℝ :=
  (codeDim C : ℝ) / (n : ℝ)

lemma codeDim_le {n : ℕ} (C : BinaryLinearCode n) : codeDim C ≤ n := by
  have h := Submodule.finrank_le C
  simpa [codeDim, Module.finrank_pi] using h

lemma card_code {n : ℕ} (C : BinaryLinearCode n) :
    Fintype.card C = 2 ^ codeDim C := by
  let b := Module.finBasis (ZMod 2) C
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rfl

/-! ## 2. `p`-Biased Boolean Analysis and Russo's Formula -/

/-- Product Bernoulli probability `μ_p(x) = ∏_i p^{x_i} (1 - p)^{1 - x_i}` on `Fin m → Bool`. -/
def bernoulliProb {m : ℕ} (p : ℝ) (x : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, if x i then p else 1 - p

/-- `p`-biased expectation `𝔼_p[g]`. -/
def muExpect {m : ℕ} (p : ℝ) (g : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ x : Fin m → Bool, bernoulliProb p x * g x

/-- Indicator `0/1` of a Boolean function. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

/-- Mean `θ(p) = 𝔼_p[f]` of a Boolean function. -/
def boolMean {m : ℕ} (f : (Fin m → Bool) → Bool) (p : ℝ) : ℝ :=
  muExpect p (fun x => boolToReal (f x))

/-- Variance `Var_p(g) = 𝔼_p[(g - 𝔼_p[g])²]`. -/
def muVar {m : ℕ} (p : ℝ) (g : (Fin m → Bool) → ℝ) : ℝ :=
  muExpect p (fun x => (g x - muExpect p g) ^ 2)

/-- Monotone increasing Boolean function: coordinatewise `x ≤ y → f x ≤ f y`. -/
def MonotoneBool {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ x y : Fin m → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true

/-- Set coordinate `j` of `x` to `b`. -/
def setCoord {m : ℕ} (x : Fin m → Bool) (j : Fin m) (b : Bool) : Fin m → Bool :=
  Function.update x j b

/-- Flip coordinate `j` of `x`. -/
def bitFlip {m : ℕ} (x : Fin m → Bool) (j : Fin m) : Fin m → Bool :=
  Function.update x j (!(x j))

/-- Discrete derivative `Δ_j f(x) = f(x^{j→1}) - f(x^{j→0})`. -/
def discreteDeriv {m : ℕ} (f : (Fin m → Bool) → Bool) (j : Fin m) (x : Fin m → Bool) : ℝ :=
  boolToReal (f (setCoord x j true)) - boolToReal (f (setCoord x j false))

/-- `j`-th coordinate influence `I_j(p) = Pr_p[f(x^{j→1}) ≠ f(x^{j→0})]`. -/
def influence {m : ℕ} (f : (Fin m → Bool) → Bool) (j : Fin m) (p : ℝ) : ℝ :=
  muExpect p (fun x => if f (setCoord x j true) ≠ f (setCoord x j false) then 1 else 0)

/-- Inner boundary sensitivity `h(x) = #{i : x_i = true ∧ f(x) = true ∧ f(x ⊕ e_i) = false}`. -/
def innerSens {m : ℕ} (f : (Fin m → Bool) → Bool) (x : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m => x i = true ∧ f x = true ∧ f (bitFlip x i) = false).card

/-- A Boolean function is invariant under a transitive subgroup of `S_m`. -/
def IsTransitiveBool {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  ∃ G : Subgroup (Equiv.Perm (Fin m)), IsTransitivePerm G ∧
    ∀ π ∈ G, ∀ x : Fin m → Bool, f (fun i => x (π.symm i)) = f x

lemma bernoulliProb_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin m → Bool) :
    0 ≤ bernoulliProb p x := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith

lemma sum_bernoulliProb {m : ℕ} (p : ℝ) :
    ∑ x : Fin m → Bool, bernoulliProb p x = 1 := by
  unfold bernoulliProb
  have h := Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1 - p)
  rw [← h]
  apply Finset.prod_eq_one
  intro i _
  simp

lemma muExpect_const {m : ℕ} (p c : ℝ) : muExpect p (fun (_ : Fin m → Bool) => c) = c := by
  unfold muExpect
  rw [← Finset.sum_mul, sum_bernoulliProb, one_mul]

lemma muExpect_add {m : ℕ} (p : ℝ) (g₁ g₂ : (Fin m → Bool) → ℝ) :
    muExpect p (fun x => g₁ x + g₂ x) = muExpect p g₁ + muExpect p g₂ := by
  unfold muExpect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma muExpect_sub {m : ℕ} (p : ℝ) (g₁ g₂ : (Fin m → Bool) → ℝ) :
    muExpect p (fun x => g₁ x - g₂ x) = muExpect p g₁ - muExpect p g₂ := by
  unfold muExpect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma muExpect_smul {m : ℕ} (p c : ℝ) (g : (Fin m → Bool) → ℝ) :
    muExpect p (fun x => c * g x) = c * muExpect p g := by
  unfold muExpect
  rw [Finset.mul_sum]
  congr 1; ext x; ring

lemma muExpect_mono {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {g₁ g₂ : (Fin m → Bool) → ℝ} (h : ∀ x, g₁ x ≤ g₂ x) :
    muExpect p g₁ ≤ muExpect p g₂ := by
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (h x) (bernoulliProb_nonneg hp0 hp1 x)

lemma muExpect_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {g : (Fin m → Bool) → ℝ} (h : ∀ x, 0 ≤ g x) :
    0 ≤ muExpect p g := by
  simpa [muExpect_const] using muExpect_mono hp0 hp1 h

lemma boolMean_mem_Icc {m : ℕ} (f : (Fin m → Bool) → Bool) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ boolMean f p ∧ boolMean f p ≤ 1 := by
  constructor
  · apply muExpect_nonneg hp0 hp1
    intro x; unfold boolToReal; split_ifs <;> norm_num
  · calc boolMean f p ≤ muExpect p (fun _ => 1) := by
          apply muExpect_mono hp0 hp1
          intro x; unfold boolToReal; split_ifs <;> norm_num
      _ = 1 := muExpect_const p 1

lemma muVar_bool {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → Bool) :
    muVar p (fun x => boolToReal (f x)) = boolMean f p * (1 - boolMean f p) := by
  unfold muVar boolMean
  set θ := muExpect p (fun x => boolToReal (f x))
  have hsq : ∀ x, (boolToReal (f x) - θ) ^ 2 =
      boolToReal (f x) - 2 * θ * boolToReal (f x) + θ ^ 2 := by
    intro x
    have h01 : boolToReal (f x) ^ 2 = boolToReal (f x) := by
      unfold boolToReal; split_ifs <;> norm_num
    nlinarith
  simp_rw [hsq]
  rw [muExpect_add, muExpect_sub, muExpect_smul, muExpect_const]
  ring

lemma bitFlip_self {m : ℕ} (x : Fin m → Bool) (j : Fin m) :
    bitFlip (bitFlip x j) j = x := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [bitFlip]
  · simp [bitFlip, hi]

/-- Derivative of a finite product of differentiable functions. -/
lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) p) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ j ∈ s, (∏ i ∈ s.erase j, f i p) * f' j) p := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const p (1 : ℝ)
  | insert a s ha ih =>
    have hfa : HasDerivAt (f a) (f' a) p := hf a (Finset.mem_insert_self a s)
    have hfs : HasDerivAt (fun t => ∏ i ∈ s, f i t)
        (∑ j ∈ s, (∏ i ∈ s.erase j, f i p) * f' j) p :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hmul := hfa.mul hfs
    have hfun : (fun t => ∏ i ∈ insert a s, f i t) = (fun t => f a t * ∏ i ∈ s, f i t) := by
      funext t; exact Finset.prod_insert ha
    rw [hfun]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j hj
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert (Finset.notMem_erase a s |> fun _ =>
        fun h => ha (Finset.mem_of_mem_erase h))]
      ring

/-- Derivative of `bernoulliProb p x` with respect to `p`. -/
lemma hasDerivAt_bernoulliProb {m : ℕ} (p : ℝ) (x : Fin m → Bool) :
    HasDerivAt (fun s => bernoulliProb s x)
      (∑ j : Fin m, (∏ i ∈ Finset.univ.erase j, if x i then p else 1 - p) *
        (if x j then (1 : ℝ) else -1)) p := by
  unfold bernoulliProb
  apply hasDerivAt_finset_prod Finset.univ
    (fun (i : Fin m) (s : ℝ) => if x i then s else 1 - s)
    (fun (i : Fin m) => if x i then (1 : ℝ) else -1) p
  intro i _
  cases hx : x i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub := (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)
    simpa only [zero_sub] using hsub
  · simp only [↓reduceIte]
    exact hasDerivAt_id' p

/-- Helper: split a sum over `Fin m → Bool` into pairs `(x, bitFlip x j)` with `x j = true`. -/
lemma sum_pair_bitFlip {m : ℕ} (j : Fin m) (F : (Fin m → Bool) → ℝ) :
    ∑ x : Fin m → Bool, F x =
      ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x j = true),
        (F x + F (bitFlip x j)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin m → Bool => x j = true)]
  rw [Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_nbij (fun x => bitFlip x j)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hxf : x j = false := Bool.eq_false_iff.mpr hx
    rw [bitFlip, Function.update_self, hxf]
    rfl
  · intro x₁ _ x₂ _ h
    have := congr_arg (fun y => bitFlip y j) h
    simpa [bitFlip_self] using this
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨bitFlip y j, ?_, bitFlip_self y j⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [bitFlip, Function.update_self, hy]
    decide
  · intro x _; rw [bitFlip_self]

/-- Sum over `x` of `bernoulliProb` with coordinate `j` omitted and `g x`. -/
lemma sum_erase_coord {m : ℕ} (p : ℝ) (j : Fin m) (g : (Fin m → Bool) → ℝ) :
    ∑ x : Fin m → Bool,
      (∏ i ∈ Finset.univ.erase j, if x i then p else 1 - p) *
      (if x j then (1 : ℝ) else -1) * g x =
    muExpect p (fun x => g (setCoord x j true) - g (setCoord x j false)) := by
  rw [sum_pair_bitFlip j]
  unfold muExpect
  rw [sum_pair_bitFlip j]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hprod : ∏ i ∈ Finset.univ.erase j, (if bitFlip x j i then p else 1 - p) =
      ∏ i ∈ Finset.univ.erase j, (if x i then p else 1 - p) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp [bitFlip, hij]
  have hbx : bitFlip x j j = false := by simp [bitFlip, hx]
  have hsetT : setCoord x j true = x := by
    funext i; by_cases hi : i = j <;> simp [setCoord, hi, hx]
  have hsetF : setCoord x j false = bitFlip x j := by
    funext i; by_cases hi : i = j <;> simp [setCoord, bitFlip, hi, hx]
  have hsetT' : setCoord (bitFlip x j) j true = x := by
    funext i; by_cases hi : i = j <;> simp [setCoord, bitFlip, hi, hx]
  have hsetF' : setCoord (bitFlip x j) j false = bitFlip x j := by
    funext i; by_cases hi : i = j <;> simp [setCoord, bitFlip, hi, hx]
  have hbp1 : bernoulliProb p x =
      p * ∏ i ∈ Finset.univ.erase j, (if x i then p else 1 - p) := by
    unfold bernoulliProb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hx]
    simp
  have hbp2 : bernoulliProb p (bitFlip x j) =
      (1 - p) * ∏ i ∈ Finset.univ.erase j, (if x i then p else 1 - p) := by
    unfold bernoulliProb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hbx, hprod]
    simp
  dsimp only
  rw [hx, hbx, hprod, hsetT, hsetF, hsetT', hsetF', hbp1, hbp2]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Russo's formula: for any monotone Boolean function `f`, `θ'(p) = ∑_j I_j(p)`. -/
theorem hasDerivAt_boolMean_russo {m : ℕ} {f : (Fin m → Bool) → Bool}
    (hf : MonotoneBool f) (p : ℝ) :
    HasDerivAt (boolMean f) (∑ j : Fin m, influence f j p) p := by
  have h1 : HasDerivAt (boolMean f)
      (∑ x : Fin m → Bool,
        (∑ j : Fin m, (∏ i ∈ Finset.univ.erase j, if x i then p else 1 - p) *
          (if x j then (1 : ℝ) else -1)) * boolToReal (f x)) p := by
    unfold boolMean muExpect
    exact HasDerivAt.fun_sum fun x _ =>
      (hasDerivAt_bernoulliProb p x).mul_const (boolToReal (f x))
  convert h1 using 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [sum_erase_coord]
  unfold influence
  congr 1; funext x
  have hle : f (setCoord x j false) = true → f (setCoord x j true) = true := by
    apply hf
    intro i hi
    by_cases hij : i = j
    · subst hij; simp [setCoord]
    · simpa [setCoord, hij] using hi
  cases hF : f (setCoord x j false) <;> cases hT : f (setCoord x j true)
  · simp [boolToReal]
  · simp [boolToReal]
  · exfalso; exact Bool.false_ne_true (hT ▸ hle hF)
  · simp [boolToReal]

/-- Inner-sensitivity form of Russo's formula: `p * θ'(p) = 𝔼_p[h(x)]` for monotone `f`. -/
theorem mul_deriv_boolMean_eq_innerSens {m : ℕ} {f : (Fin m → Bool) → Bool}
    (hf : MonotoneBool f) (p : ℝ) :
    p * (∑ j : Fin m, influence f j p) = muExpect p (fun x => (innerSens f x : ℝ)) := by
  rw [Finset.mul_sum]
  have hinner : ∀ x : Fin m → Bool, (innerSens f x : ℝ) =
      ∑ j : Fin m, if (x j = true ∧ f x = true ∧ f (bitFlip x j) = false) then (1 : ℝ) else 0 := by
    intro x
    unfold innerSens
    rw [Finset.sum_boole]
  simp_rw [hinner]
  unfold muExpect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold influence muExpect
  rw [Finset.mul_sum]
  rw [sum_pair_bitFlip j, sum_pair_bitFlip j]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hprod : ∏ i ∈ Finset.univ.erase j, (if bitFlip x j i then p else 1 - p) =
      ∏ i ∈ Finset.univ.erase j, (if x i then p else 1 - p) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [bitFlip, Finset.ne_of_mem_erase hi]
  have hbx : bitFlip x j j = false := by simp [bitFlip, hx]
  have hsetT : setCoord x j true = x := by
    funext i; by_cases hi : i = j <;> simp [setCoord, hi, hx]
  have hsetF : setCoord x j false = bitFlip x j := by
    funext i; by_cases hi : i = j <;> simp [setCoord, bitFlip, hi, hx]
  have hsetT' : setCoord (bitFlip x j) j true = x := by
    funext i; by_cases hi : i = j <;> simp [setCoord, bitFlip, hi, hx]
  have hsetF' : setCoord (bitFlip x j) j false = bitFlip x j := by
    funext i; by_cases hi : i = j <;> simp [setCoord, bitFlip, hi, hx]
  have hbp1 : bernoulliProb p x =
      p * ∏ i ∈ Finset.univ.erase j, (if x i then p else 1 - p) := by
    unfold bernoulliProb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hx]
    simp
  have hbp2 : bernoulliProb p (bitFlip x j) =
      (1 - p) * ∏ i ∈ Finset.univ.erase j, (if x i then p else 1 - p) := by
    unfold bernoulliProb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hbx, hprod]
    simp
  have hle : f (bitFlip x j) = true → f x = true := by
    apply hf
    intro i hi
    by_cases hij : i = j
    · subst hij; exact hx
    · simpa [bitFlip, hij] using hi
  dsimp only
  rw [hsetT, hsetF, hsetT', hsetF', hbp1, hbp2, hx, hbx]
  cases hF : f (bitFlip x j) <;> cases hT : f x
  · simp
  · simp; ring
  · exfalso; exact Bool.false_ne_true (hT ▸ hle hF)
  · simp

/-! ## 3. Erased Subcode Dimension, Block-Ambiguity, and Bit-EXIT -/

/-- Subcode of `C` supported inside an erasure pattern `E : Fin n → Bool`. -/
def erasedSubcode {n : ℕ} (C : BinaryLinearCode n) (E : Fin n → Bool) : BinaryLinearCode n where
  carrier := { c | c ∈ C ∧ ∀ i, E i = false → c i = 0 }
  add_mem' ha hb := ⟨C.add_mem ha.1 hb.1, fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩
  zero_mem' := ⟨C.zero_mem, fun _ _ => rfl⟩
  smul_mem' a c hc := ⟨C.smul_mem a hc.1, fun i hi => by simp [hc.2 i hi]⟩

/-- Dimension `D_C(E)` of the subcode of `C` supported inside `E`. -/
noncomputable def erasedDim {n : ℕ} (C : BinaryLinearCode n) (E : Fin n → Bool) : ℕ :=
  codeDim (erasedSubcode C E)

/-- Expected erased subcode dimension `b_C(t) = 𝔼_{E ∼ BEC(t)}[D_C(E)]`. -/
noncomputable def bC {n : ℕ} (C : BinaryLinearCode n) (t : ℝ) : ℝ :=
  muExpect t (fun E => (erasedDim C E : ℝ))

/-- Block ambiguity event `1_{D_C(E) ≥ 1}` as a Boolean function. -/
noncomputable def blkEvent {n : ℕ} (C : BinaryLinearCode n) (E : Fin n → Bool) : Bool :=
  decide (1 ≤ erasedDim C E)

/-- Block ambiguity probability `θ_blk(s) = Pr_{E ∼ BEC(s)}[D_C(E) ≥ 1]`. -/
noncomputable def thetaBlk {n : ℕ} (C : BinaryLinearCode n) (s : ℝ) : ℝ :=
  boolMean (blkEvent C) s

/-- Extrinsic bit-EXIT event `A_i(E)` on all coordinates (ignoring `E i`):
`∃ c ∈ C, c i = 1 ∧ ∀ j ≠ i, E j = false → c j = 0`. -/
noncomputable def bitExitEvent {n : ℕ} (C : BinaryLinearCode n) (i : Fin n)
    (E : Fin n → Bool) : Bool :=
  decide (∃ c ∈ C, c i = 1 ∧ ∀ j, j ≠ i → E j = false → c j = 0)

/-- Extrinsic bit-EXIT function `h_i(t) = Pr_{E ∼ BEC(t)}[A_i(E)]`. -/
noncomputable def bitExit {n : ℕ} (C : BinaryLinearCode n) (i : Fin n) (t : ℝ) : ℝ :=
  boolMean (bitExitEvent C i) t

lemma erasedSubcode_mono {n : ℕ} (C : BinaryLinearCode n) {E₁ E₂ : Fin n → Bool}
    (hE : ∀ i, E₁ i = true → E₂ i = true) :
    erasedSubcode C E₁ ≤ erasedSubcode C E₂ := by
  intro c ⟨hc, hsupp⟩
  refine ⟨hc, fun i hi => hsupp i ?_⟩
  cases h1 : E₁ i
  · rfl
  · exfalso; exact Bool.false_ne_true (hi ▸ hE i h1)

lemma erasedDim_mono {n : ℕ} (C : BinaryLinearCode n) {E₁ E₂ : Fin n → Bool}
    (hE : ∀ i, E₁ i = true → E₂ i = true) :
    erasedDim C E₁ ≤ erasedDim C E₂ :=
  Submodule.finrank_mono (erasedSubcode_mono C hE)

lemma blkEvent_monotone {n : ℕ} (C : BinaryLinearCode n) : MonotoneBool (blkEvent C) := by
  intro E₁ E₂ hE h1
  simp only [blkEvent, decide_eq_true_eq] at h1 ⊢
  exact le_trans h1 (erasedDim_mono C hE)

lemma bitExitEvent_monotone {n : ℕ} (C : BinaryLinearCode n) (i : Fin n) :
    MonotoneBool (bitExitEvent C i) := by
  intro E₁ E₂ hE h1
  simp only [bitExitEvent, decide_eq_true_eq] at h1 ⊢
  obtain ⟨c, hc, hci, hsupp⟩ := h1
  refine ⟨c, hc, hci, fun j hj hE2 => hsupp j hj ?_⟩
  cases h1j : E₁ j
  · rfl
  · exfalso; exact Bool.false_ne_true (hE2 ▸ hE j h1j)

/-- Adding coordinate `i` to an erasure pattern `E` increases `D_C(E)` by `1` iff `A_i(E)` holds,
and by `0` otherwise. -/
lemma erasedDim_setCoord_sub {n : ℕ} (C : BinaryLinearCode n) (i : Fin n) (E : Fin n → Bool) :
    (erasedDim C (setCoord E i true) : ℝ) - (erasedDim C (setCoord E i false) : ℝ) =
      boolToReal (bitExitEvent C i E) := by
  let S₀ := erasedSubcode C (setCoord E i false)
  let S₁ := erasedSubcode C (setCoord E i true)
  have hle : S₀ ≤ S₁ := by
    apply erasedSubcode_mono
    intro j hj
    by_cases hij : j = i
    · subst hij; simp [setCoord]
    · simpa [setCoord, hij] using hj
  -- Evaluation at coordinate `i` is a linear map `φ : S₁ →ₗ[ZMod 2] ZMod 2` with `ker φ = S₀`.
  let φ : S₁ →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun c => c.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker φ = S₀.comap S₁.subtype := by
    ext ⟨c, hc⟩
    simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_comap,
      Submodule.coe_subtype]
    constructor
    · intro hci
      refine ⟨hc.1, fun j hj => ?_⟩
      by_cases hij : j = i
      · subst hij; exact hci
      · exact hc.2 j (by simpa [setCoord, hij] using hj)
    · intro h0
      exact h0.2 i (by simp [setCoord])
  have hdim_ker : Module.finrank (ZMod 2) (LinearMap.ker φ) = codeDim S₀ := by
    rw [hker]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hdim_ker] at hrn
  by_cases hA : bitExitEvent C i E = true
  · simp only [hA, boolToReal, ↓reduceIte]
    simp only [bitExitEvent, decide_eq_true_eq] at hA
    obtain ⟨c, hc, hci, hsupp⟩ := hA
    have hc1 : c ∈ S₁ := ⟨hc, fun j hj => by
      by_cases hij : j = i
      · subst hij; simp [setCoord] at hj
      · exact hsupp j hij (by simpa [setCoord, hij] using hj)⟩
    have hsurj : LinearMap.range φ = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro a
      refine ⟨a • ⟨c, hc1⟩, ?_⟩
      simp [φ, hci]
    have hdim_rng : Module.finrank (ZMod 2) (LinearMap.range φ) = 1 := by
      rw [hsurj, finrank_top, Module.finrank_self]
    rw [hdim_rng] at hrn
    have hnat : erasedDim C (setCoord E i true) = erasedDim C (setCoord E i false) + 1 := by
      change 1 + codeDim S₀ = codeDim S₁ at hrn
      dsimp only [S₀, S₁] at hrn
      unfold erasedDim
      omega
    rw [hnat]; push_cast; ring
  · have hA' : bitExitEvent C i E = false := Bool.eq_false_iff.mpr hA
    simp only [hA', boolToReal, Bool.false_eq_true, ↓reduceIte]
    have hbot : LinearMap.range φ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro a ⟨⟨c, hc⟩, rfl⟩
      by_contra hne
      have hci : c i = 1 := by
        have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases h01 (c i) with h0 | h1
        · exact absurd h0 hne
        · exact h1
      apply hA
      simp only [bitExitEvent, decide_eq_true_eq]
      exact ⟨c, hc.1, hci, fun j hj hEj => hc.2 j (by simpa [setCoord, hj] using hEj)⟩
    have hdim_rng : Module.finrank (ZMod 2) (LinearMap.range φ) = 0 := by
      rw [hbot, finrank_bot]
    rw [hdim_rng, zero_add] at hrn
    have hnat : erasedDim C (setCoord E i true) = erasedDim C (setCoord E i false) := by
      unfold erasedDim codeDim
      exact hrn.symm
    rw [hnat, sub_self]

/-- Derivative of `b_C(t)` equals `∑ i, h_i(t)`. -/
theorem hasDerivAt_bC {n : ℕ} (C : BinaryLinearCode n) (t : ℝ) :
    HasDerivAt (bC C) (∑ i : Fin n, bitExit C i t) t := by
  have h1 : HasDerivAt (bC C)
      (∑ E : Fin n → Bool,
        (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, if E j then t else 1 - t) *
          (if E i then (1 : ℝ) else -1)) * (erasedDim C E : ℝ)) t := by
    unfold bC muExpect
    exact HasDerivAt.fun_sum fun E _ =>
      (hasDerivAt_bernoulliProb t E).mul_const (erasedDim C E : ℝ)
  convert h1 using 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_erase_coord]
  unfold bitExit boolMean
  congr 1; funext E
  exact (erasedDim_setCoord_sub C i E).symm

lemma bC_zero {n : ℕ} (C : BinaryLinearCode n) : bC C 0 = 0 := by
  unfold bC muExpect
  apply Finset.sum_eq_zero
  intro E _
  by_cases hE : E = fun _ => false
  · subst hE
    have hbot : erasedSubcode C (fun _ => false) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc; funext i; exact hc.2 i rfl
    have hdim0 : erasedDim C (fun _ => false) = 0 := by
      unfold erasedDim codeDim
      rw [hbot, finrank_bot]
    simp [hdim0]
  · have hzero : bernoulliProb 0 E = 0 := by
      have : ∃ i, E i = true := by
        by_contra hall
        push Not at hall
        apply hE; funext i
        cases hi : E i
        · rfl
        · exact absurd hi (hall i)
      obtain ⟨i, hi⟩ := this
      unfold bernoulliProb
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hzero]

lemma bC_one {n : ℕ} (C : BinaryLinearCode n) : bC C 1 = (codeDim C : ℝ) := by
  unfold bC muExpect
  rw [Finset.sum_eq_single (fun _ => true)]
  · have htop : erasedSubcode C (fun _ => true) = C := by
      ext c; simp [erasedSubcode]
    have hbp : bernoulliProb 1 (fun (_ : Fin n) => true) = 1 := by
      simp [bernoulliProb]
    rw [hbp, one_mul]
    simp [erasedDim, htop]
  · intro E _ hne
    have : ∃ i, E i = false := by
      by_contra hall
      push Not at hall
      apply hne; funext i
      cases hi : E i
      · exact absurd hi (hall i)
      · rfl
    obtain ⟨i, hi⟩ := this
    have hzero : bernoulliProb 1 E = 0 := by
      unfold bernoulliProb
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hzero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun t => ∑ i ∈ insert a s, f i t) = (fun t => f a t + ∑ i ∈ s, f i t) := by
      funext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∏ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun t => ∏ i ∈ insert a s, f i t) = (fun t => f a t * ∏ i ∈ s, f i t) := by
      funext t; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- BEC EXIT Area Theorem: `∫_0^t (∑ i, h_i(u)) du = b_C(t)` and `= dim(C)` at `t = 1`. -/
theorem exit_area_theorem {n : ℕ} (C : BinaryLinearCode n) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, (∑ i : Fin n, bitExit C i u) = bC C t := by
  have hcont : Continuous (fun u => ∑ i : Fin n, bitExit C i u) := by
    refine continuous_finset_sum' (Finset.univ : Finset (Fin n)) _ fun i _ => ?_
    unfold bitExit boolMean muExpect bernoulliProb
    refine continuous_finset_sum' (Finset.univ : Finset (Fin n → Bool)) _ fun E _ => ?_
    refine Continuous.mul ?_ continuous_const
    refine continuous_finset_prod' (Finset.univ : Finset (Fin n)) _ fun j _ => ?_
    cases E j
    · exact continuous_const.sub continuous_id
    · exact continuous_id
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := bC C)
    (fun u _ => hasDerivAt_bC C u) (hcont.intervalIntegrable 0 t), bC_zero, sub_zero]

theorem exit_area_theorem_one {n : ℕ} (C : BinaryLinearCode n) :
    ∫ u in (0 : ℝ)..1, (∑ i : Fin n, bitExit C i u) = (codeDim C : ℝ) := by
  rw [exit_area_theorem, bC_one]

/-- Under transitive symmetry, all bit-EXIT functions coincide. -/
lemma bitExit_eq_of_transitive {n : ℕ} {C : BinaryLinearCode n}
    (hT : IsTransitivePerm (AutCode C)) (i j : Fin n) (t : ℝ) :
    bitExit C i t = bitExit C j t := by
  obtain ⟨π, hπ, hπij⟩ := hT i j
  unfold bitExit boolMean muExpect
  refine Finset.sum_nbij (fun E k => E (π.symm k)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro E₁ _ E₂ _ h
    funext k
    have h' := congr_fun h (π k)
    simpa using h'
  · intro E _
    refine ⟨fun k => E (π k), Finset.mem_univ _, ?_⟩
    funext k; simp
  · intro E _
    congr 1
    · unfold bernoulliProb
      exact (Equiv.prod_comp π.symm (fun k => if E k then t else 1 - t)).symm
    · dsimp only
      unfold bitExitEvent
      congr 1
      rw [decide_eq_decide]
      constructor
      · rintro ⟨c, hc, hci, hsupp⟩
        refine ⟨permAct π c, hπ c hc, ?_, ?_⟩
        · simp [permAct, ← hπij, hci]
        · intro k hkj hEk
          have hk' : π.symm k ≠ i := fun h => hkj (by rw [← hπij, ← h, Equiv.apply_symm_apply])
          exact hsupp (π.symm k) hk' hEk
      · rintro ⟨c, hc, hcj, hsupp⟩
        refine ⟨permAct π⁻¹ c, (AutCode C).inv_mem hπ c hc, ?_, ?_⟩
        · simpa [permAct, Equiv.Perm.inv_def, hπij] using hcj
        · intro k hki hEk
          have hk' : π k ≠ j := fun h => hki (by rw [← hπij] at h; exact π.injective h)
          have hEk' : E (π.symm (π k)) = false := by simpa using hEk
          simpa [permAct, Equiv.Perm.inv_def] using hsupp (π k) hk' hEk'

/-! ## 4. BMS Channels, Bhattacharyya Parameter, and Block-MAP Error -/

/-- Binary entropy function `h₂(p) = -p log₂ p - (1-p) log₂(1-p)`. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))

/-- A finite-alphabet BMS channel in component-BSC mixture representation:
reliability label `ω : Ω` is drawn with probability `prob ω`, and given `ω` the channel acts
as `BSC(crossover ω)` with `crossover ω ∈ [0, 1/2]`. -/
structure BmsChannel where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [decEqΩ : DecidableEq Ω]
  prob : Ω → ℝ
  crossover : Ω → ℝ
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  prob_sum_one : ∑ ω : Ω, prob ω = 1
  crossover_bounds : ∀ ω, 0 ≤ crossover ω ∧ crossover ω ≤ 1 / 2

attribute [instance] BmsChannel.fintypeΩ BmsChannel.decEqΩ

/-- Component Bhattacharyya parameter `Z(ω) = 2 √(P(ω)(1 - P(ω)))`. -/
noncomputable def bmsZ (W : BmsChannel) (ω : W.Ω) : ℝ :=
  2 * Real.sqrt (W.crossover ω * (1 - W.crossover ω))

/-- Average logarithmic affinity `a(W) = 𝔼[log₂(1 + Z)]`. -/
noncomputable def bmsAffinity (W : BmsChannel) : ℝ :=
  ∑ ω : W.Ω, W.prob ω * Real.logb 2 (1 + bmsZ W ω)

/-- Shannon capacity `C(W) = 1 - 𝔼[h₂(P)]` of a BMS channel. -/
noncomputable def bmsCapacity (W : BmsChannel) : ℝ :=
  1 - ∑ ω : W.Ω, W.prob ω * binEntropy (W.crossover ω)

/-- Channel transition probability `W(y | x)` for `y = (ω, b) : W.Ω × ZMod 2` and `x : ZMod 2`. -/
def bmsTrans (W : BmsChannel) (x : ZMod 2) (y : W.Ω × ZMod 2) : ℝ :=
  W.prob y.1 * (if y.2 = x then 1 - W.crossover y.1 else W.crossover y.1)

/-- `n`-fold memoryless product channel probability `Wⁿ(y | c)`. -/
def bmsProdTrans (W : BmsChannel) {n : ℕ} (c : Fin n → ZMod 2) (y : Fin n → W.Ω × ZMod 2) : ℝ :=
  ∏ i : Fin n, bmsTrans W (c i) (y i)

/-- Set of maximum-likelihood codewords in `C` given channel output `y`. -/
noncomputable def mlSet (W : BmsChannel) {n : ℕ} (C : BinaryLinearCode n)
    (y : Fin n → W.Ω × ZMod 2) : Finset C :=
  Finset.univ.filter fun c : C =>
    ∀ c' : C, bmsProdTrans W c'.1 y ≤ bmsProdTrans W c.1 y

/-- Exact block-MAP error probability of a binary linear code `C` on `W^⊗n` (conditioned on
transmitting `0 ∈ C` by channel symmetry and linearity, with uniform tie-breaking over `mlSet`). -/
noncomputable def blockMapError {n : ℕ} (C : BinaryLinearCode n) (W : BmsChannel) : ℝ :=
  ∑ y : Fin n → W.Ω × ZMod 2, bmsProdTrans W 0 y *
    (1 - if (0 : C) ∈ mlSet W C y then (1 : ℝ) / ((mlSet W C y).card : ℝ) else 0)

/-- Logarithmic weight enumerator `F_C(z) = log₂ ∑_{c ∈ C} ∏_{i : c_i = 1} z_i`. -/
noncomputable def logWeightEnum {n : ℕ} (C : BinaryLinearCode n) (z : Fin n → ℝ) : ℝ :=
  Real.logb 2 (∑ c : C, ∏ i : Fin n, if c.1 i = 0 then (1 : ℝ) else z i)

/-- Binary erasure channel `BEC(ε)` as a 2-component BMS channel (`P = 0` w.p. `1 - ε`, `P = 1/2` w.p. `ε`). -/
noncomputable def becChannel (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : BmsChannel where
  Ω := Bool
  prob := fun b => if b then ε else 1 - ε
  crossover := fun b => if b then 1 / 2 else 0
  prob_nonneg := fun b => by cases b <;> simp <;> linarith
  prob_sum_one := by simp
  crossover_bounds := fun b => by cases b <;> norm_num

/-- Binary symmetric channel `BSC(p)` as a 1-component BMS channel. -/
def bscChannel (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) : BmsChannel where
  Ω := Unit
  prob := fun _ => 1
  crossover := fun _ => p
  prob_nonneg := fun _ => by norm_num
  prob_sum_one := by simp
  crossover_bounds := fun _ => ⟨h0, h1⟩

lemma bmsAffinity_bec (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    bmsAffinity (becChannel ε h0 h1) = ε := by
  unfold bmsAffinity bmsZ becChannel
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

lemma bmsAffinity_bsc (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    bmsAffinity (bscChannel p h0 h1) = Real.logb 2 (1 + 2 * Real.sqrt (p * (1 - p))) := by
  unfold bmsAffinity bmsZ bscChannel
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_mul]

lemma bmsTrans_nonneg (W : BmsChannel) (x : ZMod 2) (y : W.Ω × ZMod 2) :
    0 ≤ bmsTrans W x y := by
  unfold bmsTrans
  apply mul_nonneg (W.prob_nonneg y.1)
  have hb := W.crossover_bounds y.1
  split_ifs <;> linarith

lemma bmsProdTrans_nonneg (W : BmsChannel) {n : ℕ} (c : Fin n → ZMod 2)
    (y : Fin n → W.Ω × ZMod 2) : 0 ≤ bmsProdTrans W c y :=
  Finset.prod_nonneg fun i _ => bmsTrans_nonneg W (c i) (y i)

/-- Subcode monotonicity: `C' ≤ C → P_B^{MAP}(C', W) ≤ P_B^{MAP}(C, W)`. -/
theorem blockMapError_mono {n : ℕ} {C' C : BinaryLinearCode n} (hsub : C' ≤ C) (W : BmsChannel) :
    blockMapError C' W ≤ blockMapError C W := by
  unfold blockMapError
  apply Finset.sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (bmsProdTrans_nonneg W 0 y)
  -- Show `p_corr(C' | 0, y) ≥ p_corr(C | 0, y)`
  by_cases h0 : (0 : C) ∈ mlSet W C y
  · have h0' : (0 : C') ∈ mlSet W C' y := by
      simp only [mlSet, Finset.mem_filter, Finset.mem_univ, true_and] at h0 ⊢
      intro c'
      exact h0 ⟨c'.1, hsub c'.2⟩
    have hcard_le : (mlSet W C' y).card ≤ (mlSet W C y).card := by
      apply Finset.card_le_card_of_injOn (fun c' : C' => (⟨c'.1, hsub c'.2⟩ : C))
      · intro c' hc'
        simp only [mlSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h0 hc' ⊢
        intro c
        have h1 : bmsProdTrans W 0 y ≤ bmsProdTrans W c'.1 y := hc' 0
        have h2 : bmsProdTrans W c.1 y ≤ bmsProdTrans W 0 y := h0 c
        linarith
      · intro a _ b _ hab
        dsimp only at hab
        exact Subtype.ext (congr_arg (Subtype.val : C → _) hab)
    have hpos : (0 : ℝ) < ((mlSet W C' y).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, h0'⟩
    have hdiv : (1 : ℝ) / ((mlSet W C y).card : ℝ) ≤ (1 : ℝ) / ((mlSet W C' y).card : ℝ) :=
      one_div_le_one_div_of_le hpos (by exact_mod_cast hcard_le)
    simp only [h0, h0', ↓reduceIte]
    linarith
  · simp only [h0, ↓reduceIte, sub_zero]
    split_ifs
    · have hnonneg : (0 : ℝ) ≤ 1 / ((mlSet W C' y).card : ℝ) := by positivity
      linarith
    · linarith

/-! ## 5. Analytic Threshold Functions `C_LS`, `Γ`, `ε_blk`, `α_dist`, `Φ` -/

/-- Exact two-point logarithmic Sobolev constant `C_LS(p) = ln((1-p)/p) / (1 - 2p)` (`2` at `1/2`). -/
noncomputable def C_LS (p : ℝ) : ℝ :=
  if p = 1 / 2 then 2 else Real.log ((1 - p) / p) / (1 - 2 * p)

/-- Threshold integral `Γ(a, b) = ∫_{ln((1-b)/b)}^{ln((1-a)/a)} (tanh(u/2) / u) du`. -/
noncomputable def Gamma (a b : ℝ) : ℝ :=
  ∫ u in Real.log ((1 - b) / b)..Real.log ((1 - a) / a), Real.tanh (u / 2) / u

/-- Isoperimetric integral `Φ(ε, ε₁) = ∫_ε^{ε₁} (1 / s) √((1 + s) / (1 - s)) ds`. -/
noncomputable def Phi (ε ε₁ : ℝ) : ℝ :=
  ∫ s in ε..ε₁, (1 / s) * Real.sqrt ((1 + s) / (1 - s))

/-- Universal minimum-distance constant `α_dist(R) = (2 e^γ / π) exp(∫_{ln(R/(1-R))}^0 tanh(u/2)/u du)`. -/
noncomputable def alphaDist (R : ℝ) (eulerGamma : ℝ) : ℝ :=
  (2 * Real.exp eulerGamma / Real.pi) *
    Real.exp (∫ u in Real.log (R / (1 - R))..0, Real.tanh (u / 2) / u)

end InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity
