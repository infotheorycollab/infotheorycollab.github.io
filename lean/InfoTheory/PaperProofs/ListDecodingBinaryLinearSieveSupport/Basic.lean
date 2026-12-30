import Mathlib

/-!
# Core Definitions for the Direct-Sum Subspace Sieve

This module defines all mathematical objects of Section II of the manuscript
"A Direct-Sum Subspace Sieve for Random Linear List Decoding":
- Base-`q` logarithm, `q`-ary entropy `h_q`, discrete entropy `H_q`, total variation `d_TV`
- Inner linear code `U ≤ 𝔽^b`, full support, coset weight enumerator `A_O(z)`, rate exponent `F`
- Quotient space `D = U^t / diag(U) ≅ U^r`, block minority cost `w`, polynomial `P(z)`,
  saddle entropy `H`
- Parity exponent `a`, threshold dimension `K`
- `(p, L)`-list-decodability over all ambient centers in `𝔽^{bm}`, full-rank witness count `W_m`,
  intensity parameter `λ_k`, and uniform random `k`-subspace probability.
-/

open scoped BigOperators Classical
open Finset

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

/-- Canonical `Fintype` instance on any finite subtype/quotient/submodule. -/
local instance instFintypeOfFinite {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

/-! ### Logarithms, Entropy, and Total Variation -/

/-- Base-`q` logarithm `log_q(x) = ln(x) / ln(q)`. -/
def logq (q : ℕ) (x : ℝ) : ℝ := Real.log x / Real.log (q : ℝ)

/-- `q`-ary entropy function `h_q(x) = x log_q(q-1) - x log_q(x) - (1-x) log_q(1-x)`. -/
def qEntropy (q : ℕ) (x : ℝ) : ℝ :=
  x * logq q ((q : ℝ) - 1) - x * logq q x - (1 - x) * logq q (1 - x)

/-- Discrete Shannon entropy in base `q`: `H_q(P) = - ∑ x, P(x) log_q(P(x))`. -/
def discEntropy (q : ℕ) {α : Type*} [Fintype α] (P : α → ℝ) : ℝ :=
  - ∑ x : α, P x * logq q (P x)

/-- Natural-log discrete Shannon entropy `H(P) = - ∑ x, P(x) ln(P(x))`. -/
def natEntropy {α : Type*} [Fintype α] (P : α → ℝ) : ℝ :=
  - ∑ x : α, P x * Real.log (P x)

/-- Natural-log KL divergence `D_KL(P ‖ Q) = ∑ x, P(x) ln(P(x) / Q(x))`. -/
def natKL {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  ∑ x : α, P x * Real.log (P x / Q x)

/-- Total variation distance `d_TV(P, Q) = (1/2) ∑ x, |P(x) - Q(x)|`. -/
def tvDist {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |P x - Q x|

/-- Pushforward of a function `P : α → ℝ` along `f : α → β`. -/
def pushforward {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (P : α → ℝ) (y : β) : ℝ :=
  ∑ x ∈ univ.filter (fun x => f x = y), P x

/-- Empirical distribution of a length-`m` sequence `x : Fin m → α`. -/
def empDist {α : Type*} [DecidableEq α] {m : ℕ} (x : Fin m → α) (a : α) : ℝ :=
  ((univ.filter (fun i : Fin m => x i = a)).card : ℝ) / (m : ℝ)

/-- Probability simplex predicate on a finite type. -/
def IsProbDist {α : Type*} [Fintype α] (P : α → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ ∑ x : α, P x = 1

lemma logq_pos_base {q : ℕ} (hq : 2 ≤ q) : 0 < Real.log (q : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (by omega : 1 < q)

lemma discEntropy_eq_natEntropy_div (q : ℕ) {α : Type*} [Fintype α] (P : α → ℝ) :
    discEntropy q P = natEntropy P / Real.log (q : ℝ) := by
  unfold discEntropy natEntropy logq
  rw [neg_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma tvDist_comm {α : Type*} [Fintype α] (P Q : α → ℝ) : tvDist P Q = tvDist Q P := by
  unfold tvDist
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact abs_sub_comm (P x) (Q x)

lemma tvDist_nonneg {α : Type*} [Fintype α] (P Q : α → ℝ) : 0 ≤ tvDist P Q := by
  unfold tvDist
  positivity

lemma tvDist_triangle {α : Type*} [Fintype α] (P Q R : α → ℝ) :
    tvDist P R ≤ tvDist P Q + tvDist Q R := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro x _
  exact abs_sub_le (P x) (Q x) (R x)

lemma tvDist_self {α : Type*} [Fintype α] (P : α → ℝ) : tvDist P P = 0 := by
  unfold tvDist
  simp

lemma empDist_isProbDist {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 0 < m)
    (x : Fin m → α) : IsProbDist (empDist x) := by
  constructor
  · intro a
    unfold empDist
    positivity
  · unfold empDist
    rw [← Finset.sum_div]
    have hsum : ∑ a : α, (univ.filter fun i : Fin m => x i = a).card = m := by
      have := Finset.card_eq_sum_card_fiberwise (f := x) (s := (univ : Finset (Fin m)))
        (t := (univ : Finset α)) (fun _ _ => mem_univ _)
      simpa using this.symm
    have hsumR : ∑ a : α, ((univ.filter fun i : Fin m => x i = a).card : ℝ) = (m : ℝ) := by
      exact_mod_cast hsum
    rw [hsumR, div_self (by positivity)]

/-! ### Hamming Weight and Distance -/

/-- Hamming weight of a vector `x : Fin n → 𝔽`. -/
def hammingWt {n : ℕ} {𝔽 : Type*} [DecidableEq 𝔽] [Zero 𝔽] (x : Fin n → 𝔽) : ℕ :=
  (univ.filter fun j : Fin n => x j ≠ 0).card

/-- Hamming distance `d_H(x, y) = wt(x - y)`. -/
def hammingDist {n : ℕ} {𝔽 : Type*} [DecidableEq 𝔽] [AddGroup 𝔽] (x y : Fin n → 𝔽) : ℕ :=
  hammingWt (x - y)

/-- Block Hamming weight on `Fin m → Fin b → 𝔽`. -/
def blockHammingWt {m b : ℕ} {𝔽 : Type*} [DecidableEq 𝔽] [Zero 𝔽]
    (x : Fin m → Fin b → 𝔽) : ℕ :=
  ∑ i : Fin m, hammingWt (x i)

/-- Block Hamming distance on `Fin m → Fin b → 𝔽`. -/
def blockHammingDist {m b : ℕ} {𝔽 : Type*} [DecidableEq 𝔽] [AddGroup 𝔽]
    (x y : Fin m → Fin b → 𝔽) : ℕ :=
  blockHammingWt (x - y)

lemma hammingWt_zero {n : ℕ} {𝔽 : Type*} [DecidableEq 𝔽] [Zero 𝔽] :
    hammingWt (0 : Fin n → 𝔽) = 0 := by
  simp [hammingWt]

lemma hammingWt_eq_zero_iff {n : ℕ} {𝔽 : Type*} [DecidableEq 𝔽] [Zero 𝔽] (x : Fin n → 𝔽) :
    hammingWt x = 0 ↔ x = 0 := by
  unfold hammingWt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    ext j
    by_contra hj
    exact h (mem_univ j) hj
  · rintro rfl j _
    simp

lemma hammingWt_le {n : ℕ} {𝔽 : Type*} [DecidableEq 𝔽] [Zero 𝔽] (x : Fin n → 𝔽) :
    hammingWt x ≤ n := by
  unfold hammingWt
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma hammingWt_smul {n : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    {a : 𝔽} (ha : a ≠ 0) (x : Fin n → 𝔽) :
    hammingWt (a • x) = hammingWt x := by
  unfold hammingWt
  congr 1
  ext j
  simp [ha]

lemma hammingWt_neg {n : ℕ} {𝔽 : Type*} [AddGroup 𝔽] [DecidableEq 𝔽] (x : Fin n → 𝔽) :
    hammingWt (-x) = hammingWt x := by
  unfold hammingWt
  congr 1
  ext j
  simp

lemma hammingDist_comm {n : ℕ} {𝔽 : Type*} [AddGroup 𝔽] [DecidableEq 𝔽] (x y : Fin n → 𝔽) :
    hammingDist x y = hammingDist y x := by
  unfold hammingDist
  rw [← hammingWt_neg, neg_sub]

lemma hammingDist_self {n : ℕ} {𝔽 : Type*} [AddGroup 𝔽] [DecidableEq 𝔽] (x : Fin n → 𝔽) :
    hammingDist x x = 0 := by
  simp [hammingDist, hammingWt_zero]

lemma hammingDist_add_right {n : ℕ} {𝔽 : Type*} [AddCommGroup 𝔽] [DecidableEq 𝔽]
    (x y u : Fin n → 𝔽) : hammingDist (x + u) (y + u) = hammingDist x y := by
  simp [hammingDist]

lemma hammingDist_triangle {n : ℕ} {𝔽 : Type*} [AddGroup 𝔽] [DecidableEq 𝔽]
    (x y z : Fin n → 𝔽) : hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  unfold hammingDist hammingWt
  have hsub : (univ.filter fun j : Fin n => (x - z) j ≠ 0) ⊆
      (univ.filter fun j : Fin n => (x - y) j ≠ 0) ∪
      (univ.filter fun j : Fin n => (y - z) j ≠ 0) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and, mem_union, Pi.sub_apply] at hj ⊢
    by_contra h
    push Not at h
    have h1 : x j = y j := sub_eq_zero.mp h.1
    have h2 : y j = z j := sub_eq_zero.mp h.2
    exact hj (sub_eq_zero.mpr (h1.trans h2))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma blockHammingDist_triangle {m b : ℕ} {𝔽 : Type*} [AddGroup 𝔽] [DecidableEq 𝔽]
    (x y z : Fin m → Fin b → 𝔽) :
    blockHammingDist x z ≤ blockHammingDist x y + blockHammingDist y z := by
  unfold blockHammingDist blockHammingWt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact hammingDist_triangle (x i) (y i) (z i)

/-! ### Inner Linear Code, Coset Enumerators, and Quotient Space `D` -/

section InnerCode

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]

/-- A linear inner code `U ≤ 𝔽^b` has full support if every coordinate is nonzero on some word. -/
def FullSupport {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) : Prop :=
  ∀ j : Fin b, ∃ u ∈ U, u j ≠ 0

/-- Coset weight enumerator `A_{y+U}(z) = ∑_{x ∈ U} z^{wt(y + x)}`. -/
def cosetWeightEnum {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (y : Fin b → 𝔽) (z : ℝ) : ℝ :=
  ∑ x : U, z ^ hammingWt (y + x.1)

/-- Zero-coset inner weight enumerator `A(z) = ∑_{x ∈ U} z^{wt(x)}`. -/
def innerWeightEnum {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (z : ℝ) : ℝ :=
  cosetWeightEnum U 0 z

/-- Single-block rate exponent `F = inf_{z ∈ (0, 1]} (log_q A(z) - b p log_q z)`. -/
def innerRateExp {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (p : ℝ) : ℝ :=
  sInf ((fun z : ℝ => logq (Fintype.card 𝔽) (innerWeightEnum U z) -
    (b : ℝ) * p * logq (Fintype.card 𝔽) z) '' Set.Ioc 0 1)

/-- Inner tilted distribution `μ_z(x) = z^{wt(x)} / A(z)` on `U`. -/
def innerTilt {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (z : ℝ) (x : U) : ℝ :=
  z ^ hammingWt x.1 / innerWeightEnum U z

lemma innerWeightEnum_eq {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (z : ℝ) :
    innerWeightEnum U z = ∑ x : U, z ^ hammingWt x.1 := by
  simp [innerWeightEnum, cosetWeightEnum]

lemma innerWeightEnum_pos {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) {z : ℝ} (hz : 0 < z) :
    0 < innerWeightEnum U z := by
  rw [innerWeightEnum_eq]
  apply Finset.sum_pos
  · intro x _
    exact pow_pos hz _
  · exact ⟨0, mem_univ _⟩

lemma innerTilt_isProbDist {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) {z : ℝ} (hz : 0 < z) :
    IsProbDist (innerTilt U z) := by
  have hA := innerWeightEnum_pos U hz
  constructor
  · intro x
    unfold innerTilt
    positivity
  · unfold innerTilt
    rw [← Finset.sum_div, ← innerWeightEnum_eq, div_self hA.ne']

/-- Diagonal submodule `diag(U) = {(u, ..., u) : u ∈ U} ≤ U^t`. -/
def diagSubmodule {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (t : ℕ) : Submodule 𝔽 (Fin t → U) where
  carrier := {x | ∃ u : U, x = fun _ => u}
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, rfl⟩
  zero_mem' := ⟨0, rfl⟩
  smul_mem' := by
    rintro a _ ⟨u, rfl⟩
    exact ⟨a • u, rfl⟩

/-- The quotient vector space `D = U^t / diag(U)`. -/
abbrev QuotD {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (t : ℕ) :=
  (Fin t → U) ⧸ diagSubmodule U t

/-- Canonical `𝔽`-linear isomorphism `D = U^{L+1} / diag(U) ≃ₗ[𝔽] U^L` via
`[x_1, ..., x_{L+1}] ↦ (x_1 - x_{L+1}, ..., x_L - x_{L+1})`. -/
def quotDEquiv {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (L : ℕ) :
    QuotD U (L + 1) ≃ₗ[𝔽] (Fin L → U) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ (diagSubmodule U (L + 1))
      { toFun := fun x i => x i.castSucc - x (Fin.last L)
        map_add' := fun x y => by ext i; simp [sub_add_sub_comm]
        map_smul' := fun a x => by ext i; simp [smul_sub] }
      (by
        rintro x ⟨u, rfl⟩
        ext i
        simp))
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [LinearMap.mem_ker] at hq
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨x (Fin.last L), ?_⟩
      funext i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · have hj : x j.castSucc - x (Fin.last L) = 0 := congr_fun hq j
        exact sub_eq_zero.mp hj
      · rfl,
     by
      intro v
      refine ⟨Submodule.Quotient.mk (Fin.snoc (α := fun _ => U) v 0), ?_⟩
      funext i
      change Fin.snoc (α := fun _ => U) v 0 i.castSucc -
          Fin.snoc (α := fun _ => U) v 0 (Fin.last L) = v i
      simp [Fin.snoc_castSucc, Fin.snoc_last]⟩

/-- Canonical representative of `v ∈ QuotD U (L+1)` with last entry `0`. -/
def canonicalRep {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (L : ℕ)
    (v : QuotD U (L + 1)) : Fin (L + 1) → U :=
  Fin.snoc (α := fun _ => U) (quotDEquiv U L v) 0

lemma mk_canonicalRep {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (L : ℕ)
    (v : QuotD U (L + 1)) :
    Submodule.Quotient.mk (p := diagSubmodule U (L + 1)) (canonicalRep U L v) = v := by
  apply (quotDEquiv U L).injective
  funext i
  change Fin.snoc (α := fun _ => U) (quotDEquiv U L v) 0 i.castSucc -
      Fin.snoc (α := fun _ => U) (quotDEquiv U L v) 0 (Fin.last L) =
    quotDEquiv U L v i
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Block minority cost of a `t`-tuple `x : Fin t → Fin b → 𝔽`:
`min_{y ∈ 𝔽^b} ∑_{i=1}^t d_H(x_i, y)`. -/
def tupleMinorityCost {b t : ℕ} (x : Fin t → Fin b → 𝔽) : ℕ :=
  univ.inf' univ_nonempty (fun y : Fin b → 𝔽 => ∑ i : Fin t, hammingDist (x i) y)

lemma tupleMinorityCost_add_const {b t : ℕ} (x : Fin t → Fin b → 𝔽) (u : Fin b → 𝔽) :
    tupleMinorityCost (fun i => x i + u) = tupleMinorityCost x := by
  unfold tupleMinorityCost
  apply le_antisymm
  · rw [Finset.inf'_le_iff]
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' univ_nonempty
      (fun y : Fin b → 𝔽 => ∑ i : Fin t, hammingDist (x i) y)
    refine ⟨y + u, mem_univ _, ?_⟩
    rw [hy]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    exact hammingDist_add_right (x i) y u
  · rw [Finset.inf'_le_iff]
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' univ_nonempty
      (fun y : Fin b → 𝔽 => ∑ i : Fin t, hammingDist (x i + u) y)
    refine ⟨y - u, mem_univ _, ?_⟩
    rw [hy]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    have h : hammingDist (x i) (y - u) = hammingDist (x i + u) ((y - u) + u) :=
      (hammingDist_add_right (x i) (y - u) u).symm
    simpa [sub_add_cancel] using h

/-- Block minority cost `w : QuotD U t → ℕ`. -/
def minorityCost {b t : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)} : QuotD U t → ℕ :=
  Quotient.lift (fun x : Fin t → U => tupleMinorityCost (fun i => (x i).1)) (by
    intro x y hxy
    have hmem : x - y ∈ diagSubmodule U t :=
      (Submodule.Quotient.eq (diagSubmodule U t)).mp (Quotient.sound hxy)
    rcases hmem with ⟨u, hu⟩
    have hx : (fun i => (x i).1) = fun i => (y i).1 + u.1 := by
      ext i j
      have h1 := congr_fun hu i
      have h2 : x i - y i = u := h1
      have h3 : x i = y i + u := eq_add_of_sub_eq' h2
      simp [h3]
    rw [hx]
    exact tupleMinorityCost_add_const _ _)

/-- Coordinatewise formula for `tupleMinorityCost`:
`w(x) = ∑_{j=1}^b (t - max_{α ∈ 𝔽} |{i : x_{i,j} = α}|)`. -/
lemma tupleMinorityCost_eq_sum_coord {b t : ℕ} (x : Fin t → Fin b → 𝔽) :
    tupleMinorityCost x =
      ∑ j : Fin b, (t - univ.sup' univ_nonempty
        (fun α : 𝔽 => (univ.filter fun i : Fin t => x i j = α).card)) := by
  have hrew : ∀ y : Fin b → 𝔽,
      ∑ i : Fin t, hammingDist (x i) y =
      ∑ j : Fin b, (t - (univ.filter fun i : Fin t => x i j = y j).card) := by
    intro y
    have h1 : ∀ i : Fin t, hammingDist (x i) y =
        ∑ j : Fin b, if x i j = y j then 0 else 1 := by
      intro i
      unfold hammingDist hammingWt
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro j _
      simp [sub_eq_zero]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hsplit : (∑ i : Fin t, if x i j = y j then (0 : ℕ) else 1) +
        (univ.filter fun i : Fin t => x i j = y j).card = t := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      have : ∀ i : Fin t, (if x i j = y j then (0 : ℕ) else 1) +
          (if x i j = y j then 1 else 0) = 1 := by
        intro i; split_ifs <;> omega
      simp [this]
    omega
  unfold tupleMinorityCost
  apply le_antisymm
  · have hchoose : ∀ j : Fin b, ∃ α : 𝔽,
        (univ.filter fun i : Fin t => x i j = α).card =
        univ.sup' univ_nonempty (fun α : 𝔽 => (univ.filter fun i : Fin t => x i j = α).card) := by
      intro j
      obtain ⟨α, _, hα⟩ := Finset.exists_mem_eq_sup' univ_nonempty
        (fun α : 𝔽 => (univ.filter fun i : Fin t => x i j = α).card)
      exact ⟨α, hα.symm⟩
    choose y hy using hchoose
    calc univ.inf' univ_nonempty (fun y : Fin b → 𝔽 => ∑ i : Fin t, hammingDist (x i) y)
        ≤ ∑ i : Fin t, hammingDist (x i) y := Finset.inf'_le _ (mem_univ y)
      _ = ∑ j : Fin b, (t - (univ.filter fun i : Fin t => x i j = y j).card) := hrew y
      _ = ∑ j : Fin b, (t - univ.sup' univ_nonempty
            (fun α : 𝔽 => (univ.filter fun i : Fin t => x i j = α).card)) := by
          simp_rw [hy]
  · rw [Finset.le_inf'_iff]
    intro y _
    rw [hrew y]
    apply Finset.sum_le_sum
    intro j _
    exact Nat.sub_le_sub_left (Finset.le_sup' (fun α : 𝔽 =>
      (univ.filter fun i : Fin t => x i j = α).card) (mem_univ (y j))) t

/-- Generating polynomial `P(z) = ∑_{v ∈ D} z^{w(v)}`. -/
def P_poly {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (t : ℕ) (z : ℝ) : ℝ :=
  ∑ v : QuotD U t, z ^ minorityCost v

/-- Minority-cost saddle entropy `H = inf_{z ∈ (0, 1]} (log_q P(z) - t b p log_q z)`. -/
def saddleEntropy {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (t : ℕ) (p : ℝ) : ℝ :=
  sInf ((fun z : ℝ => logq (Fintype.card 𝔽) (P_poly U t z) -
    (t : ℝ) * (b : ℝ) * p * logq (Fintype.card 𝔽) z) '' Set.Ioc 0 1)

/-- Minority-cost tilted distribution `Q_z(v) = z^{w(v)} / P(z)` on `D`. -/
def minorityTilt {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (t : ℕ) (z : ℝ)
    (v : QuotD U t) : ℝ :=
  z ^ minorityCost v / P_poly U t z

lemma P_poly_pos {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (t : ℕ) {z : ℝ} (hz : 0 < z) :
    0 < P_poly U t z := by
  unfold P_poly
  apply Finset.sum_pos
  · intro v _
    exact pow_pos hz _
  · exact ⟨0, mem_univ _⟩

lemma minorityTilt_isProbDist {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (t : ℕ)
    {z : ℝ} (hz : 0 < z) : IsProbDist (minorityTilt U t z) := by
  have hP := P_poly_pos U t hz
  constructor
  · intro v
    unfold minorityTilt
    positivity
  · unfold minorityTilt
    rw [← Finset.sum_div]
    exact div_self hP.ne'

/-- Parity-dependent shift exponent `a`: `(L + 1) / 2` if `q = 2` and `L` is even, else `1 / 2`. -/
def parityExp (q L : ℕ) : ℝ :=
  if q = 2 ∧ Even L then ((L + 1 : ℕ) : ℝ) / 2 else (1 : ℝ) / 2

/-- Threshold dimension `K = m (d - H / L) + (a / L) log_q m`. -/
def thresholdDim {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (L : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * ((Module.finrank 𝔽 U : ℝ) - saddleEntropy U (L + 1) p / (L : ℝ)) +
    (parityExp (Fintype.card 𝔽) L / (L : ℝ)) * logq (Fintype.card 𝔽) (m : ℝ)

/-! ### List-Decodability, Witnesses, and Random Subspace Probability -/

/-- A linear subcode `C ≤ 𝔽^{bm}` is `(p, L)`-list-decodable over all ambient centers `y ∈ 𝔽^{bm}`
if `|C ∩ B(y, ⌊p b m⌋)| ≤ L` for every `y`. -/
def IsListDecodable {b m : ℕ} (C : Submodule 𝔽 (Fin m → Fin b → 𝔽)) (p : ℝ) (L : ℕ) : Prop :=
  ∀ y : Fin m → Fin b → 𝔽,
    (univ.filter fun c : C => blockHammingDist c.1 y ≤ Nat.floor (p * (b * m : ℝ))).card ≤ L

/-- Canonical embedding of `Fin m → U` into `Fin m → Fin b → 𝔽`. -/
def embedBlock {b m : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) :
    (Fin m → U) →ₗ[𝔽] (Fin m → Fin b → 𝔽) where
  toFun x i := (x i).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype 𝔽] [DecidableEq 𝔽] in
lemma embedBlock_injective {b m : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) :
    Function.Injective (embedBlock U (m := m)) := by
  intro x y h
  ext i j
  exact congr_fun (congr_fun h i) j

/-- Subspace `C ≤ U^m` embedded into `𝔽^{bm}` is `(p, L)`-list-decodable. -/
def IsSubcodeListDecodable {b m : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)}
    (C : Submodule 𝔽 (Fin m → U)) (p : ℝ) (L : ℕ) : Prop :=
  IsListDecodable (C.map (embedBlock U)) p L

/-- Set of all `k`-dimensional `𝔽`-linear subspaces of `U^m`. -/
def kSubspaces {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (m k : ℕ) :
    Finset (Submodule 𝔽 (Fin m → U)) :=
  univ.filter fun C : Submodule 𝔽 (Fin m → U) => Module.finrank 𝔽 C = k

/-- Probability that a uniformly random `k`-dimensional subspace `C ≤ U^m` is
`(p, L)`-list-decodable over all ambient centers in `𝔽^{bm}`. -/
def listDecodableProb {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (m : ℕ) (p : ℝ) (L k : ℕ) : ℝ :=
  ((kSubspaces U m k).filter fun C => IsSubcodeListDecodable C p L).card /
    ((kSubspaces U m k).card : ℝ)

/-- Matrix `X ∈ D^m` is feasible if its canonical representative words
`(x^(1), ..., x^(L), 0)` lie in a common Hamming ball of radius `R = ⌊p b m⌋`. -/
def IsFeasibleMatrix {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (m : ℕ) (p : ℝ) (L : ℕ)
    (X : Fin m → QuotD U (L + 1)) : Prop :=
  ∃ y : Fin m → Fin b → 𝔽,
    ∀ i : Fin (L + 1),
      blockHammingDist (fun r => (canonicalRep U L (X r) i).1) y ≤ Nat.floor (p * (b * m : ℝ))

/-- Full-rank feasible witness: feasible and its `L` columns are `𝔽`-linearly independent in `U^m`. -/
def IsFullRankWitness {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (m : ℕ) (p : ℝ) (L : ℕ)
    (X : Fin m → QuotD U (L + 1)) : Prop :=
  IsFeasibleMatrix U m p L X ∧
    LinearIndependent 𝔽 (fun i : Fin L => fun r : Fin m => quotDEquiv U L (X r) i)

/-- Exact count `W_m = |𝒲_m|` of full-rank feasible difference witnesses. -/
def witnessCount {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (m : ℕ) (p : ℝ) (L : ℕ) : ℕ :=
  (univ.filter (IsFullRankWitness U m p L)).card

/-- Finite intensity parameter `λ_k = W_m / ((q-1)(L+1)!) * q^{-L (d m - k)}`. -/
def lambdaParam {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (m : ℕ) (p : ℝ) (L k : ℕ) : ℝ :=
  (witnessCount U m p L : ℝ) /
      (((Fintype.card 𝔽 - 1 : ℕ) : ℝ) * (Nat.factorial (L + 1) : ℝ)) *
    ((Fintype.card 𝔽 : ℝ) ^ (-(L : ℝ) * ((Module.finrank 𝔽 U * m : ℕ) - (k : ℝ))))

/-- Total block minority cost `W(X) = ∑_{r=1}^m w(X_r)`. -/
def totalMinorityCost {b m t : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)}
    (X : Fin m → QuotD U t) : ℕ :=
  ∑ r : Fin m, minorityCost (X r)

/-- Typical full-rank witness count `W'_m(δ)`. -/
def typicalWitnessCount {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (m : ℕ) (p : ℝ) (L : ℕ)
    (Q : QuotD U (L + 1) → ℝ) (δ : ℝ) : ℕ :=
  (univ.filter fun X : Fin m → QuotD U (L + 1) =>
    IsFullRankWitness U m p L X ∧ tvDist (empDist X) Q ≤ δ).card

/-- Zero-sum hyperplane `E = {u ∈ 𝔽^t : ∑_i u_i = 0}`. -/
def zeroSumHyperplane (𝔽 : Type*) [Field 𝔽] (t : ℕ) : Submodule 𝔽 (Fin t → 𝔽) where
  carrier := {u | ∑ i : Fin t, u i = 0}
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hu hv ⊢
    rw [Finset.sum_add_distrib, hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro a u hu
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hu ⊢
    rw [← Finset.mul_sum, hu, mul_zero]

/-- Pairing `u · v = ∑_{i=1}^t u_i x_i ∈ U` for `u ∈ E` and `v = [x_1, ..., x_t] ∈ D`. -/
def pairingEV {b t : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)}
    (u : zeroSumHyperplane 𝔽 t) : QuotD U t →ₗ[𝔽] U :=
  Submodule.liftQ (diagSubmodule U t)
    { toFun := fun x => ∑ i : Fin t, u.1 i • x i
      map_add' := fun x y => by simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        simp [smul_comm a, Finset.smul_sum] }
    (by
      rintro x ⟨w, rfl⟩
      show ∑ i : Fin t, u.1 i • w = 0
      rw [← Finset.sum_smul, u.2, zero_smul])

/-- Projection map `v ↦ (u ↦ u · v)` for a subspace `V ≤ E`. -/
def projMap {b t : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)}
    (V : Submodule 𝔽 (zeroSumHyperplane 𝔽 t)) (v : QuotD U t) : V → U :=
  fun u => pairingEV u.1 v

/-- Projection entropy `f(V) = H_q(projMap V (X))` under `X ~ Q`. -/
def projEntropy {b t : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)}
    (Q : QuotD U t → ℝ) (V : Submodule 𝔽 (zeroSumHyperplane 𝔽 t)) : ℝ :=
  discEntropy (Fintype.card 𝔽) (pushforward (projMap V) Q)

end InnerCode

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve
