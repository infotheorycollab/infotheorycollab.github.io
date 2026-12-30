import InfoTheory.Core.Entropy
import InfoTheory.Core.Quantum
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Definitions for Degradable Quantum Multiple-Access Channels

Defines rate-bound triples `RateTriple = ℝ × ℝ × ℝ`, nonnegative rate pentagons `pentagon`,
the Yard–Hayden–Devetak single-letter region `Q1Region`, the time-shared-triple region
`QTSRegion`, the regularized multi-letter capacity region `CQRegion`, the one-sided-product
region `OneSidedRegion`, and the finite-dimensional QMAC interface `QMACSystem`.
-/

open scoped BigOperators
open Set

namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion

/-- A rate-bound triple `(F₁, F₂, F₁₂) ∈ ℝ³`. -/
abbrev RateTriple := ℝ × ℝ × ℝ

/-- First individual rate bound `F₁ = I(R₁ ⟩ Bⁿ R₂)`. -/
def RateTriple.f1 (τ : RateTriple) : ℝ := τ.1

/-- Second individual rate bound `F₂ = I(R₂ ⟩ Bⁿ R₁)`. -/
def RateTriple.f2 (τ : RateTriple) : ℝ := τ.2.1

/-- Sum-rate bound `F₁₂ = I(R₁ R₂ ⟩ Bⁿ)`. -/
def RateTriple.f12 (τ : RateTriple) : ℝ := τ.2.2

/-- Componentwise order on rate triples: `τ ≤ τ'` iff `τ₁ ≤ τ'₁`, `τ₂ ≤ τ'₂`, `τ₁₂ ≤ τ'₁₂`. -/
def RateTriple.leComp (τ τ' : RateTriple) : Prop :=
  τ.1 ≤ τ'.1 ∧ τ.2.1 ≤ τ'.2.1 ∧ τ.2.2 ≤ τ'.2.2

/-- Nonnegativity of all three coordinates of a rate triple. -/
def RateTriple.Nonneg (τ : RateTriple) : Prop :=
  0 ≤ τ.1 ∧ 0 ≤ τ.2.1 ∧ 0 ≤ τ.2.2

/-- Nonnegative rate pentagon `𝒫(τ) = {(Q₁, Q₂) ∈ ℝ_{≥ 0}² : Q₁ ≤ τ₁, Q₂ ≤ τ₂, Q₁ + Q₂ ≤ τ₁₂}`. -/
def pentagon (τ : RateTriple) : Set (ℝ × ℝ) :=
  { q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 ≤ τ.1 ∧ q.2 ≤ τ.2.1 ∧ q.1 + q.2 ≤ τ.2.2 }

/-- Single-letter Yard–Hayden–Devetak region `𝒬⁽¹⁾(𝒯) = cl(conv(⋃_{τ ∈ 𝒯} 𝒫(τ)))`. -/
def Q1Region (T : Set RateTriple) : Set (ℝ × ℝ) :=
  closure (convexHull ℝ (⋃ τ ∈ T, pentagon τ))

/-- Time-shared-triple single-letter region `𝒬_TS⁽¹⁾(𝒯) = ⋃_{τ ∈ conv(𝒯)} 𝒫(τ)`. -/
def QTSRegion (T : Set RateTriple) : Set (ℝ × ℝ) :=
  ⋃ τ ∈ convexHull ℝ T, pentagon τ

/-- Normalization of a rate region by blocklength `n`: `(1/n) S`. -/
noncomputable def scaleRegion (n : ℕ) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun q : ℝ × ℝ => (q.1 / (n : ℝ), q.2 / (n : ℝ))) '' S

/-- Regularized multi-letter Yard–Hayden–Devetak region `𝒞_Q = cl(⋃_{n ≥ 1} (1/n) 𝒬⁽¹⁾(𝒯_n))`. -/
noncomputable def CQRegion (Tblock : ℕ → Set RateTriple) : Set (ℝ × ℝ) :=
  closure (⋃ n : ℕ, ⋃ (_ : 0 < n), scaleRegion n (Q1Region (Tblock n)))

/-- Support functional `l₁ Q₁ + l₂ Q₂`. -/
def supportVal (l₁ l₂ : ℝ) (q : ℝ × ℝ) : ℝ :=
  l₁ * q.1 + l₂ * q.2

/-- Elementary monotonicity of `pentagon` in the componentwise order. -/
lemma pentagon_mono {τ τ' : RateTriple} (h : τ.leComp τ') :
    pentagon τ ⊆ pentagon τ' := by
  intro q hq
  exact ⟨hq.1, hq.2.1, hq.2.2.1.trans h.1, hq.2.2.2.1.trans h.2.1, hq.2.2.2.2.trans h.2.2⟩

/-- Scaling a pentagon by `1/n` equals the pentagon of the scaled triple (for `n > 0`). -/
lemma scaleRegion_pentagon {n : ℕ} (hn : 0 < n) (τ : RateTriple) :
    scaleRegion n (pentagon τ) = pentagon (τ.1 / (n : ℝ), τ.2.1 / (n : ℝ), τ.2.2 / (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  ext ⟨q₁, q₂⟩
  constructor
  · rintro ⟨⟨x₁, x₂⟩, ⟨hx1, hx2, hx3, hx4, hx5⟩, hEq⟩
    have hq1 : q₁ = x₁ / (n : ℝ) := (Prod.mk.inj hEq).1.symm
    have hq2 : q₂ = x₂ / (n : ℝ) := (Prod.mk.inj hEq).2.symm
    rw [hq1, hq2]
    refine ⟨div_nonneg hx1 hnR.le, div_nonneg hx2 hnR.le,
      div_le_div_of_nonneg_right hx3 hnR.le,
      div_le_div_of_nonneg_right hx4 hnR.le, ?_⟩
    rw [← add_div]
    exact div_le_div_of_nonneg_right hx5 hnR.le
  · rintro ⟨hq1, hq2, hq3, hq4, hq5⟩
    refine ⟨(q₁ * (n : ℝ), q₂ * (n : ℝ)), ?_, ?_⟩
    · refine ⟨mul_nonneg hq1 hnR.le, mul_nonneg hq2 hnR.le,
        (le_div_iff₀ hnR).mp hq3, (le_div_iff₀ hnR).mp hq4, ?_⟩
      have := (le_div_iff₀ hnR).mp hq5
      linarith
    · ext <;> simp [hnR.ne']

/-- Every pentagon `pentagon τ` is convex. -/
lemma convex_pentagon (τ : RateTriple) : Convex ℝ (pentagon τ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · nlinarith [hx.1, hy.1]
  · nlinarith [hx.2.1, hy.2.1]
  · calc a * x.1 + b * y.1 ≤ a * τ.1 + b * τ.1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.2.1 hb)
      _ = τ.1 := by rw [← add_mul, hab, one_mul]
  · calc a * x.2 + b * y.2 ≤ a * τ.2.1 + b * τ.2.1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.2.2.1 hb)
      _ = τ.2.1 := by rw [← add_mul, hab, one_mul]
  · calc (a * x.1 + b * y.1) + (a * x.2 + b * y.2)
        = a * (x.1 + x.2) + b * (y.1 + y.2) := by ring
      _ ≤ a * τ.2.2 + b * τ.2.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2.2.2 hb)
      _ = τ.2.2 := by rw [← add_mul, hab, one_mul]

/-- The `QTSRegion` is always convex. -/
lemma convex_QTSRegion (T : Set RateTriple) : Convex ℝ (QTSRegion T) := by
  intro x hx y hy a b ha hb hab
  rcases mem_iUnion₂.mp hx with ⟨τx, hτx, hqx⟩
  rcases mem_iUnion₂.mp hy with ⟨τy, hτy, hqy⟩
  refine mem_iUnion₂.mpr ⟨a • τx + b • τy, convex_convexHull ℝ T hτx hτy ha hb hab, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · nlinarith [hqx.1, hqy.1]
  · nlinarith [hqx.2.1, hqy.2.1]
  · nlinarith [hqx.2.2.1, hqy.2.2.1]
  · nlinarith [hqx.2.2.2.1, hqy.2.2.2.1]
  · nlinarith [hqx.2.2.2.2, hqy.2.2.2.2]

/-- `Q1Region T ⊆ closure (QTSRegion T)` always, and `Q1Region T ⊆ QTSRegion T` when `QTSRegion T`
    is closed. -/
lemma Q1Region_subset_QTSRegion {T : Set RateTriple} (hclosed : IsClosed (QTSRegion T)) :
    Q1Region T ⊆ QTSRegion T := by
  refine closure_minimal ?_ hclosed
  refine convexHull_min ?_ (convex_QTSRegion T)
  intro q hq
  rcases mem_iUnion₂.mp hq with ⟨τ, hτ, hqp⟩
  exact mem_iUnion₂.mpr ⟨τ, subset_convexHull ℝ T hτ, hqp⟩

/-- Abstract interface for a finite-dimensional two-sender QMAC `𝒩 : ℒ(ℋ_{A₁} ⊗ ℋ_{A₂}) → ℒ(ℋ_B)`
    together with its `n`-use pure-product rate triples `τ⁽ⁿ⁾(ρ₁⁽ⁿ⁾, ρ₂⁽ⁿ⁾) = (F₁, F₂, F₁₂)`
    and per-use marginals. -/
structure QMACSystem where
  /-- Input Hilbert space dimensions `d₁ = dim ℋ_{A₁}`, `d₂ = dim ℋ_{A₂}`. -/
  d1 : ℕ
  d2 : ℕ
  hd1 : 0 < d1
  hd2 : 0 < d2
  /-- `n`-use reduced input density spaces for Senders 1 and 2. -/
  State1 : ℕ → Type
  State2 : ℕ → Type
  /-- Per-use slot marginals `ρ_{i,t} = Tr_{A_i^{[n] \ {t}}}(ρ_i⁽ⁿ⁾)`. -/
  marg1 : ∀ {n : ℕ}, State1 n → Fin n → State1 1
  marg2 : ∀ {n : ℕ}, State2 n → Fin n → State2 1
  /-- Product-state constructors `⨂_{t=1}^n ρ_{i,t}`. -/
  prod1 : ∀ {n : ℕ}, (Fin n → State1 1) → State1 n
  prod2 : ∀ {n : ℕ}, (Fin n → State2 1) → State2 n
  /-- Marginals of a product state are its factors. -/
  marg1_prod1 : ∀ {n : ℕ} (f : Fin n → State1 1) (t : Fin n), marg1 (prod1 f) t = f t
  marg2_prod2 : ∀ {n : ℕ} (f : Fin n → State2 1) (t : Fin n), marg2 (prod2 f) t = f t
  /-- Convex mixture operation on `n`-use input states (for `a ∈ [0, 1]`). -/
  mix1 : ∀ {n : ℕ}, ℝ → State1 n → State1 n → State1 n
  mix2 : ∀ {n : ℕ}, ℝ → State2 n → State2 n → State2 n
  /-- `n`-use rate-bound triple `τ⁽ⁿ⁾(ρ₁⁽ⁿ⁾, ρ₂⁽ⁿ⁾) = (F₁, F₂, F₁₂)`. -/
  triple : ∀ (n : ℕ), State1 n → State2 n → RateTriple
  /-- Auxiliary conditional entropies `H(R₁ | Bⁿ)` and `H(R₂ | Bⁿ)` appearing in
      `F₁ = F₁₂ + H(R₂ | Bⁿ)` and `F₂ = F₁₂ + H(R₁ | Bⁿ)`. -/
  hR1_given_B : ∀ (n : ℕ), State1 n → State2 n → ℝ
  hR2_given_B : ∀ (n : ℕ), State1 n → State2 n → ℝ
  /-- Algebraic identity `F₁ = F₁₂ + H(R₂ | Bⁿ)` (eq. (15) in `main.tex`). -/
  cut_diff_1 : ∀ (n : ℕ) (ρ₁ : State1 n) (ρ₂ : State2 n),
    (triple n ρ₁ ρ₂).1 = (triple n ρ₁ ρ₂).2.2 + hR2_given_B n ρ₁ ρ₂
  /-- Symmetric algebraic identity `F₂ = F₁₂ + H(R₁ | Bⁿ)`. -/
  cut_diff_2 : ∀ (n : ℕ) (ρ₁ : State1 n) (ρ₂ : State2 n),
    (triple n ρ₁ ρ₂).2.1 = (triple n ρ₁ ρ₂).2.2 + hR1_given_B n ρ₁ ρ₂
  /-- Additivity of triples on product-across-uses inputs (entropies add on tensor products). -/
  triple_prod : ∀ {n : ℕ} (f₁ : Fin n → State1 1) (f₂ : Fin n → State2 1),
    triple n (prod1 f₁) (prod2 f₂) =
      (∑ t : Fin n, (triple 1 (f₁ t) (f₂ t)).1,
       ∑ t : Fin n, (triple 1 (f₁ t) (f₂ t)).2.1,
       ∑ t : Fin n, (triple 1 (f₁ t) (f₂ t)).2.2)
  /-- Degradability predicate `∃ 𝒟 CPTP, 𝒟 ∘ 𝒩 = 𝒩ᶜ`. -/
  IsDegradable : Prop

namespace QMACSystem

variable (N : QMACSystem)

/-- Predicate that Sender 1's `n`-use input is a product state across uses. -/
def IsProd1 {n : ℕ} (ρ₁ : N.State1 n) : Prop :=
  ρ₁ = N.prod1 (N.marg1 ρ₁)

/-- Predicate that Sender 2's `n`-use input is a product state across uses. -/
def IsProd2 {n : ℕ} (ρ₂ : N.State2 n) : Prop :=
  ρ₂ = N.prod2 (N.marg2 ρ₂)

/-- Single-use triple set `𝒯₁(𝒩)`. -/
def T1 : Set RateTriple :=
  { τ | ∃ (ρ₁ : N.State1 1) (ρ₂ : N.State2 1), τ = N.triple 1 ρ₁ ρ₂ }

/-- `n`-use triple set `𝒯_n(𝒩)`. -/
def Tblock (n : ℕ) : Set RateTriple :=
  { τ | ∃ (ρ₁ : N.State1 n) (ρ₂ : N.State2 n), τ = N.triple n ρ₁ ρ₂ }

/-- `n`-use triple set restricted to one-sided-product inputs. -/
def TblockOneSided (n : ℕ) : Set RateTriple :=
  { τ | ∃ (ρ₁ : N.State1 n) (ρ₂ : N.State2 n), (N.IsProd1 ρ₁ ∨ N.IsProd2 ρ₂) ∧ τ = N.triple n ρ₁ ρ₂ }

/-- Single-letter Yard–Hayden–Devetak region `𝒬⁽¹⁾(𝒩)`. -/
def Q1 : Set (ℝ × ℝ) := Q1Region N.T1

/-- Time-shared-triple single-letter region `𝒬_TS⁽¹⁾(𝒩)`. -/
def QTS : Set (ℝ × ℝ) := QTSRegion N.T1

/-- Regularized Yard–Hayden–Devetak quantum capacity region `𝒞_Q(𝒩)`. -/
noncomputable def CQ : Set (ℝ × ℝ) := CQRegion N.Tblock

/-- One-sided-product regularized capacity region `𝒞_Q^{1-prod}(𝒩)`. -/
noncomputable def OneSidedCQ : Set (ℝ × ℝ) := CQRegion N.TblockOneSided

end QMACSystem

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion
