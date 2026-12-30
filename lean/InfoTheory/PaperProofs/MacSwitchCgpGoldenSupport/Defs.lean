import InfoTheory.Bridge.CoverThomas
import InfoTheory.PaperProofs.MacSwitchCgpGoldenSupport.SliceCore
import Mathlib.Analysis.Convex.Hull

/-!
# Definitions for the Binary Switch MAC with Common Noncausal State

Formalizes:
- The fair binary switch MAC `switchOut (s x1 x2 : Bool) : Bool`
- Single-letter CGP joint laws `CgpLaw U₀ U₁ U₂` with arbitrary finite auxiliaries
- The four rate-region constraints (2)–(5) (`r1Bound`, `r2Bound`, `a3Bound`, `a4Bound`)
- The regions `cgpRegion` ($\mathcal{R}_{\mathrm{CGP}}$) and `igpRegion` ($\mathcal{R}_{\mathrm{IGP}}$)
- Binary slices `SliceLaw` (`σ, α, β, γ, δ ∈ [0, 1]`)
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MacSwitchCgpGolden

/-- Binary switch MAC output: `Y = X₁` if `S = false` (0), `Y = X₂` if `S = true` (1). -/
def switchOut (s x1 x2 : Bool) : Bool :=
  if s then x2 else x1

/-- A common-description Gel'fand–Pinsker (CGP) single-letter auxiliary law on the fair binary
    switch MAC with finite auxiliary alphabets `U₀, U₁, U₂`.
    Represents `P_S(s) p(u₀|s) p(u₁,x₁|u₀,s) p(u₂,x₂|u₀,s)` with `S ~ Bern(1/2)`. -/
structure CgpLaw (U₀ U₁ U₂ : Type*) [Fintype U₀] [Fintype U₁] [Fintype U₂] where
  pU0 : Bool → ProbDist U₀
  pU1X1 : U₀ → Bool → ProbDist (U₁ × Bool)
  pU2X2 : U₀ → Bool → ProbDist (U₂ × Bool)

namespace CgpLaw

variable {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]

/-- Joint probability distribution of `(S, U₀, U₁, U₂, X₁, X₂)` induced by a `CgpLaw`. -/
noncomputable def joint (L : CgpLaw U₀ U₁ U₂) :
    ProbDist (Bool × U₀ × U₁ × U₂ × Bool × Bool) where
  pmf := fun ⟨s, u0, u1, u2, x1, x2⟩ =>
    (1 / 2 : ℝ) * (L.pU0 s).pmf u0 * (L.pU1X1 u0 s).pmf (u1, x1) * (L.pU2X2 u0 s).pmf (u2, x2)
  nonneg := fun ⟨s, u0, u1, u2, x1, x2⟩ => by
    have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    exact mul_nonneg (mul_nonneg (mul_nonneg h0 ((L.pU0 s).nonneg u0))
      ((L.pU1X1 u0 s).nonneg (u1, x1))) ((L.pU2X2 u0 s).nonneg (u2, x2))
  sum_one := by
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (s : Bool) (u0 : U₀),
        (∑ u1 : U₁, ∑ u2 : U₂, ∑ x1 : Bool, ∑ x2 : Bool,
          (1 / 2 : ℝ) * (L.pU0 s).pmf u0 * (L.pU1X1 u0 s).pmf (u1, x1) *
            (L.pU2X2 u0 s).pmf (u2, x2)) = (1 / 2 : ℝ) * (L.pU0 s).pmf u0 := by
      intro s u0
      have h2 : ∀ u2 : U₂, ∑ x2 : Bool, (L.pU2X2 u0 s).pmf (u2, x2) =
          (L.pU2X2 u0 s).fst.pmf u2 := fun _ => rfl
      have hsum2 : (∑ u2 : U₂, ∑ x2 : Bool, (L.pU2X2 u0 s).pmf (u2, x2)) = 1 := by
        simpa [Fintype.sum_prod_type] using (L.pU2X2 u0 s).sum_one
      have hsum1 : (∑ u1 : U₁, ∑ x1 : Bool, (L.pU1X1 u0 s).pmf (u1, x1)) = 1 := by
        simpa [Fintype.sum_prod_type] using (L.pU1X1 u0 s).sum_one
      calc
        ∑ u1 : U₁, ∑ u2 : U₂, ∑ x1 : Bool, ∑ x2 : Bool,
            (1 / 2 : ℝ) * (L.pU0 s).pmf u0 * (L.pU1X1 u0 s).pmf (u1, x1) *
              (L.pU2X2 u0 s).pmf (u2, x2)
          = ∑ u1 : U₁, ∑ x1 : Bool, ∑ u2 : U₂, ∑ x2 : Bool,
              ((1 / 2 : ℝ) * (L.pU0 s).pmf u0 * (L.pU1X1 u0 s).pmf (u1, x1)) *
                (L.pU2X2 u0 s).pmf (u2, x2) := by
              refine Finset.sum_congr rfl fun u1 _ => ?_
              rw [Finset.sum_comm]
        _ = ∑ u1 : U₁, ∑ x1 : Bool,
              ((1 / 2 : ℝ) * (L.pU0 s).pmf u0 * (L.pU1X1 u0 s).pmf (u1, x1)) *
                (∑ u2 : U₂, ∑ x2 : Bool, (L.pU2X2 u0 s).pmf (u2, x2)) := by
              refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun x1 _ => ?_
              simp_rw [← Finset.mul_sum]
        _ = ((1 / 2 : ℝ) * (L.pU0 s).pmf u0) *
              (∑ u1 : U₁, ∑ x1 : Bool, (L.pU1X1 u0 s).pmf (u1, x1)) := by
              rw [hsum2]
              simp_rw [mul_one, ← Finset.mul_sum]
        _ = (1 / 2 : ℝ) * (L.pU0 s).pmf u0 := by rw [hsum1, mul_one]
    simp_rw [hinner, ← Finset.mul_sum, ProbDist.sum_one]
    simp

/-- Right-hand side of constraint (2): `I(U₁; Y | U₀, U₂) - I(U₁; S | U₀, U₂)`. -/
noncomputable def r1Bound (L : CgpLaw U₀ U₁ U₂) : ℝ :=
  condMutualInfo (L.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ => (u1, switchOut s x1 x2, (u0, u2))) -
  condMutualInfo (L.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => (u1, s, (u0, u2)))

/-- Right-hand side of constraint (3): `I(U₂; Y | U₀, U₁) - I(U₂; S | U₀, U₁)`. -/
noncomputable def r2Bound (L : CgpLaw U₀ U₁ U₂) : ℝ :=
  condMutualInfo (L.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ => (u2, switchOut s x1 x2, (u0, u1))) -
  condMutualInfo (L.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => (u2, s, (u0, u1)))

/-- Right-hand side of constraint (4): `I(U₁, U₂; Y | U₀) - I(U₁, U₂; S | U₀)`. -/
noncomputable def a3Bound (L : CgpLaw U₀ U₁ U₂) : ℝ :=
  condMutualInfo (L.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ => ((u1, u2), switchOut s x1 x2, u0)) -
  condMutualInfo (L.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => ((u1, u2), s, u0))

/-- Right-hand side of constraint (5): `I(U₀, U₁, U₂; Y) - I(U₀, U₁, U₂; S)`. -/
noncomputable def a4Bound (L : CgpLaw U₀ U₁ U₂) : ℝ :=
  mutualInfo (L.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ => ((u0, u1, u2), switchOut s x1 x2)) -
  mutualInfo (L.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => ((u0, u1, u2), s))

/-- Membership `(R₁, R₂) ∈ R(p)` in Definition 1. -/
def InRegion (L : CgpLaw U₀ U₁ U₂) (R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧
  R₁ ≤ L.r1Bound ∧
  R₂ ≤ L.r2Bound ∧
  R₁ + R₂ ≤ L.a3Bound ∧
  R₁ + R₂ ≤ L.a4Bound

end CgpLaw

/-- The union `⋃_p R(p)` over all finite auxiliary alphabets `(Fin n₀, Fin n₁, Fin n₂)`. -/
def cgpRawRegion : Set (ℝ × ℝ) :=
  { p | ∃ (n₀ n₁ n₂ : ℕ) (L : CgpLaw (Fin n₀) (Fin n₁) (Fin n₂)), L.InRegion p.1 p.2 }

/-- The common-description Gel'fand–Pinsker region `R_CGP = cl(conv(⋃_p R(p)))`. -/
def cgpRegion : Set (ℝ × ℝ) :=
  closure (convexHull ℝ cgpRawRegion)

/-- The union `⋃_p R(p)` with constant `U₀ = Unit` and finite `(Fin n₁, Fin n₂)`. -/
def igpRawRegion : Set (ℝ × ℝ) :=
  { p | ∃ (n₁ n₂ : ℕ) (L : CgpLaw Unit (Fin n₁) (Fin n₂)), L.InRegion p.1 p.2 }

/-- The independent-auxiliary Gel'fand–Pinsker region `R_IGP = cl(conv(⋃_{p: U₀ const} R(p)))`. -/
def igpRegion : Set (ℝ × ℝ) :=
  closure (convexHull ℝ igpRawRegion)

/-- A five-parameter binary slice: `S ~ Bern(σ)`, `V₁ - S - V₂`, with
    `α = P(V₁=1|S=0)`, `β = P(V₂=1|S=0)`, `γ = P(V₁=1|S=1)`, `δ = P(V₂=1|S=1)`. -/
structure SliceLaw where
  σ : ℝ
  α : ℝ
  β : ℝ
  γ : ℝ
  δ : ℝ
  hσ : σ ∈ Set.Icc (0 : ℝ) 1
  hα : α ∈ Set.Icc (0 : ℝ) 1
  hβ : β ∈ Set.Icc (0 : ℝ) 1
  hγ : γ ∈ Set.Icc (0 : ℝ) 1
  hδ : δ ∈ Set.Icc (0 : ℝ) 1

namespace SliceLaw

/-- Joint distribution of `(S, V₁, V₂)` in a slice. -/
def joint (sl : SliceLaw) : ProbDist (Bool × Bool × Bool) where
  pmf := fun ⟨s, v1, v2⟩ =>
    (if s then sl.σ else 1 - sl.σ) *
    (if s then (if v1 then sl.γ else 1 - sl.γ) else (if v1 then sl.α else 1 - sl.α)) *
    (if s then (if v2 then sl.δ else 1 - sl.δ) else (if v2 then sl.β else 1 - sl.β))
  nonneg := fun ⟨s, v1, v2⟩ => by
    obtain ⟨hσ0, hσ1⟩ := sl.hσ
    obtain ⟨hα0, hα1⟩ := sl.hα
    obtain ⟨hβ0, hβ1⟩ := sl.hβ
    obtain ⟨hγ0, hγ1⟩ := sl.hγ
    obtain ⟨hδ0, hδ1⟩ := sl.hδ
    have hσ' : 0 ≤ 1 - sl.σ := by linarith
    have hα' : 0 ≤ 1 - sl.α := by linarith
    have hβ' : 0 ≤ 1 - sl.β := by linarith
    have hγ' : 0 ≤ 1 - sl.γ := by linarith
    have hδ' : 0 ≤ 1 - sl.δ := by linarith
    cases s <;> cases v1 <;> cases v2 <;> simp <;> positivity
  sum_one := by
    simp_rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring

/-- `H(S | V₁, V₂, Y)` in bits for a slice. -/
noncomputable def condEntS (sl : SliceLaw) : ℝ :=
  condEntropy (sl.joint.map fun ⟨s, v1, v2⟩ => (s, (v1, v2, switchOut s v1 v2)))

/-- `H(Y)` in bits for a slice. -/
noncomputable def entY (sl : SliceLaw) : ℝ :=
  shannonEntropy (sl.joint.map fun ⟨s, v1, v2⟩ => switchOut s v1 v2)

/-- `H(S)` in bits for a slice. -/
noncomputable def entS (sl : SliceLaw) : ℝ :=
  shannonEntropy (sl.joint.map fun ⟨s, _, _⟩ => s)

/-- The nat-valued slice functional `Ψ(σ, α, β, γ, δ)` of eq. (6). -/
noncomputable def psi (sl : SliceLaw) : ℝ :=
  K ((1 - sl.σ) * (1 - sl.α) * (1 - sl.β)) (sl.σ * (1 - sl.δ) * (1 - sl.γ)) +
  K ((1 - sl.σ) * sl.α * sl.β) (sl.σ * sl.δ * sl.γ) +
  (Real.binEntropy ((1 - sl.σ) * sl.α + sl.σ * sl.δ) - Real.binEntropy sl.σ) / 2

end SliceLaw

end InfoTheory.PaperProofs.MacSwitchCgpGolden
