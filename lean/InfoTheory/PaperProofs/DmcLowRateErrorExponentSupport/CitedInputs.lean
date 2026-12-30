import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.Defs

/-!
# Cited External Literature Inputs

Per §1.6 of the manuscript standards, external published/textbook theorems cited
in `paper/dmc-low-rate-error-exponent/main.tex` are packaged cleanly as explicit
hypothesis structures — never custom global `axiom` declarations:

1. `GallagerAchievabilityInput`: Gallager (1965, 1968) random-coding and expurgated
   achievability bounds `E_r(W, R) ≤ E_-(W, R)` and `E_ex(W, R) ≤ E_-(W, R)`, plus
   `E_-(W, R) ≤ E_+(W, R)` (which is also elementary) and `E_0(1, U; W) ≤ I(U, W) ≤ C(W)`
   (Gallager 1968, Thm. 5.6.3).
2. `SionSlaterInput`: Sion's minimax theorem (Sion 1958) and Slater strong convex duality
   for the constant-composition channel divergence-mutual-information program
   (Csiszár 1995; Csiszár–Körner 2011) used in Lemma 3(1).
-/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open scoped BigOperators
open InfoTheory Finset Real
open InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter

/-- Cited Gallager (1965, 1968) random-coding and expurgated achievability bounds
    and fixed-input `E_0` concavity bound `a_z ≤ C(W)`. -/
structure GallagerAchievabilityInput {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) where
  /-- Gallager (1965, 1968): random-coding achievability `E_r(W, R) ≤ E_-(W, R)`. -/
  er_le_E_minus : ∀ R, 0 < R → R < W.capacity → randomCodingExponent W R ≤ E_minus W R
  /-- Gallager (1965, 1968): expurgated achievability `E_ex(W, R) ≤ E_-(W, R)`. -/
  eex_le_E_minus : ∀ R, 0 < R → R < W.capacity → expurgatedExponent W R ≤ E_minus W R
  /-- Gallager (1968, Thm. 5.6.3): concavity of `ρ ↦ E₀(ρ, U; W)` gives `E₀(1, U; W) ≤ I(U, W) ≤ C(W)`. -/
  az_le_capacity : aParam (bhatt W) ≤ W.capacity

/-- Constant-composition channel divergence `D(V ‖ W | P)` for `V, W : DMC Bool β`. -/
def condKL {β : Type*} [Fintype β] (P : ProbDist Bool) (V W : DMC Bool β) : ℝ :=
  ∑ x : Bool, P.pmf x *
    ∑ y : β, if V.trans x y ≤ 0 then 0 else V.trans x y * log2 (V.trans x y / W.trans x y)

/-- Support-compatible channel class `𝒱_W = {V : supp(V_x) ⊆ supp(W_x) ∀ x}`. -/
def SupportCompat {β : Type*} [Fintype β] (W V : DMC Bool β) : Prop :=
  ∀ x y, W.trans x y = 0 → V.trans x y = 0

/-- Constant-composition Gallager dual `G_P(ρ) = inf_{V ∈ 𝒱_W} {D(V ‖ W | P) + ρ I(P, V)}`. -/
def GP {β : Type*} [Fintype β] (W : DMC Bool β) (P : ProbDist Bool) (ρ : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ V : DMC Bool β, SupportCompat W V ∧
    v = condKL P V W + ρ * V.mutualInfo P }

/-- Constant-composition sphere-packing exponent `S_P(r) = inf_{V ∈ 𝒱_W, I(P,V) ≤ r} D(V ‖ W | P)`. -/
def SP {β : Type*} [Fintype β] (W : DMC Bool β) (P : ProbDist Bool) (r : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ V : DMC Bool β, SupportCompat W V ∧ V.mutualInfo P ≤ r ∧
    v = condKL P V W }

/-- Cited Sion (1958) minimax & Slater strong convex duality (Csiszár 1995) inputs
    for Lemma 3(1): `S_P(r) = sup_{ρ ≥ 0} {G_P(ρ) - ρ r}` and `sup_P G_P(ρ) = A_W(ρ)`. -/
structure SionSlaterInput {β : Type*} [Fintype β] (W : DMC Bool β) where
  /-- Slater strong convex duality on `𝒱_W`: `S_P(r) ≤ sup_{ρ ≥ 0} {G_P(ρ) - ρ r}`. -/
  slater_duality_le : ∀ (P : ProbDist Bool) (r : ℝ), 0 < r →
    SP W P r ≤ sSup { v : ℝ | ∃ ρ : ℝ, 0 ≤ ρ ∧ v = GP W P ρ - ρ * r }
  /-- Sion minimax / Csiszár (1995): `sup_P G_P(ρ) ≤ A_W(ρ)` for all `ρ ≥ 0`. -/
  sion_minimax_le : ∀ (P : ProbDist Bool) (ρ : ℝ), 0 ≤ ρ → GP W P ρ ≤ AW W ρ
  /-- Sion minimax reverse: for every `ρ ≥ 0` and `P`, `E₀(ρ, P; W) ≤ sup_{P'} G_{P'}(ρ)`. -/
  sion_minimax_ge : ∀ (ρ : ℝ), 0 ≤ ρ →
    AW W ρ ≤ sSup { v : ℝ | ∃ P : ProbDist Bool, v = GP W P ρ }

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
