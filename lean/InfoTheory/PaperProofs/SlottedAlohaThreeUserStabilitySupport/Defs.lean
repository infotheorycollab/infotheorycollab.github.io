import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Core Definitions for Three-User Slotted ALOHA Stability Region

This module defines the mathematical objects appearing in
`paper/slotted-aloha-three-user-stability/main.tex`:
- The collision-channel capacity / persistent-queue region `M_N` and the
  independent-queue region `hatLambda_N(p)` (eqs. (3)–(4)).
- Three-user dominant-system parameters `(q₁, a₂, a₃, r₂, r₃, s₂, s₃, c)`,
  Branch 1 and Branch 2 stability conditions (eqs. (12)–(15)), the quadratic
  `f(x)`, roots `x_±^ind`, `q₂, q₃`, and `μ₁^ind`.
- Bernoulli and Geometric arrival PGFs `φ_B, φ_G`, the bivariate kernel
  `R(x, y)`, the quadratic coefficients `A(y), B(y), C(y)` and dual
  coefficients `A_y(x), B_y(x), C_y(x)`, equilibrium points `x_eq, y_eq, y_max, v₀`.
- Boundary-value coefficients `coeff(x), rhs(x)` and the independent-queue
  normalized boundary PGF `Ĥ₂^ind(x)` and pole reciprocal `g_ind`.
- Stationary-law records for three-user and `N`-user dominant systems.
-/

noncomputable section

open Real Complex Set Filter Topology
open scoped BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-! ### 1. General `N`-user regions `M_N` and `hatLambda_N(p)` -/

/-- Persistent-queue / collision-channel throughput map
`q ↦ (q_i ∏_{j ≠ i} (1 - q_j))_i`. -/
def alohaThroughput {N : ℕ} (q : Fin N → ℝ) (i : Fin N) : ℝ :=
  q i * ∏ j ∈ Finset.univ.erase i, (1 - q j)

/-- The Tsybakov–Mikhailov / Massey–Mathys region `M_N` (eq. (3)). -/
def regionM (N : ℕ) : Set (Fin N → ℝ) :=
  {lam | (∀ i, 0 ≤ lam i) ∧
    ∃ q : Fin N → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ ∀ i, lam i ≤ alohaThroughput q i}

/-- The independent-queue outer region `Λ̂_N(p)` for fixed `p ∈ [0, 1]^N` (eq. (4)). -/
def hatLambda {N : ℕ} (p : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {lam | (∀ i, 0 ≤ lam i) ∧
    ∃ q : Fin N → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ p i) ∧ ∀ i, lam i ≤ alohaThroughput q i}

lemma hatLambda_subset_regionM {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    hatLambda p ⊆ regionM N := by
  rintro lam ⟨hlam, q, hq, hle⟩
  exact ⟨hlam, q, fun i => ⟨(hq i).1, le_trans (hq i).2 (hp i).2⟩, hle⟩

/-- `hatLambda p` is closed (in fact compact) for `p ∈ [0, 1]^N`. -/
theorem hatLambda_isCompact {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) :
    IsCompact (hatLambda p) := by
  let Q : Set (Fin N → ℝ) := Set.pi Set.univ (fun i => Set.Icc 0 (p i))
  have hQ : IsCompact Q := isCompact_univ_pi fun i => isCompact_Icc
  let Φ : (Fin N → ℝ) → (Fin N → ℝ) := fun q i => alohaThroughput q i
  have hΦ : Continuous Φ := by
    refine continuous_pi fun i => ?_
    dsimp only [Φ]
    unfold alohaThroughput
    fun_prop
  -- `hatLambda p` is the projection of the compact set
  -- `{(lam, q) ∈ [0, 1]^N × Q | ∀ i, lam i ≤ Φ q i}` (using `alohaThroughput q i ≤ 1` when `q_j ∈ [0, 1]`
  -- or generally `B = ∏_i [0, M]` for an upper bound `M`).
  have hB_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ Q, ∀ i, alohaThroughput q i ≤ M := by
    have hImg : IsCompact (Φ '' Q) := hQ.image hΦ
    rcases hImg.isBounded.subset_closedBall (0 : Fin N → ℝ) with ⟨R, hR⟩
    refine ⟨max R 0, le_max_right _ _, fun q hq i => ?_⟩
    have hmem : Φ q ∈ Metric.closedBall (0 : Fin N → ℝ) R := hR ⟨q, hq, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hi : |Φ q i| ≤ ‖Φ q‖ := by
      simpa using norm_le_pi_norm (Φ q) i
    exact le_trans (le_abs_self _) (le_trans hi (le_trans hmem (le_max_left _ _)))
  rcases hB_exists with ⟨M, hM0, hM⟩
  let Box : Set (Fin N → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 M)
  have hBox : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
  let S : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
    (Box ×ˢ Q) ∩ {pq | ∀ i, pq.1 i ≤ Φ pq.2 i}
  have hS_closed : IsClosed {pq : (Fin N → ℝ) × (Fin N → ℝ) | ∀ i, pq.1 i ≤ Φ pq.2 i} := by
    have : {pq : (Fin N → ℝ) × (Fin N → ℝ) | ∀ i, pq.1 i ≤ Φ pq.2 i} =
        ⋂ i : Fin N, {pq | pq.1 i ≤ Φ pq.2 i} := by ext pq; simp
    rw [this]
    exact isClosed_iInter fun i =>
      isClosed_le ((continuous_apply i).comp continuous_fst)
        ((continuous_apply i).comp (hΦ.comp continuous_snd))
  have hS : IsCompact S := (hBox.prod hQ).inter_right hS_closed
  have hEq : hatLambda p = Prod.fst '' S := by
    ext lam
    constructor
    · rintro ⟨hlam, q, hq, hle⟩
      have hqQ : q ∈ Q := fun i _ => hq i
      have hlamB : lam ∈ Box := fun i _ => ⟨hlam i, le_trans (hle i) (hM q hqQ i)⟩
      exact ⟨(lam, q), ⟨⟨hlamB, hqQ⟩, hle⟩, rfl⟩
    · rintro ⟨⟨lam', q⟩, ⟨⟨hlamB, hqQ⟩, hle⟩, rfl⟩
      exact ⟨fun i => (hlamB i (Set.mem_univ i)).1, q, fun i => hqQ i (Set.mem_univ i), hle⟩
  rw [hEq]
  exact hS.image continuous_fst

lemma hatLambda_isClosed {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) :
    IsClosed (hatLambda p) :=
  (hatLambda_isCompact hp).isClosed

lemma regionM_isCompact (N : ℕ) : IsCompact (regionM N) := by
  have hEq : regionM N = hatLambda (fun _ : Fin N => (1 : ℝ)) := by
    ext lam; rfl
  rw [hEq]
  exact hatLambda_isCompact (fun _ => zero_le_one)

lemma regionM_isClosed (N : ℕ) : IsClosed (regionM N) :=
  (regionM_isCompact N).isClosed

/-- Two-dimensional `M_2` region: `{(a₂, a₃) ∈ ℝ₊² | ∃ q₂, q₃ ∈ [0, 1], a₂ ≤ q₂(1-q₃) ∧ a₃ ≤ q₃(1-q₂)}`. -/
def regionM2 : Set (ℝ × ℝ) :=
  {a | 0 ≤ a.1 ∧ 0 ≤ a.2 ∧
    ∃ q2 q3 : ℝ, 0 ≤ q2 ∧ q2 ≤ 1 ∧ 0 ≤ q3 ∧ q3 ≤ 1 ∧
      a.1 ≤ q2 * (1 - q3) ∧ a.2 ≤ q3 * (1 - q2)}

/-- Interior condition for `M_2`: `a₂, a₃ > 0` and `√a₂ + √a₃ < 1`. -/
def inIntM2 (a2 a3 : ℝ) : Prop :=
  0 < a2 ∧ 0 < a3 ∧ Real.sqrt a2 + Real.sqrt a3 < 1

/-! ### 2. Three-user dominant-system `S₁` parameters -/

/-- Parameter bundle for the three-user dominant system `S₁` with
`p₁ ∈ [0, 1)`, `p₂, p₃ ∈ (0, 1)`, and `λ₂, λ₃ > 0`. -/
structure Params3 where
  p1 : ℝ
  p2 : ℝ
  p3 : ℝ
  lam2 : ℝ
  lam3 : ℝ
  hp1_nonneg : 0 ≤ p1
  hp1_lt : p1 < 1
  hp2_pos : 0 < p2
  hp2_lt : p2 < 1
  hp3_pos : 0 < p3
  hp3_lt : p3 < 1
  hlam2_pos : 0 < lam2
  hlam3_pos : 0 < lam3

namespace Params3

variable (P : Params3)

def q1 : ℝ := 1 - P.p1
def a2 : ℝ := P.lam2 / P.q1
def a3 : ℝ := P.lam3 / P.q1
def r2 : ℝ := P.q1 * P.p2
def r3 : ℝ := P.q1 * P.p3
def s2 : ℝ := P.q1 * P.p2 * (1 - P.p3)
def s3 : ℝ := P.q1 * P.p3 * (1 - P.p2)
def c : ℝ := P.q1 * P.p2 * P.p3

lemma q1_pos : 0 < P.q1 := by unfold q1; linarith [P.hp1_lt]
lemma q1_le_one : P.q1 ≤ 1 := by unfold q1; linarith [P.hp1_nonneg]
lemma a2_pos : 0 < P.a2 := div_pos P.hlam2_pos P.q1_pos
lemma a3_pos : 0 < P.a3 := div_pos P.hlam3_pos P.q1_pos
lemma r2_pos : 0 < P.r2 := mul_pos P.q1_pos P.hp2_pos
lemma r3_pos : 0 < P.r3 := mul_pos P.q1_pos P.hp3_pos
lemma s2_pos : 0 < P.s2 := mul_pos (mul_pos P.q1_pos P.hp2_pos) (by linarith [P.hp3_lt])
lemma s3_pos : 0 < P.s3 := mul_pos (mul_pos P.q1_pos P.hp3_pos) (by linarith [P.hp2_lt])
lemma c_pos : 0 < P.c := mul_pos (mul_pos P.q1_pos P.hp2_pos) P.hp3_pos

lemma s2_add_c : P.s2 + P.c = P.r2 := by unfold s2 c r2; ring
lemma s3_add_c : P.s3 + P.c = P.r3 := by unfold s3 c r3; ring
lemma lam2_eq : P.lam2 = P.q1 * P.a2 := by
  unfold a2; field_simp [P.q1_pos.ne']
lemma lam3_eq : P.lam3 = P.q1 * P.a3 := by
  unfold a3; field_simp [P.q1_pos.ne']

lemma s2_add_s3_lt_q1 : P.s2 + P.s3 < P.q1 := by
  unfold s2 s3
  have h1 : 0 < P.p2 * P.p3 + (1 - P.p2) * (1 - P.p3) := by
    nlinarith [P.hp2_pos, P.hp2_lt, P.hp3_pos, P.hp3_lt]
  nlinarith [P.q1_pos]

lemma s2_add_s3_lt_one : P.s2 + P.s3 < 1 :=
  lt_of_lt_of_le P.s2_add_s3_lt_q1 P.q1_le_one

/-- Branch 1 stability condition (eq. (12)). -/
def Branch1 : Prop :=
  P.a2 < P.p2 * (1 - P.p3) ∧ P.a2 / (1 - P.p3) + P.a3 / P.p3 < 1

/-- Branch 2 stability condition (eq. (13)). -/
def Branch2 : Prop :=
  P.a3 < P.p3 * (1 - P.p2) ∧ P.a3 / (1 - P.p2) + P.a2 / P.p2 < 1

/-- Swap users 2 and 3. -/
def swap23 : Params3 where
  p1 := P.p1
  p2 := P.p3
  p3 := P.p2
  lam2 := P.lam3
  lam3 := P.lam2
  hp1_nonneg := P.hp1_nonneg
  hp1_lt := P.hp1_lt
  hp2_pos := P.hp3_pos
  hp2_lt := P.hp3_lt
  hp3_pos := P.hp2_pos
  hp3_lt := P.hp2_lt
  hlam2_pos := P.hlam3_pos
  hlam3_pos := P.hlam2_pos

lemma branch1_swap23 : P.swap23.Branch1 ↔ P.Branch2 := by
  unfold Branch1 Branch2 swap23 a2 a3 q1
  rfl

lemma lam2_lt_s2 (hB1 : P.Branch1) : P.lam2 < P.s2 := by
  rw [P.lam2_eq]
  unfold s2
  nlinarith [hB1.1, P.q1_pos]

lemma lam2_lt_one (hB1 : P.Branch1) : P.lam2 < 1 := by
  have h1 := P.lam2_lt_s2 hB1
  have h2 : P.s2 < P.s2 + P.s3 := by linarith [P.s3_pos]
  linarith [P.s2_add_s3_lt_one]

lemma a2_add_a3_lt_one (hB1 : P.Branch1) : P.a2 + P.a3 < 1 := by
  have h1 : P.a2 < P.a2 / (1 - P.p3) := by
    rw [lt_div_iff₀ (by linarith [P.hp3_lt])]
    nlinarith [P.a2_pos, P.hp3_pos]
  have h2 : P.a3 < P.a3 / P.p3 := by
    rw [lt_div_iff₀ P.hp3_pos]
    nlinarith [P.a3_pos, P.hp3_lt]
  linarith [hB1.2]

lemma lam2_add_lam3_lt_q1 (hB1 : P.Branch1) : P.lam2 + P.lam3 < P.q1 := by
  rw [P.lam2_eq, P.lam3_eq]
  nlinarith [P.a2_add_a3_lt_one hB1, P.q1_pos]

lemma lam2_add_lam3_lt_one (hB1 : P.Branch1) : P.lam2 + P.lam3 < 1 :=
  lt_of_lt_of_le (P.lam2_add_lam3_lt_q1 hB1) P.q1_le_one

lemma lam3_lt_one (hB1 : P.Branch1) : P.lam3 < 1 := by
  linarith [P.lam2_add_lam3_lt_one hB1, P.hlam2_pos]

/-- The independent-queue quadratic `f(x) = x² - (1 - a₂ - a₃) x + a₂ a₃`. -/
def quadF (x : ℝ) : ℝ :=
  x ^ 2 - (1 - P.a2 - P.a3) * x + P.a2 * P.a3

/-- Discriminant `Δ = (1 - a₂ - a₃)² - 4 a₂ a₃`. -/
def discDelta : ℝ :=
  (1 - P.a2 - P.a3) ^ 2 - 4 * P.a2 * P.a3

/-- Smaller root `x_-^ind` of `f(x) = 0`. -/
def xMinusInd : ℝ :=
  (1 - P.a2 - P.a3 - Real.sqrt P.discDelta) / 2

/-- Larger root `x_+^ind` of `f(x) = 0`. -/
def xPlusInd : ℝ :=
  (1 - P.a2 - P.a3 + Real.sqrt P.discDelta) / 2

/-- Branch-1 collision upper bound `x_B = p₃ a₂ / (1 - p₃)`. -/
def xB : ℝ :=
  P.p3 * P.a2 / (1 - P.p3)

/-- Independent-queue transmission probabilities `q₂, q₃`. -/
def q2Ind : ℝ := P.a2 + P.xMinusInd
def q3Ind : ℝ := P.a3 + P.xMinusInd

/-- Independent-queue busy probabilities `r₂^ind = q₂/p₂`, `r₃^ind = q₃/p₃`. -/
def r2Ind : ℝ := P.q2Ind / P.p2
def r3Ind : ℝ := P.q3Ind / P.p3

/-- Independent-queue service rate `μ₁^ind = p₁ (1 - a₂ - a₃ - x_-^ind)`. -/
def mu1Ind : ℝ := P.p1 * (1 - P.a2 - P.a3 - P.xMinusInd)

end Params3

/-! ### 3. Arrival law PGFs, kernel `R(x, y)`, and quadratic coefficients -/

/-- The two canonical algebraic arrival laws treated in Section III. -/
inductive ArrivalLaw
  | bernoulli
  | geometric
  deriving DecidableEq, Repr

/-- Complex PGF `φ(z)` of Bernoulli or Geometric arrivals with mean `λ`. -/
def arrivalPGF (law : ArrivalLaw) (lam : ℝ) (z : ℂ) : ℂ :=
  match law with
  | .bernoulli => (1 - (lam : ℂ)) + (lam : ℂ) * z
  | .geometric => (1 + (lam : ℂ) * (1 - z))⁻¹

/-- Real PGF `φ(z)` of Bernoulli or Geometric arrivals with mean `λ`. -/
def arrivalPGFReal (law : ArrivalLaw) (lam : ℝ) (z : ℝ) : ℝ :=
  match law with
  | .bernoulli => (1 - lam) + lam * z
  | .geometric => (1 + lam * (1 - z))⁻¹

/-- Poisson PGF `e^{λ(z - 1)}` (complex). -/
def poissonPGF (lam : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((lam : ℂ) * (z - 1))

/-- Bivariate kernel `R(x, y) = 1/(φ₂(x)φ₃(y)) - 1 - s₂(x⁻¹ - 1) - s₃(y⁻¹ - 1)` (eq. (15)). -/
def kernelR (P : Params3) (law : ArrivalLaw) (x y : ℂ) : ℂ :=
  (arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 y)⁻¹ - 1
    - (P.s2 : ℂ) * (x⁻¹ - 1) - (P.s3 : ℂ) * (y⁻¹ - 1)

namespace Params3

variable (P : Params3)

/-- Equilibrium point `x_eq > 1` (Bernoulli or Geometric). -/
def xEq (law : ArrivalLaw) : ℝ :=
  match law with
  | .bernoulli => P.s2 * (1 - P.lam2) / (P.lam2 * (1 - P.s2))
  | .geometric => P.s2 / P.lam2

/-- Equilibrium point `y_eq > 0` (Bernoulli or Geometric). -/
def yEq (law : ArrivalLaw) : ℝ :=
  match law with
  | .bernoulli => P.s3 * (1 - P.lam3) / (P.lam3 * (1 - P.s3))
  | .geometric => P.s3 / P.lam3

/-- `y_max = min(1, y_eq)`. -/
def yMax (law : ArrivalLaw) : ℝ := min 1 (P.yEq law)

/-- `v₀ = y_max⁻¹ - 1 = max(0, y_eq⁻¹ - 1)`. -/
def v0 (law : ArrivalLaw) : ℝ := (P.yMax law)⁻¹ - 1

/-- Quadratic coefficients `A(y), B(y), C(y)` of `R(x, y) = 0` in `x` (Section III-B). -/
def coeffA (law : ArrivalLaw) (y : ℝ) : ℝ :=
  match law with
  | .bernoulli => P.lam2 * (1 - P.s2 + P.s3 * (y⁻¹ - 1))
  | .geometric => P.lam2 * (1 + P.lam3 * (1 - y))

def coeffB (law : ArrivalLaw) (y : ℝ) : ℝ :=
  match law with
  | .bernoulli => (1 - P.lam2) * (1 - P.s2 + P.s3 * (y⁻¹ - 1)) + P.lam2 * P.s2
      - (arrivalPGFReal .bernoulli P.lam3 y)⁻¹
  | .geometric => (1 - P.s2 + P.s3 * (y⁻¹ - 1))
      - (1 + P.lam2) * (1 + P.lam3 * (1 - y))

def coeffC (law : ArrivalLaw) (_y : ℝ) : ℝ :=
  match law with
  | .bernoulli => (1 - P.lam2) * P.s2
  | .geometric => P.s2

/-- Discriminant `Δ_x(y) = B(y)² - 4 A(y) C(y)`. -/
def discX (law : ArrivalLaw) (y : ℝ) : ℝ :=
  (P.coeffB law y) ^ 2 - 4 * P.coeffA law y * P.coeffC law y

/-- Cleared-denominator discriminant polynomial `D_x(y)` of degree ≤ 4. -/
def polyDx (law : ArrivalLaw) (y : ℝ) : ℝ :=
  match law with
  | .bernoulli => y ^ 2 * (arrivalPGFReal .bernoulli P.lam3 y) ^ 2 * P.discX .bernoulli y
  | .geometric => y ^ 2 * P.discX .geometric y

/-- Dual quadratic coefficients `A_y(x), B_y(x), C_y(x)` (swapping 2 ↔ 3). -/
def coeffAy (law : ArrivalLaw) (x : ℝ) : ℝ := P.swap23.coeffA law x
def coeffBy (law : ArrivalLaw) (x : ℝ) : ℝ := P.swap23.coeffB law x
def coeffCy (law : ArrivalLaw) (x : ℝ) : ℝ := P.swap23.coeffC law x

/-- Upper kernel curve branch `x_+(y) = (-B(y) + i √(-Δ_x(y))) / (2 A(y))`. -/
def xPlusCurve (law : ArrivalLaw) (y : ℝ) : ℂ :=
  ⟨-P.coeffB law y / (2 * P.coeffA law y),
   Real.sqrt (-P.discX law y) / (2 * P.coeffA law y)⟩

/-- Boundary-condition coefficient `coeff(x) = -(c u - s₃ v) / (c v - s₂ u)` (eq. (16)). -/
def bcCoeff (x y : ℂ) : ℂ :=
  let u := x⁻¹ - 1
  let v := y⁻¹ - 1
  (((P.s3 : ℂ) * v - (P.c : ℂ) * u)) / ((P.c : ℂ) * v - (P.s2 : ℂ) * u)

/-- Boundary-condition RHS `rhs(x) = -(s₂ u + s₃ v) / (c v - s₂ u)` (eq. (16)). -/
def bcRhs (x y : ℂ) : ℂ :=
  let u := x⁻¹ - 1
  let v := y⁻¹ - 1
  (0 - ((P.s2 : ℂ) * u + (P.s3 : ℂ) * v)) / ((P.c : ℂ) * v - (P.s2 : ℂ) * u)

/-- Pole reciprocal `g_ind` of `Ĥ₂^ind(x)` (Theorem 2). -/
def gInd (law : ArrivalLaw) : ℝ :=
  match law with
  | .bernoulli => (P.q2Ind - P.p2 * P.lam2) / (P.p2 * (1 - P.lam2))
  | .geometric => P.q2Ind / P.p2

/-- Exact independent-queue normalized boundary PGF `Ĥ₂^ind(x)` (eq. (17)). -/
def H2Ind (law : ArrivalLaw) (x : ℂ) : ℂ :=
  match law with
  | .bernoulli => (P.q2Ind : ℂ) * x /
      ((P.p2 : ℂ) * (1 - (P.lam2 : ℂ)) * (1 - (P.gInd .bernoulli : ℂ) * x))
  | .geometric => (P.q2Ind : ℂ) * x /
      ((P.p2 : ℂ) * (1 - (P.gInd .geometric : ℂ) * x))

end Params3

/-! ### 4. Stationary law records for three-user `S₁` -/

/-- Quadrant summary of a stationary stable distribution of `(Q₂, Q₃)` in `S₁`
under rate balance. -/
structure StationaryQuadrants (P : Params3) where
  pi00 : ℝ
  pi10 : ℝ
  pi01 : ℝ
  pi11 : ℝ
  hpi00_pos : 0 < pi00
  hpi10_nonneg : 0 ≤ pi10
  hpi01_nonneg : 0 ≤ pi01
  hpi11_nonneg : 0 ≤ pi11
  hsum : pi00 + pi10 + pi01 + pi11 = 1
  /-- Stationary rate balance for queue 2: `a₂ = p₂ ρ₂ - p₂ p₃ π₁₁`. -/
  hbal2 : P.a2 = P.p2 * (pi10 + pi11) - P.p2 * P.p3 * pi11
  /-- Stationary rate balance for queue 3: `a₃ = p₃ ρ₃ - p₂ p₃ π₁₁`. -/
  hbal3 : P.a3 = P.p3 * (pi01 + pi11) - P.p2 * P.p3 * pi11

namespace StationaryQuadrants

variable {P : Params3} (S : StationaryQuadrants P)

def rho2 : ℝ := S.pi10 + S.pi11
def rho3 : ℝ := S.pi01 + S.pi11
def xColl : ℝ := P.p2 * P.p3 * S.pi11
def covI2I3 : ℝ := S.pi11 - S.rho2 * S.rho3
def mu1 : ℝ := P.p1 * (S.pi00 + (1 - P.p2) * S.pi10 + (1 - P.p3) * S.pi01
  + (1 - P.p2) * (1 - P.p3) * S.pi11)

end StationaryQuadrants

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
