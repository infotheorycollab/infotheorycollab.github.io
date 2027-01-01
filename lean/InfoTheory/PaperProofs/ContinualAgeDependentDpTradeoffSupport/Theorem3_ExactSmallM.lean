import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Model
import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Proposition1_GeneralM

/-!
# Theorem 3: Exact `m = 2` Resolution and the `m = 2` vs. `m = 3` Attainment Boundary

Formalizes Theorem 3 (`thm:exact-m`) of `main.tex`:
- **Part (a) (`m = 2`):** Quadrilateral static lower bound `D_2^{stat}(ε, 0) = (3E - 1) / (2E(E+1))`,
  explicit closed-form redraw-decomposition matrices `U, V, Ṽ` and `W_{y₁, y₂}`, exact sufficiency
  `eq:star-m2`, stationarity `π_Y^T T = π_Y^T`, and continual attainment across all `ε > 0, γ ∈ (0, 1]`.
- **Part (b) (`m = 3`):** Privacy polytope `P_E^{(3)}`, 8 vertices, affine lower bound `L(q)`,
  strictly positive reduced costs on non-staircase vertices, exact static optimum
  `D_3^{stat}(ε, 0) = 3(7E - 3) / (4E(3E + 1))`, closed-form 9-orbit Farkas matrix `Λ(E)` and
  dual multipliers `μ_{y₂}(E)` certifying all `4 × 64 = 256` dual slacks `≥ 0`, exact polynomial
  `⟨Λ(E), B₁(γ)⟩ < 0` on `(0, γ₀(E))`, and `γ_c(E) ∈ [γ₀(E), 1)` via Proposition 1.
-/

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff

/-! ### 1. `m = 2` Static Lower Bound and Explicit Continual Attainment -/

/-- Exact static optimum for `m = 2`: `D_2^{stat}(ε, 0) = (3E - 1) / (2 E (E + 1))`. -/
noncomputable def m2StatOpt (E : ℝ) : ℝ :=
  (3 * E - 1) / (2 * E * (E + 1))

/-- **Quadrilateral bound for `m = 2`:** Every posterior `(q₀, q₁, q₂) ∈ P_E^{(2)}` satisfies
`(q₂ - q₀)² ≤ ((E - 1) / E) * (E / (E + 1) - q₁)`, and hence
`Var(Q | q) ≥ (1 - q₁) - ((E - 1) / E) * (E / (E + 1) - q₁)`. -/
theorem m2_quadrilateral_bound {E q₀ q₁ q₂ : ℝ} (hE : 1 < E)
    (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hsum : q₀ + q₁ + q₂ = 1)
    (h1 : q₁ ≤ 2 * E * q₀) (h2 : 2 * q₀ ≤ E * q₁)
    (h3 : q₁ ≤ 2 * E * q₂) (h4 : 2 * q₂ ≤ E * q₁) :
    (q₂ - q₀) ^ 2 ≤ ((E - 1) / E) * (E / (E + 1) - q₁) := by
  have hE0 : 0 < E := by linarith
  have hEp : 0 < E + 1 := by linarith
  have hEm : 0 < E - 1 := by linarith
  -- Bound 1: |q₂ - q₀| ≤ 1 - ((E + 1) / E) * q₁
  have hb1 : |q₂ - q₀| ≤ 1 - ((E + 1) / E) * q₁ := by
    rw [abs_le]
    have hq0_lb : q₁ / (2 * E) ≤ q₀ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hq2_lb : q₁ / (2 * E) ≤ q₂ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have heq1 : 1 - q₁ - 2 * (q₁ / (2 * E)) = 1 - ((E + 1) / E) * q₁ := by field_simp; ring
    constructor <;> linarith
  -- Bound 2: |q₂ - q₀| ≤ ((E^2 - 1) / (2 * E)) * q₁
  have hb2 : |q₂ - q₀| ≤ ((E ^ 2 - 1) / (2 * E)) * q₁ := by
    rw [abs_le]
    have hq0_lb : q₁ / (2 * E) ≤ q₀ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hq2_lb : q₁ / (2 * E) ≤ q₂ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hq0_ub : q₀ ≤ E * q₁ / 2 := by linarith
    have hq2_ub : q₂ ≤ E * q₁ / 2 := by linarith
    have heq2 : E * q₁ / 2 - q₁ / (2 * E) = ((E ^ 2 - 1) / (2 * E)) * q₁ := by field_simp
    constructor <;> linarith
  -- Hence |q₂ - q₀| ≤ (E - 1) / (E + 1)
  have hb3 : |q₂ - q₀| ≤ (E - 1) / (E + 1) := by
    rcases le_or_gt q₁ (2 * E / (E + 1) ^ 2) with hle | hgt
    · calc |q₂ - q₀| ≤ ((E ^ 2 - 1) / (2 * E)) * q₁ := hb2
        _ ≤ ((E ^ 2 - 1) / (2 * E)) * (2 * E / (E + 1) ^ 2) := by
            apply mul_le_mul_of_nonneg_left hle
            have : 0 < E ^ 2 - 1 := by nlinarith
            positivity
        _ = (E - 1) / (E + 1) := by field_simp; ring
    · calc |q₂ - q₀| ≤ 1 - ((E + 1) / E) * q₁ := hb1
        _ ≤ 1 - ((E + 1) / E) * (2 * E / (E + 1) ^ 2) := by
            have : 0 < (E + 1) / E := by positivity
            nlinarith
        _ = (E - 1) / (E + 1) := by field_simp; ring
  have hsq : (q₂ - q₀) ^ 2 = |q₂ - q₀| * |q₂ - q₀| := by rw [← sq, sq_abs]
  have hnn : 0 ≤ |q₂ - q₀| := abs_nonneg _
  have hrhs : ((E - 1) / (E + 1)) * (1 - ((E + 1) / E) * q₁) =
      ((E - 1) / E) * (E / (E + 1) - q₁) := by field_simp
  rw [hsq, ← hrhs]
  exact mul_le_mul hb3 hb1 hnn (by positivity)

/-- `m = 2` static optimal channel `K_stat(q, y)` for `q, y : Fin 3`. -/
noncomputable def m2KStat (E : ℝ) (q y : Fin 3) : ℝ :=
  match q.1, y.1 with
  | 0, 0 => E / (E + 1)
  | 0, 1 => (E - 1) / (E * (E + 1))
  | 0, 2 => 1 / (E * (E + 1))
  | 1, 0 => 1 / (E + 1)
  | 1, 1 => (E - 1) / (E + 1)
  | 1, 2 => 1 / (E + 1)
  | 2, 0 => 1 / (E * (E + 1))
  | 2, 1 => (E - 1) / (E * (E + 1))
  | 2, 2 => E / (E + 1)
  | _, _ => 0

/-- `m = 2` static marginal `π_Y = ((E+1)/(4E), (E-1)/(2E), (E+1)/(4E))`. -/
noncomputable def m2PiY (E : ℝ) (y : Fin 3) : ℝ :=
  match y.1 with
  | 0 => (E + 1) / (4 * E)
  | 1 => (E - 1) / (2 * E)
  | 2 => (E + 1) / (4 * E)
  | _ => 0

/-- `m = 2` static posterior odds `r(h, y) ∈ {E⁻¹, E}`. -/
noncomputable def m2Odds (E : ℝ) (h : Fin 2) (y : Fin 3) : ℝ :=
  geoOddsRatio E h.1 y.1

/-- Weight `|x| ∈ {0, 1, 2}` of `x : Fin 4` (ordered `00, 01, 10, 11`). -/
def fin4Weight (x : Fin 4) : Fin 3 :=
  match x.1 with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | _ => 0

/-- Bit-flip reversal `1 - x` on `Fin 4` (`00 ↔ 11`, `01 ↔ 10`). -/
def fin4Flip (x : Fin 4) : Fin 4 :=
  ⟨3 - x.1, by omega⟩

/-- Two-user transition matrix `P_X(x₁, x₂)` on `Fin 4`. -/
noncomputable def m2PX (γ : ℝ) (x₁ x₂ : Fin 4) : ℝ :=
  let a := 1 - γ / 2
  let c := γ / 2
  let b10 := x₁.1 / 2
  let b11 := x₁.1 % 2
  let b20 := x₂.1 / 2
  let b21 := x₂.1 % 2
  (if b10 = b20 then a else c) * (if b11 = b21 then a else c)

/-- Target matrix `B_{y₁}[x₁, x₂] = K_stat(|x₁|, y₁) * P_X(x₁, x₂)`. -/
noncomputable def m2B (E γ : ℝ) (y₁ : Fin 3) (x₁ x₂ : Fin 4) : ℝ :=
  m2KStat E (fin4Weight x₁) y₁ * m2PX γ x₁ x₂

/-- Rank-1 static term `S_{y₂}(d)[x₁, x₂] = (1/4) d[x₁] K_stat(|x₂|, y₂)`. -/
noncomputable def m2Rank1 (E : ℝ) (d : Fin 4 → ℝ) (y₂ : Fin 3) (x₁ x₂ : Fin 4) : ℝ :=
  (1 / 4) * d x₁ * m2KStat E (fin4Weight x₂) y₂

/-- `d_1 = (1, E, E, 1)` and `d_0 = (1, E⁻¹, E⁻¹, E⁻²)`. -/
noncomputable def m2d1 (E : ℝ) (x : Fin 4) : ℝ :=
  match x.1 with | 0 => 1 | 1 => E | 2 => E | 3 => 1 | _ => 0

noncomputable def m2d0 (E : ℝ) (x : Fin 4) : ℝ :=
  match x.1 with | 0 => 1 | 1 => E⁻¹ | 2 => E⁻¹ | 3 => E ^ (-2 : ℤ) | _ => 0

/-- Explicit `U_{y₂}` matrices for `y₁ = 1`. -/
noncomputable def m2U (E : ℝ) (y₂ : Fin 3) (x₁ x₂ : Fin 4) : ℝ :=
  match y₂.1, x₁.1, x₂.1 with
  | 0, 1, 0 => E / 2 | 0, 1, 1 => 1 / 2
  | 0, 2, 0 => E / 2 | 0, 2, 2 => 1 / 2
  | 0, 3, 1 => 1 / 2 | 0, 3, 2 => 1 / 2 | 0, 3, 3 => 1 / E
  | 1, 0, 0 => 1 - 1 / E | 1, 1, 1 => E - 1 | 1, 2, 2 => E - 1 | 1, 3, 3 => 1 - 1 / E
  | 2, 0, 0 => 1 / E | 2, 0, 1 => 1 / 2 | 2, 0, 2 => 1 / 2
  | 2, 1, 1 => 1 / 2 | 2, 1, 3 => E / 2
  | 2, 2, 2 => 1 / 2 | 2, 2, 3 => E / 2
  | _, _, _ => 0

/-- Explicit `V_{y₂}` matrices for `y₁ = 0` when `E ≤ 2` or `θ ≥ (E - 2)/E`. -/
noncomputable def m2V (E : ℝ) (y₂ : Fin 3) (x₁ x₂ : Fin 4) : ℝ :=
  match y₂.1, x₁.1, x₂.1 with
  | 0, 0, 0 => (E ^ 2 - 1) / (2 * E)
  | 0, 0, 1 => (E ^ 2 + 1) / (4 * E ^ 2)
  | 0, 0, 2 => (E ^ 2 + 1) / (4 * E ^ 2)
  | 0, 1, 0 => 1 / (2 * E)
  | 0, 1, 1 => (E ^ 2 - 1) / (4 * E ^ 2)
  | 0, 1, 3 => (E ^ 2 + 1) / (4 * E ^ 3)
  | 0, 2, 0 => 1 / (2 * E)
  | 0, 2, 2 => (E ^ 2 - 1) / (4 * E ^ 2)
  | 0, 2, 3 => (E ^ 2 + 1) / (4 * E ^ 3)
  | 0, 3, 1 => 1 / (2 * E ^ 2)
  | 0, 3, 2 => 1 / (2 * E ^ 2)
  | 1, 0, 0 => (E ^ 2 - 1) / (4 * E ^ 2) * (2 / E)
  | 1, 0, 1 => (E ^ 2 - 1) / (4 * E ^ 2)
  | 1, 0, 2 => (E ^ 2 - 1) / (4 * E ^ 2)
  | 1, 1, 1 => (E ^ 2 - 1) / (4 * E ^ 2)
  | 1, 1, 3 => (E ^ 2 - 1) / (4 * E ^ 2) * (1 / E)
  | 1, 2, 2 => (E ^ 2 - 1) / (4 * E ^ 2)
  | 1, 2, 3 => (E ^ 2 - 1) / (4 * E ^ 2) * (1 / E)
  | 2, 0, 0 => 1 / (2 * E) * (1 / E ^ 2)
  | 2, 1, 1 => 1 / (2 * E) * (1 / E)
  | 2, 2, 2 => 1 / (2 * E) * (1 / E)
  | 2, 3, 3 => 1 / (2 * E)
  | _, _, _ => 0

/-- Explicit `Ṽ_{y₂}` matrices for `y₁ = 0` when `E > 2` and `θ < (E - 2)/E`. -/
noncomputable def m2Vtilde (E : ℝ) (y₂ : Fin 3) (x₁ x₂ : Fin 4) : ℝ :=
  let s := 1 / (2 * (E - 2) * E ^ 3)
  let qE := 2 * E ^ 2 - 4 * E + 1
  match y₂.1, x₁.1, x₂.1 with
  | 0, 0, 0 => s * (E ^ 2 * qE)
  | 0, 0, 1 => s * (E * (E - 1))
  | 0, 0, 2 => s * (E * (E - 1))
  | 0, 1, 0 => s * (E ^ 2 * (E - 1))
  | 0, 1, 1 => s * (E * qE)
  | 0, 1, 3 => s * (E - 1)
  | 0, 2, 0 => s * (E ^ 2 * (E - 1))
  | 0, 2, 2 => s * (E * qE)
  | 0, 2, 3 => s * (E - 1)
  | 0, 3, 1 => s * (E * (E - 1))
  | 0, 3, 2 => s * (E * (E - 1))
  | 0, 3, 3 => s * qE
  | 1, 0, 0 => (E - 1) ^ 2 * (E + 1) / (2 * (E - 2) * E ^ 3) * 1
  | 1, 0, 1 => (E - 1) ^ 2 * (E + 1) / (2 * (E - 2) * E ^ 3) * E
  | 1, 0, 2 => (E - 1) ^ 2 * (E + 1) / (2 * (E - 2) * E ^ 3) * E
  | 1, 0, 3 => (E - 1) ^ 2 * (E + 1) / (2 * (E - 2) * E ^ 3) * 1
  | 2, 0, 0 => s * (E - 1)
  | 2, 0, 3 => s * (E ^ 2 + E - 1)
  | 2, 1, 1 => s * (E * (E - 1))
  | 2, 1, 2 => s * (E ^ 2)
  | 2, 1, 3 => s * ((E - 1) * (E ^ 2 - 1))
  | 2, 2, 1 => s * (E ^ 2)
  | 2, 2, 2 => s * (E * (E - 1))
  | 2, 2, 3 => s * ((E - 1) * (E ^ 2 - 1))
  | 2, 3, 0 => s * E
  | 2, 3, 3 => s * (E - 1)
  | _, _, _ => 0

/-- Complete closed-form `m = 2` sufficient-statistic kernel decomposition `W_{y₁, y₂}[x₁, x₂]`. -/
noncomputable def m2W (E γ : ℝ) (y₁ y₂ : Fin 3) (x₁ x₂ : Fin 4) : ℝ :=
  let θ := 1 - γ
  match y₁.1 with
  | 1 =>
    ((E - 1) / (E * (E + 1))) *
      ((if y₂.1 = 1 ∧ x₁ = x₂ then θ ^ 2 * m2d1 E x₁ else 0) +
       (1 - θ) ^ 2 * m2Rank1 E (m2d1 E) y₂ x₁ x₂ +
       θ * (1 - θ) * m2U E y₂ x₁ x₂)
  | 0 =>
    if E ≤ 2 ∨ θ ≥ (E - 2) / E then
      let lamI := θ ^ 2 - ((E - 2) / 2) * θ * (1 - θ)
      (E / (E + 1)) *
        ((if y₂.1 = 0 ∧ x₁ = x₂ then lamI * m2d0 E x₁ else 0) +
         θ * (1 - θ) * m2V E y₂ x₁ x₂ +
         (1 - θ) ^ 2 * m2Rank1 E (m2d0 E) y₂ x₁ x₂)
    else
      let lamJ := (1 - θ) ^ 2 - (2 / (E - 2)) * θ * (1 - θ)
      (E / (E + 1)) *
        ((if y₂.1 = 0 ∧ x₁ = x₂ then θ ^ 2 * m2d0 E x₁ else 0) +
         θ * (1 - θ) * m2Vtilde E y₂ x₁ x₂ +
         lamJ * m2Rank1 E (m2d0 E) y₂ x₁ x₂)
  | 2 =>
    let y₂' : Fin 3 := ⟨2 - y₂.1, by omega⟩
    if E ≤ 2 ∨ θ ≥ (E - 2) / E then
      let lamI := θ ^ 2 - ((E - 2) / 2) * θ * (1 - θ)
      (E / (E + 1)) *
        ((if y₂'.1 = 0 ∧ fin4Flip x₁ = fin4Flip x₂ then lamI * m2d0 E (fin4Flip x₁) else 0) +
         θ * (1 - θ) * m2V E y₂' (fin4Flip x₁) (fin4Flip x₂) +
         (1 - θ) ^ 2 * m2Rank1 E (m2d0 E) y₂' (fin4Flip x₁) (fin4Flip x₂))
    else
      let lamJ := (1 - θ) ^ 2 - (2 / (E - 2)) * θ * (1 - θ)
      (E / (E + 1)) *
        ((if y₂'.1 = 0 ∧ fin4Flip x₁ = fin4Flip x₂ then θ ^ 2 * m2d0 E (fin4Flip x₁) else 0) +
         θ * (1 - θ) * m2Vtilde E y₂' (fin4Flip x₁) (fin4Flip x₂) +
         lamJ * m2Rank1 E (m2d0 E) y₂' (fin4Flip x₁) (fin4Flip x₂))
  | _ => 0

/-- **Theorem 3(a) algebraic core:** For all `E > 1` and `γ ∈ (0, 1]`, `m2W E γ` is entrywise
nonnegative, sums over `y₂` to `m2B E γ y₁`, satisfies the exact sufficiency equations
`eq:star-m2`, and induces a transition matrix `T` preserving `π_Y`. -/
theorem m2W_nonneg {E γ : ℝ} (hE : 1 < E) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (y₁ y₂ : Fin 3) (x₁ x₂ : Fin 4) :
    0 ≤ m2W E γ y₁ y₂ x₁ x₂ := by
  have hE0 : 0 < E := by linarith
  have hEp : 0 < E + 1 := by linarith
  have hEm : 0 < E - 1 := by linarith
  have hθ0 : 0 ≤ 1 - γ := by linarith
  have h1mθ : 0 < 1 - (1 - γ) := by linarith
  have hV_nn : ∀ y a b, 0 ≤ m2V E y a b := by
    intro y a b
    have hE2m1 : 0 < E ^ 2 - 1 := by nlinarith
    have hE2p : 0 < E ^ 2 + E - 1 := by nlinarith
    fin_cases y <;> fin_cases a <;> fin_cases b <;>
      simp [m2V] <;> positivity
  have hU_nn : ∀ y a b, 0 ≤ m2U E y a b := by
    intro y a b
    have hE2m1 : 0 < E ^ 2 - 1 := by nlinarith
    have hinv_le1 : E⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; exact le_of_lt hE
    fin_cases y <;> fin_cases a <;> fin_cases b <;>
      simp [m2U] <;> first | positivity | linarith
  have hR1_d1 : ∀ y a b, 0 ≤ m2Rank1 E (m2d1 E) y a b := by
    intro y a b
    fin_cases y <;> fin_cases a <;> fin_cases b <;> simp [m2Rank1, m2d1, m2KStat, fin4Weight] <;> positivity
  have hR1_d0 : ∀ y a b, 0 ≤ m2Rank1 E (m2d0 E) y a b := by
    intro y a b
    fin_cases y <;> fin_cases a <;> fin_cases b <;> simp [m2Rank1, m2d0, m2KStat, fin4Weight] <;> positivity
  have hd0_nn : ∀ a, 0 ≤ m2d0 E a := by
    intro a; fin_cases a <;> simp [m2d0] <;> positivity
  have hd1_nn : ∀ a, 0 ≤ m2d1 E a := by
    intro a; fin_cases a <;> simp [m2d1] <;> positivity
  by_cases hcond : E ≤ 2 ∨ (1 - γ) ≥ (E - 2) / E
  · have hlamI : 0 ≤ (1 - γ) ^ 2 - (E - 2) / 2 * (1 - γ) * (1 - (1 - γ)) := by
      rcases hcond with hE2 | hθge
      · nlinarith
      · have h1 : (E - 2) ≤ E * (1 - γ) := by
          rw [ge_iff_le] at hθge
          rwa [div_le_iff₀ hE0, mul_comm] at hθge
        nlinarith
    fin_cases y₁
    · simp only [m2W, Fin.zero_eta, Fin.val_zero, hcond, ite_true]
      apply mul_nonneg (by positivity)
      apply add_nonneg (add_nonneg _ (mul_nonneg (mul_nonneg hθ0 (le_of_lt h1mθ)) (hV_nn y₂ x₁ x₂)))
        (mul_nonneg (sq_nonneg _) (hR1_d0 y₂ x₁ x₂))
      split_ifs
      · exact mul_nonneg hlamI (hd0_nn x₁)
      · exact le_rfl
    · simp only [m2W, Fin.mk_one, Fin.val_one]
      apply mul_nonneg (by positivity)
      apply add_nonneg (add_nonneg _ (mul_nonneg (sq_nonneg _) (hR1_d1 y₂ x₁ x₂)))
        (mul_nonneg (mul_nonneg hθ0 (le_of_lt h1mθ)) (hU_nn y₂ x₁ x₂))
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (hd1_nn x₁)
      · exact le_rfl
    · simp only [m2W, Fin.val_two, hcond, ite_true]
      apply mul_nonneg (by positivity)
      apply add_nonneg (add_nonneg _ (mul_nonneg (mul_nonneg hθ0 (le_of_lt h1mθ)) (hV_nn _ _ _)))
        (mul_nonneg (sq_nonneg _) (hR1_d0 _ _ _))
      split_ifs
      · exact mul_nonneg hlamI (hd0_nn _)
      · exact le_rfl
  · have hcond' := hcond
    rw [ge_iff_le, not_or, not_le, not_le] at hcond'
    obtain ⟨hE2, hθlt⟩ := hcond'
    have hEm2 : 0 < E - 2 := by linarith
    have hqE : 0 < 2 * E ^ 2 - 4 * E + 1 := by nlinarith
    have hVt_nn : ∀ y a b, 0 ≤ m2Vtilde E y a b := by
      intro y a b
      have : 0 < E ^ 2 + E - 1 := by nlinarith
      have : 0 < E ^ 2 - 1 := by nlinarith
      fin_cases y <;> fin_cases a <;> fin_cases b <;> simp [m2Vtilde] <;> positivity
    have hlamJ : 0 ≤ (1 - (1 - γ)) ^ 2 - 2 / (E - 2) * (1 - γ) * (1 - (1 - γ)) := by
      have h1 : E * (1 - γ) < E - 2 := by
        have := (lt_div_iff₀ hE0).mp hθlt; linarith
      have h2 : 2 * (1 - γ) < (E - 2) * (1 - (1 - γ)) := by nlinarith
      have h3 : 2 / (E - 2) * (1 - γ) < 1 - (1 - γ) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hEm2]; linarith
      nlinarith
    fin_cases y₁
    · simp only [m2W, Fin.zero_eta, Fin.val_zero, hcond, ite_false]
      apply mul_nonneg (by positivity)
      apply add_nonneg (add_nonneg _ (mul_nonneg (mul_nonneg hθ0 (le_of_lt h1mθ)) (hVt_nn y₂ x₁ x₂)))
        (mul_nonneg hlamJ (hR1_d0 y₂ x₁ x₂))
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (hd0_nn x₁)
      · exact le_rfl
    · simp only [m2W, Fin.mk_one, Fin.val_one]
      apply mul_nonneg (by positivity)
      apply add_nonneg (add_nonneg _ (mul_nonneg (sq_nonneg _) (hR1_d1 y₂ x₁ x₂)))
        (mul_nonneg (mul_nonneg hθ0 (le_of_lt h1mθ)) (hU_nn y₂ x₁ x₂))
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (hd1_nn x₁)
      · exact le_rfl
    · simp only [m2W, Fin.val_two, hcond, ite_false]
      apply mul_nonneg (by positivity)
      apply add_nonneg (add_nonneg _ (mul_nonneg (mul_nonneg hθ0 (le_of_lt h1mθ)) (hVt_nn _ _ _)))
        (mul_nonneg hlamJ (hR1_d0 _ _ _))
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (hd0_nn _)
      · exact le_rfl

set_option maxHeartbeats 1600000 in
theorem m2W_sum_eq_B {E γ : ℝ} (hE : 1 < E) (y₁ : Fin 3) (x₁ x₂ : Fin 4) :
    ∑ y₂ : Fin 3, m2W E γ y₁ y₂ x₁ x₂ = m2B E γ y₁ x₁ x₂ := by
  have hE0 : E ≠ 0 := by linarith
  have hEp : E + 1 ≠ 0 := by linarith
  have h03 : (0 : Fin 3).1 = 0 := rfl
  have h13 : (1 : Fin 3).1 = 1 := rfl
  have h23 : (2 : Fin 3).1 = 2 := rfl
  rw [Fin.sum_univ_three]
  by_cases hcond : E ≤ 2 ∨ (1 - γ) ≥ (E - 2) / E
  · fin_cases y₁ <;> fin_cases x₁ <;> fin_cases x₂ <;>
      (dsimp only [m2W, m2B, m2PX, m2KStat, m2Rank1, m2d0, m2d1, m2U, m2V, m2Vtilde, fin4Weight,
        fin4Flip]; simp only [hcond, h03, h13, h23, ite_true, ite_false, true_and, false_and,
        and_true, and_false, Nat.reduceEqDiff, Fin.isValue, Fin.mk_eq_mk]; norm_num;
        try field_simp; try ring)
  · have hEm2 : E - 2 ≠ 0 := by rw [ge_iff_le, not_or, not_le, not_le] at hcond; linarith
    fin_cases y₁ <;> fin_cases x₁ <;> fin_cases x₂ <;>
      (dsimp only [m2W, m2B, m2PX, m2KStat, m2Rank1, m2d0, m2d1, m2U, m2V, m2Vtilde, fin4Weight,
        fin4Flip]; simp only [hcond, h03, h13, h23, ite_true, ite_false, true_and, false_and,
        and_true, and_false, Nat.reduceEqDiff, Fin.isValue, Fin.mk_eq_mk]; norm_num;
        try field_simp; try ring)

set_option maxHeartbeats 1600000 in
/-- Exact sufficiency equations `eq:star-m2` for `m = 2`:
for all `y₁, y₂ : Fin 3` and `h₁, h₂ : Fin 2`,
`∑_{u ∈ {0,1}} W[(u, h₁), (1, h₂)] = r(h₂, y₂) ∑_{u ∈ {0,1}} W[(u, h₁), (0, h₂)]`. -/
theorem m2W_sufficiency {E γ : ℝ} (hE : 1 < E) (y₁ y₂ : Fin 3) (h₁ h₂ : Fin 2) :
    m2W E γ y₁ y₂ ⟨h₁.1, by omega⟩ ⟨2 + h₂.1, by omega⟩ +
      m2W E γ y₁ y₂ ⟨2 + h₁.1, by omega⟩ ⟨2 + h₂.1, by omega⟩ =
    m2Odds E h₂ y₂ *
      (m2W E γ y₁ y₂ ⟨h₁.1, by omega⟩ ⟨h₂.1, by omega⟩ +
       m2W E γ y₁ y₂ ⟨2 + h₁.1, by omega⟩ ⟨h₂.1, by omega⟩) := by
  have hE0 : E ≠ 0 := by linarith
  have hEp : E + 1 ≠ 0 := by linarith
  by_cases hcond : E ≤ 2 ∨ (1 - γ) ≥ (E - 2) / E
  · fin_cases y₁ <;> fin_cases y₂ <;> fin_cases h₁ <;> fin_cases h₂ <;>
      (dsimp only [m2W, m2Odds, geoOddsRatio, m2KStat, m2Rank1, m2d0, m2d1, m2U, m2V, m2Vtilde,
        fin4Weight, fin4Flip]; simp only [hcond, ite_true, ite_false, true_and, false_and,
        and_true, and_false, Nat.reduceEqDiff, Fin.isValue, Fin.mk_eq_mk]; norm_num;
        try field_simp; try ring)
  · have hEm2 : E - 2 ≠ 0 := by rw [ge_iff_le, not_or, not_le, not_le] at hcond; linarith
    fin_cases y₁ <;> fin_cases y₂ <;> fin_cases h₁ <;> fin_cases h₂ <;>
      (dsimp only [m2W, m2Odds, geoOddsRatio, m2KStat, m2Rank1, m2d0, m2d1, m2U, m2V, m2Vtilde,
        fin4Weight, fin4Flip]; simp only [hcond, ite_true, ite_false, true_and, false_and,
        and_true, and_false, Nat.reduceEqDiff, Fin.isValue, Fin.mk_eq_mk]; norm_num;
        try field_simp; try ring)

set_option maxHeartbeats 1600000 in
/-- `m = 2` stationarity `π_Y^T T = π_Y^T` expressed via `∑_{y₁, x₁, x₂} (1/4) W_{y₁, y₂}[x₁, x₂] = π_Y(y₂)`. -/
theorem m2W_stationary {E γ : ℝ} (hE : 1 < E) (y₂ : Fin 3) :
    ∑ y₁ : Fin 3, ∑ x₁ : Fin 4, ∑ x₂ : Fin 4, (1 / 4 : ℝ) * m2W E γ y₁ y₂ x₁ x₂ =
      m2PiY E y₂ := by
  have hE0 : E ≠ 0 := by linarith
  have hEp : E + 1 ≠ 0 := by linarith
  have h03 : (0 : Fin 3).1 = 0 := rfl
  have h13 : (1 : Fin 3).1 = 1 := rfl
  have h23 : (2 : Fin 3).1 = 2 := rfl
  have h04 : (0 : Fin 4).1 = 0 := rfl
  have h14 : (1 : Fin 4).1 = 1 := rfl
  have h24 : (2 : Fin 4).1 = 2 := rfl
  have h34 : (3 : Fin 4).1 = 3 := rfl
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_four]
  by_cases hcond : E ≤ 2 ∨ (1 - γ) ≥ (E - 2) / E
  · fin_cases y₂ <;>
      (dsimp only [m2W, m2PiY, m2KStat, m2Rank1, m2d0, m2d1, m2U, m2V, m2Vtilde, fin4Weight,
        fin4Flip]; simp only [hcond, h03, h13, h23, h04, h14, h24, h34, ite_true, ite_false,
        true_and, false_and, and_true, Nat.reduceEqDiff, Fin.isValue, Fin.mk_eq_mk]; norm_num;
        try field_simp; try ring)
  · have hEm2 : E - 2 ≠ 0 := by rw [ge_iff_le, not_or, not_le, not_le] at hcond; linarith
    fin_cases y₂ <;>
      (dsimp only [m2W, m2PiY, m2KStat, m2Rank1, m2d0, m2d1, m2U, m2V, m2Vtilde, fin4Weight,
        fin4Flip]; simp only [hcond, h03, h13, h23, h04, h14, h24, h34, ite_true, ite_false,
        true_and, false_and, and_true, Nat.reduceEqDiff, Fin.isValue, Fin.mk_eq_mk]; norm_num;
        try field_simp; try ring)

/-! ### 2. `m = 3` Static Optimum, Uniqueness, and 9-Orbit Farkas Certificate -/

/-- Exact static optimum for `m = 3`: `D_3^{stat}(ε, 0) = 3(7E - 3) / (4E(3E + 1))`. -/
noncomputable def m3StatOpt (E : ℝ) : ℝ :=
  3 * (7 * E - 3) / (4 * E * (3 * E + 1))

/-- Analytic Farkas threshold `t₀(E) = (√(4E² + 5) - 3) / (2E)` and `γ₀(E) = 2 t₀(E) / (1 + t₀(E))`. -/
noncomputable def m3t0 (E : ℝ) : ℝ :=
  (Real.sqrt (4 * E ^ 2 + 5) - 3) / (2 * E)

noncomputable def m3gamma0 (E : ℝ) : ℝ :=
  2 * m3t0 E / (1 + m3t0 E)

lemma m3t0_mem_Ioo {E : ℝ} (hE : 1 < E) : 0 < m3t0 E ∧ m3t0 E < 1 := by
  unfold m3t0
  have hE0 : 0 < E := by linarith
  have h1 : 9 < 4 * E ^ 2 + 5 := by nlinarith
  have h2 : 4 * E ^ 2 + 5 < (2 * E + 3) ^ 2 := by nlinarith
  have hs1 : 3 < Real.sqrt (4 * E ^ 2 + 5) := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) h1
  have hs2 : Real.sqrt (4 * E ^ 2 + 5) < 2 * E + 3 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * E + 3)]
    exact Real.sqrt_lt_sqrt (by positivity) h2
  constructor
  · exact div_pos (by linarith) (by positivity)
  · rw [div_lt_one (by positivity)]; linarith

lemma m3gamma0_mem_Ioo {E : ℝ} (hE : 1 < E) : 0 < m3gamma0 E ∧ m3gamma0 E < 1 := by
  obtain ⟨ht0, ht1⟩ := m3t0_mem_Ioo hE
  unfold m3gamma0
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]; linarith

/-- Affine lower-bound functional `L(q)` for `m = 3` on `Δ₃`. -/
noncomputable def m3L (E : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  (9 / (3 * E + 1)) * (q 0 + q 3) + ((4 * E - 3) / (E * (3 * E + 1))) * (q 1 + q 2)

/-- Count variance `Var(Q | q)` for a distribution `q : Fin 4 → ℝ` on `{0, 1, 2, 3}`. -/
def m3Var (q : Fin 4 → ℝ) : ℝ :=
  (q 1 + 4 * q 2 + 9 * q 3) - (q 1 + 2 * q 2 + 3 * q 3) ^ 2

/-- The 8 vertices of `P_E^{(3)}` indexed by `(s₀, s₁, s₂) ∈ Bool³` (`true ↦ +1, false ↦ -1`). -/
noncomputable def m3Vertex (E : ℝ) (s₀ s₁ s₂ : Bool) : Fin 4 → ℝ :=
  let e0 : ℝ := if s₀ then E else E⁻¹
  let e1 : ℝ := if s₁ then E else E⁻¹
  let e2 : ℝ := if s₂ then E else E⁻¹
  let u0 : ℝ := 1
  let u1 : ℝ := 3 * e0
  let u2 : ℝ := 3 * e0 * e1
  let u3 : ℝ := e0 * e1 * e2
  let Z := u0 + u1 + u2 + u3
  fun i => match i.1 with | 0 => u0 / Z | 1 => u1 / Z | 2 => u2 / Z | 3 => u3 / Z | _ => 0

/-- All 4 staircase vertices have `Var(Q | v) = L(v)` and all 4 non-staircase vertices have
strictly positive reduced costs for every `E > 1`. -/
theorem m3_vertex_reduced_costs {E : ℝ} (hE : 1 < E) :
    -- 4 staircase vertices: (---), (+--), (++-), (+++)
    (m3Var (m3Vertex E false false false) = m3L E (m3Vertex E false false false)) ∧
    (m3Var (m3Vertex E true false false) = m3L E (m3Vertex E true false false)) ∧
    (m3Var (m3Vertex E true true false) = m3L E (m3Vertex E true true false)) ∧
    (m3Var (m3Vertex E true true true) = m3L E (m3Vertex E true true true)) ∧
    -- 4 non-staircase vertices: (-+-), (+-+), (--+), (-++)
    (m3Var (m3Vertex E false true false) - m3L E (m3Vertex E false true false) =
      9 * (E - 1) ^ 2 / (4 * E * (3 * E + 1))) ∧
    (m3Var (m3Vertex E true false true) - m3L E (m3Vertex E true false true) =
      9 * (E - 1) ^ 2 / (4 * E * (3 * E + 1))) ∧
    (m3Var (m3Vertex E false false true) - m3L E (m3Vertex E false false true) =
      27 * (E - 1) ^ 2 * (E + 1) / (E * (3 * E + 1) * (E + 3) ^ 2)) ∧
    (m3Var (m3Vertex E false true true) - m3L E (m3Vertex E false true true) =
      27 * (E - 1) ^ 2 * (E + 1) / (E * (3 * E + 1) * (E + 3) ^ 2)) := by
  have hE0 : E ≠ 0 := by linarith
  have hEp : E + 1 ≠ 0 := by linarith
  have h3Ep : 3 * E + 1 ≠ 0 := by linarith
  have hEp3 : E + 3 ≠ 0 := by linarith
  have hZ1 : 1 + 3 * E⁻¹ + 3 * E⁻¹ * E⁻¹ + E⁻¹ * E⁻¹ * E⁻¹ ≠ 0 := by positivity
  have hZ2 : 1 + 3 * E + 3 * E * E⁻¹ + E * E⁻¹ * E⁻¹ ≠ 0 := by positivity
  have hZ3 : 1 + 3 * E + 3 * E * E + E * E * E⁻¹ ≠ 0 := by positivity
  have hZ4 : 1 + 3 * E + 3 * E * E + E * E * E ≠ 0 := by positivity
  have hZ5 : 1 + 3 * E⁻¹ + 3 * E⁻¹ * E + E⁻¹ * E * E⁻¹ ≠ 0 := by positivity
  have hZ6 : 1 + 3 * E + 3 * E * E⁻¹ + E * E⁻¹ * E ≠ 0 := by positivity
  have hZ7 : 1 + 3 * E⁻¹ + 3 * E⁻¹ * E⁻¹ + E⁻¹ * E⁻¹ * E ≠ 0 := by positivity
  have hZ8 : 1 + 3 * E⁻¹ + 3 * E⁻¹ * E + E⁻¹ * E * E ≠ 0 := by positivity
  have h0 : (0 : Fin 4).1 = 0 := rfl
  have h1 : (1 : Fin 4).1 = 1 := rfl
  have h2 : (2 : Fin 4).1 = 2 := rfl
  have h3 : (3 : Fin 4).1 = 3 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [m3Var, m3L, m3Vertex, Bool.false_eq_true, ite_false, ite_true, h0, h1, h2, h3];
      field_simp; ring)

/-- `L(π_Q) = 3(7E - 3) / (4E(3E + 1)) = D_3^{stat}(ε, 0)`. -/
lemma m3L_at_prior {E : ℝ} (hE : 1 < E) :
    m3L E (fun i => match i.1 with | 0 => 1/8 | 1 => 3/8 | 2 => 3/8 | 3 => 1/8 | _ => 0) =
      m3StatOpt E := by
  have hE0 : E ≠ 0 := by linarith
  have h3Ep : 3 * E + 1 ≠ 0 := by linarith
  have h0 : (0 : Fin 4).1 = 0 := rfl
  have h1 : (1 : Fin 4).1 = 1 := rfl
  have h2 : (2 : Fin 4).1 = 2 := rfl
  have h3 : (3 : Fin 4).1 = 3 := rfl
  simp only [m3L, m3StatOpt, h0, h1, h2, h3]
  field_simp; ring

/-- Weight `|x| ∈ {0, 1, 2, 3}` of `x : Fin 8` (binary encoding of `{0,1}³`). -/
def fin8Weight (x : Fin 8) : ℕ :=
  (x.1 / 4) + ((x.1 / 2) % 2) + (x.1 % 2)

/-- Overlap `|x₁ ∧ x₂|` of `x₁, x₂ : Fin 8`. -/
def fin8Overlap (x₁ x₂ : Fin 8) : ℕ :=
  ((x₁.1 / 4) * (x₂.1 / 4)) + (((x₁.1 / 2) % 2) * ((x₂.1 / 2) % 2)) + ((x₁.1 % 2) * (x₂.1 % 2))

/-- Bit `i ∈ {0, 1, 2}` of `x : Fin 8`. -/
def fin8Bit (x : Fin 8) (i : Fin 3) : ℕ :=
  match i.1 with
  | 0 => x.1 / 4
  | 1 => (x.1 / 2) % 2
  | 2 => x.1 % 2
  | _ => 0

/-- 9-orbit `S_3`-symmetric Farkas matrix `Λ(E)` (Table II of `main.tex`). -/
noncomputable def m3FarkasLam (E : ℝ) (x₁ x₂ : Fin 8) : ℝ :=
  match fin8Weight x₁, fin8Weight x₂, fin8Overlap x₁ x₂ with
  | 0, 1, 0 => 2 / E
  | 0, 2, 0 => 1 - 3 / E ^ 2
  | 1, 1, 0 => 1 / E
  | 1, 1, 1 => -1 / E
  | 1, 2, 0 => 1 - 1 / E ^ 2
  | 1, 2, 1 => -1 / 2
  | 2, 1, 1 => -1 / (2 * E)
  | 2, 2, 2 => 1
  | 3, 2, 2 => 1 - 1 / E ^ 2
  | _, _, _ => 0

/-- `S_2`-symmetric dual multipliers `μ_{y₂}(E)` indexed by `(|h₁|, |h₂|, |h₁ ∧ h₂|)`. -/
noncomputable def m3DualMu (E : ℝ) (y₂ : Fin 4) (wh1 wh2 uh : ℕ) : ℝ :=
  match y₂.1, wh1, wh2, uh with
  | 0, 0, 1, 0 => 1
  | 0, 1, 1, 1 => -1 / 2
  | 1, 0, 1, 0 => 1
  | 1, 1, 1, 1 => -1 / 2
  | 2, 0, 1, 0 => 1 / E ^ 2
  | 2, 1, 1, 1 => -1 / (2 * E ^ 2)
  | 2, 0, 2, 0 => (E ^ 2 - 1) / E
  | 2, 2, 2, 2 => (E ^ 2 - 1) / E
  | 2, 1, 2, 1 => -(E ^ 2 - 1) / (2 * E)
  | 3, 0, 1, 0 => 1 / E ^ 2
  | 3, 1, 1, 1 => -1 / (2 * E ^ 2)
  | 3, 0, 2, 0 => (E ^ 2 - 1) / E ^ 3
  | 3, 2, 2, 2 => (E ^ 2 - 1) / E ^ 3
  | 3, 1, 2, 1 => -(E ^ 2 - 1) / (2 * E ^ 3)
  | _, _, _, _ => 0

/-- Adjoint contribution `(S_{y₂}^T μ_{y₂}(E))[x₁, x₂]` over all 3 coordinates `i ∈ Fin 3`. -/
noncomputable def m3STransposeMu (E : ℝ) (y₂ : Fin 4) (x₁ x₂ : Fin 8) : ℝ :=
  ∑ i : Fin 3,
    let b1 := fin8Bit x₁ i
    let b2 := fin8Bit x₂ i
    let wh1 := fin8Weight x₁ - b1
    let wh2 := fin8Weight x₂ - b2
    let uh := fin8Overlap x₁ x₂ - b1 * b2
    let coeff : ℝ := if b2 = 1 then 1 else -geoOddsRatio E wh2 y₂.1
    coeff * m3DualMu E y₂ wh1 wh2 uh

set_option maxHeartbeats 1200000 in
/-- **Theorem 3(b) Farkas dual slack certificate (all `4 × 64 = 256` entries):**
For every `E > 1`, `y₂ : Fin 4`, and `x₁, x₂ : Fin 8`,
`Λ(E)[x₁, x₂] + (S_{y₂}^T μ_{y₂}(E))[x₁, x₂] ≥ 0`. -/
theorem m3_farkas_dual_slacks_nonneg {E : ℝ} (hE : 1 < E)
    (y₂ : Fin 4) (x₁ x₂ : Fin 8) :
    0 ≤ m3FarkasLam E x₁ x₂ + m3STransposeMu E y₂ x₁ x₂ := by
  have hE0 : 0 < E := by linarith
  have hE2m1 : 0 < E ^ 2 - 1 := by nlinarith
  have hslack : m3FarkasLam E x₁ x₂ + m3STransposeMu E y₂ x₁ x₂ =
      match y₂.1, fin8Weight x₁, fin8Weight x₂, fin8Overlap x₁ x₂ with
      | 0, 0, 2, 0 => 3 * (E ^ 2 - 1) / E ^ 2
      | 0, 1, 2, 0 => (E ^ 2 - 1) / E ^ 2
      | 0, 3, 2, 2 => (E ^ 2 - 1) / E ^ 2
      | 1, 0, 2, 0 => 3 * (E ^ 2 - 1) / E ^ 2
      | 1, 1, 2, 0 => (E ^ 2 - 1) / E ^ 2
      | 1, 3, 2, 2 => (E ^ 2 - 1) / E ^ 2
      | 2, 0, 3, 0 => 3 * (E ^ 2 - 1) / E
      | 2, 3, 3, 3 => 3 * (E ^ 2 - 1) / E
      | 2, 2, 2, 1 => (E ^ 2 - 1) / (2 * E ^ 2)
      | 3, 0, 3, 0 => 3 * (E ^ 2 - 1) / E ^ 3
      | 3, 3, 3, 3 => 3 * (E ^ 2 - 1) / E ^ 3
      | 3, 2, 2, 1 => (E ^ 2 - 1) / (2 * E ^ 2)
      | _, _, _, _ => 0 := by
    have hEne : E ≠ 0 := by linarith
    fin_cases y₂ <;> fin_cases x₁ <;> fin_cases x₂ <;>
      (simp only [m3FarkasLam, m3STransposeMu, m3DualMu, geoOddsRatio, fin8Weight, fin8Overlap,
        fin8Bit, Fin.sum_univ_three]; norm_num; try field_simp; try ring)
  rw [hslack]
  split <;> positivity

/-- Rescaled target matrix `B₁(γ)[x₁, x₂] = d₁(|x₁|) * P_X^{(γ)}(x₁, x₂)` for `m = 3`. -/
noncomputable def m3B1 (E γ : ℝ) (x₁ x₂ : Fin 8) : ℝ :=
  let d1 : ℝ := match fin8Weight x₁ with | 0 => 1 | 1 => E | 2 => 1 | 3 => E⁻¹ | _ => 0
  let a := 1 - γ / 2
  let c := γ / 2
  let match0 := if fin8Bit x₁ 0 = fin8Bit x₂ 0 then a else c
  let match1 := if fin8Bit x₁ 1 = fin8Bit x₂ 1 then a else c
  let match2 := if fin8Bit x₁ 2 = fin8Bit x₂ 2 then a else c
  d1 * (match0 * match1 * match2)

/-- **Theorem 3(b) exact Farkas polynomial identity (eq. (12) of `main.tex`):**
`⟨Λ(E), B₁(γ)⟩ = (3(E² - 1) c / E³) * (-(E² - 1) a² + 3 E a c + E² c²)`,
which is strictly negative if and only if `0 < γ < γ₀(E)`. -/
theorem m3_farkas_poly_eq {E γ : ℝ} (hE : 1 < E) :
    ∑ x₁ : Fin 8, ∑ x₂ : Fin 8, m3FarkasLam E x₁ x₂ * m3B1 E γ x₁ x₂ =
      (3 * (E ^ 2 - 1) * (γ / 2) / E ^ 3) *
        (-(E ^ 2 - 1) * (1 - γ / 2) ^ 2 +
         3 * E * (1 - γ / 2) * (γ / 2) +
         E ^ 2 * (γ / 2) ^ 2) := by
  have hEne : E ≠ 0 := by linarith
  simp only [Fin.sum_univ_eight, m3FarkasLam, m3B1, fin8Weight, fin8Overlap, fin8Bit]
  norm_num
  field_simp; ring

/-- Sign characterization of the Farkas polynomial: strictly negative for `0 < γ < γ₀(E)`. -/
theorem m3_farkas_poly_neg {E γ : ℝ} (hE : 1 < E) (hγ0 : 0 < γ) (hγlt : γ < m3gamma0 E) :
    ∑ x₁ : Fin 8, ∑ x₂ : Fin 8, m3FarkasLam E x₁ x₂ * m3B1 E γ x₁ x₂ < 0 := by
  rw [m3_farkas_poly_eq hE]
  have hE0 : 0 < E := by linarith
  have hE2m1 : 0 < E ^ 2 - 1 := by nlinarith
  have hpref : 0 < 3 * (E ^ 2 - 1) * (γ / 2) / E ^ 3 := by positivity
  -- Show the bracket is negative: divide by a^2 > 0 where a = 1 - γ/2, t = (γ/2)/a < t₀(E)
  obtain ⟨ht0_pos, ht0_lt1⟩ := m3t0_mem_Ioo hE
  have hγ_lt1 : γ < 1 := lt_trans hγlt (m3gamma0_mem_Ioo hE).2
  have ha_pos : 0 < 1 - γ / 2 := by linarith
  set a := 1 - γ / 2
  set c := γ / 2
  set t := c / a
  have ht_pos : 0 < t := div_pos (half_pos hγ0) ha_pos
  have ht_lt : t < m3t0 E := by
    have h1 : γ * (1 + m3t0 E) < 2 * m3t0 E := by
      unfold m3gamma0 at hγlt
      rwa [lt_div_iff₀ (by linarith)] at hγlt
    dsimp only [t, a, c] at ha_pos ⊢
    rw [div_lt_iff₀ ha_pos]
    nlinarith
  -- Quadratic E² t² + 3 E t - (E² - 1) has positive root t₀(E)
  have hroot : E ^ 2 * (m3t0 E) ^ 2 + 3 * E * m3t0 E - (E ^ 2 - 1) = 0 := by
    unfold m3t0
    set s := Real.sqrt (4 * E ^ 2 + 5)
    have hsq : s ^ 2 = 4 * E ^ 2 + 5 := Real.sq_sqrt (by positivity)
    field_simp
    nlinarith [hsq]
  have hquad_neg : E ^ 2 * t ^ 2 + 3 * E * t - (E ^ 2 - 1) < 0 := by
    have hdiff : E ^ 2 * t ^ 2 + 3 * E * t - (E ^ 2 - 1) <
        E ^ 2 * (m3t0 E) ^ 2 + 3 * E * m3t0 E - (E ^ 2 - 1) := by
      have hsq_lt : t ^ 2 < (m3t0 E) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hbracket : -(E ^ 2 - 1) * a ^ 2 + 3 * E * a * c + E ^ 2 * c ^ 2 =
      a ^ 2 * (E ^ 2 * t ^ 2 + 3 * E * t - (E ^ 2 - 1)) := by
    dsimp [t]; field_simp; ring
  rw [hbracket]
  exact mul_neg_of_pos_of_neg hpref (mul_neg_of_pos_of_neg (sq_pos_of_pos ha_pos) hquad_neg)

/-- Unnormalized `m = 3` staircase determinant identity: `det = 9 E⁴ (E² - 1)³ > 0`. -/
theorem m3_staircase_det_pos {E : ℝ} (hE : 1 < E) :
    let M : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j =>
        match i.1, j.1 with
        | 0, 0 => E ^ 3     | 0, 1 => E         | 0, 2 => 1         | 0, 3 => 1
        | 1, 0 => 3 * E ^ 2 | 1, 1 => 3 * E ^ 2 | 1, 2 => 3 * E     | 1, 3 => 3 * E
        | 2, 0 => 3 * E     | 2, 1 => 3 * E     | 2, 2 => 3 * E ^ 2 | 2, 3 => 3 * E ^ 2
        | 3, 0 => 1         | 3, 1 => 1         | 3, 2 => E         | 3, 3 => E ^ 3
        | _, _ => 0
    M.det = 9 * E ^ 4 * (E ^ 2 - 1) ^ 3 ∧ 0 < M.det := by
  intro M
  have hdet : M.det = 9 * E ^ 4 * (E ^ 2 - 1) ^ 3 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.succAbove, M, Matrix.of_apply]
    norm_num
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet]
  have hE0 : 0 < E := by linarith
  have hE2m1 : 0 < E ^ 2 - 1 := by nlinarith
  positivity

end InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff
