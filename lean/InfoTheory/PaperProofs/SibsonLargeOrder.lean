import InfoTheory.PaperProofs.SibsonLargeOrderSupport.MainTheorem

/-!
# Large-Order Sibson Capacity and Input Selection for Peak-Constrained Gaussian Channels

Top-level verification entry point for `paper/sibson-large-order/main.tex`.
All five stated results (Proposition 1, Theorem 1, Lemma 1, Lemma 2, Lemma 3) are proved
from scratch in Lean 4 + Mathlib with zero external `CitedInputs` and zero `sorry`s:

- **Proposition 1 (`prop:params`)**: `H_lt_top_iff`, `critP_lt_P0`, `optParams_props`,
  `optParams_unique`, `muStar_mem_feasibleSet`, `integral_qFun_le`, `integral_qFun_muStar`,
  `integrable_log_qFun`.
- **Theorem 1 (`thm:main`)**: `theorem_1_main`, `capacity_expansion_and_muStar_shortfall`,
  `weak_selection_of_shortfall_zero` (using `BAlpha_muStar_lower_liminf` and
  `BAlpha_facewise_upper_bound`).
- **Lemma 1 (`lem:kernel`)**: `kernel_mass_bound`, `kernel_weak_upper_bound`,
  `kernel_sphere_tail_zero`, `kernel_lower_floor_muStar`, `kernel_lower_liminf_muStar`.
- **Lemma 2 (`lem:flat`)**: `flat_mass_bound`, `flat_weak_upper_bound`,
  `flat_lower_floor_muStar`, `flat_lower_liminf_muStar`.
- **Lemma 3 (`lem:sphere`)**: `tendsto_sphereLaplaceEps_zero`, `sphere_tail_bound`,
  `sphere_weak_upper_bound`, `sphere_lower_floor_muStar`, `sphere_lower_liminf_muStar`.
-/

namespace InfoTheory.PaperProofs.SibsonLargeOrder

/-! ## Top-level aliases matching `paper/sibson-large-order/main.tex` -/

/-- Proposition 1 (`prop:params`), part 1: `H < ∞ ↔ n ≥ 3`. -/
abbrev proposition_1_H_lt_top_iff := @ValidSet.H_lt_top_iff

/-- Proposition 1 (`prop:params`), part 1: strict threshold inequality `J / H < P₀`. -/
abbrev proposition_1_critP_lt_P0 := @ValidSet.critP_lt_P0

/-- Proposition 1 (`prop:params`), part 2: existence and complementary-slackness properties of
`(c, λ, m)` and `μ_*`. -/
abbrev proposition_1_optParams_props := @ValidSet.optParams_props

/-- Proposition 1 (`prop:params`), part 2: uniqueness of `(c, λ, m)`. -/
abbrev proposition_1_optParams_unique := @ValidSet.optParams_unique

/-- Proposition 1 (`prop:params`), part 2: feasibility `μ_* ∈ M(K, P)`. -/
abbrev proposition_1_muStar_feasible := @ValidSet.muStar_mem_feasibleSet

/-- Proposition 1 (`prop:params`), part 3: `∫ q dμ ≤ J` for all `μ ∈ M(K, P)`. -/
abbrev proposition_1_integral_qFun_le := @ValidSet.integral_qFun_le

/-- Proposition 1 (`prop:params`), part 3: `∫ q dμ_* = J`. -/
abbrev proposition_1_integral_qFun_muStar := @ValidSet.integral_qFun_muStar

/-- Proposition 1 (`prop:params`), part 3: `log q ∈ L¹(τ)`. -/
abbrev proposition_1_integrable_log_qFun := @ValidSet.integrable_log_qFun

/-- Theorem 1 (`thm:main`): two-term capacity expansion through `1/α`, `o(1/α)` optimality of `μ_*`,
and weak selection `μ_α ⇒ μ_*` for every feasible family with `o(1/α)` capacity shortfall. -/
abbrev theorem_1_main := @ValidSet.theorem_1_main

/-- Theorem 1 (`thm:main`), capacity expansion and `μ_*` shortfall. -/
abbrev theorem_1_capacity_expansion := @ValidSet.capacity_expansion_and_muStar_shortfall

/-- Theorem 1 (`thm:main`), weak selection of all `o(1/α)`-near-optimal feasible families. -/
abbrev theorem_1_weak_selection := @ValidSet.weak_selection_of_shortfall_zero

/-- Lemma 1 (`lem:kernel`), part 1: uniform face mass bound. -/
abbrev lemma_1_mass_bound := @ValidSet.kernel_mass_bound

/-- Lemma 1 (`lem:kernel`), part 2: facewise weak upper bound for `ψ ∈ C_c(F)`. -/
abbrev lemma_1_weak_upper_bound := @ValidSet.kernel_weak_upper_bound

/-- Lemma 1 (`lem:kernel`), part 3: spherical-tail vanishing for `K = B_A` (`n ≥ 2`). -/
abbrev lemma_1_sphere_tail_zero := @ValidSet.kernel_sphere_tail_zero

/-- Lemma 1 (`lem:kernel`), part 4 (floor): uniform positive floor for `μ_*`. -/
abbrev lemma_1_lower_floor_muStar := @ValidSet.kernel_lower_floor_muStar

/-- Lemma 1 (`lem:kernel`), part 4 (liminf): pointwise asymptotic lower bound `1 / q(π y)` for `μ_*`. -/
abbrev lemma_1_lower_liminf_muStar := @ValidSet.kernel_lower_liminf_muStar

/-- Lemma 2 (`lem:flat`), part 1: flat-face mass bound (`C_F = 1`). -/
abbrev lemma_2_flat_mass_bound := @ValidSet.flat_mass_bound

/-- Lemma 2 (`lem:flat`), part 2: flat-face weak upper bound for `ψ ∈ C_c(F)`. -/
abbrev lemma_2_flat_weak_upper_bound := @ValidSet.flat_weak_upper_bound

/-- Lemma 2 (`lem:flat`), part 3 (floor): flat-face convexity-homothety uniform floor for `μ_*`. -/
abbrev lemma_2_flat_lower_floor_muStar := @ValidSet.flat_lower_floor_muStar

/-- Lemma 2 (`lem:flat`), part 3 (liminf): flat-face asymptotic lower bound `1 / q(π y)` for `μ_*`. -/
abbrev lemma_2_flat_lower_liminf_muStar := @ValidSet.flat_lower_liminf_muStar

/-- Lemma 3 (`lem:sphere`), Step A: uniform spherical Laplace angular asymptotic. -/
abbrev lemma_3_sphere_angular_asymptotic := @tendsto_sphereLaplaceEps_zero

/-- Lemma 3 (`lem:sphere`), part 1: uniform exterior tail bound on `{|y| ≥ R}`. -/
abbrev lemma_3_sphere_tail_bound := @sphere_tail_bound

/-- Lemma 3 (`lem:sphere`), part 2: spherical weak upper bound. -/
abbrev lemma_3_sphere_weak_upper_bound := @sphere_weak_upper_bound

/-- Lemma 3 (`lem:sphere`), part 3 (floor): spherical uniform floor for `μ_*`. -/
abbrev lemma_3_sphere_lower_floor_muStar := @sphere_lower_floor_muStar

/-- Lemma 3 (`lem:sphere`), part 3 (liminf): spherical asymptotic lower bound `1 / q(π y)` for `μ_*`. -/
abbrev lemma_3_sphere_lower_liminf_muStar := @sphere_lower_liminf_muStar

/-! ## Standard-Axiom Verification Guard -/

run_cmd do
  for result in #[
      -- Proposition 1 (`prop:params`)
      ``ValidSet.H_lt_top_iff,
      ``ValidSet.critP_lt_P0,
      ``ValidSet.optParams_props,
      ``ValidSet.optParams_unique,
      ``ValidSet.muStar_mem_feasibleSet,
      ``ValidSet.integral_qFun_le,
      ``ValidSet.integral_qFun_muStar,
      ``ValidSet.integrable_log_qFun,
      -- Theorem 1 (`thm:main`) & Dual Bounds
      ``ValidSet.BAlpha_muStar_lower_liminf,
      ``ValidSet.BAlpha_facewise_upper_bound,
      ``ValidSet.capacity_expansion_and_muStar_shortfall,
      ``ValidSet.weak_selection_of_shortfall_zero,
      ``ValidSet.theorem_1_main,
      -- Lemma 1 (`lem:kernel`)
      ``ValidSet.kernel_mass_bound,
      ``ValidSet.kernel_weak_upper_bound,
      ``ValidSet.kernel_sphere_tail_zero,
      ``ValidSet.kernel_lower_floor_muStar,
      ``ValidSet.kernel_lower_liminf_muStar,
      -- Lemma 2 (`lem:flat`)
      ``ValidSet.flat_mass_bound,
      ``ValidSet.flat_weak_upper_bound,
      ``ValidSet.flat_lower_floor_muStar,
      ``ValidSet.flat_lower_liminf_muStar,
      -- Lemma 3 (`lem:sphere`)
      ``tendsto_sphereLaplaceEps_zero,
      ``sphere_tail_bound,
      ``sphere_weak_upper_bound,
      ``sphere_lower_floor_muStar,
      ``sphere_lower_liminf_muStar
    ] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SibsonLargeOrder
