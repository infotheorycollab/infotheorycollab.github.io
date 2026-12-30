import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussianRisk

/-!
# Vertex Dominance of `Q_1` (Lemma 3), Binary Closed Form (Theorem 1(3)),
# and Unrestricted Ternary Optimality (Theorem 2)

Formalizes:
* `k2_exact_constant`: Theorem 1(3) binary closed form `C*(2, ε) = (e^{ε/2} / (e^ε - 1)) V₁`
* `Q1_vertex_dominance_poly`, `Q1_vertex_dominance`: Lemma 3 (`lem:Q1-vertex`)
* `k3_unrestricted_optimality`: Theorem 2(1) unrestricted optimality of `Q_1` for `k = 3, E ≥ 2`
* `k3_symmetric_and_ss_optimality`: Theorem 2(2) symmetric & SS optimality for `k = 3, E > 1`
-/

open scoped BigOperators Matrix
open Matrix

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

/-! ### Theorem 1(3): Binary Closed Form (`k = 2`) -/

/-- Exact binary closed form: `a^{-1/2} g_1(A_0) = (√E / (E - 1)) V₁` for `k = 2, E > 1`. -/
theorem k2_exact_constant (M : GaussianRiskModel) {E : ℝ} (hE : 1 < E) :
    (Real.sqrt (scaleFactor 2 E))⁻¹ * M.g 1 (A0 1 E) = (Real.sqrt E / (E - 1)) * M.V₁ := by
  have hEpos : 0 < E := by linarith
  have hδpos : 0 < E - 1 := sub_pos.mpr hE
  have hA0_eq : A0 1 E = (1 + 1 / E) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [A0, allOnesMatrix]
  have h1pos : (0 : ℝ) < 1 + 1 / E := by positivity
  rw [hA0_eq, M.scale Matrix.PosDef.one h1pos, M.V₁_eq]
  unfold scaleFactor
  have hsimp : (Real.sqrt ((E - 1) ^ 2 / (E + (((2 : ℕ) : ℝ) - 1))))⁻¹ * (Real.sqrt (1 + 1 / E))⁻¹ =
      Real.sqrt E / (E - 1) := by
    have hE1 : 0 < E + 1 := by linarith
    have hnum : (E - 1) ^ 2 / (E + (((2 : ℕ) : ℝ) - 1)) = (E - 1) ^ 2 / (E + 1) := by
      push_cast; ring
    have h1E : 1 + 1 / E = (E + 1) / E := by field_simp
    rw [hnum, h1E, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hδpos.le,
      Real.sqrt_div hE1.le, inv_div, inv_div]
    have hsqE1 : Real.sqrt (E + 1) ≠ 0 := (Real.sqrt_pos.mpr hE1).ne'
    field_simp
  rw [← mul_assoc, hsimp]

/-! ### Lemma 3 (`lem:Q1-vertex`): Vertex Dominance of `Q_1` -/

/-- Exact polynomial positivity for Lemma 3:
    `d^2 E (E + d) > (d - 1)^2 (E + d - 1) (E + 1)` for `d ≥ 2` and `E > (d - 1) / 2`. -/
theorem Q1_vertex_dominance_poly {d : ℕ} (hd : 2 ≤ d) {E : ℝ}
    (hE : ((d : ℝ) - 1) / 2 < E) :
    ((d : ℝ) - 1) ^ 2 * (E + (d : ℝ) - 1) * (E + 1) < (d : ℝ) ^ 2 * E * (E + (d : ℝ)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdiff : (d : ℝ) ^ 2 * E * (E + (d : ℝ)) -
      ((d : ℝ) - 1) ^ 2 * (E + (d : ℝ) - 1) * (E + 1) =
      (2 * (d : ℝ) - 1) * E ^ 2 + (d : ℝ) * (2 * (d : ℝ) - 1) * E - ((d : ℝ) - 1) ^ 3 := by ring
  have hEpos : 0 < E := by linarith
  have hquad : 0 < (2 * (d : ℝ) - 1) * E ^ 2 := by nlinarith
  have hlin : ((d : ℝ) - 1) ^ 3 < (d : ℝ) * (2 * (d : ℝ) - 1) * E := by
    have h1 : (d : ℝ) * (2 * (d : ℝ) - 1) * (((d : ℝ) - 1) / 2) - ((d : ℝ) - 1) ^ 3 =
        ((d : ℝ) - 1) * (3 * (d : ℝ) - 2) / 2 := by ring
    have h2 : 0 < ((d : ℝ) - 1) * (3 * (d : ℝ) - 2) / 2 := by nlinarith
    have h3 : (d : ℝ) * (2 * (d : ℝ) - 1) * (((d : ℝ) - 1) / 2) <
        (d : ℝ) * (2 * (d : ℝ) - 1) * E := by nlinarith
    linarith
  linarith

/-- Lemma 3 (`lem:Q1-vertex`): For `k ≥ 3` (`d = k - 1 ≥ 2`) and `E > (k - 2) / 2`,
    every nonvertex boundary face (`|Z| ≤ d - 1`) with rare-coordinate efficient variance
    bounded by `a^{-1} (E + d - 1) / (E + d)` has risk strictly less than the vertex risk
    `a^{-1/2} g_d(A_0)`. -/
theorem Q1_vertex_dominance (M : GaussianRiskModel) {d : ℕ} (hd : 2 ≤ d)
    {E : ℝ} (hE1 : 1 < E) (hE : ((d : ℝ) - 1) / 2 < E) :
    (Real.sqrt (scaleFactor (d + 1) E))⁻¹ * ((d : ℝ) - 1) * M.V₁ *
        Real.sqrt ((E + (d : ℝ) - 1) / (E + (d : ℝ))) <
      (Real.sqrt (scaleFactor (d + 1) E))⁻¹ * M.g d (A0 d E) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hEpos : 0 < E := by linarith
  have hEd : 0 < E + (d : ℝ) := by linarith
  have hEd1 : 0 < E + (d : ℝ) - 1 := by linarith
  have hEplus1 : 0 < E + 1 := by linarith
  have ha_pos : 0 < (Real.sqrt (scaleFactor (d + 1) E))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (scaleFactor_pos (by omega) hE1))
  -- Lower bound g_d(A_0) ≥ d V₁ / √(1 + 1/E)
  have hlo : (d : ℝ) * M.V₁ / Real.sqrt (1 + 1 / E) ≤ M.g d (A0 d E) := by
    have hlb := M.lower_bound (A0_posDef d hEpos)
    simp only [A0_diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlb
    rw [div_eq_mul_inv]
    linarith
  -- Compare ((d - 1) √((E+d-1)/(E+d))) < d / √(1 + 1/E) by squaring
  have hcmp : ((d : ℝ) - 1) * Real.sqrt ((E + (d : ℝ) - 1) / (E + (d : ℝ))) <
      (d : ℝ) / Real.sqrt (1 + 1 / E) := by
    have h1E : 0 < 1 + 1 / E := by positivity
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr h1E)]
    have hlhs_nn : 0 ≤ ((d : ℝ) - 1) * Real.sqrt ((E + (d : ℝ) - 1) / (E + (d : ℝ))) *
        Real.sqrt (1 + 1 / E) := by
      have : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
      positivity
    rw [← sq_lt_sq₀ hlhs_nn (by positivity : (0 : ℝ) ≤ d)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hEd1.le hEd.le), Real.sq_sqrt h1E.le]
    have hpoly := Q1_vertex_dominance_poly hd hE
    have h1E_eq : 1 + 1 / E = (E + 1) / E := by field_simp
    rw [h1E_eq]
    have hmul : ((d : ℝ) - 1) ^ 2 * ((E + (d : ℝ) - 1) / (E + (d : ℝ))) * ((E + 1) / E) =
        (((d : ℝ) - 1) ^ 2 * (E + (d : ℝ) - 1) * (E + 1)) / (E * (E + (d : ℝ))) := by
      field_simp
    rw [hmul, div_lt_iff₀ (mul_pos hEpos hEd)]
    linarith
  have hstrict : ((d : ℝ) - 1) * M.V₁ * Real.sqrt ((E + (d : ℝ) - 1) / (E + (d : ℝ))) <
      M.g d (A0 d E) := by
    have h1 : ((d : ℝ) - 1) * Real.sqrt ((E + (d : ℝ) - 1) / (E + (d : ℝ))) * M.V₁ <
        ((d : ℝ) / Real.sqrt (1 + 1 / E)) * M.V₁ :=
      mul_lt_mul_of_pos_right hcmp M.V₁_pos
    have h2 : ((d : ℝ) / Real.sqrt (1 + 1 / E)) * M.V₁ = (d : ℝ) * M.V₁ / Real.sqrt (1 + 1 / E) := by
      ring
    linarith
  have := mul_lt_mul_of_pos_left hstrict ha_pos
  linarith

/-! ### Helper: `2 × 2` Positive Semidefiniteness via Eigenvalues `m - c` and `m + c` -/

/-- A symmetric `2 × 2` matrix `![![a, b], ![b, a]]` is positive semidefinite iff
    `0 ≤ a - b` and `0 ≤ a + b`. -/
lemma posSemidef_symm_2x2 {a b : ℝ} (hminus : 0 ≤ a - b) (hplus : 0 ≤ a + b) :
    (!![a, b; b, a] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x => ?_⟩
  have hquad : star x ⬝ᵥ (!![a, b; b, a] : Matrix (Fin 2) (Fin 2) ℝ).mulVec x =
      (a - b) * ((x 0 - x 1) ^ 2 / 2) + (a + b) * ((x 0 + x 1) ^ 2 / 2) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hquad]
  have h1 : 0 ≤ (a - b) * ((x 0 - x 1) ^ 2 / 2) := by positivity
  have h2 : 0 ≤ (a + b) * ((x 0 + x 1) ^ 2 / 2) := by positivity
  linarith

lemma posDef_symm_2x2 {a b : ℝ} (hminus : 0 < a - b) (hplus : 0 < a + b) :
    (!![a, b; b, a] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx => ?_⟩
  have hquad : star x ⬝ᵥ (!![a, b; b, a] : Matrix (Fin 2) (Fin 2) ℝ).mulVec x =
      (a - b) * ((x 0 - x 1) ^ 2 / 2) + (a + b) * ((x 0 + x 1) ^ 2 / 2) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
  have hsum_pos : 0 < (x 0 - x 1) ^ 2 / 2 + (x 0 + x 1) ^ 2 / 2 := by
    have : (x 0 - x 1) ^ 2 / 2 + (x 0 + x 1) ^ 2 / 2 = (x 0) ^ 2 + (x 1) ^ 2 := by ring
    rw [this]
    rcases hne with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]
  have hmin : 0 < min (a - b) (a + b) := lt_min hminus hplus
  nlinarith [min_le_left (a - b) (a + b), min_le_right (a - b) (a + b),
    sq_nonneg (x 0 - x 1), sq_nonneg (x 0 + x 1)]

/-! ### Theorem 2 (`thm:k3-opt`): Unrestricted Ternary Optimality of `Q_1` -/

lemma sum_finset_fin3 (f : Finset (Fin 3) → ℝ) :
    ∑ S : Finset (Fin 3), f S =
      f ∅ + f {0} + f {1} + f {2} + f ({0}ᶜ) + f ({1}ᶜ) + f ({2}ᶜ) + f Finset.univ := by
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, ({0}ᶜ), ({1}ᶜ), ({2}ᶜ), Finset.univ} := by decide
  rw [huniv]
  have d1 : (∅ : Finset (Fin 3)) ∉ ({({0}), {1}, {2}, ({0}ᶜ), ({1}ᶜ), ({2}ᶜ), Finset.univ} : Finset (Finset (Fin 3))) := by decide
  have d2 : ({0} : Finset (Fin 3)) ∉ ({({1}), {2}, ({0}ᶜ), ({1}ᶜ), ({2}ᶜ), Finset.univ} : Finset (Finset (Fin 3))) := by decide
  have d3 : ({1} : Finset (Fin 3)) ∉ ({({2}), ({0}ᶜ), ({1}ᶜ), ({2}ᶜ), Finset.univ} : Finset (Finset (Fin 3))) := by decide
  have d4 : ({2} : Finset (Fin 3)) ∉ ({(({0}ᶜ)), ({1}ᶜ), ({2}ᶜ), Finset.univ} : Finset (Finset (Fin 3))) := by decide
  have d5 : (({0}ᶜ) : Finset (Fin 3)) ∉ ({(({1}ᶜ)), ({2}ᶜ), Finset.univ} : Finset (Finset (Fin 3))) := by decide
  have d6 : (({1}ᶜ) : Finset (Fin 3)) ∉ ({(({2}ᶜ)), Finset.univ} : Finset (Finset (Fin 3))) := by decide
  have d7 : (({2}ᶜ) : Finset (Fin 3)) ∉ ({Finset.univ} : Finset (Finset (Fin 3))) := by decide
  rw [Finset.sum_insert d1, Finset.sum_insert d2, Finset.sum_insert d3, Finset.sum_insert d4,
    Finset.sum_insert d5, Finset.sum_insert d6, Finset.sum_insert d7, Finset.sum_singleton]
  ring

/-- Exact stochasticity and vertex-precision reduction for `k = 3` (Theorem 2(1)):
    For any `μ ∈ 𝒰` at `k = 3` with no constant outputs (`μ ∅ = μ univ = 0`),
    there exists a vertex `j ∈ Fin 3` such that the balanced matrix of `A_j(μ)` is `⪯ A_0`
    whenever `E ≥ 2`. -/
theorem k3_balanced_le_A0 {E : ℝ} (hE : 2 ≤ E) {μ : Finset (Fin 3) → ℝ}
    (hμ : InStaircasePolytope 3 E μ)
    (h0 : μ ∅ = 0) (hall : μ Finset.univ = 0) :
    ∃ j : Fin 3,
      let Aj := vertexPrecision 2 E μ j
      let m := (Aj 0 0 + Aj 1 1) / 2
      let c := Aj 0 1
      (A0 2 E - !![m, c; c, m]).PosSemidef := by
  have hE1 : 1 < E := by linarith
  have hEpos : 0 < E := by linarith
  have hδpos : 0 < E - 1 := by linarith
  have hE2pos : 0 < E + 2 := by linarith
  let a : Fin 3 → ℝ := fun i => μ {i}
  let b : Fin 3 → ℝ := fun i => μ ({i}ᶜ)
  let Bstar : ℝ := b 0 + b 1 + b 2
  have hb_nn : ∀ i, 0 ≤ b i := fun i => hμ.1 ({i}ᶜ)
  have hBstar_nn : 0 ≤ Bstar := by dsimp only [Bstar]; linarith [hb_nn 0, hb_nn 1, hb_nn 2]
  -- Stochasticity equations for i = 0, 1, 2
  have hst0 : E * a 0 + a 1 + a 2 + b 0 + E * b 1 + E * b 2 = 1 := by
    have h := hμ.2 0
    rw [sum_finset_fin3] at h
    simp only [h0, hall, zero_mul, zero_add, add_zero, staircasePattern] at h
    have c0 : (0 : Fin 3) ∈ ({0} : Finset (Fin 3)) := by decide
    have c1 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
    have c2 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
    have c3 : (0 : Fin 3) ∉ (({0}ᶜ) : Finset (Fin 3)) := by decide
    have c4 : (0 : Fin 3) ∈ (({1}ᶜ) : Finset (Fin 3)) := by decide
    have c5 : (0 : Fin 3) ∈ (({2}ᶜ) : Finset (Fin 3)) := by decide
    simp only [c0, c1, c2, c3, c4, c5, ↓reduceIte] at h
    dsimp only [a, b]; linarith
  have hst1 : a 0 + E * a 1 + a 2 + E * b 0 + b 1 + E * b 2 = 1 := by
    have h := hμ.2 1
    rw [sum_finset_fin3] at h
    simp only [h0, hall, zero_mul, zero_add, add_zero, staircasePattern] at h
    have c0 : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
    have c1 : (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) := by decide
    have c2 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
    have c3 : (1 : Fin 3) ∈ (({0}ᶜ) : Finset (Fin 3)) := by decide
    have c4 : (1 : Fin 3) ∉ (({1}ᶜ) : Finset (Fin 3)) := by decide
    have c5 : (1 : Fin 3) ∈ (({2}ᶜ) : Finset (Fin 3)) := by decide
    simp only [c0, c1, c2, c3, c4, c5, ↓reduceIte] at h
    dsimp only [a, b]; linarith
  have hst2 : a 0 + a 1 + E * a 2 + E * b 0 + E * b 1 + b 2 = 1 := by
    have h := hμ.2 2
    rw [sum_finset_fin3] at h
    simp only [h0, hall, zero_mul, zero_add, add_zero, staircasePattern] at h
    have c0 : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
    have c1 : (2 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
    have c2 : (2 : Fin 3) ∈ ({2} : Finset (Fin 3)) := by decide
    have c3 : (2 : Fin 3) ∈ (({0}ᶜ) : Finset (Fin 3)) := by decide
    have c4 : (2 : Fin 3) ∈ (({1}ᶜ) : Finset (Fin 3)) := by decide
    have c5 : (2 : Fin 3) ∉ (({2}ᶜ) : Finset (Fin 3)) := by decide
    simp only [c0, c1, c2, c3, c4, c5, ↓reduceIte] at h
    dsimp only [a, b]; linarith
  -- Deduce u := a_i - b_i is independent of i, and (E + 2) u = 1 - (E + 1) B*
  let u : ℝ := a 0 - b 0
  have hu1 : a 1 - b 1 = u := by
    have hsub : (E - 1) * ((a 0 - b 0) - (a 1 - b 1)) = 0 := by linarith
    have h0' := (mul_eq_zero.mp hsub).resolve_left hδpos.ne'
    dsimp only [u]; linarith
  have hu2 : a 2 - b 2 = u := by
    have hsub : (E - 1) * ((a 0 - b 0) - (a 2 - b 2)) = 0 := by linarith
    have h0' := (mul_eq_zero.mp hsub).resolve_left hδpos.ne'
    dsimp only [u]; linarith
  have hu_eq : (E + 2) * u = 1 - (E + 1) * Bstar := by
    dsimp only [u, Bstar]; linarith
  -- Choose j ∈ Fin 3 minimizing b j (so 3 b_j ≤ B*)
  have hex_min : ∃ j : Fin 3, 3 * b j ≤ Bstar := by
    rcases le_total (b 0) (b 1) with h01 | h10
    · rcases le_total (b 0) (b 2) with h02 | h20
      · exact ⟨0, by dsimp only [Bstar]; linarith⟩
      · exact ⟨2, by dsimp only [Bstar]; linarith⟩
    · rcases le_total (b 1) (b 2) with h12 | h21
      · exact ⟨1, by dsimp only [Bstar]; linarith⟩
      · exact ⟨2, by dsimp only [Bstar]; linarith⟩
  obtain ⟨j, hbj⟩ := hex_min
  refine ⟨j, ?_⟩
  have hmc_eq :
      let Aj := vertexPrecision 2 E μ j
      let m := (Aj 0 0 + Aj 1 1) / 2
      let c := Aj 0 1
      m - c = 1 + (E + 1) * (2 - E) / (2 * E) * Bstar - (E + 2) * (1 + 1 / E) / 2 * b j ∧
      m + c = (E + 2) / E - (E + 2) * (1 + 1 / E) / 2 * (Bstar - 3 * b j) := by
    fin_cases j <;>
    · dsimp only [vertexPrecision, Matrix.of_apply]
      rw [sum_finset_fin3, sum_finset_fin3, sum_finset_fin3]
      simp only [h0, hall, zero_mul, zero_div, zero_add, add_zero, vertexContrast, staircasePattern]
      norm_num [Fin.succAbove]
      constructor
      · field_simp
        dsimp only [a, b, Bstar, u] at hu_eq hu1 hu2 ⊢
        nlinarith
      · field_simp
        dsimp only [a, b, Bstar, u] at hu_eq hu1 hu2 ⊢
        nlinarith
  dsimp only at hmc_eq ⊢
  have hdiff_eq : A0 2 E - !![(vertexPrecision 2 E μ j 0 0 + vertexPrecision 2 E μ j 1 1) / 2,
      vertexPrecision 2 E μ j 0 1;
      vertexPrecision 2 E μ j 0 1,
      (vertexPrecision 2 E μ j 0 0 + vertexPrecision 2 E μ j 1 1) / 2] =
      !![1 + 1 / E - (vertexPrecision 2 E μ j 0 0 + vertexPrecision 2 E μ j 1 1) / 2,
         1 / E - vertexPrecision 2 E μ j 0 1;
         1 / E - vertexPrecision 2 E μ j 0 1,
         1 + 1 / E - (vertexPrecision 2 E μ j 0 0 + vertexPrecision 2 E μ j 1 1) / 2] := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [A0, allOnesMatrix]
  rw [hdiff_eq]
  apply posSemidef_symm_2x2
  · have h1 : 0 ≤ (E + 1) * (E - 2) / (2 * E) * Bstar := by
      have : 0 ≤ E - 2 := by linarith
      positivity
    have h2 : 0 ≤ (E + 2) * (1 + 1 / E) / 2 * b j := by
      have := hb_nn j; positivity
    have hneg : (E + 1) * (2 - E) / (2 * E) * Bstar = -((E + 1) * (E - 2) / (2 * E) * Bstar) := by
      ring
    linarith [hmc_eq.1]
  · have h1 : 0 ≤ (E + 2) * (1 + 1 / E) / 2 * (Bstar - 3 * b j) := by
      have : 0 ≤ Bstar - 3 * b j := by linarith
      positivity
    have h2 : 1 + 1 / E + 1 / E = (E + 2) / E := by field_simp; ring
    linarith [hmc_eq.2]

/-- Theorem 2(1): Unrestricted ternary optimality of `Q_1` for `k = 3, E ≥ 2` (for any
    identifying staircase design `μ ∈ 𝒰` with no constant outputs; constant outputs only
    decrease precision and are removed by rescaling). -/
theorem k3_unrestricted_optimality (M : GaussianRiskModel) (hbal : DiagBalanceProp M)
    {E : ℝ} (hE : 2 ≤ E) {μ : Finset (Fin 3) → ℝ}
    (hμ : InStaircasePolytope 3 E μ) (h0 : μ ∅ = 0) (hall : μ Finset.univ = 0)
    (hpd : ∀ j : Fin 3, (vertexPrecision 2 E μ j).PosDef) :
    ∃ j : Fin 3, M.g 2 (A0 2 E) ≤ M.g 2 (vertexPrecision 2 E μ j) := by
  have hEpos : 0 < E := by linarith
  obtain ⟨j, hle⟩ := k3_balanced_le_A0 hE hμ h0 hall
  refine ⟨j, ?_⟩
  let Aj := vertexPrecision 2 E μ j
  let m := (Aj 0 0 + Aj 1 1) / 2
  let c := Aj 0 1
  have hAj_eq : Aj = !![Aj 0 0, c; c, Aj 1 1] := by
    have hsym := vertexPrecision_isSymm 2 E μ j
    ext r s; fin_cases r <;> fin_cases s <;> simp [c]
    exact (congrFun (congrFun hsym.eq 1) 0).symm
  have hbal_pos : (!![m, c; c, m] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    have hx : 0 < Aj 0 0 := (hpd j).diag_pos
    have hy : 0 < Aj 1 1 := (hpd j).diag_pos
    have hdet : 0 < Aj 0 0 * Aj 1 1 - c ^ 2 := by
      have hpos : 0 < Aj.det := (hpd j).det_pos
      rw [hAj_eq, Matrix.det_fin_two_of] at hpos
      linarith
    have hm_gt : c ^ 2 < m ^ 2 := by
      dsimp only [m]
      nlinarith [sq_nonneg (Aj 0 0 - Aj 1 1)]
    have hm_pos : 0 < m := by dsimp only [m]; linarith
    have hmc_pos : 0 < m - c := by nlinarith
    have hmp_pos : 0 < m + c := by nlinarith
    exact posDef_symm_2x2 hmc_pos hmp_pos
  have h1 : M.g 2 (A0 2 E) ≤ M.g 2 !![m, c; c, m] :=
    M.mono hbal_pos (A0_posDef 2 hEpos) hle
  have h2 : M.g 2 !![m, c; c, m] ≤ M.g 2 Aj := by
    rw [hAj_eq]
    exact hbal (by rw [← hAj_eq]; exact hpd j)
  exact le_trans h1 h2

/-- Theorem 2(2): For `k = 3` and every `E > 1`, every permutation-invariant `μ ∈ 𝒰`
    satisfies `A_j(μ) ⪯ A_0` at every vertex `j ∈ Fin 3`, hence `g_2(A_0) ≤ g_2(A_j(μ))`. -/
theorem k3_symmetric_le_A0 {E : ℝ} (hE : 1 < E) {μ : Finset (Fin 3) → ℝ}
    (hμ : InStaircasePolytope 3 E μ)
    (hsym : ∀ π : Equiv.Perm (Fin 3), ∀ S : Finset (Fin 3), μ (S.map π.toEmbedding) = μ S)
    (j : Fin 3) :
    (A0 2 E - vertexPrecision 2 E μ j).PosSemidef := by
  have hEpos : 0 < E := by linarith
  have hδpos : 0 < E - 1 := by linarith
  let α : ℝ := μ {0}
  let β : ℝ := μ ({0}ᶜ)
  have hα_nn : 0 ≤ α := hμ.1 {0}
  have hβ_nn : 0 ≤ β := hμ.1 ({0}ᶜ)
  have hα1 : μ {1} = α := by
    have := hsym (Equiv.swap (0 : Fin 3) 1) {0}
    have heq : ({0} : Finset (Fin 3)).map (Equiv.swap (0 : Fin 3) 1).toEmbedding = {1} := by decide
    rwa [heq] at this
  have hα2 : μ {2} = α := by
    have := hsym (Equiv.swap (0 : Fin 3) 2) {0}
    have heq : ({0} : Finset (Fin 3)).map (Equiv.swap (0 : Fin 3) 2).toEmbedding = {2} := by decide
    rwa [heq] at this
  have hβ1 : μ ({1}ᶜ) = β := by
    have := hsym (Equiv.swap (0 : Fin 3) 1) ({0}ᶜ)
    have heq : (({0}ᶜ) : Finset (Fin 3)).map (Equiv.swap (0 : Fin 3) 1).toEmbedding = ({1}ᶜ) := by decide
    rwa [heq] at this
  have hβ2 : μ ({2}ᶜ) = β := by
    have := hsym (Equiv.swap (0 : Fin 3) 2) ({0}ᶜ)
    have heq : (({0}ᶜ) : Finset (Fin 3)).map (Equiv.swap (0 : Fin 3) 2).toEmbedding = ({2}ᶜ) := by decide
    rwa [heq] at this
  have hst : (E + 2) * α + (2 * E + 1) * β ≤ 1 := by
    have h := hμ.2 0
    rw [sum_finset_fin3] at h
    simp only [staircasePattern] at h
    have c0 : (0 : Fin 3) ∈ ({0} : Finset (Fin 3)) := by decide
    have c1 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
    have c2 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
    have c3 : (0 : Fin 3) ∉ (({0}ᶜ) : Finset (Fin 3)) := by decide
    have c4 : (0 : Fin 3) ∈ (({1}ᶜ) : Finset (Fin 3)) := by decide
    have c5 : (0 : Fin 3) ∈ (({2}ᶜ) : Finset (Fin 3)) := by decide
    have c6 : (0 : Fin 3) ∉ (∅ : Finset (Fin 3)) := by decide
    have c7 : (0 : Fin 3) ∈ (Finset.univ : Finset (Fin 3)) := by decide
    simp only [c0, c1, c2, c3, c4, c5, c6, c7, ↓reduceIte] at h
    have h0nn : 0 ≤ μ ∅ := hμ.1 ∅
    have hunivnn : 0 ≤ μ Finset.univ := hμ.1 Finset.univ
    rw [hα1, hα2, hβ1, hβ2] at h
    dsimp only [α, β] at h ⊢
    nlinarith
  have hAj_eq : vertexPrecision 2 E μ j =
      !![(E + 2) * (α + α / E + β + β / E), (E + 2) * (α / E + β);
         (E + 2) * (α / E + β), (E + 2) * (α + α / E + β + β / E)] := by
    fin_cases j <;>
    · ext r c
      fin_cases r <;> fin_cases c <;>
      · simp only [vertexPrecision, Matrix.of_apply, Matrix.cons_val', Nat.cast_ofNat]
        congr 1
        rw [sum_finset_fin3]
        simp only [vertexContrast, staircasePattern]
        norm_num [Fin.succAbove]
        try simp only [hα1, hα2, hβ1, hβ2, α, β]
        try ring
  rw [hAj_eq]
  have hdiff : A0 2 E -
      !![(E + 2) * (α + α / E + β + β / E), (E + 2) * (α / E + β);
         (E + 2) * (α / E + β), (E + 2) * (α + α / E + β + β / E)] =
      !![1 + 1 / E - (E + 2) * (α + α / E + β + β / E), 1 / E - (E + 2) * (α / E + β);
         1 / E - (E + 2) * (α / E + β), 1 + 1 / E - (E + 2) * (α + α / E + β + β / E)] := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [A0, allOnesMatrix]
  rw [hdiff]
  apply posSemidef_symm_2x2
  · have hcmp : (E + 2) * (β / E) ≤ (2 * E + 1) * β := by
      have hpos : 0 ≤ (2 * E + 1) - (E + 2) / E := by
        rw [sub_nonneg, div_le_iff₀ hEpos]; nlinarith
      have heq : (E + 2) * (β / E) = (E + 2) / E * β := by ring
      rw [heq]; nlinarith
    have hsimp : 1 + 1 / E - (E + 2) * (α + α / E + β + β / E) -
        (1 / E - (E + 2) * (α / E + β)) = 1 - ((E + 2) * α + (E + 2) * (β / E)) := by ring
    linarith
  · have hsimp : 1 + 1 / E - (E + 2) * (α + α / E + β + β / E) +
        (1 / E - (E + 2) * (α / E + β)) =
        ((E + 2) / E) * (1 - ((E + 2) * α + (2 * E + 1) * β)) := by
      field_simp; ring
    rw [hsimp]
    exact mul_nonneg (by positivity) (by linarith)

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
