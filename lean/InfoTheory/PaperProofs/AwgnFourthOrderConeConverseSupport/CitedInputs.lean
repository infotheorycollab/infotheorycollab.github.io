import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Defs

/-!
# Cited Literature Inputs and Classical Spherical Disintegration Interfaces

Per §1.6 of the manuscript standards, external published theorems cited in
`paper/awgn-fourth-order-cone-converse/main.tex` are packaged as explicit
hypothesis structures (never global Lean `axiom` declarations), together with
proved non-vacuity sanity checks:

1. `SidakInput`: Šidák's inequality (Šidák 1967, JASA 62(318); Khatri 1967,
   Ann. Math. Statist. 38(6)), in the symmetric Gaussian slab form restated in
   Hoehner–Kur (2026, Proc. AMS, Lemma 1).
2. `FellerEdgeworthInput`: One-term Edgeworth expansion for the normalized
   chi-square sum `X = (H - m) / √(2m)`, `H ~ χ²_m` (Feller 1971, Vol. II,
   2nd ed., Sec. XVI.4, Th. 1).
3. `SphericalDisintegrationInput`: Classical radial/transverse spherical-coordinate
   disintegration of `N(0, I_n)` and uniform measure `σ_n` on `S^{n-1}`
   (Shannon 1959, BSTJ 38(3), Secs. II–IV): the one-dimensional marginal
   density, radial disintegration, and the exact mean error of the spherical
   random-code ensemble in Eq. (18).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

/-- Orthogonal projection of `x` onto `u⊥`: `Π_u x = x - ⟨x, u⟩ u`. -/
def projPerp {n : ℕ} (u x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i - innerProd x u * u i

/-- Normalized chi-square CDF `Pr((H - m) / √(2m) ≤ x)` for `H ~ χ²_m`. -/
def chiSqNormCDF (m : ℕ) (x : ℝ) : ℝ :=
  ∫ h in Ioo (0 : ℝ) ((m : ℝ) + Real.sqrt (2 * (m : ℝ)) * x), chiSqPDF m h

/-- One-term Edgeworth approximation `Ψ_m(x) = Φ(x) + (√2 / (3√m)) (1 - x²) φ(x)`
for normalized `χ²_m` (skewness `μ₃ / σ³ = 8 / 2^{3/2} = 2√2`). -/
def edgeworthPsi (m : ℕ) (x : ℝ) : ℝ :=
  Phi x + (Real.sqrt 2 / (3 * Real.sqrt (m : ℝ))) * (1 - x ^ 2) * phi x

/-- Conditional one-sided Gaussian exceedance probability `p(u; x, τ)` for `⟨Π_u x, G⟩ ≥ τ`
given `U = u` (for unit vectors `x, u ∈ S^{n-1}` and `τ > 0`): equals
`Q(τ / √(1 - ⟨x, u⟩²))` when `|⟨x, u⟩| < 1`, and `0` when `|⟨x, u⟩| = 1`. -/
def condExceedProb {n : ℕ} (x u : Fin n → ℝ) (τ : ℝ) : ℝ :=
  if |innerProd x u| < 1 then
    Q_tail (τ / Real.sqrt (1 - (innerProd x u) ^ 2))
  else 0

/-! ### 1. Šidák's Inequality (Šidák 1967; Khatri 1967; Hoehner–Kur 2026, Lemma 1) -/

/-- Šidák's inequality for symmetric Gaussian slabs (eq. (7) of `main.tex`). -/
structure SidakInput where
  /-- For `G ~ N(0, I_n)`, `a_1, …, a_m ∈ ℝⁿ`, and `τ_1, …, τ_m > 0`,
      `Pr(∀ i, |⟨a_i, G⟩| ≤ τ_i) ≥ ∏_i Pr(|⟨a_i, G⟩| ≤ τ_i)`. -/
  sidak_slab : ∀ {n m : ℕ} (a : Fin m → Fin n → ℝ) (τ : Fin m → ℝ),
    1 ≤ n → 1 ≤ m → (∀ i, 0 < τ i) →
    ∏ i : Fin m, (stdGaussN n).real {g | |innerProd (a i) g| ≤ τ i} ≤
      (stdGaussN n).real {g | ∀ i : Fin m, |innerProd (a i) g| ≤ τ i}

/-! ### 2. Edgeworth Expansion for Chi-Square (Feller 1971, Vol. II, Sec. XVI.4, Th. 1) -/

/-- One-term uniform Edgeworth expansion for the normalized chi-square sum
`X = (H - m) / √(2m)`, `H ~ χ²_m`, `m = n - 1` (Appendix D, Step 3). -/
structure FellerEdgeworthInput where
  /-- Uniform `o(n^{-1/2})` Edgeworth remainder:
      `∀ ε > 0, ∀ᶠ n, ∀ x, |Pr(X ≤ x) - Ψ_{n-1}(x)| ≤ ε / √n`. -/
  chiSq_edgeworth : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
    |chiSqNormCDF (n - 1) x - edgeworthPsi (n - 1) x| ≤ ε / Real.sqrt (n : ℝ)

/-! ### 3. Classical Spherical & Gaussian Disintegration (Shannon 1959, Secs. II–III) -/

/-- Classical spherical-coordinate disintegration of `N(0, I_n)` and uniform measure
`σ_n` on `S^{n-1}` (Shannon 1959, Secs. II–III). -/
structure SphericalDisintegrationInput where
  /-- `unifSphere n` is a probability measure for `n ≥ 1`. -/
  unifSphere_prob : ∀ n ≥ 1, IsProbabilityMeasure (unifSphere n)
  /-- `unifSphere n` is supported on the unit sphere `S^{n-1}`. -/
  unifSphere_ae_unit : ∀ n ≥ 1, ∀ᵐ θ ∂(unifSphere n), OnUnitSphere θ
  /-- 1D marginal cap area: for `n ≥ 4` and `x ∈ S^{n-1}`,
      `σ_n({θ | s ≤ ⟨x, θ⟩}) = v_n(s)`. -/
  cap_measure : ∀ {n : ℕ}, 4 ≤ n → ∀ (x : Fin n → ℝ), OnUnitSphere x → ∀ s : ℝ,
    (unifSphere n).real {θ | s ≤ innerProd x θ} = v_n n s
  /-- Hyperplane sections have measure zero: `σ_n({θ | ⟨x, θ⟩ = s}) = 0`. -/
  hyperplane_null : ∀ {n : ℕ}, 4 ≤ n → ∀ (x : Fin n → ℝ), OnUnitSphere x → ∀ s : ℝ,
    (unifSphere n).real {θ | innerProd x θ = s} = 0
  /-- 1D marginal expectation: for `n ≥ 4`, `x ∈ S^{n-1}`, and measurable `g : ℝ → ℝ`,
      `∫ θ, g(⟨x, θ⟩) dσ_n(θ) = ∫ s in (-1, 1), g(s) f_n(s) ds`. -/
  marginal_integral : ∀ {n : ℕ}, 4 ≤ n → ∀ (x : Fin n → ℝ), OnUnitSphere x →
    ∀ (g : ℝ → ℝ), Measurable g → (∀ s, 0 ≤ g s) →
      ∫ θ, g (innerProd x θ) ∂(unifSphere n) = ∫ s in Ioo (-1 : ℝ) 1, g s * f_n n s
  /-- Polar disintegration of the AWGN channel (Sec. V-A):
      `f_S(s) = psi_n(s) * f_n(s)` for `s ∈ (-1, 1)`. -/
  polar_disintegration :
    ∀ {P : ℝ} {n : ℕ}, 0 < P → 4 ≤ n → ∀ s ∈ Ioo (-1 : ℝ) 1,
      f_S P n s = psi_n P n s * f_n n s
  /-- Shannon's published exact random spherical ensemble mean (1959, Sec. IV, Eq. (18)),
  with the polar ML loss `epsML` averaged over the independent spherical codewords. -/
  random_code_mean :
    ∀ {P : ℝ} {n M : ℕ} (hM : 0 < M), 0 < P → 4 ≤ n →
      ∫ u, epsML P n M hM u ∂(Measure.pi (fun _ : Fin M => unifSphere n)) = bar_e P n M

/-! ### 4. Non-Vacuity Sanity Checks -/

/-- Sanity check for `SidakInput`: the `m = 1` case holds identically with equality. -/
lemma sidak_slab_one {n : ℕ} (a : Fin 1 → Fin n → ℝ) (τ : Fin 1 → ℝ) :
    ∏ i : Fin 1, (stdGaussN n).real {g | |innerProd (a i) g| ≤ τ i} =
      (stdGaussN n).real {g | ∀ i : Fin 1, |innerProd (a i) g| ≤ τ i} := by
  simp only [Fin.prod_univ_one, Fin.forall_fin_one]

/-- Sanity check for `projPerp`: `⟨Π_u x, u⟩ = 0` whenever `u ∈ S^{n-1}`. -/
lemma innerProd_projPerp_self {n : ℕ} {u x : Fin n → ℝ} (hu : OnUnitSphere u) :
    innerProd (projPerp u x) u = 0 := by
  unfold innerProd projPerp
  have hsq : ∑ i : Fin n, u i * u i = 1 := by
    simpa only [OnUnitSphere, sqNorm, sq] using hu
  calc
    ∑ i : Fin n, (x i - innerProd x u * u i) * u i
      = ∑ i : Fin n, (x i * u i - innerProd x u * (u i * u i)) := by
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ i : Fin n, x i * u i) - innerProd x u * (∑ i : Fin n, u i * u i) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = innerProd x u - innerProd x u * 1 := by rw [hsq]; rfl
    _ = 0 := by ring

/-- Sanity check for `condExceedProb`: `0 ≤ condExceedProb x u τ` whenever `Q_tail ≥ 0`. -/
lemma condExceedProb_nonneg_of_Q_nonneg {n : ℕ} (x u : Fin n → ℝ) (τ : ℝ)
    (hQ : ∀ y, 0 ≤ Q_tail y) : 0 ≤ condExceedProb x u τ := by
  unfold condExceedProb
  split_ifs
  · exact hQ _
  · exact le_rfl

/-- Sanity check for `edgeworthPsi`: at `x = ±1`, the Edgeworth correction vanishes. -/
lemma edgeworthPsi_at_one (m : ℕ) : edgeworthPsi m 1 = Phi 1 := by
  unfold edgeworthPsi
  ring

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
