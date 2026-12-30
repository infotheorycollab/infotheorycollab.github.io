import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Theorem 4 (Finite-n Christoffel–Darboux Energy Converse)
# and Appendix A (Tridiagonal Root Brackets & Cauchy-Circle Bounds)

Formalizes:
- Appendix A, Lemma `lem:krawtchouk_roots`:
  - `gershgorin_tridiagonal_bound`: Gershgorin upper bound `λ ≤ 2 √(t (n - t + 1))`
    for the `(t+1) × (t+1)` Krawtchouk Jacobi matrix `J_{t+1}`, giving `x₁(t+1) ≥ n/2 - √(t(n-t+1))`.
  - `rayleigh_tridiagonal_bound`: Rayleigh quotient lower bound on `λ_max(J_t)` using the
    last-`m` indicator vector, giving `x₁(t) ≤ n/2 - ((m-1)/m) √((t-m)(n-t))`.
- Appendix A, Lemma `lem:cauchy_circle`:
  - `cauchy_circle_modulus_max`: exact derivative proof that
    `g(c) = x log(1 + r² - 2rc) + (n - x) log(1 + r² + 2rc)` is nondecreasing on `[-1, 1]`
    for `0 ≤ x ≤ δ' n`, so `|1 - r e^{iθ}|^x |1 + r e^{iθ}|^{n-x}` is maximized at `θ = 0`.
  - `cauchy_circle_r_identities`: exact algebraic identities
    `(1 - r)² = 2 δ' / (1 - τ')`, `(1 + r)² = 2 (1 - δ') / (1 - τ')`,
    and `(1 - r)² / ((1 + r)² z) > 1` for `τ' < τ₁(z)`.
- Theorem 4:
  - `cd_dual_energy_finite`: for any Delsarte dual certificate `f` with nonnegative Krawtchouk
    coefficients and `f(i) ≤ 0` for `i ≥ a`, `M f₀ ≤ f(0) + 2 S_z(A) * max_{1 ≤ i < a} (f(i)/z^i)`.
  - `cd_exponent_cancellation`: exact cancellation `h₂(τ) + 2 τ log₂ √(τ/(1-τ)) + log₂(1-τ) = 0`.
  - `cd_exact_collapse`: eq. (14), collapse of all four energy exponents to `a_z - R` on `[R₁(p), 1)`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Real Finset Filter Topology

/-! ### Appendix A, Lemma `lem:krawtchouk_roots`: Tridiagonal Root Bracket -/

/-- Superdiagonal entry `b_j = √((j + 1) * (n - j))` (0-indexed) of the Krawtchouk Jacobi matrix `J_k`. -/
def jacobiSubdiag (n j : ℕ) : ℝ := Real.sqrt (((j + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ))

/-- Symmetric tridiagonal Krawtchouk Jacobi matrix `J_k` of size `k × k`. -/
def jacobiEntry (n k : ℕ) (i j : Fin k) : ℝ :=
  if i.1 + 1 = j.1 then jacobiSubdiag n i.1
  else if j.1 + 1 = i.1 then jacobiSubdiag n j.1
  else 0

lemma jacobiSubdiag_nonneg (n j : ℕ) : 0 ≤ jacobiSubdiag n j := Real.sqrt_nonneg _

lemma jacobiSubdiag_mono {n j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) (hbound : 2 * j₂ + 1 ≤ n) :
    jacobiSubdiag n j₁ ≤ jacobiSubdiag n j₂ := by
  unfold jacobiSubdiag
  apply Real.sqrt_le_sqrt
  have h1 : (j₁ + 1) * (n - j₁) ≤ (j₂ + 1) * (n - j₂) := by
    have hle1 : j₁ ≤ n := by omega
    have hle2 : j₂ ≤ n := by omega
    zify [hle1, hle2]
    nlinarith
  exact_mod_cast h1

/-- **Appendix A, Lemma `lem:krawtchouk_roots` (Gershgorin lower bound on `x₁(t+1)`)**:
    For any eigenvalue `λ` and nonzero eigenvector `v : Fin (t + 1) → ℝ` of `J_{t+1}` with `2 t ≤ n`,
    `λ ≤ 2 √(t (n - t + 1))`, equivalently `(n - λ) / 2 ≥ n / 2 - √(t (n - t + 1))`. -/
theorem gershgorin_tridiagonal_bound {n t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t ≤ n)
    {lam : ℝ} {v : Fin (t + 1) → ℝ} (hv_ne : ∃ i, v i ≠ 0)
    (heig : ∀ i : Fin (t + 1), ∑ j : Fin (t + 1), jacobiEntry n (t + 1) i j * v j = lam * v i) :
    lam ≤ 2 * Real.sqrt ((t : ℝ) * ((n - t + 1 : ℕ) : ℝ)) ∧
    (n : ℝ) / 2 - Real.sqrt ((t : ℝ) * ((n - t + 1 : ℕ) : ℝ)) ≤ ((n : ℝ) - lam) / 2 := by
  -- Pick `i₀` maximizing `|v i|`
  obtain ⟨i₀, _, hi₀max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (t + 1)))
    (fun i => |v i|) Finset.univ_nonempty
  have hv_pos : 0 < |v i₀| := by
    obtain ⟨j, hj⟩ := hv_ne
    exact lt_of_lt_of_le (abs_pos.mpr hj) (hi₀max j (Finset.mem_univ j))
  -- Row sum of `|J_{t+1}|` at row `i₀` is at most `2 * jacobiSubdiag n (t - 1)`
  have hrow : ∑ j : Fin (t + 1), |jacobiEntry n (t + 1) i₀ j| ≤
      2 * Real.sqrt ((t : ℝ) * ((n - t + 1 : ℕ) : ℝ)) := by
    have htop : jacobiSubdiag n (t - 1) = Real.sqrt ((t : ℝ) * ((n - t + 1 : ℕ) : ℝ)) := by
      unfold jacobiSubdiag
      congr 1
      have h1 : t - 1 + 1 = t := by omega
      have h2 : n - (t - 1) = n - t + 1 := by omega
      rw [h1, h2]
    rw [← htop]
    -- At most two nonzero entries in row `i₀`: `j = i₀ + 1` and `j = i₀ - 1`
    have hsum_le : ∑ j : Fin (t + 1), |jacobiEntry n (t + 1) i₀ j| =
        (∑ j ∈ (Finset.univ : Finset (Fin (t + 1))).filter (fun j => i₀.1 + 1 = j.1),
          jacobiSubdiag n i₀.1) +
        (∑ j ∈ (Finset.univ : Finset (Fin (t + 1))).filter (fun j => j.1 + 1 = i₀.1),
          jacobiSubdiag n j.1) := by
      have hsplit : ∀ j : Fin (t + 1),
          |jacobiEntry n (t + 1) i₀ j| =
          (if i₀.1 + 1 = j.1 then jacobiSubdiag n i₀.1 else 0) +
          (if j.1 + 1 = i₀.1 then jacobiSubdiag n j.1 else 0) := by
        intro j
        unfold jacobiEntry
        by_cases h1 : i₀.1 + 1 = j.1
        · have h2 : ¬ j.1 + 1 = i₀.1 := by omega
          simp [h1, h2, abs_of_nonneg (jacobiSubdiag_nonneg n _)]
        · by_cases h2 : j.1 + 1 = i₀.1
          · simp [h1, h2, abs_of_nonneg (jacobiSubdiag_nonneg n _)]
          · simp [h1, h2]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hsum_le]
    have hpart1 : ∑ j ∈ (Finset.univ : Finset (Fin (t + 1))).filter (fun j => i₀.1 + 1 = j.1),
        jacobiSubdiag n i₀.1 ≤ jacobiSubdiag n (t - 1) := by
      have hcard : ((Finset.univ : Finset (Fin (t + 1))).filter (fun j => i₀.1 + 1 = j.1)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        exact Fin.ext ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
      by_cases hne : ((Finset.univ : Finset (Fin (t + 1))).filter (fun j => i₀.1 + 1 = j.1)).Nonempty
      · obtain ⟨j, hj⟩ := hne
        have hlt : i₀.1 ≤ t - 1 := by
          have := (Finset.mem_filter.mp hj).2
          have := j.2
          omega
        have hcard1 : ((Finset.univ : Finset (Fin (t + 1))).filter (fun j => i₀.1 + 1 = j.1)).card = 1 :=
          le_antisymm hcard (Finset.card_pos.mpr ⟨j, hj⟩)
        rw [Finset.sum_const, hcard1, one_nsmul]
        exact jacobiSubdiag_mono hlt (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact jacobiSubdiag_nonneg n _
    have hpart2 : ∑ j ∈ (Finset.univ : Finset (Fin (t + 1))).filter (fun j => j.1 + 1 = i₀.1),
        jacobiSubdiag n j.1 ≤ jacobiSubdiag n (t - 1) := by
      have hcard : ((Finset.univ : Finset (Fin (t + 1))).filter (fun j => j.1 + 1 = i₀.1)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      by_cases hne : ((Finset.univ : Finset (Fin (t + 1))).filter (fun j => j.1 + 1 = i₀.1)).Nonempty
      · obtain ⟨j, hj⟩ := hne
        have hlt : j.1 ≤ t - 1 := by
          have := (Finset.mem_filter.mp hj).2
          have := i₀.2
          omega
        have hsub : ((Finset.univ : Finset (Fin (t + 1))).filter (fun j => j.1 + 1 = i₀.1)) = {j} := by
          ext k; simp only [Finset.mem_singleton]
          constructor
          · intro hk; have := (Finset.mem_filter.mp hk).2; have := (Finset.mem_filter.mp hj).2; exact Fin.ext (by omega)
          · rintro rfl; exact hj
        rw [hsub, Finset.sum_singleton]
        exact jacobiSubdiag_mono hlt (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact jacobiSubdiag_nonneg n _
    linarith
  have hmul : |lam| * |v i₀| ≤ (2 * Real.sqrt ((t : ℝ) * ((n - t + 1 : ℕ) : ℝ))) * |v i₀| := by
    calc |lam| * |v i₀| = |lam * v i₀| := (abs_mul _ _).symm
      _ = |∑ j : Fin (t + 1), jacobiEntry n (t + 1) i₀ j * v j| := by rw [heig i₀]
      _ ≤ ∑ j : Fin (t + 1), |jacobiEntry n (t + 1) i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin (t + 1), |jacobiEntry n (t + 1) i₀ j| * |v j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin (t + 1), |jacobiEntry n (t + 1) i₀ j| * |v i₀| :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi₀max j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : Fin (t + 1), |jacobiEntry n (t + 1) i₀ j|) * |v i₀| := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * Real.sqrt ((t : ℝ) * ((n - t + 1 : ℕ) : ℝ))) * |v i₀| :=
          mul_le_mul_of_nonneg_right hrow hv_pos.le
  have hlam_abs : |lam| ≤ 2 * Real.sqrt ((t : ℝ) * ((n - t + 1 : ℕ) : ℝ)) :=
    le_of_mul_le_mul_right hmul hv_pos
  have hlam : lam ≤ 2 * Real.sqrt ((t : ℝ) * ((n - t + 1 : ℕ) : ℝ)) :=
    le_trans (le_abs_self lam) hlam_abs
  exact ⟨hlam, by linarith⟩

/-- **Appendix A, Lemma `lem:krawtchouk_roots` (Rayleigh-quotient upper bound on `x₁(t)`)**:
    For the indicator vector `v : Fin t → ℝ` supported on the last `m` coordinates (`1 ≤ m ≤ t`, `2 t ≤ n`),
    the Rayleigh quotient `(vᵀ J_t v) / ‖v‖²` is at least `2 * ((m - 1) / m) * √((t - m) * (n - t))`. -/
theorem rayleigh_tridiagonal_bound {n t m : ℕ} (hm1 : 1 ≤ m) (hmt : m ≤ t) (h2t : 2 * t ≤ n) :
    let v : Fin t → ℝ := fun i => if t - m ≤ i.1 then 1 else 0
    (∑ i : Fin t, v i ^ 2) = (m : ℝ) ∧
    (2 * ((m - 1 : ℕ) : ℝ) / (m : ℝ)) * Real.sqrt (((t - m : ℕ) : ℝ) * ((n - t : ℕ) : ℝ)) ≤
      (∑ i : Fin t, ∑ j : Fin t, v i * jacobiEntry n t i j * v j) / (∑ i : Fin t, v i ^ 2) := by
  intro v
  have hnorm : ∑ i : Fin t, v i ^ 2 = (m : ℝ) := by
    have hnat : ((Finset.univ : Finset (Fin t)).filter (fun i => t - m ≤ i.1)).card = m := by
      have hbij : ((Finset.univ : Finset (Fin t)).filter (fun i => t - m ≤ i.1)).card =
          (Finset.range m).card := by
        apply Finset.card_bij (fun i _ => i.1 - (t - m))
        · intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_range]; omega
        · intro i₁ hi₁ i₂ hi₂ h
          rw [Finset.mem_filter] at hi₁ hi₂
          exact Fin.ext (by omega)
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨t - m + k, by omega⟩, ?_, by dsimp only; omega⟩
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
      rw [hbij, Finset.card_range]
    have hsq : ∀ i : Fin t, v i ^ 2 = if t - m ≤ i.1 then 1 else 0 := by
      intro i; simp only [v]; split_ifs <;> norm_num
    simp only [hsq, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    exact_mod_cast hnat
  refine ⟨hnorm, ?_⟩
  rw [hnorm]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm_pos]
  -- Lower bound `∑_{i, j} v_i J_{ij} v_j`: every active pair `(i, i+1)` with `t - m ≤ i < t - 1`
  -- contributes `2 * jacobiSubdiag n i ≥ 2 * √((t - m) * (n - t))`.
  have hquad : ∑ i : Fin t, ∑ j : Fin t, v i * jacobiEntry n t i j * v j ≥
      2 * ((m - 1 : ℕ) : ℝ) * Real.sqrt (((t - m : ℕ) : ℝ) * ((n - t : ℕ) : ℝ)) := by
    -- Split `jacobiEntry` into upper and lower diagonals
    have hsplit : ∑ i : Fin t, ∑ j : Fin t, v i * jacobiEntry n t i j * v j =
        2 * ∑ i ∈ (Finset.univ : Finset (Fin t)).filter (fun i => t - m ≤ i.1 ∧ i.1 + 1 < t),
          jacobiSubdiag n i.1 := by
      have hterm : ∀ i j : Fin t, v i * jacobiEntry n t i j * v j =
          (if i.1 + 1 = j.1 then v i * jacobiSubdiag n i.1 * v j else 0) +
          (if j.1 + 1 = i.1 then v i * jacobiSubdiag n j.1 * v j else 0) := by
        intro i j
        unfold jacobiEntry
        by_cases h1 : i.1 + 1 = j.1
        · have h2 : ¬ j.1 + 1 = i.1 := by omega
          simp [h1, h2]
        · by_cases h2 : j.1 + 1 = i.1
          · simp [h1, h2]
          · simp [h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsym : ∑ i : Fin t, ∑ j : Fin t, (if j.1 + 1 = i.1 then v i * jacobiSubdiag n j.1 * v j else 0) =
          ∑ i : Fin t, ∑ j : Fin t, (if i.1 + 1 = j.1 then v i * jacobiSubdiag n i.1 * v j else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> ring
      rw [hsym, ← two_mul]
      congr 1
      have hinner : ∀ i : Fin t,
          ∑ j : Fin t, (if i.1 + 1 = j.1 then v i * jacobiSubdiag n i.1 * v j else 0) =
          if t - m ≤ i.1 ∧ i.1 + 1 < t then jacobiSubdiag n i.1 else 0 := by
        intro i
        by_cases hlt : i.1 + 1 < t
        · let j₀ : Fin t := ⟨i.1 + 1, hlt⟩
          rw [Finset.sum_eq_single j₀]
          · simp only [j₀, ↓reduceIte, v]
            by_cases htm : t - m ≤ i.1
            · have htm' : t - m ≤ i.1 + 1 := by omega
              simp [htm, htm', hlt]
            · simp [htm]
          · intro j _ hj
            rw [if_neg]; intro h; exact hj (Fin.ext h.symm)
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · rw [if_neg (fun h => hlt h.2)]
          apply Finset.sum_eq_zero; intro j _
          rw [if_neg]; intro h; omega
      simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hsplit]
    have hcard : ((Finset.univ : Finset (Fin t)).filter (fun i => t - m ≤ i.1 ∧ i.1 + 1 < t)).card = m - 1 := by
      have hbij : ((Finset.univ : Finset (Fin t)).filter (fun i => t - m ≤ i.1 ∧ i.1 + 1 < t)).card =
          (Finset.range (m - 1)).card := by
        apply Finset.card_bij (fun i _ => i.1 - (t - m))
        · intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_range]; omega
        · intro i₁ hi₁ i₂ hi₂ h
          rw [Finset.mem_filter] at hi₁ hi₂
          exact Fin.ext (by omega)
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨t - m + k, by omega⟩, ?_, by dsimp only; omega⟩
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
      rw [hbij, Finset.card_range]
    have hle_each : ∀ i ∈ (Finset.univ : Finset (Fin t)).filter (fun i => t - m ≤ i.1 ∧ i.1 + 1 < t),
        Real.sqrt (((t - m : ℕ) : ℝ) * ((n - t : ℕ) : ℝ)) ≤ jacobiSubdiag n i.1 := by
      intro i hi
      rw [Finset.mem_filter] at hi
      unfold jacobiSubdiag
      apply Real.sqrt_le_sqrt
      have hnat : (t - m) * (n - t) ≤ (i.1 + 1) * (n - i.1) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact_mod_cast hnat
    have hsum_ge : ((m - 1 : ℕ) : ℝ) * Real.sqrt (((t - m : ℕ) : ℝ) * ((n - t : ℕ) : ℝ)) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin t)).filter (fun i => t - m ≤ i.1 ∧ i.1 + 1 < t),
          jacobiSubdiag n i.1 := by
      calc ((m - 1 : ℕ) : ℝ) * Real.sqrt (((t - m : ℕ) : ℝ) * ((n - t : ℕ) : ℝ))
          = ∑ _i ∈ (Finset.univ : Finset (Fin t)).filter (fun i => t - m ≤ i.1 ∧ i.1 + 1 < t),
              Real.sqrt (((t - m : ℕ) : ℝ) * ((n - t : ℕ) : ℝ)) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hle_each
    linarith
  linarith

/-! ### Appendix A, Lemma `lem:cauchy_circle`: Modulus Maximization & Identities -/

/-- **Appendix A, Lemma `lem:cauchy_circle` (modulus maximization on `|u| = r`)**:
    For `r ∈ (0, 1)`, `δ' = 1/2 - r / (1 + r²)`, `0 ≤ x ≤ δ' n`, and `c ∈ [-1, 1]`,
    `x log(1 + r² - 2rc) + (n - x) log(1 + r² + 2rc) ≤ x log((1 - r)²) + (n - x) log((1 + r)²)`. -/
theorem cauchy_circle_modulus_max {r n x c : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hn0 : 0 ≤ n) (hx0 : 0 ≤ x) (hx_le : x ≤ (1 / 2 - r / (1 + r ^ 2)) * n)
    (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    x * Real.log (1 + r ^ 2 - 2 * r * c) + (n - x) * Real.log (1 + r ^ 2 + 2 * r * c) ≤
      x * Real.log ((1 - r) ^ 2) + (n - x) * Real.log ((1 + r) ^ 2) := by
  let g : ℝ → ℝ := fun t =>
    x * Real.log (1 + r ^ 2 - 2 * r * t) + (n - x) * Real.log (1 + r ^ 2 + 2 * r * t)
  have h1r : 0 < 1 - r := by linarith
  have hpos_minus : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < 1 + r ^ 2 - 2 * r * t := by
    intro t ht
    have : 2 * r * t ≤ 2 * r := by nlinarith [ht.2]
    nlinarith [sq_nonneg (1 - r)]
  have hpos_plus : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < 1 + r ^ 2 + 2 * r * t := by
    intro t ht
    have : -2 * r ≤ 2 * r * t := by nlinarith [ht.1]
    nlinarith [sq_nonneg (1 - r)]
  have hderiv : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt g
        (2 * r * ((n - 2 * x) * (1 + r ^ 2) - 2 * n * r * t) /
          ((1 + r ^ 2 - 2 * r * t) * (1 + r ^ 2 + 2 * r * t))) t := by
    intro t ht
    have hm := hpos_minus t ht
    have hp := hpos_plus t ht
    have hd1 : HasDerivAt (fun s => 1 + r ^ 2 - 2 * r * s) (-2 * r) t := by
      have hmul : HasDerivAt (fun s => 2 * r * s) (2 * r) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * r)
      simpa using hmul.const_sub (1 + r ^ 2)
    have hd2 : HasDerivAt (fun s => 1 + r ^ 2 + 2 * r * s) (2 * r) t := by
      have hmul : HasDerivAt (fun s => 2 * r * s) (2 * r) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * r)
      exact hmul.const_add (1 + r ^ 2)
    have hlog1 := hd1.log hm.ne'
    have hlog2 := hd2.log hp.ne'
    have hcomb := (hlog1.const_mul x).add (hlog2.const_mul (n - x))
    exact hcomb.congr_deriv (by field_simp [hm.ne', hp.ne']; ring)
  have hmono : MonotoneOn g (Set.Icc (-1 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (-1 : ℝ) 1)
    · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hderiv t ht').deriv]
      have hm := hpos_minus t ht'
      have hp := hpos_plus t ht'
      apply div_nonneg _ (mul_pos hm hp).le
      have h1r2 : 0 < 1 + r ^ 2 := by positivity
      have hnum1 : 2 * n * r ≤ (n - 2 * x) * (1 + r ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_right hx_le h1r2.le
        have halg : (1 / 2 - r / (1 + r ^ 2)) * n * (1 + r ^ 2) =
            (n / 2) * (1 + r ^ 2) - n * r := by
          field_simp [h1r2.ne']
        linarith
      have hnum2 : 2 * n * r * t ≤ 2 * n * r := by nlinarith [ht'.2, mul_nonneg hn0 hr0.le]
      nlinarith
  have hle := hmono ⟨hc1, hc2⟩ ⟨by norm_num, le_rfl⟩ hc2
  simpa only [g, mul_one, show 1 + r ^ 2 - 2 * r = (1 - r) ^ 2 by ring,
    show 1 + r ^ 2 + 2 * r = (1 + r) ^ 2 by ring] using hle

/-- Exact algebraic identities for `r = √(τ' / (1 - τ'))` and `δ' = 1/2 - √(τ'(1 - τ'))`. -/
lemma cauchy_circle_r_identities {τ' z : ℝ} (hτ0 : 0 < τ') (hτ1 : τ' < 1 / 2)
    (hz0 : 0 < z) (hz1 : z < 1) :
    let r := Real.sqrt (τ' / (1 - τ'))
    let δ' := 1 / 2 - Real.sqrt (τ' * (1 - τ'))
    0 < r ∧ r < 1 ∧
    δ' = 1 / 2 - r / (1 + r ^ 2) ∧
    (1 - r) ^ 2 = 2 * δ' / (1 - τ') ∧
    (1 + r) ^ 2 = 2 * (1 - δ') / (1 - τ') ∧
    (τ' < tau1 z → 1 < (1 - r) ^ 2 / ((1 + r) ^ 2 * z)) := by
  intro r δ'
  have h1τ : 0 < 1 - τ' := by linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hτ0 h1τ)
  have hr_sq : r ^ 2 = τ' / (1 - τ') := Real.sq_sqrt (div_nonneg hτ0.le h1τ.le)
  have hr_lt1 : r < 1 := by
    have : r ^ 2 < 1 := by rw [hr_sq, div_lt_one h1τ]; linarith
    nlinarith
  have h1r2 : 1 + r ^ 2 = 1 / (1 - τ') := by
    rw [hr_sq]; field_simp [h1τ.ne']; ring
  have hr_prod : r * (1 - τ') = Real.sqrt (τ' * (1 - τ')) := by
    have h1 : (r * (1 - τ')) ^ 2 = τ' * (1 - τ') := by
      rw [mul_pow, hr_sq]; field_simp [h1τ.ne']
    rw [← Real.sqrt_sq (mul_nonneg hr_pos.le h1τ.le), h1]
  have hδ_eq : δ' = 1 / 2 - r / (1 + r ^ 2) := by
    simp only [δ', h1r2, ← hr_prod]
    field_simp [h1τ.ne']
  have h1mr : (1 - r) ^ 2 = 2 * δ' / (1 - τ') := by
    have : (1 - r) ^ 2 = 1 + r ^ 2 - 2 * r := by ring
    rw [this, hδ_eq, h1r2]
    field_simp [h1τ.ne']
  have h1pr : (1 + r) ^ 2 = 2 * (1 - δ') / (1 - τ') := by
    have : (1 + r) ^ 2 = 1 + r ^ 2 + 2 * r := by ring
    rw [this, hδ_eq, h1r2]
    field_simp [h1τ.ne']; ring
  refine ⟨hr_pos, hr_lt1, hδ_eq, h1mr, h1pr, ?_⟩
  intro hτ_lt
  -- `τ' < τ₁(z)` implies `r < (1 - √z) / (1 + √z)`, hence `(1 - r)/(1 + r) > √z`
  have hsqz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hsqz1 : Real.sqrt z < 1 := by
    have : Real.sqrt z ^ 2 < 1 ^ 2 := by rw [Real.sq_sqrt hz0.le]; linarith
    nlinarith
  have htau1_rat : tau1 z / (1 - tau1 z) = ((1 - Real.sqrt z) / (1 + Real.sqrt z)) ^ 2 := by
    unfold tau1
    have h1z : 0 < 1 + z := by linarith
    have hden : 1 - (1 - Real.sqrt z) ^ 2 / (2 * (1 + z)) = (1 + Real.sqrt z) ^ 2 / (2 * (1 + z)) := by
      field_simp [h1z.ne']
      nlinarith [Real.sq_sqrt hz0.le]
    rw [hden]
    have hpos_den : (1 + Real.sqrt z) ^ 2 ≠ 0 := by positivity
    field_simp [h1z.ne', hpos_den]
  have htau1_lt1 : tau1 z < 1 := by
    unfold tau1
    rw [div_lt_one (by linarith)]
    nlinarith [Real.sq_sqrt hz0.le]
  have hdiv_lt : τ' / (1 - τ') < tau1 z / (1 - tau1 z) := by
    rw [div_lt_div_iff₀ h1τ (by linarith)]
    nlinarith
  rw [htau1_rat, ← hr_sq] at hdiv_lt
  have hr_lt_rat : r < (1 - Real.sqrt z) / (1 + Real.sqrt z) := by
    have hpos_rhs : 0 < (1 - Real.sqrt z) / (1 + Real.sqrt z) := div_pos (by linarith) (by linarith)
    nlinarith
  rw [lt_div_iff₀ (by linarith : 0 < 1 + Real.sqrt z)] at hr_lt_rat
  have hfrac_gt : Real.sqrt z < (1 - r) / (1 + r) := by
    rw [lt_div_iff₀ (by linarith : 0 < 1 + r)]
    linarith
  have hsq_gt : z < ((1 - r) / (1 + r)) ^ 2 := by
    rw [← Real.sq_sqrt hz0.le]
    exact sq_lt_sq' (by linarith) hfrac_gt
  rw [div_pow] at hsq_gt
  rw [one_lt_div (by positivity)]
  rw [lt_div_iff₀ (by positivity)] at hsq_gt
  linarith

/-! ### Theorem 4: Finite-n Christoffel–Darboux Dual Energy Bound & Collapse -/

/-- Exact exponent cancellation in Theorem 4 as `τ' ↑ τ`:
    `h₂(τ) + 2 τ log₂(√(τ / (1 - τ))) + log₂(1 - τ) = 0`. -/
lemma cd_exponent_cancellation {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    h2 τ + 2 * τ * log2 (Real.sqrt (τ / (1 - τ))) + log2 (1 - τ) = 0 := by
  have h1τ : 0 < 1 - τ := by linarith
  have hsqrt : log2 (Real.sqrt (τ / (1 - τ))) = (1 / 2) * (log2 τ - log2 (1 - τ)) := by
    rw [Real.sqrt_eq_rpow, log2_rpow (div_pos hτ0 h1τ), log2_div hτ0.ne' h1τ.ne']
  rw [hsqrt, h2_eq]
  ring

/-- **Theorem 4 (Finite-n Dual Energy Inequality)**:
    For any Delsarte dual certificate `f(i) = ∑_{k=0}^n f_k P_k(t_i)` with `f_k ≥ 0`, `f_0 > 0`,
    `f(i) ≤ 0` for `i ≥ a`, and `f(i) / z^i ≤ B` for `1 ≤ i < a`, every Delsarte-feasible
    spectrum `A` of mass `M` obeys `M f_0 ≤ f(0) + 2 B * delsarteEnergy z A`. -/
theorem cd_dual_energy_finite {n : ℕ} {M z a B : ℝ} {A f_coeff : Fin (n + 1) → ℝ}
    (hz0 : 0 < z) (hB0 : 0 ≤ B) (hA : DelsarteFeasible n M A)
    (hf_nonneg : ∀ k : Fin (n + 1), 0 ≤ f_coeff k)
    (hf_neg : ∀ i : Fin (n + 1), a ≤ (i.1 : ℝ) →
      ∑ k : Fin (n + 1), f_coeff k * krawtchoukNorm n k.1 i.1 ≤ 0)
    (hf_bound : ∀ i : Fin (n + 1), 0 < i.1 → (i.1 : ℝ) < a →
      (∑ k : Fin (n + 1), f_coeff k * krawtchoukNorm n k.1 i.1) / z ^ i.1 ≤ B) :
    M * f_coeff 0 ≤
      (∑ k : Fin (n + 1), f_coeff k * krawtchoukNorm n k.1 0) + 2 * B * delsarteEnergy z A := by
  let f : Fin (n + 1) → ℝ := fun i => ∑ k : Fin (n + 1), f_coeff k * krawtchoukNorm n k.1 i.1
  -- Lower bound: `M * f_coeff 0 ≤ ∑_i A_i f(i)`
  have hlow : M * f_coeff 0 ≤ ∑ i : Fin (n + 1), A i * f i := by
    have hswap : ∑ i : Fin (n + 1), A i * f i =
        ∑ k : Fin (n + 1), f_coeff k * (∑ i : Fin (n + 1), A i * krawtchoukNorm n k.1 i.1) := by
      simp_rw [f, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hswap]
    have h0 : M * f_coeff 0 = f_coeff 0 * (∑ i : Fin (n + 1), A i * krawtchoukNorm n 0 i.1) := by
      have hk0 : ∀ i : Fin (n + 1), krawtchoukNorm n 0 i.1 = 1 := fun i => by
        unfold krawtchoukNorm krawtchouk; simp [realChoose]
      simp_rw [hk0, mul_one, hA.mass_eq, mul_comm]
    rw [h0]
    exact Finset.single_le_sum (fun k _ => mul_nonneg (hf_nonneg k) (hA.krawtchouk_nonneg k))
      (Finset.mem_univ 0)
  -- Upper bound: `∑_i A_i f(i) ≤ f(0) + 2 B * delsarteEnergy z A`
  have hup : ∑ i : Fin (n + 1), A i * f i ≤ f 0 + 2 * B * delsarteEnergy z A := by
    have hsplit : ∑ i : Fin (n + 1), A i * f i =
        A 0 * f 0 + ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1),
          A i * f i := by
      have huniv : (Finset.univ : Finset (Fin (n + 1))) =
          {0} ∪ (Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.1)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          true_and, true_iff]
        by_cases h0 : i = 0
        · exact Or.inl h0
        · exact Or.inr (Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h)))
      have hdisj : Disjoint ({0} : Finset (Fin (n + 1)))
          (Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.1)) := by
        rw [Finset.disjoint_singleton_left, Finset.mem_filter]; simp
      conv_lhs => rw [huniv]
      rw [Finset.sum_union hdisj, Finset.sum_singleton]
    rw [hsplit, hA.A0_eq_one, one_mul]
    unfold delsarteEnergy
    have h2 : 2 * B * ((1 / 2) * ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1),
        A i * z ^ i.1) =
        ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1),
          A i * (B * z ^ i.1) := by
      have : 2 * B * ((1 / 2) * ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1),
          A i * z ^ i.1) =
          B * ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1),
            A i * z ^ i.1 := by ring
      rw [this, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [h2]
    suffices hle : ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1), A i * f i ≤
        ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1), A i * (B * z ^ i.1) by
      linarith
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_filter] at hi
    apply mul_le_mul_of_nonneg_left _ (hA.nonneg i)
    by_cases hia : (i.1 : ℝ) < a
    · have hb := hf_bound i hi.2 hia
      rwa [div_le_iff₀ (pow_pos hz0 i.1)] at hb
    · push Not at hia
      exact le_trans (hf_neg i hia) (mul_nonneg hB0 (pow_nonneg hz0.le i.1))
  have hf0 : f 0 = ∑ k : Fin (n + 1), f_coeff k * krawtchoukNorm n k.1 0 := rfl
  rw [hf0] at hup
  linarith

/-- **Theorem 4, eq. (14) (Exact Collapse on `[R₁(p), 1)`)**:
    Whenever `a_z - R ≤ F_minus z R ≤ F_plus z R ≤ a_z - R` and
    `a_z - R ≤ FD_minus z R ≤ FD_plus z R ≤ a_z - R` (from random coding + Theorem 4 eq. (13)
    + Section 2 repeats comparison), all four energy exponents coincide at `a_z - R`. -/
theorem cd_exact_collapse {z R : ℝ} (hz0 : 0 < z)
    (hR : R1 z ≤ R)
    (hcd : FD_plus z R ≤ Gz z (qParam z) - R)
    (hFD_le : FD_minus z R ≤ FD_plus z R)
    (hF_le : F_minus z R ≤ F_plus z R)
    (hF_le_FD : F_plus z R ≤ FD_plus z R)
    (hrand_F : aParam z - R ≤ F_minus z R)
    (hrand_FD : aParam z - R ≤ FD_minus z R) :
    FD_minus z R = aParam z - R ∧
    FD_plus z R = aParam z - R ∧
    F_minus z R = aParam z - R ∧
    F_plus z R = aParam z - R := by
  rw [Gz_at_q hz0] at hcd
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
