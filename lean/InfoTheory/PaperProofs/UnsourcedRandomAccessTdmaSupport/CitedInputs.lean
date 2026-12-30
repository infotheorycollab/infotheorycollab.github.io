import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Phi

/-! The only published theorem used without proof, and the consequences drawn from it. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-- **Uniqueness of the regular simplex under a peak energy budget.**

Source: M. Su, K. Yang, H. Xu, C.-L. I, "The Equality Cases of the Weak Simplex Conjecture",
arXiv:2608.19093v1 (2026), Theorem 3(b); the inequality itself is A. Mulgund, arXiv:2607.14087 (2026),
Corollaries 2.6 and 2.8. For `M ≥ 2` equiprobable messages, unit-variance white Gaussian noise and
codewords of energy at most `A > 0`, a codebook that maximises the probability of correct
maximum-likelihood decoding is a regular simplex whose codewords all have energy `A`. The source allows
every ambient dimension; the statement below is its case of ambient dimension `d`, for every `d` in
which at least one regular simplex exists, that is `M - 1 ≤ d`. -/
def SimplexUniqueness : Prop :=
  ∀ (M : ℕ), 2 ≤ M → ∀ (d : ℕ), M - 1 ≤ d → ∀ (A : ℝ), 0 < A → ∀ C : Fin M → Euc d, (∀ m, ‖C m‖ ^ 2 ≤ A) →
    (∀ D : Fin M → Euc d, (∀ m, ‖D m‖ ^ 2 ≤ A) → Pc D ≤ Pc C) →
      ∀ i j, ⟪C i, C j⟫ = if i = j then A else -A / (M - 1)

lemma Phi_strictMono {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : Phi x < Phi y := by
  have := Phi_lower hx h.le le_rfl
  have := mul_pos (pdf_pos y) (sub_pos.2 h)
  linarith

/-- The cited statement holds for two messages, in every dimension: a proved instance. -/
theorem simplexUniqueness_two (d : ℕ) (hd : 1 ≤ d) (A : ℝ) (hA : 0 < A) (C : Fin 2 → Euc d)
    (hC : ∀ m, ‖C m‖ ^ 2 ≤ A) (hopt : ∀ D : Fin 2 → Euc d, (∀ m, ‖D m‖ ^ 2 ≤ A) → Pc D ≤ Pc C) (i j : Fin 2) :
    ⟪C i, C j⟫ = if i = j then A else -A / (((2:ℕ):ℝ) - 1) := by
  let e : Euc d := EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1
  have he : ‖e‖ = 1 := by simp [e]
  have hn : ‖√A • e‖ = √A := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
  have h1 := hopt (anti (√A • e)) fun m => by
    fin_cases m
    · show ‖-(√A • e)‖ ^ 2 ≤ A; rw [norm_neg, hn, sq_sqrt hA.le]
    · show ‖√A • e‖ ^ 2 ≤ A; rw [hn, sq_sqrt hA.le]
  rw [Pc_anti', hn, Pc_two] at h1
  have h2 : √A ≤ ‖C 1 - C 0‖ / 2 := by
    by_contra hlt; push Not at hlt
    linarith [Phi_strictMono (by positivity) hlt]
  have h3 : 4 * A ≤ ‖C 1 - C 0‖ ^ 2 := by
    have := pow_le_pow_left₀ (sqrt_nonneg _) h2 2
    rw [sq_sqrt hA.le] at this; linarith
  have h4 := norm_sub_sq_real (C 1) (C 0)
  have h5 := norm_add_sq_real (C 1) (C 0)
  have a0 := hC 0
  have a1 := hC 1
  have h6 : ⟪C 1, C 0⟫ = -A := by nlinarith [sq_nonneg ‖C 1 + C 0‖]
  have h7 : ‖C 0‖ ^ 2 = A := by nlinarith [sq_nonneg ‖C 1 + C 0‖]
  have h8 : ‖C 1‖ ^ 2 = A := by nlinarith [sq_nonneg ‖C 1 + C 0‖]
  have h9 : ⟪C 0, C 1⟫ = -A := by rw [real_inner_comm]; exact h6
  fin_cases i <;> fin_cases j
  · simpa using h7
  · simpa using by rw [h9]; norm_num
  · simpa using by rw [h6]; norm_num
  · simpa using h8

variable {M : ℕ} [NeZero M]

/-- With the cited theorem, optimal single-user constellations span `M - 1` dimensions. -/
theorem R1_eq (hs : SimplexUniqueness) (hM : 2 ≤ M) {A : ℝ} (hA : 0 < A) : R1 M A = M - 1 := by
  refine le_antisymm (R1_le hA.le) ?_
  obtain ⟨C, hC, hdim⟩ : R1 M A ∈ affDim '' Optimal M A := Nat.sInf_mem ((exists_optimal hA.le).image _)
  have hG := hs M hM (M - 1) le_rfl A hA C hC.1 fun D hD => by rw [hC.2]; exact Pc_le_PcStar hD
  have hM1 : (0:ℝ) < M - 1 := by have : (2:ℝ) ≤ M := by exact_mod_cast hM
                                 linarith
  have hind : AffineIndependent ℝ C := by
    rw [affineIndependent_iff]
    intro s w h0 hsum j hj
    have h1 := congrArg (fun x => ⟪x, C j⟫) hsum
    simp only [sum_inner, real_inner_smul_left, inner_zero_left, hG] at h1
    have h2 : ∀ i ∈ s, w i * (if i = j then A else -A / (M - 1)) =
        (-A / (M - 1)) * w i + if i = j then (A + A / (M - 1)) * w j else 0 := fun i _ => by
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, zero_add,
      Finset.sum_ite_eq' s j, if_pos hj] at h1
    have : 0 < A + A / (M - 1) := by positivity
    exact (mul_eq_zero.1 h1).resolve_left this.ne'
  rw [← hdim, affDim, hind.finrank_vectorSpan (n := M - 1) (by rw [Fintype.card_fin]; omega)]

/-- **Corollary (binary payload).** -/
theorem R1_two {A : ℝ} (hA : 0 < A) : R1 2 A = 1 :=
  le_antisymm (R1_le hA.le) (one_le_R1 le_rfl hA)

/-- Exact density for one-bit payloads, no cited input. -/
theorem threshold_binary {ε A₀ : ℝ} (hε : 0 < ε) (hA₀ : 0 < A₀) (hP : Phi (√A₀) = 1 - ε) :
    (∀ μ > 0, ENNReal.ofReal A₀ ≤ limitEnergy 2 μ ε) ∧ ∀ μ > 0, limitEnergy 2 μ ε = ENNReal.ofReal A₀ ↔ μ ≤ 1 := by
  have h := threshold (M := 2) le_rfl hε hA₀ (by rw [PcStar_two hA₀.le]; exact hP)
  simpa [R1_two hA₀] using h

/-- Exact density for every payload size, given the cited uniqueness theorem. -/
theorem threshold_simplex (hs : SimplexUniqueness) (hM : 2 ≤ M) {ε A₀ : ℝ} (hε : 0 < ε) (hA₀ : 0 < A₀)
    (hP : PcStar M A₀ = 1 - ε) :
    ∀ μ > 0, limitEnergy M μ ε = ENNReal.ofReal A₀ ↔ μ ≤ 1 / ((M:ℝ) - 1) := by
  intro μ hμ
  have h := (threshold hM hε hA₀ hP).2 μ hμ
  rw [R1_eq hs hM hA₀, Nat.cast_sub (by omega), Nat.cast_one] at h
  have hM1 : (0:ℝ) < M - 1 := by have : (2:ℝ) ≤ M := by exact_mod_cast hM
                                 linarith
  rw [h, le_div_iff₀ hM1]

/-- The same statement for the energy per bit `A/(2k)` of `k`-bit payloads. -/
theorem threshold_per_bit {k : ℕ} (hk : 1 ≤ k) {ε A₀ : ℝ} (hε : 0 < ε) (hA₀ : 0 < A₀)
    (hP : PcStar (2 ^ k) A₀ = 1 - ε) :
    ∀ μ > 0, limitEnergyPerBit k μ ε = ENNReal.ofReal (A₀ / (2 * k)) ↔ μ * R1 (2 ^ k) A₀ ≤ 1 := by
  intro μ hμ
  haveI : NeZero (2 ^ k) := ⟨by positivity⟩
  have hM : 2 ≤ 2 ^ k := by calc 2 = 2 ^ 1 := rfl
                              _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
  rw [← (threshold hM hε hA₀ hP).2 μ hμ, limitEnergyPerBit]
  have hk0 : (0:ℝ) < 2 * k := by have : (0:ℝ) < k := by exact_mod_cast hk
                                 positivity
  have e : (2 * (k:ℝ≥0∞)) = ENNReal.ofReal (2 * k) := by
    rw [ENNReal.ofReal_mul two_pos.le]; simp
  rw [ENNReal.ofReal_div_of_pos hk0, e]
  have h0 : ENNReal.ofReal (2 * k) ≠ 0 := (ENNReal.ofReal_pos.2 hk0).ne'
  constructor
  · intro h
    have := congrArg (· * ENNReal.ofReal (2 * k)) h
    simpa only [ENNReal.div_mul_cancel h0 ENNReal.ofReal_ne_top] using this
  · intro h; rw [h]

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
