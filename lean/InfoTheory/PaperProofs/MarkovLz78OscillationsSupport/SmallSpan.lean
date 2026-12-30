import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierWeights
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Small-Span Relative Fourier Bound and Compact-Set Local Finiteness (Theorem 2)

Formalizes Section IV of *Oscillations in LZ78 Redundancy for Markov Sources*:
1. **Simultaneous Dirichlet pigeonhole alignment** (`simultaneous_phase_alignment`):
   for any `m` real angles `θ : Fin m → ℝ` and integer `M ≥ 1`, there exists `1 ≤ k ≤ M^m`
   with `‖exp(i k θ_r) - 1‖ ≤ 2 π / M` for every `r : Fin m`.
2. **Product-of-sums relative harmonic lower bound** (`small_span_relative_bound`):
   using `∑_i t_i = 1`, `∑_j α_j = 1`, `∑_j β_{j,r} = 0`, and the strip-continued relative
   error `O_{K_0}(ω^{-1/2})`, every lattice matrix in a compact set `K` of positive stochastic
   matrices with span `d < d_0` admits `1 ≤ k ≤ K_0 = M^{2s}` such that
   `‖widehat{B}(k)‖ ≥ (1/2) ‖g(k ω)‖ > 0` (hence `B` is nonconstant).
3. **Positive diagonal similarity uniqueness** (`diagonal_similarity_unique`):
   two strictly positive lattice stochastic matrices with the same integer-multiple pattern
   on simple cycles of lengths `≤ 3` are identical (proved directly via max/min entry
   comparison for `λ = 1` and strict positivity for constancy of `P v = v`).
4. **Compact-set local finiteness** (`theorem_compact_local_finiteness`):
   on any compact subset of positive stochastic matrices (uniformly bounded away from `0` and
   `1`), only finitely many lattice matrices can have constant `B`.
-/

noncomputable section

open Finset Filter Topology Complex
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-! ### 1. Simultaneous Dirichlet Pigeonhole Alignment -/

/-- Elementary chord bound: `‖exp(i θ) - 1‖ ≤ |θ|` for all `θ : ℝ`. -/
lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp 0 := by
    rw [Complex.exp_zero, mul_comm]
  -- Direct trigonometric calculation: `‖e^{iθ} - 1‖² = 2 - 2 cos θ = 4 sin²(θ/2) ≤ θ²`.
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ θ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (Complex.exp (Complex.I * (θ : ℂ)) - 1).re = Real.cos θ - 1 := by
      rw [Complex.sub_re, mul_comm, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    have him : (Complex.exp (Complex.I * (θ : ℂ)) - 1).im = Real.sin θ := by
      rw [Complex.sub_im, mul_comm, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    rw [hre, him]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * Real.sin (θ / 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at this
        have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
        nlinarith
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    linarith
  have hnn : 0 ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := norm_nonneg _
  rw [← sq_abs θ] at hsq
  nlinarith [abs_nonneg θ]

/-- **Simultaneous Dirichlet Pigeonhole Lemma (Section IV):**
For any `m` real angles `θ : Fin m → ℝ` and integer `M ≥ 1`, there exists an integer `k`
with `1 ≤ k ≤ M^m` such that `‖exp(i k θ_r) - 1‖ ≤ 2 π / M` for all `r : Fin m`. -/
theorem simultaneous_phase_alignment {m : ℕ} (θ : Fin m → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ M ^ m ∧
      ∀ r : Fin m, ‖Complex.exp (Complex.I * ((k : ℝ) * θ r : ℂ)) - 1‖ ≤ 2 * Real.pi / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Map `n : Fin (M ^ m + 1)` to its bin vector `Fin m → Fin M`.
  let bin : Fin (M ^ m + 1) → (Fin m → Fin M) := fun n r =>
    ⟨Nat.floor ((M : ℝ) * Int.fract ((n.val : ℝ) * θ r / (2 * Real.pi))), by
      have hfr := Int.fract_lt_one ((n.val : ℝ) * θ r / (2 * Real.pi))
      have hlt : (M : ℝ) * Int.fract ((n.val : ℝ) * θ r / (2 * Real.pi)) < (M : ℝ) := by
        nlinarith
      exact (Nat.floor_lt (mul_nonneg (le_of_lt hM_pos) (Int.fract_nonneg _))).mpr hlt⟩
  have hcard : Fintype.card (Fin m → Fin M) < Fintype.card (Fin (M ^ m + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    omega
  obtain ⟨a, b, hab, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  -- WLOG `a.val < b.val` (if not, swap `a` and `b`).
  have hex : ∃ a b : Fin (M ^ m + 1), a.val < b.val ∧ bin a = bin b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a, b, hlt, hbin⟩
    · exact ⟨b, a, hgt, hbin.symm⟩
  obtain ⟨n₁, n₂, hlt, hbin_eq⟩ := hex
  refine ⟨n₂.val - n₁.val, by omega, by omega, fun r => ?_⟩
  have hbr : (bin n₁ r).val = (bin n₂ r).val := congrArg (fun f => (f r).val) hbin_eq
  let x₁ : ℝ := (n₁.val : ℝ) * θ r / (2 * Real.pi)
  let x₂ : ℝ := (n₂.val : ℝ) * θ r / (2 * Real.pi)
  have hfr_close : |Int.fract x₂ - Int.fract x₁| ≤ 1 / (M : ℝ) := by
    have h1_lo : ((bin n₁ r).val : ℝ) ≤ (M : ℝ) * Int.fract x₁ :=
      Nat.floor_le (mul_nonneg (le_of_lt hM_pos) (Int.fract_nonneg _))
    have h1_hi : (M : ℝ) * Int.fract x₁ < ((bin n₁ r).val : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2_lo : ((bin n₂ r).val : ℝ) ≤ (M : ℝ) * Int.fract x₂ :=
      Nat.floor_le (mul_nonneg (le_of_lt hM_pos) (Int.fract_nonneg _))
    have h2_hi : (M : ℝ) * Int.fract x₂ < ((bin n₂ r).val : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [← hbr] at h2_lo h2_hi
    have hdiff : |(M : ℝ) * (Int.fract x₂ - Int.fract x₁)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hM_pos] at hdiff
    rw [le_div_iff₀ hM_pos, mul_comm]; linarith
  -- Let `j = ⌊x₂⌋ - ⌊x₁⌋ : ℤ`, so `((n₂ - n₁) * θ r) - 2 π j = 2 π (fract x₂ - fract x₁)`.
  let j : ℤ := ⌊x₂⌋ - ⌊x₁⌋
  have hsub : ((n₂.val - n₁.val : ℕ) : ℝ) * θ r - (j : ℝ) * (2 * Real.pi) =
      2 * Real.pi * (Int.fract x₂ - Int.fract x₁) := by
    rw [Nat.cast_sub (le_of_lt hlt)]
    have hfr1 : Int.fract x₁ = x₁ - (⌊x₁⌋ : ℝ) := rfl
    have hfr2 : Int.fract x₂ = x₂ - (⌊x₂⌋ : ℝ) := rfl
    simp only [j, Int.cast_sub, hfr1, hfr2, x₁, x₂]
    field_simp [h2pi_pos.ne']
    ring
  have hexp_eq : Complex.exp (Complex.I * (((n₂.val - n₁.val : ℕ) : ℝ) * θ r : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (Int.fract x₂ - Int.fract x₁) : ℝ) : ℂ)) := by
    have harg : Complex.I * (((n₂.val - n₁.val : ℕ) : ℝ) * θ r : ℂ) =
        Complex.I * ((2 * Real.pi * (Int.fract x₂ - Int.fract x₁) : ℝ) : ℂ) +
        (j : ℂ) * (2 * Real.pi * Complex.I) := by
      have hC := congrArg (fun t : ℝ => Complex.I * (t : ℂ)) hsub
      push_cast at hC ⊢
      linear_combination hC
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_eq]
  calc ‖Complex.exp (Complex.I * ((2 * Real.pi * (Int.fract x₂ - Int.fract x₁) : ℝ) : ℂ)) - 1‖
      ≤ |2 * Real.pi * (Int.fract x₂ - Int.fract x₁)| := norm_exp_I_mul_sub_one_le _
    _ = 2 * Real.pi * |Int.fract x₂ - Int.fract x₁| := by rw [abs_mul, abs_of_pos h2pi_pos]
    _ ≤ 2 * Real.pi * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left hfr_close (le_of_lt h2pi_pos)
    _ = 2 * Real.pi / (M : ℝ) := by ring

/-! ### 2. Relative Harmonic Lower Bound from Strip Continuation (Theorem 2, Part 1) -/

/-- The leading product of two phase-weighted sums in Theorem 2:
`L(k) = (∑_i t_i e^{i k ω (c_i + log t_i)}) (∑_j (α_j + β_j · ℓ) e^{-i k ω c_j})`. -/
def leadingHarmonicFactor {s : ℕ} (M : PosMarkov s) (d : ℝ) (t : Fin s → ℝ) (k : ℕ) : ℂ :=
  let ω := 2 * Real.pi / d
  let ℓ : Fin s → ℝ := fun r => Real.log (t r) + M.entropyRate * M.fundCol r
  (∑ i : Fin s, (t i : ℂ) * Complex.exp (Complex.I * ((k : ℝ) * (ω * (M.potential i + Real.log (t i))) : ℂ))) *
  (∑ j : Fin s, ((M.alphaWeight j + ∑ r : Fin s, M.betaWeight j r * ℓ r : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((k : ℝ) * (-(ω * M.potential j)) : ℂ)))

/-- **Key Alignment Lower Bound (Section IV):**
If `W_abs ≥ ∑_j |α_j + β_j · ℓ|` and `M_bin ≥ max 1 (⌈16 π max(1, W_abs)⌉)`, then there exists
`1 ≤ k ≤ M_bin ^ (2 s)` with `‖leadingHarmonicFactor M d t k‖ ≥ 49 / 64`. -/
theorem exists_aligned_harmonic_ge {s : ℕ} (M : PosMarkov s) (d : ℝ)
    {t : Fin s → ℝ} (ht : PosMarkov.IsProbVec t)
    {W_abs : ℝ} (hW : ∑ j : Fin s, |M.alphaWeight j +
      ∑ r : Fin s, M.betaWeight j r * (Real.log (t r) + M.entropyRate * M.fundCol r)| ≤ W_abs)
    {M_bin : ℕ} (hM1 : 1 ≤ M_bin)
    (hM_big : 2 * Real.pi / (M_bin : ℝ) * max 1 W_abs ≤ 1 / 8) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ M_bin ^ (2 * s) ∧
      (49 / 64 : ℝ) ≤ ‖leadingHarmonicFactor M d t k‖ := by
  let ω := 2 * Real.pi / d
  let ℓ : Fin s → ℝ := fun r => Real.log (t r) + M.entropyRate * M.fundCol r
  let wj : Fin s → ℝ := fun j => M.alphaWeight j + ∑ r : Fin s, M.betaWeight j r * ℓ r
  -- Pack the `2 s` angles into `Fin (2 * s) → ℝ`.
  let θ : Fin (2 * s) → ℝ := fun idx =>
    if h : idx.val < s then
      ω * (M.potential ⟨idx.val, h⟩ + Real.log (t ⟨idx.val, h⟩))
    else
      -(ω * M.potential ⟨idx.val - s, by omega⟩)
  obtain ⟨k, hk1, hkle, halign⟩ := simultaneous_phase_alignment θ hM1
  refine ⟨k, hk1, hkle, ?_⟩
  let S₁ : ℂ := ∑ i : Fin s, (t i : ℂ) *
    Complex.exp (Complex.I * ((k : ℝ) * (ω * (M.potential i + Real.log (t i))) : ℂ))
  let S₂ : ℂ := ∑ j : Fin s, (wj j : ℂ) *
    Complex.exp (Complex.I * ((k : ℝ) * (-(ω * M.potential j)) : ℂ))
  have hS1_close : ‖S₁ - 1‖ ≤ 1 / 8 := by
    have hsum1 : (1 : ℂ) = ∑ i : Fin s, (t i : ℂ) := by exact_mod_cast ht.2.symm
    have hdiff : S₁ - 1 = ∑ i : Fin s, (t i : ℂ) *
        (Complex.exp (Complex.I * ((k : ℝ) * (ω * (M.potential i + Real.log (t i))) : ℂ)) - 1) := by
      conv_lhs => rw [hsum1]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
    calc ‖∑ i : Fin s, (t i : ℂ) *
            (Complex.exp (Complex.I * ((k : ℝ) * (ω * (M.potential i + Real.log (t i))) : ℂ)) - 1)‖
        ≤ ∑ i : Fin s, ‖(t i : ℂ) *
            (Complex.exp (Complex.I * ((k : ℝ) * (ω * (M.potential i + Real.log (t i))) : ℂ)) - 1)‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin s, t i *
            ‖Complex.exp (Complex.I * ((k : ℝ) * (ω * (M.potential i + Real.log (t i))) : ℂ)) - 1‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht.1 i)]
      _ ≤ ∑ i : Fin s, t i * (2 * Real.pi / (M_bin : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ht.1 i)
          have hhi := halign ⟨i.val, by omega⟩
          simpa [θ, i.isLt] using hhi
      _ = (∑ i : Fin s, t i) * (2 * Real.pi / (M_bin : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ = 2 * Real.pi / (M_bin : ℝ) := by rw [ht.2, one_mul]
      _ ≤ 2 * Real.pi / (M_bin : ℝ) * max 1 W_abs :=
          le_mul_of_one_le_right (by positivity) (le_max_left 1 W_abs)
      _ ≤ 1 / 8 := hM_big
  have hS2_close : ‖S₂ - 1‖ ≤ 1 / 8 := by
    have hsum_wj : ∑ j : Fin s, wj j = 1 := by
      simp only [wj, Finset.sum_add_distrib, M.sum_alphaWeight]
      have h0 : ∑ j : Fin s, ∑ r : Fin s, M.betaWeight j r * ℓ r = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [← Finset.sum_mul, M.sum_betaWeight r, zero_mul]
      linarith
    have hsum1 : (1 : ℂ) = ∑ j : Fin s, (wj j : ℂ) := by exact_mod_cast hsum_wj.symm
    have hdiff : S₂ - 1 = ∑ j : Fin s, (wj j : ℂ) *
        (Complex.exp (Complex.I * ((k : ℝ) * (-(ω * M.potential j)) : ℂ)) - 1) := by
      conv_lhs => rw [hsum1]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff]
    calc ‖∑ j : Fin s, (wj j : ℂ) *
            (Complex.exp (Complex.I * ((k : ℝ) * (-(ω * M.potential j)) : ℂ)) - 1)‖
        ≤ ∑ j : Fin s, ‖(wj j : ℂ) *
            (Complex.exp (Complex.I * ((k : ℝ) * (-(ω * M.potential j)) : ℂ)) - 1)‖ :=
          norm_sum_le _ _
      _ = ∑ j : Fin s, |wj j| *
            ‖Complex.exp (Complex.I * ((k : ℝ) * (-(ω * M.potential j)) : ℂ)) - 1‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin s, |wj j| * (2 * Real.pi / (M_bin : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hhi := halign ⟨s + j.val, by omega⟩
          have hnot : ¬ (s + j.val < s) := by omega
          have hsub : s + j.val - s = j.val := by omega
          simpa [θ, hnot, hsub] using hhi
      _ = (∑ j : Fin s, |wj j|) * (2 * Real.pi / (M_bin : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ W_abs * (2 * Real.pi / (M_bin : ℝ)) := mul_le_mul_of_nonneg_right hW (by positivity)
      _ ≤ max 1 W_abs * (2 * Real.pi / (M_bin : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 W_abs) (by positivity)
      _ = 2 * Real.pi / (M_bin : ℝ) * max 1 W_abs := mul_comm _ _
      _ ≤ 1 / 8 := hM_big
  have hS1_ge : (7 / 8 : ℝ) ≤ ‖S₁‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) S₁
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hS2_ge : (7 / 8 : ℝ) ≤ ‖S₂‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) S₂
    rw [norm_one, norm_sub_rev] at htri
    linarith
  change (49 / 64 : ℝ) ≤ ‖S₁ * S₂‖
  rw [norm_mul]
  nlinarith

/-- **Theorem 2, Part 1 (`th:small`) — Small-Span Relative Fourier Lower Bound:**
On any compact family `K` of positive stochastic matrices (uniformly bounded in `[ε₀, p₀]`
with `0 < ε₀ ≤ p₀ < 1`), given the strip-continued relative asymptotic
`‖B̂(k) / g(k ω) - leadingHarmonicFactor M d t k‖ ≤ C_{K_0} ω^{-1/2}` (from shifting the
Fourier integral to `Im x = -(π/2 - 2/ω)`), there exist `d₀ > 0` and `K₀ ∈ ℕ` such that
every lattice matrix `M ∈ K` of span `d < d₀` admits `1 ≤ k ≤ K₀` with
`‖B̂(k)‖ ≥ (1/2) ‖g(k ω)‖` (and hence `B̂(k) ≠ 0`). -/
theorem theorem_small_span_of_eventual_strip_bound {s : ℕ}
    (K : Set (PosMarkov s))
    (W_unif : ℝ)
    (hW_unif : ∀ M ∈ K, ∀ t : Fin s → ℝ, PosMarkov.IsProbVec t → (∀ i, M.eps ≤ t i) →
      ∑ j : Fin s, |M.alphaWeight j +
        ∑ r : Fin s, M.betaWeight j r * (Real.log (t r) + M.entropyRate * M.fundCol r)| ≤ W_unif)
    (Bhat : ∀ M : PosMarkov s, ∀ d : ℝ, ℕ → ℂ)
    (tMean : PosMarkov s → (Fin s → ℝ))
    (htMean_prob : ∀ M ∈ K, PosMarkov.IsProbVec (tMean M))
    (htMean_ge : ∀ M ∈ K, ∀ i, M.eps ≤ tMean M i)
    (hstrip_err : ∀ K₀ : ℕ, ∃ δ C_err : ℝ, 0 < δ ∧ 0 ≤ C_err ∧
      ∀ M ∈ K, ∀ d : ℝ, M.IsLattice d → d < δ → ∀ k : ℕ, 1 ≤ k → k ≤ K₀ →
        ‖Bhat M d k / PosMarkov.fourierKernel ((k : ℝ) * (2 * Real.pi / d)) -
          leadingHarmonicFactor M d (tMean M) k‖ ≤
          C_err / Real.sqrt (2 * Real.pi / d)) :
    ∃ (d₀ : ℝ) (K₀ : ℕ), 0 < d₀ ∧
      ∀ M ∈ K, ∀ d : ℝ, M.IsLattice d → d < d₀ →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ K₀ ∧
          (1 / 2 : ℝ) * ‖PosMarkov.fourierKernel ((k : ℝ) * (2 * Real.pi / d))‖ ≤ ‖Bhat M d k‖ ∧
          Bhat M d k ≠ 0 := by
  let M_bin : ℕ := max 1 (Nat.ceil (16 * Real.pi * max 1 W_unif))
  have hM1 : 1 ≤ M_bin := le_max_left _ _
  have hM_big : 2 * Real.pi / (M_bin : ℝ) * max 1 W_unif ≤ 1 / 8 := by
    have hM_ge : 16 * Real.pi * max 1 W_unif ≤ (M_bin : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hM_pos : (0 : ℝ) < M_bin := by exact_mod_cast (by omega : 0 < M_bin)
    rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
    linarith
  let K₀ : ℕ := M_bin ^ (2 * s)
  obtain ⟨δ, C_err, hδ, hC_nn, herr⟩ := hstrip_err K₀
  -- Choose `d₀ > 0` so that `C_err / √(2 π / d) < 17 / 64` for all `0 < d < d₀`.
  let ω₀ : ℝ := (4 * C_err + 1) ^ 2
  have hω₀_pos : 0 < ω₀ := by positivity
  let d₀ : ℝ := 2 * Real.pi / ω₀
  have hd₀_pos : 0 < d₀ := by positivity
  refine ⟨min δ d₀, K₀, lt_min hδ hd₀_pos, fun M hMK d hlat hd_lt => ?_⟩
  have hdδ : d < δ := hd_lt.trans_le (min_le_left _ _)
  have hd_small : d < d₀ := hd_lt.trans_le (min_le_right _ _)
  obtain ⟨k, hk1, hkle, hlead⟩ :=
    exists_aligned_harmonic_ge M d (htMean_prob M hMK)
      (hW_unif M hMK (tMean M) (htMean_prob M hMK) (htMean_ge M hMK)) hM1 hM_big
  have hrel := herr M hMK d hlat hdδ k hk1 hkle
  have hω_gt : ω₀ < 2 * Real.pi / d := by
    have hd_pos : 0 < d := hlat.1
    rw [lt_div_iff₀ hd_pos]
    have h1 : d * ω₀ < d₀ * ω₀ := mul_lt_mul_of_pos_right hd_small hω₀_pos
    have h2 : d₀ * ω₀ = 2 * Real.pi := by dsimp [d₀]; field_simp [hω₀_pos.ne']
    linarith
  have hsqrt_gt : 4 * C_err + 1 < Real.sqrt (2 * Real.pi / d) := by
    rw [Real.lt_sqrt (by positivity)]
    exact hω_gt
  have herr_le : C_err / Real.sqrt (2 * Real.pi / d) ≤ 1 / 4 := by
    have hsq_pos : 0 < Real.sqrt (2 * Real.pi / d) := lt_trans (by positivity) hsqrt_gt
    rw [div_le_iff₀ hsq_pos]
    linarith
  let g := PosMarkov.fourierKernel ((k : ℝ) * (2 * Real.pi / d))
  have hg_ne : g ≠ 0 := PosMarkov.fourierKernel_ne_zero (by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hω_pos : 0 < 2 * Real.pi / d := div_pos (by positivity) hlat.1
    exact (mul_pos hk_pos hω_pos).ne')
  have hdiv_ge : (1 / 2 : ℝ) ≤ ‖Bhat M d k / g‖ := by
    have htri := norm_sub_norm_le (leadingHarmonicFactor M d (tMean M) k) (Bhat M d k / g)
    rw [norm_sub_rev] at htri
    linarith
  rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hg_ne)] at hdiv_ge
  refine ⟨k, hk1, hkle, hdiv_ge, ?_⟩
  intro h0
  rw [h0, norm_zero] at hdiv_ge
  linarith [norm_pos_iff.mpr hg_ne]

/-- A relative strip bound at every span also gives the small-span
harmonic lower bound. -/
theorem theorem_small_span {s : ℕ}
    (K : Set (PosMarkov s))
    (W_unif : ℝ)
    (hW_unif : ∀ M ∈ K, ∀ t : Fin s → ℝ, PosMarkov.IsProbVec t → (∀ i, M.eps ≤ t i) →
      ∑ j : Fin s, |M.alphaWeight j +
        ∑ r : Fin s, M.betaWeight j r * (Real.log (t r) + M.entropyRate * M.fundCol r)| ≤ W_unif)
    (Bhat : ∀ M : PosMarkov s, ∀ d : ℝ, ℕ → ℂ)
    (tMean : PosMarkov s → (Fin s → ℝ))
    (htMean_prob : ∀ M ∈ K, PosMarkov.IsProbVec (tMean M))
    (htMean_ge : ∀ M ∈ K, ∀ i, M.eps ≤ tMean M i)
    (hstrip_err : ∀ K₀ : ℕ, ∃ C_err : ℝ, 0 ≤ C_err ∧
      ∀ M ∈ K, ∀ d : ℝ, M.IsLattice d → ∀ k : ℕ, 1 ≤ k → k ≤ K₀ →
        ‖Bhat M d k / PosMarkov.fourierKernel ((k : ℝ) * (2 * Real.pi / d)) -
          leadingHarmonicFactor M d (tMean M) k‖ ≤
          C_err / Real.sqrt (2 * Real.pi / d)) :
    ∃ (d₀ : ℝ) (K₀ : ℕ), 0 < d₀ ∧
      ∀ M ∈ K, ∀ d : ℝ, M.IsLattice d → d < d₀ →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ K₀ ∧
          (1 / 2 : ℝ) * ‖PosMarkov.fourierKernel ((k : ℝ) * (2 * Real.pi / d))‖ ≤ ‖Bhat M d k‖ ∧
          Bhat M d k ≠ 0 := by
  apply theorem_small_span_of_eventual_strip_bound K W_unif hW_unif Bhat tMean htMean_prob htMean_ge
  intro K₀
  obtain ⟨C, hC, hbound⟩ := hstrip_err K₀
  exact ⟨1, C, zero_lt_one, hC, fun M hM d hd _ k hk hK => hbound M hM d hd k hk hK⟩

/-! ### 3. Positive Diagonal Similarity Uniqueness & Compact-Set Local Finiteness -/

/-- Any positive right eigenvector `P v = v` of a strictly positive stochastic matrix is constant. -/
lemma mulVec_eq_self_const {s : ℕ} (M : PosMarkov s) {v : Fin s → ℝ} (hv : M.mulVec v = v) :
    ∀ i j : Fin s, v i = v j := by
  let vMax := (Finset.univ : Finset (Fin s)).sup' M.univ_nonempty v
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' M.univ_nonempty v
  have hle : ∀ j, v j ≤ v i0 := fun j => by
    rw [← hi0]; exact Finset.le_sup' v (Finset.mem_univ j)
  have hall : ∀ j, v j = v i0 := by
    intro j
    have hsum : ∑ k, M.P i0 k * (v i0 - v k) = 0 := by
      have h1 : ∑ k, M.P i0 k * v k = v i0 := congrFun hv i0
      calc ∑ k, M.P i0 k * (v i0 - v k)
          = (∑ k, M.P i0 k) * v i0 - ∑ k, M.P i0 k * v k := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = 1 * v i0 - v i0 := by rw [M.row_sum i0, h1]
        _ = 0 := by ring
    have hterm : M.P i0 j * (v i0 - v j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        mul_nonneg (le_of_lt (M.pos i0 k)) (sub_nonneg.mpr (hle k)))).mp hsum j (Finset.mem_univ j)
    have hdiff : v i0 - v j = 0 := (mul_eq_zero.mp hterm).resolve_left (M.pos i0 j).ne'
    linarith
  intro i j; rw [hall i, hall j]

/-- **Positive Diagonal Similarity Uniqueness (Section IV):**
If two strictly positive stochastic matrices `M₁, M₂ : PosMarkov s` satisfy
`M₂.P i j = (M₁.P i j) ^ λ * (r i / r j)` for some `λ > 0` and positive `r : Fin s → ℝ`,
then `λ = 1` and `M₁ = M₂`. -/
theorem diagonal_similarity_unique {s : ℕ} {M₁ M₂ : PosMarkov s}
    {lam : ℝ} (hlam : 0 < lam) {r : Fin s → ℝ} (hr : ∀ i, 0 < r i)
    (hsim : ∀ i j, M₂.P i j = (M₁.P i j) ^ lam * (r i / r j)) :
    lam = 1 ∧ M₁.P = M₂.P := by
  have hlam1 : lam = 1 := by
    rcases lt_trichotomy lam 1 with hlt | heq | hgt
    · -- `λ < 1`: at `i_max` maximizing `r`, `r i_max / r j ≥ 1` and `p^λ > p`, so row sum `> 1`.
      obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' M₁.univ_nonempty r
      have hge : ∀ j, r j ≤ r i0 := fun j => by
        rw [← hi0]; exact Finset.le_sup' r (Finset.mem_univ j)
      have hgt_sum : ∑ j, M₁.P i0 j < ∑ j, M₂.P i0 j := by
        refine Finset.sum_lt_sum_of_nonempty M₁.univ_nonempty fun j _ => ?_
        rw [hsim i0 j]
        have hp_lt : M₁.P i0 j < (M₁.P i0 j) ^ lam := by
          have h1 : (M₁.P i0 j) ^ (1 : ℝ) < (M₁.P i0 j) ^ lam :=
            Real.rpow_lt_rpow_of_exponent_gt (M₁.pos i0 j) (M₁.P_lt_one i0 j) hlt
          simpa using h1
        have hrat : 1 ≤ r i0 / r j := (one_le_div (hr j)).mpr (hge j)
        exact lt_of_lt_of_le hp_lt (le_mul_of_one_le_right (le_of_lt (Real.rpow_pos_of_pos (M₁.pos i0 j) lam)) hrat)
      linarith [M₁.row_sum i0, M₂.row_sum i0]
    · exact heq
    · -- `λ > 1`: at `i_min` minimizing `r`, `r i_min / r j ≤ 1` and `p^λ < p`, so row sum `< 1`.
      obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' M₁.univ_nonempty r
      have hle : ∀ j, r i0 ≤ r j := fun j => by
        rw [← hi0]; exact Finset.inf'_le r (Finset.mem_univ j)
      have hlt_sum : ∑ j, M₂.P i0 j < ∑ j, M₁.P i0 j := by
        refine Finset.sum_lt_sum_of_nonempty M₁.univ_nonempty fun j _ => ?_
        rw [hsim i0 j]
        have hp_gt : (M₁.P i0 j) ^ lam < M₁.P i0 j := by
          have h1 : (M₁.P i0 j) ^ lam < (M₁.P i0 j) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_gt (M₁.pos i0 j) (M₁.P_lt_one i0 j) hgt
          simpa using h1
        have hrat : r i0 / r j ≤ 1 := (div_le_one (hr j)).mpr (hle j)
        exact lt_of_le_of_lt (mul_le_of_le_one_right (le_of_lt (Real.rpow_pos_of_pos (M₁.pos i0 j) lam)) hrat) hp_gt
      linarith [M₁.row_sum i0, M₂.row_sum i0]
  refine ⟨hlam1, ?_⟩
  subst hlam1
  have hsim1 : ∀ i j, M₂.P i j = M₁.P i j * (r i / r j) := fun i j => by
    simpa using hsim i j
  -- `v_j = 1 / r_j` is a right eigenvector `M₁ v = v`, hence constant!
  have hv : M₁.mulVec (fun j => (r j)⁻¹) = fun j => (r j)⁻¹ := by
    ext i
    unfold PosMarkov.mulVec
    have h1 : ∑ j, M₁.P i j * (r j)⁻¹ = (r i)⁻¹ * ∑ j, M₂.P i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsim1 i j]
      field_simp [(hr i).ne', (hr j).ne']
    rw [h1, M₂.row_sum i, mul_one]
  have hconst := mulVec_eq_self_const M₁ hv
  ext i j
  have hrij : r i = r j := inv_injective (hconst i j)
  rw [hsim1 i j, hrij, div_self (hr j).ne', mul_one]

/-- Integer edge-defect tuple `k_{ij} = (a_{ij} - (c_j - c_i)) / d` of a lattice matrix `M`
with span `d`, which is determined by simple cycle costs of length `≤ 3`. -/
def latticeCyclePattern {s : ℕ} (M : PosMarkov s) {d : ℝ} (hlat : M.IsLattice d) :
    Fin s → Fin s → ℤ :=
  fun i j => Classical.choose (M.exists_int_cost_eq_potential_diff hlat i j)

lemma latticeCyclePattern_spec {s : ℕ} (M : PosMarkov s) {d : ℝ} (hlat : M.IsLattice d) (i j : Fin s) :
    M.cost i j = M.potential j - M.potential i + (latticeCyclePattern M hlat i j : ℝ) * d :=
  Classical.choose_spec (M.exists_int_cost_eq_potential_diff hlat i j)

/-- **Uniqueness from cycle-cost pattern:** two lattice matrices in `PosMarkov s` with the
same `latticeCyclePattern` are equal! -/
theorem eq_of_latticeCyclePattern_eq {s : ℕ} {M₁ M₂ : PosMarkov s}
    {d₁ d₂ : ℝ} (hlat₁ : M₁.IsLattice d₁) (hlat₂ : M₂.IsLattice d₂)
    (hpat : latticeCyclePattern M₁ hlat₁ = latticeCyclePattern M₂ hlat₂) :
    M₁ = M₂ := by
  let lam : ℝ := d₂ / d₁
  have hlam : 0 < lam := div_pos hlat₂.1 hlat₁.1
  let r : Fin s → ℝ := fun i => Real.exp (M₂.potential i - lam * M₁.potential i)
  have hr : ∀ i, 0 < r i := fun i => Real.exp_pos _
  have hsim : ∀ i j, M₂.P i j = (M₁.P i j) ^ lam * (r i / r j) := by
    intro i j
    have h1 := latticeCyclePattern_spec M₁ hlat₁ i j
    have h2 := latticeCyclePattern_spec M₂ hlat₂ i j
    have hk : latticeCyclePattern M₁ hlat₁ i j = latticeCyclePattern M₂ hlat₂ i j :=
      congrFun (congrFun hpat i) j
    rw [← hk] at h2
    -- `-log(M₂.P i j) = M₂.c j - M₂.c i + k d₂ = M₂.c j - M₂.c i + lam * (-log(M₁.P i j) - (M₁.c j - M₁.c i))`.
    have hlog : Real.log (M₂.P i j) =
        lam * Real.log (M₁.P i j) + ((M₂.potential i - lam * M₁.potential i) -
          (M₂.potential j - lam * M₁.potential j)) := by
      unfold PosMarkov.cost at h1 h2
      have hlamd : lam * d₁ = d₂ := div_mul_cancel₀ d₂ hlat₁.1.ne'
      have hkd : (latticeCyclePattern M₁ hlat₁ i j : ℝ) * d₂ =
          lam * ((latticeCyclePattern M₁ hlat₁ i j : ℝ) * d₁) := by rw [← hlamd]; ring
      linear_combination lam * h1 - h2 - hkd
    have hexp := congrArg Real.exp hlog
    rw [Real.exp_log (M₂.pos i j), Real.exp_add, Real.exp_sub] at hexp
    have hrpow : Real.exp (lam * Real.log (M₁.P i j)) = (M₁.P i j) ^ lam := by
      rw [Real.rpow_def_of_pos (M₁.pos i j), mul_comm]
    rw [hrpow] at hexp
    exact hexp
  have hPeq := (diagonal_similarity_unique hlam hr hsim).2
  cases M₁; cases M₂; simp only [PosMarkov.mk.injEq]; exact hPeq

/-- **Theorem 2, Part 2 (`th:small`) — Compact-Set Local Finiteness:**
On any uniformly bounded subset `K` of `PosMarkov s` (`∀ M ∈ K, ε₀ ≤ M.eps`), for any
`d₀ > 0`, the set of lattice matrices in `K` with span `d ≥ d₀` is FINITE!
Consequently, combining with Part 1 (`d < d₀ ⇒ B` nonconstant), at most finitely many
lattice matrices in `K` can have constant `B`. -/
theorem theorem_compact_local_finiteness {s : ℕ}
    (K : Set (PosMarkov s)) {ε₀ d₀ : ℝ} (hε₀ : 0 < ε₀) (hd₀ : 0 < d₀)
    (hK_eps : ∀ M ∈ K, ε₀ ≤ M.eps) :
    { M ∈ K | ∃ d : ℝ, M.IsLattice d ∧ d₀ ≤ d }.Finite := by
  let B_int : ℤ := ⌈3 * (-Real.log ε₀) / d₀⌉ + 1
  -- Show every `M` in the set has `latticeCyclePattern M hlat i j ∈ Icc (-B_int) B_int`.
  let S_large := { M ∈ K | ∃ d : ℝ, M.IsLattice d ∧ d₀ ≤ d }
  let Φ : S_large → (Fin s → Fin s → Finset.Icc (-B_int) B_int) := fun ⟨M, hMK, hlat_ex⟩ =>
    let d := Classical.choose hlat_ex
    let hd := Classical.choose_spec hlat_ex
    fun i j => ⟨latticeCyclePattern M hd.1 i j, by
      rw [Finset.mem_Icc]
      have hspec := latticeCyclePattern_spec M hd.1 i j
      have hcost_bound : ∀ a b : Fin s, M.cost a b ≤ -Real.log ε₀ := fun a b => by
        unfold PosMarkov.cost
        have hle : ε₀ ≤ M.P a b := (hK_eps M hMK).trans (M.eps_le a b)
        linarith [Real.log_le_log hε₀ hle]
      have hcost_nn : ∀ a b : Fin s, 0 ≤ M.cost a b := fun a b => le_of_lt (M.cost_pos a b)
      have hpot_bound : ∀ a : Fin s, 0 ≤ M.potential a ∧ M.potential a ≤ -Real.log ε₀ :=
        fun a => ⟨hcost_nn _ _, hcost_bound _ _⟩
      have habs : |(latticeCyclePattern M hd.1 i j : ℝ) * d| ≤ 3 * (-Real.log ε₀) := by
        have heq : (latticeCyclePattern M hd.1 i j : ℝ) * d =
            M.cost i j - M.potential j + M.potential i := by linarith
        rw [heq, abs_le]
        constructor <;> linarith [hcost_nn i j, hcost_bound i j, hpot_bound i, hpot_bound j]
      rw [abs_mul, abs_of_pos hd.1.1] at habs
      have hdiv : |(latticeCyclePattern M hd.1 i j : ℝ)| ≤ 3 * (-Real.log ε₀) / d₀ := by
        have h1 : |(latticeCyclePattern M hd.1 i j : ℝ)| * d₀ ≤
            |(latticeCyclePattern M hd.1 i j : ℝ)| * d :=
          mul_le_mul_of_nonneg_left hd.2 (abs_nonneg _)
        rw [le_div_iff₀ hd₀]; linarith
      have hceil : 3 * (-Real.log ε₀) / d₀ ≤ (B_int : ℝ) := by
        dsimp [B_int]; push_cast; linarith [Int.le_ceil (3 * (-Real.log ε₀) / d₀)]
      have hbound : |(latticeCyclePattern M hd.1 i j : ℝ)| ≤ (B_int : ℝ) := hdiv.trans hceil
      rw [abs_le] at hbound
      exact ⟨by exact_mod_cast hbound.1, by exact_mod_cast hbound.2⟩⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨M₁, hM₁K, h₁⟩ ⟨M₂, hM₂K, h₂⟩ heq
    have hpat : latticeCyclePattern M₁ (Classical.choose_spec h₁).1 =
        latticeCyclePattern M₂ (Classical.choose_spec h₂).1 := by
      ext i j
      exact congrArg Subtype.val (congrFun (congrFun heq i) j)
    exact Subtype.ext (eq_of_latticeCyclePattern_eq (Classical.choose_spec h₁).1
      (Classical.choose_spec h₂).1 hpat)
  have hfin : Finite S_large := Finite.of_injective Φ hΦ_inj
  exact Set.toFinite S_large

end InfoTheory.PaperProofs.MarkovLz78Oscillations
