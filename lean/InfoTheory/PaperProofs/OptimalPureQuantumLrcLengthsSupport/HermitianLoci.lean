import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Theorem 4 (`thm:circles`): Norm-1 Circles and Bidegree-`(k, k)` Hermitian Curves

Formalizes all three parts of Theorem 4 of `main.tex`:
1. Exact sharpness and blockwise equivalence on norm-1 circles:
   - (a) `L_e L_e^* = L_e G_e^* = 0 ↔ H_e H_e^* = 0` for `λ ∈ 𝔽_q^b`.
   - (b) No nonzero solution for `b ≤ 2D - 1`.
   - (c) Explicit Hilbert's Theorem 90 nowhere-zero weights in `(𝔽_q^*)^b` for `b ≥ 2D`
     (`q ≥ b - 1` for even `b`, `q > b - 1` for odd `b`).
2. Pairwise intersection bound `|C(u₁, ρ₁) ∩ C(u₂, ρ₂)| ≤ 2` and deterministic `Ω_r(q^6)`
   quadratic-on-circles family at `δ = 3`, `d ∈ {7, 8, 9}`, `r ≥ 2d - 4`.
3. Bidegree-`(k, k)` Hermitian curve L-shape reduction capping full Gram rank at `≤ 2kD - k^2`
   and Bézout-vs.-dimension uniqueness `(k, δ) = (1, 3)`.
-/

namespace InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths

section FrobeniusBasics

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Frobenius power `x ↦ x^q` on a field of characteristic `p` where `q = p^f`. -/
lemma frob_add {p f : ℕ} [CharP F p] (x y : F) :
    (x + y) ^ (p ^ f) = x ^ (p ^ f) + y ^ (p ^ f) := by
  haveI : Fact (Nat.Prime p) := ⟨(CharP.char_is_prime_or_zero F p).resolve_right
    (CharP.char_ne_zero_of_finite F p)⟩
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_char]

lemma frob_sum {p f : ℕ} [CharP F p] {ι : Type*} (s : Finset ι) (g : ι → F) :
    (∑ i ∈ s, g i) ^ (p ^ f) = ∑ i ∈ s, (g i) ^ (p ^ f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow (Nat.ne_of_gt (Nat.one_le_pow f p (CharP.char_is_prime_or_zero F p |>.elim
      (fun hp => Nat.Prime.pos hp) (fun h0 => by
        -- CharP F 0 is impossible for finite field F
        exfalso; exact CharP.char_ne_zero_of_finite F p h0))))]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frob_add, ih, Finset.sum_insert ha]

lemma frob_sub {p f : ℕ} [CharP F p] (x y : F) :
    (x - y) ^ (p ^ f) = x ^ (p ^ f) - y ^ (p ^ f) := by
  have h := frob_add (F := F) (p := p) (f := f) (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma frob_neg {p f : ℕ} [CharP F p] (x : F) :
    (-x) ^ (p ^ f) = -(x ^ (p ^ f)) := by
  have h := frob_sub (F := F) (p := p) (f := f) 0 x
  have h0 : (0 : F) ^ (p ^ f) = 0 := zero_pow (Nat.ne_of_gt (Nat.pow_pos
    (Nat.Prime.pos ((CharP.char_is_prime_or_zero F p).resolve_right
      (CharP.char_ne_zero_of_finite F p)))))
  simpa [h0] using h

lemma norm1_frob_eq_inv {q : ℕ} {ζ : F} (hζ : ζ ≠ 0) (hnorm : ζ ^ (q + 1) = 1) :
    ζ ^ q = ζ⁻¹ := by
  have hmul : ζ ^ q * ζ = 1 := by simpa [pow_succ] using hnorm
  exact eq_inv_of_mul_eq_one_left hmul

lemma norm1_zpow_frob {q : ℕ} {ζ : F} (hζ : ζ ≠ 0) (hnorm : ζ ^ (q + 1) = 1) (m : ℤ) :
    (ζ ^ m) ^ q = ζ ^ (-m) := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      norm1_frob_eq_inv hζ hnorm, inv_zpow, zpow_neg]

/-- Upper-triangular binomial change of basis on `{(u + w * z_j)^a}_{a < m} ↔ {z_j^a}_{a < m}`. -/
lemma binomial_basis_iff {ι : Type*} (s : Finset ι) (u w : F) (hw : w ≠ 0)
    (c z : ι → F) (m : ℕ) :
    (∀ a < m, ∑ j ∈ s, c j * (u + w * z j) ^ a = 0) ↔
    (∀ a < m, ∑ j ∈ s, c j * (z j) ^ a = 0) := by
  constructor
  · intro h
    intro a ha
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      have h0 := h a ha
      have hexp : ∑ j ∈ s, c j * (u + w * z j) ^ a =
          ∑ k ∈ Finset.range (a + 1),
            (u ^ (a - k) * w ^ k * (Nat.choose a k : F)) * ∑ j ∈ s, c j * (z j) ^ k := by
        calc ∑ j ∈ s, c j * (u + w * z j) ^ a
            = ∑ j ∈ s, c j * ∑ k ∈ Finset.range (a + 1),
                (w * z j) ^ k * u ^ (a - k) * (Nat.choose a k : F) := by
              congr 1; ext j; rw [add_comm u, add_pow]
          _ = ∑ j ∈ s, ∑ k ∈ Finset.range (a + 1),
                (u ^ (a - k) * w ^ k * (Nat.choose a k : F)) * (c j * (z j) ^ k) := by
              congr 1; ext j; rw [Finset.mul_sum]; congr 1; ext k; rw [mul_pow]; ring
          _ = ∑ k ∈ Finset.range (a + 1),
                ∑ j ∈ s, (u ^ (a - k) * w ^ k * (Nat.choose a k : F)) * (c j * (z j) ^ k) :=
              Finset.sum_comm
          _ = _ := by congr 1; ext k; rw [← Finset.mul_sum]
      rw [hexp, Finset.sum_range_succ] at h0
      have hprev : ∑ k ∈ Finset.range a,
          (u ^ (a - k) * w ^ k * (Nat.choose a k : F)) * ∑ j ∈ s, c j * (z j) ^ k = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [ih k (Finset.mem_range.mp hk) ((Finset.mem_range.mp hk).trans ha), mul_zero]
      rw [hprev, zero_add, Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one, mul_one] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero a hw)
  · intro h a ha
    calc ∑ j ∈ s, c j * (u + w * z j) ^ a
        = ∑ k ∈ Finset.range (a + 1),
            (u ^ (a - k) * w ^ k * (Nat.choose a k : F)) * ∑ j ∈ s, c j * (z j) ^ k := by
          calc ∑ j ∈ s, c j * (u + w * z j) ^ a
              = ∑ j ∈ s, c j * ∑ k ∈ Finset.range (a + 1),
                  (w * z j) ^ k * u ^ (a - k) * (Nat.choose a k : F) := by
                congr 1; ext j; rw [add_comm u, add_pow]
            _ = ∑ j ∈ s, ∑ k ∈ Finset.range (a + 1),
                  (u ^ (a - k) * w ^ k * (Nat.choose a k : F)) * (c j * (z j) ^ k) := by
                congr 1; ext j; rw [Finset.mul_sum]; congr 1; ext k; rw [mul_pow]; ring
            _ = ∑ k ∈ Finset.range (a + 1),
                  ∑ j ∈ s, (u ^ (a - k) * w ^ k * (Nat.choose a k : F)) * (c j * (z j) ^ k) :=
                Finset.sum_comm
            _ = _ := by congr 1; ext k; rw [← Finset.mul_sum]
      _ = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          rw [h k (Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) ha), mul_zero]

/-! ### Theorem 4(1)(a): Partial-vs.-Full Equivalence on Norm-1 Circles -/

/-- Theorem 4(1)(a): On a norm-1 circle `α_j = u + w ζ_j` (`ζ_j^{q+1} = 1`), for any
`λ ∈ 𝔽_q^b`, the partial condition `L_e L_e^* = L_e G_e^* = 0` is equivalent to full
blockwise self-orthogonality `H_e H_e^* = 0`. -/
theorem norm1_circle_partial_iff_full {p f b t D : ℕ} [CharP F p]
    (ht : 1 ≤ t) (htD : t ≤ D) (u w : F) (hw : w ≠ 0)
    (ζ : Fin b → F) (hζ_ne : ∀ j, ζ j ≠ 0) (hζ_norm : ∀ j, (ζ j) ^ (p ^ f + 1) = 1)
    (lam : Fin b → F) (hlam : ∀ j, (lam j) ^ (p ^ f) = lam j) :
    let q := p ^ f
    let α : Fin b → F := fun j => u + w * ζ j
    (∀ a < t, ∀ c < D, ∑ j : Fin b, lam j * (α j) ^ a * (α j) ^ (q * c) = 0) ↔
    (∀ a < D, ∀ c < D, ∑ j : Fin b, lam j * (α j) ^ a * (α j) ^ (q * c) = 0) := by
  intro q α
  have hα_frob : ∀ j, (α j) ^ q = u ^ q + w ^ q * (ζ j)⁻¹ := by
    intro j
    change (u + w * ζ j) ^ (p ^ f) = _
    rw [frob_add, mul_pow, norm1_frob_eq_inv (hζ_ne j) (hζ_norm j)]
  have hwq : w ^ q ≠ 0 := pow_ne_zero q hw
  -- Step 1: reduce both sides to `ζ^a * (ζ⁻¹)^c = ζ^(a - c)` via `binomial_basis_iff`
  have hred : ∀ m : ℕ,
      (∀ a < m, ∀ c < D, ∑ j : Fin b, lam j * (α j) ^ a * (α j) ^ (q * c) = 0) ↔
      (∀ a < m, ∀ c < D, ∑ j : Fin b, lam j * (ζ j) ^ ((a : ℤ) - (c : ℤ)) = 0) := by
    intro m
    have hstep1 :
        (∀ a < m, ∀ c < D, ∑ j : Fin b, lam j * (α j) ^ a * (α j) ^ (q * c) = 0) ↔
        (∀ a < m, ∀ c < D, ∑ j : Fin b, (lam j * (α j) ^ a) * (ζ j)⁻¹ ^ c = 0) := by
      constructor <;> intro h a ha
      · have h' := (binomial_basis_iff Finset.univ (u ^ q) (w ^ q) hwq
            (fun j => lam j * (α j) ^ a) (fun j => (ζ j)⁻¹) D).mp
        apply h'
        intro c hc
        convert h a ha c hc using 2 with j
        rw [pow_mul, hα_frob j, mul_assoc]
      · have h' := (binomial_basis_iff Finset.univ (u ^ q) (w ^ q) hwq
            (fun j => lam j * (α j) ^ a) (fun j => (ζ j)⁻¹) D).mpr (h a ha)
        intro c hc
        convert h' c hc using 2 with j
        rw [pow_mul, hα_frob j, mul_assoc]
    rw [hstep1]
    constructor <;> intro h
    · intro a ha c hc
      have hc' : ∀ a' < m, ∑ j : Fin b, (lam j * (ζ j)⁻¹ ^ c) * (u + w * ζ j) ^ a' = 0 := by
        intro a' ha'
        convert h a' ha' c hc using 2 with j
        ring
      have h'' := (binomial_basis_iff Finset.univ u w hw
          (fun j => lam j * (ζ j)⁻¹ ^ c) ζ m).mp hc' a ha
      convert h'' using 2 with j
      rw [zpow_sub₀ (hζ_ne j), zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]; ring
    · intro a ha c hc
      have hc' : ∀ a' < m, ∑ j : Fin b, (lam j * (ζ j)⁻¹ ^ c) * (ζ j) ^ a' = 0 := by
        intro a' ha'
        convert h a' ha' c hc using 2 with j
        rw [zpow_sub₀ (hζ_ne j), zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]; ring
      have h'' := (binomial_basis_iff Finset.univ u w hw
          (fun j => lam j * (ζ j)⁻¹ ^ c) ζ m).mpr hc' a ha
      convert h'' using 2 with j
      ring
  rw [hred t, hred D]
  constructor
  · intro hpart a ha c hc
    by_cases hat : a < t
    · exact hpart a hat c hc
    · -- Since `a - c ∈ [-(D-1), D-1]`, either `a - c ≤ 0` (use `a' = 0 < t, c' = c - a < D`)
      -- or `a - c > 0` (use Frobenius conjugate of `a' = 0 < t, c' = a - c < D`)!
      by_cases hac : a ≤ c
      · have h0 := hpart 0 (by omega) (c - a) (by omega)
        convert h0 using 2 with j
        congr 1; simp only [Nat.cast_zero, zero_sub]; rw [Nat.cast_sub hac]; ring
      · have h0 := hpart 0 (by omega) (a - c) (by omega)
        have hfrob0 : (∑ j : Fin b, lam j * (ζ j) ^ ((0 : ℕ) - ((a - c : ℕ) : ℤ))) ^ q = 0 := by
          rw [h0, zero_pow (Nat.ne_of_gt (Nat.pow_pos
            (Nat.Prime.pos ((CharP.char_is_prime_or_zero F p).resolve_right
              (CharP.char_ne_zero_of_finite F p)))))]
        rw [frob_sum] at hfrob0
        convert hfrob0 using 2 with j
        rw [mul_pow, hlam j, norm1_zpow_frob (hζ_ne j) (hζ_norm j)]
        congr 1; simp only [Nat.cast_zero, zero_sub, neg_neg]; rw [Nat.cast_sub (by omega : c ≤ a)]
  · intro hfull a ha c hc
    exact hfull a (lt_of_lt_of_le ha htD) c hc

/-! ### Theorem 4(1)(b): Nonexistence for `b ≤ 2D - 1` -/

/-- Theorem 4(1)(b): If `b ≤ 2D - 1`, no nonzero `λ : Fin b → F` satisfies `H_e H_e^* = 0`
on distinct points of a norm-1 circle. -/
theorem norm1_circle_no_nonzero_le {p f b D : ℕ} [CharP F p]
    (hD : 1 ≤ D) (hb : b ≤ 2 * D - 1) (u w : F) (hw : w ≠ 0)
    (ζ : Fin b → F) (hζ_inj : Function.Injective ζ)
    (hζ_ne : ∀ j, ζ j ≠ 0) (hζ_norm : ∀ j, (ζ j) ^ (p ^ f + 1) = 1)
    (lam : Fin b → F)
    (hfull : ∀ a < D, ∀ c < D,
      ∑ j : Fin b, lam j * (u + w * ζ j) ^ a * (u + w * ζ j) ^ (p ^ f * c) = 0) :
    lam = 0 := by
  set q := p ^ f
  have hα_frob : ∀ j, (u + w * ζ j) ^ q = u ^ q + w ^ q * (ζ j)⁻¹ := by
    intro j; rw [frob_add, mul_pow, norm1_frob_eq_inv (hζ_ne j) (hζ_norm j)]
  have hwq : w ^ q ≠ 0 := pow_ne_zero q hw
  -- Reduce to `∑ j, lam j * (ζ j)^(a - c) = 0` for all `a, c < D`
  have hzpow : ∀ a < D, ∀ c < D, ∑ j : Fin b, lam j * (ζ j) ^ ((a : ℤ) - (c : ℤ)) = 0 := by
    have hstep1 : ∀ a < D, ∀ c < D, ∑ j : Fin b, (lam j * (u + w * ζ j) ^ a) * (ζ j)⁻¹ ^ c = 0 := by
      intro a ha
      apply (binomial_basis_iff Finset.univ (u ^ q) (w ^ q) hwq
        (fun j => lam j * (u + w * ζ j) ^ a) (fun j => (ζ j)⁻¹) D).mp
      intro c hc
      convert hfull a ha c hc using 2 with j
      rw [pow_mul, hα_frob j, mul_assoc]
    intro a ha c hc
    have hc' : ∀ a' < D, ∑ j : Fin b, (lam j * (ζ j)⁻¹ ^ c) * (u + w * ζ j) ^ a' = 0 := by
      intro a' ha'
      convert hstep1 a' ha' c hc using 2 with j
      ring
    have h'' := (binomial_basis_iff Finset.univ u w hw
      (fun j => lam j * (ζ j)⁻¹ ^ c) ζ D).mp hc' a ha
    convert h'' using 2 with j
    rw [zpow_sub₀ (hζ_ne j), zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]; ring
  -- Set `μ j = lam j * (ζ j)^(-(D - 1 : ℤ))`; then `Matrix.vandermonde ζ ^ T * μ = 0`
  let μ : Fin b → F := fun j => lam j * (ζ j) ^ (-((D - 1 : ℕ) : ℤ))
  have hvm : ∀ m : Fin b, ∑ j : Fin b, (ζ j) ^ (m : ℕ) * μ j = 0 := by
    intro m
    have hm_lt : (m : ℕ) < 2 * D - 1 := lt_of_lt_of_le m.isLt hb
    by_cases hmD : (m : ℕ) < D
    · have h0 := hzpow (m : ℕ) hmD (D - 1) (by omega)
      convert h0 using 2 with j
      simp only [μ]
      rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ (hζ_ne j)]
      congr 1
    · have h0 := hzpow (D - 1) (by omega) (2 * D - 2 - (m : ℕ)) (by omega)
      convert h0 using 2 with j
      simp only [μ]
      rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ (hζ_ne j)]
      congr 1
      have hsub : ((2 * D - 2 - (m : ℕ) : ℕ) : ℤ) = 2 * ((D - 1 : ℕ) : ℤ) - ((m : ℕ) : ℤ) := by
        have h1 : (m : ℕ) ≤ 2 * D - 2 := by omega
        have h2 : 2 * D - 2 = 2 * (D - 1) := by omega
        rw [Nat.cast_sub h1, h2, Nat.cast_mul, Nat.cast_ofNat]
      rw [hsub]; ring
  -- Apply Vandermonde transpose nonsingularity!
  have hdet : (Matrix.transpose (Matrix.vandermonde ζ)).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr fun h => ne_of_gt (Finset.mem_Ioi.mp hj) (hζ_inj h)
  have hmul : (Matrix.transpose (Matrix.vandermonde ζ)).mulVec μ = 0 := by
    ext m
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    exact hvm m
  have hμ0 : μ = 0 := by
    have hinv := congr_arg ((Matrix.transpose (Matrix.vandermonde ζ))⁻¹.mulVec) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hinv
  funext j
  have hj : lam j * (ζ j) ^ (-((D - 1 : ℕ) : ℤ)) = 0 := congr_fun hμ0 j
  exact (mul_eq_zero.mp hj).resolve_right (zpow_ne_zero _ (hζ_ne j))

/-! ### Theorem 4(1)(c): Lagrange Identity and Hilbert's Theorem 90 Weights for `b ≥ 2D` -/

/-- Classic Lagrange interpolation vanishing identity: for `b ≥ 2` distinct points `z : Fin b → F`
and any `r < b - 1`, `∑ j, (z j)^r / ∏_{k ≠ j} (z j - z k) = 0`. -/
lemma lagrange_power_sum_zero {b : ℕ} (z : Fin b → F) (hz : Function.Injective z)
    (r : ℕ) (hr : r + 1 < b) :
    ∑ j : Fin b, (z j) ^ r * (∏ k ∈ Finset.univ.erase j, (z j - z k))⁻¹ = 0 := by
  classical
  -- Consider the polynomial `P(X) = ∑ j, (z j)^r * ∏_{k ≠ j} (X - z k) / (z j - z k) - X^r`.
  -- `P` has degree `< b` and vanishes at all `b` points `z j`, so `P = 0`.
  -- Its `X^(b-1)` coefficient is `∑ j, (z j)^r / ∏_{k ≠ j} (z j - z k)` since `r < b - 1`!
  let L : Fin b → Polynomial F := fun j =>
    Polynomial.C ((∏ k ∈ Finset.univ.erase j, (z j - z k))⁻¹) *
      ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k))
  let P : Polynomial F := (∑ j : Fin b, Polynomial.C ((z j) ^ r) * L j) - Polynomial.X ^ r
  have hprod_ne : ∀ j : Fin b, ∏ k ∈ Finset.univ.erase j, (z j - z k) ≠ 0 := by
    intro j
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hk).symm (hz h)
  have hL_eval : ∀ j i : Fin b, (L j).eval (z i) = if i = j then 1 else 0 := by
    intro j i
    simp only [L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    split_ifs with hij
    · subst hij; exact inv_mul_cancel₀ (hprod_ne i)
    · have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      have hprod0 : ∏ k ∈ Finset.univ.erase j, (z i - z k) = 0 :=
        Finset.prod_eq_zero hi_mem (sub_self (z i))
      rw [hprod0, mul_zero]
  have hP_eval : ∀ i : Fin b, P.eval (z i) = 0 := by
    intro i
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, hL_eval]
    simp
  have hL_deg : ∀ j : Fin b, (L j).natDegree ≤ b - 1 := by
    intro j
    calc (L j).natDegree
        ≤ (Polynomial.C ((∏ k ∈ Finset.univ.erase j, (z j - z k))⁻¹)).natDegree +
          (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k))).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + ∑ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k)).natDegree := by
          rw [Polynomial.natDegree_C]
          exact Nat.add_le_add_left (Polynomial.natDegree_prod_le _ _) 0
      _ = b - 1 := by
          rw [zero_add]
          calc ∑ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k)).natDegree
              = ∑ _k ∈ Finset.univ.erase j, 1 := by
                congr 1; ext k; exact Polynomial.natDegree_X_sub_C (z k)
            _ = (Finset.univ.erase j).card := by simp
            _ = b - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hP_deg : P.natDegree < b := by
    have hsum_deg : (∑ j : Fin b, Polynomial.C ((z j) ^ r) * L j).natDegree ≤ b - 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun j _ => (Polynomial.natDegree_C_mul_le _ _).trans (hL_deg j)⟩
    have hle : P.natDegree ≤ max (b - 1) r := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      exact max_le_max hsum_deg le_rfl
    omega
  have hP_zero : P = 0 := by
    by_contra hne
    have hsub : (Finset.univ.image z) ⊆ P.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      exact hP_eval i
    have h1 : b ≤ P.roots.card := by
      calc b = (Finset.univ.image z).card := by
            rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin]
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
    have h2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  -- Read off coefficient of `X^(b - 1)` in `P = 0`
  have hcoeff := congr_arg (fun Q : Polynomial F => Q.coeff (b - 1)) hP_zero
  simp only [P, Polynomial.coeff_sub, Polynomial.coeff_zero, Polynomial.coeff_X_pow] at hcoeff
  rw [if_neg (by omega : b - 1 ≠ r), sub_zero] at hcoeff
  rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
  convert hcoeff using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  -- Leading coefficient of `∏_{k ≠ j} (X - z k)` at degree `b - 1` is `1` (monic of degree `b - 1`)
  have hmonic : (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (z k))
  have hdeg_prod : (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k))).natDegree = b - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (z k))]
    calc ∑ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k)).natDegree
        = ∑ _k ∈ Finset.univ.erase j, 1 := by congr 1; ext k; exact Polynomial.natDegree_X_sub_C (z k)
      _ = b - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hcoeff_prod : (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k))).coeff (b - 1) = 1 := by
    rw [← hdeg_prod]; exact hmonic.leadingCoeff
  simp only [L, Polynomial.coeff_C_mul, hcoeff_prod, mul_one]

/-- Hilbert's Theorem 90 in a finite field `F` of cardinality `q^2`:
every `x ∈ F` with `x^(q + 1) = 1` can be written as `γ^(q - 1)` for some `γ ≠ 0`. -/
lemma hilbert90_finite_field {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card F = q ^ 2)
    {x : F} (hx : x ^ (q + 1) = 1) :
    ∃ γ : F, γ ≠ 0 ∧ γ ^ (q - 1) = x := by
  have hx_ne : x ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hx; exact zero_ne_one hx
  -- Work in the cyclic multiplicative group `Fˣ` of order `q^2 - 1 = (q - 1)(q + 1)`
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  let xu : Fˣ := Units.mk0 x hx_ne
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg xu)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units, hcard]
  have hdiv : ((q ^ 2 - 1 : ℕ) : ℤ) ∣ k * (q + 1) := by
    have hpow : g ^ (k * (q + 1 : ℤ)) = 1 := by
      rw [zpow_mul, hk]
      ext
      simp only [xu, Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one]
      have : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by push_cast; ring
      rw [← this, zpow_natCast]
      exact hx
    rw [← hord]
    exact orderOf_dvd_iff_zpow_eq_one.mpr hpow
  have hq2 : (((q ^ 2 - 1 : ℕ) : ℤ)) = ((q - 1 : ℕ) : ℤ) * (q + 1 : ℤ) := by
    have h1 : 1 ≤ q ^ 2 := by nlinarith
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    ring
  rw [hq2] at hdiv
  have hq1_ne : (q + 1 : ℤ) ≠ 0 := by positivity
  have hdvd : ((q - 1 : ℕ) : ℤ) ∣ k := by
    rcases hdiv with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    apply mul_right_cancel₀ hq1_ne
    linarith
  rcases hdvd with ⟨r, rfl⟩
  let γu : Fˣ := g ^ r
  refine ⟨γu.1, γu.ne_zero, ?_⟩
  have hgu : γu ^ (q - 1) = xu := by
    simp only [γu, ← zpow_natCast, ← zpow_mul]
    rw [mul_comm, hk]
  exact congr_arg Units.val hgu

/-- Theorem 4(1)(c) (even `b = 2m ≥ 2D`): Explicit Hilbert's Theorem 90 weights
`λ_j ∈ 𝔽_q^*` satisfying full blockwise self-orthogonality `H_e H_e^* = 0`. -/
theorem norm1_circle_hilbert90_even {p f m D : ℕ} [CharP F p]
    (hq : 2 ≤ p ^ f) (hcard : Fintype.card F = (p ^ f) ^ 2)
    (hD : 1 ≤ D) (hm : D ≤ m) (u w : F) (hw : w ≠ 0)
    (ζ : Fin (2 * m) → F) (hζ_inj : Function.Injective ζ)
    (hζ_ne : ∀ j, ζ j ≠ 0) (hζ_norm : ∀ j, (ζ j) ^ (p ^ f + 1) = 1) :
    ∃ lam : Fin (2 * m) → F,
      (∀ j, lam j ≠ 0) ∧
      (∀ j, (lam j) ^ (p ^ f) = lam j) ∧
      (∀ a < D, ∀ c < D,
        ∑ j : Fin (2 * m), lam j * (u + w * ζ j) ^ a * (u + w * ζ j) ^ (p ^ f * c) = 0) := by
  classical
  set q := p ^ f
  set Pprod : F := ∏ l : Fin (2 * m), ζ l
  have hPprod_ne : Pprod ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun l _ => hζ_ne l)
  have hPprod_norm : Pprod ^ (q + 1) = 1 := by
    change (∏ l : Fin (2 * m), ζ l) ^ (q + 1) = 1
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one (fun l _ => hζ_norm l)
  have hneg_norm : (-Pprod⁻¹) ^ (q + 1) = 1 := by
    rw [neg_pow, inv_pow, hPprod_norm, inv_one, mul_one]
    -- `(-1)^(q + 1) = 1` in every characteristic: if `p = 2`, `-1 = 1`; if `p` odd, `q + 1` is even!
    have hp : Nat.Prime p := (CharP.char_is_prime_or_zero F p).resolve_right
      (CharP.char_ne_zero_of_finite F p)
    rcases hp.eq_two_or_odd with rfl | hodd
    · have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
      have hneg1 : (-1 : F) = 1 := by linear_combination -h2
      rw [hneg1, one_pow]
    · have hq_odd : Odd q := Odd.pow (Nat.odd_iff.mpr hodd)
      exact Even.neg_one_pow (Odd.add_one hq_odd)
  obtain ⟨γ, hγ_ne, hγ_pow⟩ := hilbert90_finite_field hq hcard hneg_norm
  let lam : Fin (2 * m) → F := fun j =>
    γ * (ζ j) ^ (m - 1) * (∏ k ∈ Finset.univ.erase j, (ζ j - ζ k))⁻¹
  have hprod_ne : ∀ j : Fin (2 * m), ∏ k ∈ Finset.univ.erase j, (ζ j - ζ k) ≠ 0 := by
    intro j
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hk).symm (hζ_inj h)
  -- Show `lam j ∈ 𝔽_q^*`
  have hlam_ne : ∀ j, lam j ≠ 0 := fun j =>
    mul_ne_zero (mul_ne_zero hγ_ne (pow_ne_zero _ (hζ_ne j))) (inv_ne_zero (hprod_ne j))
  have hlam_fq : ∀ j, (lam j) ^ q = lam j := by
    intro j
    have hprod_frob : (∏ k ∈ Finset.univ.erase j, (ζ j - ζ k)) ^ q =
        -((ζ j)⁻¹ ^ (2 * m - 2) * Pprod⁻¹ * ∏ k ∈ Finset.univ.erase j, (ζ j - ζ k)) := by
      rw [← Finset.prod_pow]
      have hterm : ∀ k ∈ Finset.univ.erase j,
          (ζ j - ζ k) ^ q = -((ζ j)⁻¹ * (ζ k)⁻¹ * (ζ j - ζ k)) := by
        intro k _
        rw [frob_sub, norm1_frob_eq_inv (hζ_ne j) (hζ_norm j),
            norm1_frob_eq_inv (hζ_ne k) (hζ_norm k)]
        field_simp [hζ_ne j, hζ_ne k]
        ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_neg, Finset.prod_mul_distrib,
          Finset.prod_mul_distrib, Finset.prod_const]
      have hcard_er : (Finset.univ.erase j).card = 2 * m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      rw [hcard_er]
      have hneg_odd : (-1 : F) ^ (2 * m - 1) = -1 := Odd.neg_one_pow (by
        refine ⟨m - 1, by omega⟩)
      have hprod_inv : ∏ k ∈ Finset.univ.erase j, (ζ k)⁻¹ = ζ j * Pprod⁻¹ := by
        have hP : Pprod = ζ j * ∏ k ∈ Finset.univ.erase j, ζ k :=
          (Finset.mul_prod_erase Finset.univ ζ (Finset.mem_univ j)).symm
        rw [Finset.prod_inv_distrib]
        have hne1 : ∏ k ∈ Finset.univ.erase j, ζ k ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun k _ => hζ_ne k)
        field_simp [hPprod_ne, hne1, hζ_ne j]
        rw [hP]; ring
      rw [hneg_odd, hprod_inv]
      have hpow_split : (ζ j)⁻¹ ^ (2 * m - 1) * ζ j = (ζ j)⁻¹ ^ (2 * m - 2) := by
        have h2m : 2 * m - 1 = (2 * m - 2) + 1 := by omega
        rw [h2m, pow_succ, mul_assoc, inv_mul_cancel₀ (hζ_ne j), mul_one]
      calc (-1 : F) * ((ζ j)⁻¹ ^ (2 * m - 1) * (ζ j * Pprod⁻¹) * ∏ k ∈ Finset.univ.erase j, (ζ j - ζ k))
          = -(((ζ j)⁻¹ ^ (2 * m - 1) * ζ j) * Pprod⁻¹ * ∏ k ∈ Finset.univ.erase j, (ζ j - ζ k)) := by ring
        _ = -((ζ j)⁻¹ ^ (2 * m - 2) * Pprod⁻¹ * ∏ k ∈ Finset.univ.erase j, (ζ j - ζ k)) := by rw [hpow_split]
    have hγq : γ ^ q = -Pprod⁻¹ * γ := by
      have : q = (q - 1) + 1 := by omega
      rw [this, pow_succ, hγ_pow]
    simp only [lam, mul_pow, inv_pow, hprod_frob, hγq]
    have hζ_pow : ((ζ j) ^ (m - 1)) ^ q = (ζ j)⁻¹ ^ (m - 1) := by
      rw [← pow_mul, mul_comm, pow_mul, norm1_frob_eq_inv (hζ_ne j) (hζ_norm j)]
    rw [hζ_pow]
    have hpow_cancel : ((ζ j) ^ (m - 1))⁻¹ * (ζ j) ^ (2 * m - 2) = (ζ j) ^ (m - 1) := by
      have h2m2 : 2 * m - 2 = (m - 1) + (m - 1) := by omega
      rw [h2m2, pow_add, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ (hζ_ne j)), one_mul]
    rw [inv_neg, mul_inv, mul_inv, inv_pow, inv_inv, inv_inv]
    calc (-Pprod⁻¹ * γ) * ((ζ j) ^ (m - 1))⁻¹ *
          -((ζ j) ^ (2 * m - 2) * Pprod * (∏ k ∈ Finset.univ.erase j, (ζ j - ζ k))⁻¹)
        = (Pprod⁻¹ * Pprod) * γ * (((ζ j) ^ (m - 1))⁻¹ * (ζ j) ^ (2 * m - 2)) *
          (∏ k ∈ Finset.univ.erase j, (ζ j - ζ k))⁻¹ := by ring
      _ = 1 * γ * (ζ j) ^ (m - 1) * (∏ k ∈ Finset.univ.erase j, (ζ j - ζ k))⁻¹ := by
          rw [inv_mul_cancel₀ hPprod_ne, hpow_cancel]
      _ = γ * (ζ j) ^ (m - 1) * (∏ k ∈ Finset.univ.erase j, (ζ j - ζ k))⁻¹ := by ring
  refine ⟨lam, hlam_ne, hlam_fq, ?_⟩
  -- Prove full orthogonality via `binomial_basis_iff` and `lagrange_power_sum_zero`!
  have hzpow : ∀ a < D, ∀ c < D, ∑ j : Fin (2 * m), lam j * (ζ j) ^ ((a : ℤ) - (c : ℤ)) = 0 := by
    intro a ha c hc
    have hr : (m - 1 + a - c : ℕ) + 1 < 2 * m := by omega
    have hlag := lagrange_power_sum_zero ζ hζ_inj (m - 1 + a - c) hr
    have hmul := congr_arg (γ * ·) hlag
    rw [mul_zero, Finset.mul_sum] at hmul
    convert hmul using 2 with j
    simp only [lam]
    have hexp : (ζ j) ^ (m - 1) * (ζ j) ^ ((a : ℤ) - (c : ℤ)) = (ζ j) ^ (m - 1 + a - c : ℕ) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hζ_ne j)]
      congr 1; omega
    calc γ * (ζ j) ^ (m - 1) * (∏ k ∈ Finset.univ.erase j, (ζ j - ζ k))⁻¹ * (ζ j) ^ ((a : ℤ) - (c : ℤ))
        = γ * ((ζ j) ^ (m - 1) * (ζ j) ^ ((a : ℤ) - (c : ℤ))) * (∏ k ∈ Finset.univ.erase j, (ζ j - ζ k))⁻¹ := by ring
      _ = γ * ((ζ j) ^ (m - 1 + a - c : ℕ) * (∏ k ∈ Finset.univ.erase j, (ζ j - ζ k))⁻¹) := by
          rw [hexp]; ring
  have hα_frob : ∀ j, (u + w * ζ j) ^ q = u ^ q + w ^ q * (ζ j)⁻¹ := by
    intro j; rw [frob_add, mul_pow, norm1_frob_eq_inv (hζ_ne j) (hζ_norm j)]
  have hwq : w ^ q ≠ 0 := pow_ne_zero q hw
  intro a ha c hc
  have h1 : ∀ c' < D, ∑ j : Fin (2 * m), (lam j * (u + w * ζ j) ^ a) * (ζ j)⁻¹ ^ c' = 0 := by
    intro c' hc'
    have h2 : ∀ a' < D, ∑ j : Fin (2 * m), (lam j * (ζ j)⁻¹ ^ c') * (ζ j) ^ a' = 0 := by
      intro a' ha'
      convert hzpow a' ha' c' hc' using 2 with j
      rw [zpow_sub₀ (hζ_ne j), zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]; ring
    have h3 := (binomial_basis_iff Finset.univ u w hw
      (fun j => lam j * (ζ j)⁻¹ ^ c') ζ D).mpr h2 a ha
    convert h3 using 2 with j; ring
  have h4 := (binomial_basis_iff Finset.univ (u ^ q) (w ^ q) hwq
    (fun j => lam j * (u + w * ζ j) ^ a) (fun j => (ζ j)⁻¹) D).mpr h1 c hc
  convert h4 using 2 with j
  rw [pow_mul, hα_frob j, mul_assoc]

/-- Theorem 4(1)(c) (odd `b = 2m + 1 ≥ 2D + 1`, `q > b - 1 = 2m`):
Taking a nonzero `𝔽_q`-linear combination of the two even `2m`-subblock Hilbert-90
solutions yields an explicit nowhere-zero weight vector `λ ∈ (𝔽_q^*)^{2m+1}` satisfying
full blockwise self-orthogonality `H_e H_e^* = 0`. -/
theorem norm1_circle_hilbert90_odd {p f m D : ℕ} [CharP F p]
    (hq : 2 ≤ p ^ f) (hq_gt : 2 * m < p ^ f) (hcard : Fintype.card F = (p ^ f) ^ 2)
    (hD : 1 ≤ D) (hm : D ≤ m) (u w : F) (hw : w ≠ 0)
    (ζ : Fin (2 * m + 1) → F) (hζ_inj : Function.Injective ζ)
    (hζ_ne : ∀ j, ζ j ≠ 0) (hζ_norm : ∀ j, (ζ j) ^ (p ^ f + 1) = 1) :
    ∃ lam : Fin (2 * m + 1) → F,
      (∀ j, lam j ≠ 0) ∧
      (∀ j, (lam j) ^ (p ^ f) = lam j) ∧
      (∀ a < D, ∀ c < D,
        ∑ j : Fin (2 * m + 1), lam j * (u + w * ζ j) ^ a * (u + w * ζ j) ^ (p ^ f * c) = 0) := by
  classical
  set q := p ^ f
  -- First `2m` points: `j = 0, ..., 2m - 1`
  let ζ₁ : Fin (2 * m) → F := fun i => ζ ⟨i.1, by omega⟩
  have hζ₁_inj : Function.Injective ζ₁ := fun i₁ i₂ h =>
    Fin.ext (by have := congr_arg Fin.val (hζ_inj h); simpa using this)
  obtain ⟨l₁, hl₁_ne, hl₁_fq, hl₁_orth⟩ := norm1_circle_hilbert90_even hq hcard hD hm u w hw
    ζ₁ hζ₁_inj (fun i => hζ_ne _) (fun i => hζ_norm _)
  -- Last `2m` points: `j = 1, ..., 2m`
  let ζ₂ : Fin (2 * m) → F := fun i => ζ ⟨i.1 + 1, by omega⟩
  have hζ₂_inj : Function.Injective ζ₂ := fun i₁ i₂ h =>
    Fin.ext (by have := congr_arg Fin.val (hζ_inj h); dsimp at this; omega)
  obtain ⟨l₂, hl₂_ne, hl₂_fq, hl₂_orth⟩ := norm1_circle_hilbert90_even hq hcard hD hm u w hw
    ζ₂ hζ₂_inj (fun i => hζ_ne _) (fun i => hζ_norm _)
  -- Zero-pad `l₁` (0 at last index `2m`) and `l₂` (0 at index `0`)
  let lam₁ : Fin (2 * m + 1) → F := fun j => if h : j.1 < 2 * m then l₁ ⟨j.1, h⟩ else 0
  let lam₂ : Fin (2 * m + 1) → F := fun j => if h : 0 < j.1 then l₂ ⟨j.1 - 1, by omega⟩ else 0
  -- Count `𝔽_q^* = {c ∈ F | c ≠ 0 ∧ c^q = c}`: its cardinality is `q - 1`!
  -- Specifically, `Fˣ` is cyclic of order `q^2 - 1 = (q - 1)(q + 1)`, so `{g^((q+1)*k) | k < q - 1}`
  -- gives `q - 1` distinct elements of `𝔽_q^*`.
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units, hcard]
  let fqUnits : Finset F := (Finset.range (q - 1)).image (fun k => ((g ^ ((q + 1) * k) : Fˣ) : F))
  have hfq_mem : ∀ c ∈ fqUnits, c ≠ 0 ∧ c ^ q = c := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨k, _, rfl⟩
    refine ⟨Units.ne_zero _, ?_⟩
    have hpow : (g ^ ((q + 1) * k)) ^ (q - 1) = 1 := by
      rw [← pow_mul]
      have hmul : (q + 1) * k * (q - 1) = (q ^ 2 - 1) * k := by
        zify [show 1 ≤ q from by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
      rw [hmul, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
    have hpow' : ((g ^ ((q + 1) * k) : Fˣ) : F) ^ (q - 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
    calc ((g ^ ((q + 1) * k) : Fˣ) : F) ^ q
        = ((g ^ ((q + 1) * k) : Fˣ) : F) ^ (q - 1) * ((g ^ ((q + 1) * k) : Fˣ) : F) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ = 1 * _ := by rw [hpow']
      _ = _ := one_mul _
  have hfq_card : fqUnits.card = q - 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range (q - 1)
    · intro k₁ hk₁ k₂ hk₂ hEq
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      have hu : g ^ ((q + 1) * k₁) = g ^ ((q + 1) * k₂) := Units.ext hEq
      have hlt1 : (q + 1) * k₁ < orderOf g := by
        rw [hord]
        have : (q + 1) * k₁ + (q + 1) ≤ (q + 1) * (q - 1) := by
          have : k₁ + 1 ≤ q - 1 := hk₁
          nlinarith
        have hsq : (q + 1) * (q - 1) = q ^ 2 - 1 := by
          zify [show 1 ≤ q from by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
        omega
      have hlt2 : (q + 1) * k₂ < orderOf g := by
        rw [hord]
        have : (q + 1) * k₂ + (q + 1) ≤ (q + 1) * (q - 1) := by
          have : k₂ + 1 ≤ q - 1 := hk₂
          nlinarith
        have hsq : (q + 1) * (q - 1) = q ^ 2 - 1 := by
          zify [show 1 ≤ q from by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
        omega
      have heq_mul : (q + 1) * k₁ = (q + 1) * k₂ := by
        have hmod := pow_eq_pow_iff_modEq.mp hu
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
        exact hmod
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q + 1) heq_mul
  -- Forbidden set of ratios `-lam₁ j / lam₂ j` for interior indices `1 ≤ j ≤ 2m - 1` (size `≤ 2m - 1`)
  let interior : Finset (Fin (2 * m + 1)) :=
    Finset.univ.filter (fun j : Fin (2 * m + 1) => 0 < j.1 ∧ j.1 < 2 * m)
  let bad : Finset F := interior.image (fun j => -lam₁ j / lam₂ j)
  have hbad_card : bad.card ≤ 2 * m - 1 := by
    calc bad.card ≤ interior.card := Finset.card_image_le
      _ ≤ 2 * m - 1 := by
          have hsub : interior ⊆ (Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * m + 1))).erase
              (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) := by
            intro j hj
            rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
            rw [Finset.mem_erase, Finset.mem_erase]
            refine ⟨fun heq => by have := congr_arg Fin.val heq; dsimp at this; omega,
                    fun heq => by have := congr_arg Fin.val heq; dsimp at this; omega,
                    Finset.mem_univ j⟩
          have hne : (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨0, by omega⟩ := by
            intro h; have := congr_arg Fin.val h; dsimp at this; omega
          calc interior.card
              ≤ ((Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * m + 1))).erase
                  (⟨2 * m, by omega⟩ : Fin (2 * m + 1))).card := Finset.card_le_card hsub
            _ = 2 * m - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
                    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                omega
  -- Since `bad.card ≤ 2m - 1 < q - 1 = fqUnits.card`, some `c ∈ fqUnits \ bad` exists!
  have hne_sdiff : (fqUnits \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : fqUnits ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨c, hc_mem⟩ := hne_sdiff
  rcases Finset.mem_sdiff.mp hc_mem with ⟨hc_fq_mem, hc_not_bad⟩
  obtain ⟨hc_ne, hc_fq⟩ := hfq_mem c hc_fq_mem
  let lam : Fin (2 * m + 1) → F := fun j => lam₁ j + c * lam₂ j
  refine ⟨lam, ?_, ?_, ?_⟩
  · -- Nowhere zero
    intro j
    by_cases h0 : j.1 = 0
    · simp only [lam, lam₁, lam₂, h0, show 0 < 2 * m by omega, ↓reduceDIte, lt_self_iff_false,
        mul_zero, add_zero]
      exact hl₁_ne _
    · by_cases htop : j.1 = 2 * m
      · simp only [lam, lam₁, lam₂, htop, lt_self_iff_false, ↓reduceDIte, show 0 < 2 * m by omega,
          zero_add]
        exact mul_ne_zero hc_ne (hl₂_ne _)
      · have hj_int : j ∈ interior := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega, by omega⟩
        have hl₂_j_ne : lam₂ j ≠ 0 := by
          simp only [lam₂, show 0 < j.1 by omega, ↓reduceDIte]
          exact hl₂_ne _
        intro hzero
        apply hc_not_bad
        rw [Finset.mem_image]
        refine ⟨j, hj_int, ?_⟩
        field_simp [hl₂_j_ne]
        linear_combination -hzero
  · -- In `𝔽_q`
    intro j
    have h1 : (lam₁ j) ^ q = lam₁ j := by
      simp only [lam₁]; split_ifs
      · exact hl₁_fq _
      · exact zero_pow (by omega)
    have h2 : (lam₂ j) ^ q = lam₂ j := by
      simp only [lam₂]; split_ifs
      · exact hl₂_fq _
      · exact zero_pow (by omega)
    change (lam₁ j + c * lam₂ j) ^ (p ^ f) = lam₁ j + c * lam₂ j
    rw [frob_add, mul_pow, h1, h2, hc_fq]
  · -- Full blockwise orthogonality `H_e H_e^* = 0`
    intro a ha d_exp hd
    have hsum1 : ∑ j : Fin (2 * m + 1), lam₁ j * (u + w * ζ j) ^ a * (u + w * ζ j) ^ (q * d_exp) = 0 := by
      rw [Fin.sum_univ_castSucc]
      have hlast : lam₁ (Fin.last (2 * m)) * (u + w * ζ (Fin.last (2 * m))) ^ a *
          (u + w * ζ (Fin.last (2 * m))) ^ (q * d_exp) = 0 := by
        simp [lam₁]
      rw [hlast, add_zero]
      convert hl₁_orth a ha d_exp hd using 2 with i
      simp only [lam₁, ζ₁, Fin.val_castSucc, i.isLt, ↓reduceDIte]
      rfl
    have hsum2 : ∑ j : Fin (2 * m + 1), lam₂ j * (u + w * ζ j) ^ a * (u + w * ζ j) ^ (q * d_exp) = 0 := by
      rw [Fin.sum_univ_succ]
      have hfirst : lam₂ 0 * (u + w * ζ 0) ^ a * (u + w * ζ 0) ^ (q * d_exp) = 0 := by
        simp [lam₂]
      rw [hfirst, zero_add]
      convert hl₂_orth a ha d_exp hd using 2 with i
      simp only [lam₂, ζ₂, Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
      rfl
    calc ∑ j : Fin (2 * m + 1), (lam₁ j + c * lam₂ j) * (u + w * ζ j) ^ a * (u + w * ζ j) ^ (q * d_exp)
        = (∑ j : Fin (2 * m + 1), lam₁ j * (u + w * ζ j) ^ a * (u + w * ζ j) ^ (q * d_exp)) +
          c * (∑ j : Fin (2 * m + 1), lam₂ j * (u + w * ζ j) ^ a * (u + w * ζ j) ^ (q * d_exp)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
      _ = 0 + c * 0 := by rw [hsum1, hsum2]
      _ = 0 := by ring

/-- Theorem 4(2) dependency-freeness: Any family `ℋ` of `b`-subsets of `F` whose distinct
members intersect in at most 2 points is `(D, 3)`-dependency-free for every `D ≤ 8`
(covering `d ∈ {7, 8, 9}`). -/
theorem pair_inter_le_two_isDepFree {V : Type*} [DecidableEq V] {D : ℕ} (hD : D ≤ 8)
    (ℋ : Finset (Finset V))
    (hinter : ∀ e₁ ∈ ℋ, ∀ e₂ ∈ ℋ, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 2) :
    IsDepFree D 3 ℋ := by
  rintro ⟨u, hu2, S, U, hS_inj, hS_mem, hU_sub, hU_ge, hsum_le, hcov2⟩
  have hu_eq : u = 2 := by
    have h1 : 3 * u ≤ ∑ a : Fin u, (U a).card := by
      calc 3 * u = ∑ _a : Fin u, 3 := by simp [mul_comm]
        _ ≤ ∑ a : Fin u, (U a).card := Finset.sum_le_sum (fun a _ => hU_ge a)
    omega
  subst hu_eq
  have hsub : U 0 ⊆ S 0 ∩ S 1 := by
    intro v hv
    have h2 := hcov2 v ⟨0, hv⟩
    have hv1 : v ∈ U 1 := by
      by_contra hnot
      have hsub0 : Finset.univ.filter (fun a : Fin 2 => v ∈ U a) ⊆ {0} := by
        intro a ha
        have ha_mem := (Finset.mem_filter.mp ha).2
        fin_cases a
        · exact Finset.mem_singleton_self 0
        · exact absurd ha_mem hnot
      have hle := Finset.card_le_card hsub0
      simp at hle; omega
    exact Finset.mem_inter.mpr ⟨hU_sub 0 hv, hU_sub 1 hv1⟩
  have hne : S 0 ≠ S 1 := fun h => absurd (hS_inj h) (by decide)
  have hle2 := hinter (S 0) (hS_mem 0) (S 1) (hS_mem 1) hne
  have hge3 : 3 ≤ (S 0 ∩ S 1).card := (hU_ge 0).trans (Finset.card_le_card hsub)
  omega

/-! ### Theorem 4(2): Norm-1 Circle Pairwise Intersection Bound `≤ 2` -/

/-- Norm-1 circle `C(u, ρ) = {z ∈ F : (z - u)^(q + 1) = ρ}`. -/
def norm1Circle (q : ℕ) (u ρ : F) : Finset F :=
  Finset.univ.filter (fun z : F => (z - u) ^ (q + 1) = ρ)

/-- Theorem 4(2) core geometric lemma: Any two distinct norm-1 circles `C(u₁, ρ₁)` and `C(u₂, ρ₂)`
in `F` (`|F| = q^2`) intersect in at most 2 points! -/
theorem norm1_circle_inter_card_le_two {p f : ℕ} [CharP F p]
    {u₁ u₂ ρ₁ ρ₂ : F} (hne : (u₁, ρ₁) ≠ (u₂, ρ₂)) :
    (norm1Circle (p ^ f) u₁ ρ₁ ∩ norm1Circle (p ^ f) u₂ ρ₂).card ≤ 2 := by
  classical
  set q := p ^ f
  by_cases hu : u₁ = u₂
  · subst hu
    have hρ : ρ₁ ≠ ρ₂ := fun h => hne (by simp [h])
    have hempty : norm1Circle q u₁ ρ₁ ∩ norm1Circle q u₁ ρ₂ = ∅ := by
      ext z; simp only [Finset.mem_inter, norm1Circle, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩; exact hρ (h1.symm.trans h2)
    rw [hempty, Finset.card_empty]; omega
  · -- `u₁ ≠ u₂`: subtracting `(z - u₁)^(q+1) = ρ₁` and `(z - u₂)^(q+1) = ρ₂` eliminates `z^(q+1)`
    -- and expresses `z^q = A * z + B`, which substituted into `(z - u₁)(z^q - u₁^q) = ρ₁` gives
    -- a nonzero degree-`≤ 2` polynomial `Q(z) = (z - u₁)(A z + B - u₁^q) - ρ₁`!
    have hdiff : u₂ - u₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
    have hdiff_q : u₁ ^ q - u₂ ^ q ≠ 0 := by
      rw [← frob_sub]; exact pow_ne_zero q (sub_ne_zero.mpr hu)
    let A : F := (u₁ ^ q - u₂ ^ q) / (u₂ - u₁)
    let B : F := (ρ₁ - ρ₂ - (u₁ ^ (q + 1) - u₂ ^ (q + 1))) / (u₂ - u₁)
    let Q : Polynomial F :=
      (Polynomial.X - Polynomial.C u₁) *
        (Polynomial.C A * Polynomial.X + Polynomial.C (B - u₁ ^ q)) - Polynomial.C ρ₁
    have hA_ne : A ≠ 0 := div_ne_zero hdiff_q hdiff
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hcoeff2 := congr_arg (fun P : Polynomial F => P.coeff 2) hQ0
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C,
        show (2 : ℕ) ≠ 0 by omega, if_false, sub_zero, Polynomial.coeff_zero] at hcoeff2
      -- Compute coeff 2 of `(X - C u₁) * (C A * X + C (B - u₁^q))` directly: it equals `A`!
      have hexpand : (Polynomial.X - Polynomial.C u₁) *
          (Polynomial.C A * Polynomial.X + Polynomial.C (B - u₁ ^ q)) =
          Polynomial.C A * Polynomial.X ^ 2 +
          Polynomial.C (B - u₁ ^ q - u₁ * A) * Polynomial.X -
          Polynomial.C (u₁ * (B - u₁ ^ q)) := by
        simp only [map_sub, map_mul]; ring
      rw [hexpand] at hcoeff2
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hcoeff2
      simp at hcoeff2
      exact hA_ne hcoeff2
    have hQ_deg : Q.natDegree ≤ 2 := by
      have hexpand : Q = Polynomial.C A * Polynomial.X ^ 2 +
          Polynomial.C (B - u₁ ^ q - u₁ * A) * Polynomial.X -
          Polynomial.C (u₁ * (B - u₁ ^ q) + ρ₁) := by
        simp only [Q, map_add, map_sub, map_mul]; ring
      rw [hexpand]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hsub : norm1Circle q u₁ ρ₁ ∩ norm1Circle q u₂ ρ₂ ⊆ Q.roots.toFinset := by
      intro z hz
      rw [Finset.mem_inter, norm1Circle, norm1Circle, Finset.mem_filter, Finset.mem_filter] at hz
      rcases hz with ⟨⟨_, hz1⟩, ⟨_, hz2⟩⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
      have hexp1 : (z - u₁) ^ (q + 1) = z ^ q * z - u₁ ^ q * z - u₁ * z ^ q + u₁ ^ (q + 1) := by
        rw [pow_succ, frob_sub, pow_succ]; ring
      have hexp2 : (z - u₂) ^ (q + 1) = z ^ q * z - u₂ ^ q * z - u₂ * z ^ q + u₂ ^ (q + 1) := by
        rw [pow_succ, frob_sub, pow_succ]; ring
      have hzq : z ^ q = A * z + B := by
        have hsub_eq : (u₂ - u₁) * z ^ q =
            (u₁ ^ q - u₂ ^ q) * z + (ρ₁ - ρ₂ - (u₁ ^ (q + 1) - u₂ ^ (q + 1))) := by
          linear_combination hz1 - hz2 - hexp1 + hexp2
        simp only [A, B]
        field_simp [hdiff]
        linear_combination hsub_eq
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      have h1' : (z - u₁) * (z ^ q - u₁ ^ q) = ρ₁ := by
        rw [← frob_sub, ← pow_succ']; exact hz1
      rw [hzq] at h1'
      linear_combination h1'
    calc (norm1Circle q u₁ ρ₁ ∩ norm1Circle q u₂ ρ₂).card
        ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ 2 := hQ_deg

/-! ### Theorem 4(3): Bidegree-`(k, k)` Hermitian Curve L-Shape Reduction and Bézout Uniqueness -/

/-- Theorem 4(3) (L-shape monomial reduction): On `C_F = {z ∈ F : ∑_{i,j ≤ k} c_{ij} z^i z^{qj} = 0}`
with `c_{kk} ≠ 0` and `1 ≤ k ≤ D`, every monomial `z^a z^{qc}` (`a < D, c < D`) lies in the
`F`-span of the thickness-`k` L-shape `{z^a z^{qc} : a < D, c < D, min a c < k}`,
which has cardinality `2 * k * D - k ^ 2`. -/
theorem bidegree_kk_lshape_span {q k D : ℕ} (hk : 1 ≤ k) (hkD : k ≤ D)
    (c : Fin (k + 1) → Fin (k + 1) → F) (hckk : c ⟨k, by omega⟩ ⟨k, by omega⟩ ≠ 0)
    (S : Finset F)
    (hcurve : ∀ z ∈ S, ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      c i j * z ^ (i : ℕ) * z ^ (q * (j : ℕ)) = 0) :
    let Lshape : Finset (Fin D × Fin D) :=
      Finset.univ.filter (fun p : Fin D × Fin D => min (p.1 : ℕ) (p.2 : ℕ) < k)
    Lshape.card = 2 * k * D - k ^ 2 ∧
    ∀ a c_exp : Fin D,
      (fun z : S => (z.1) ^ (a : ℕ) * (z.1) ^ (q * (c_exp : ℕ))) ∈
        Submodule.span F (Lshape.image (fun p : Fin D × Fin D =>
          fun z : S => (z.1) ^ (p.1 : ℕ) * (z.1) ^ (q * (p.2 : ℕ))) : Set (S → F)) := by
  classical
  intro Lshape
  constructor
  · -- Cardinality of L-shape: `D^2 - (D - k)^2 = 2kD - k^2`
    have hcompl : (Finset.univ.filter (fun p : Fin D × Fin D => ¬ min (p.1 : ℕ) (p.2 : ℕ) < k)).card =
        (D - k) * (D - k) := by
      have hfilt : Finset.univ.filter (fun p : Fin D × Fin D => ¬ min (p.1 : ℕ) (p.2 : ℕ) < k) =
          (Finset.univ.filter (fun a : Fin D => k ≤ (a : ℕ))) ×ˢ
          (Finset.univ.filter (fun b : Fin D => k ≤ (b : ℕ))) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, not_lt, le_min_iff]
      rw [hfilt, Finset.card_product]
      have h1 : (Finset.univ.filter (fun a : Fin D => k ≤ (a : ℕ))).card = D - k := by
        have h2 : (Finset.univ.filter (fun a : Fin D => (a : ℕ) < k)).card = k := by
          let f : Fin k → Fin D := fun i => ⟨i.1, lt_of_lt_of_le i.isLt hkD⟩
          have hf_inj : Function.Injective f := fun i j h =>
            Fin.ext (by simpa [f] using congr_arg Fin.val h)
          have himg : Finset.univ.image f = Finset.univ.filter (fun a : Fin D => (a : ℕ) < k) := by
            ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
            constructor
            · rintro ⟨i, rfl⟩; exact i.isLt
            · intro hlt; exact ⟨⟨a.1, hlt⟩, Fin.ext rfl⟩
          rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin D))) (p := fun a : Fin D => (a : ℕ) < k)
        simp only [Finset.card_univ, Fintype.card_fin, not_lt] at hsum
        omega
      rw [h1]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin D × Fin D)))
      (p := fun p : Fin D × Fin D => min (p.1 : ℕ) (p.2 : ℕ) < k)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsum
    rw [hcompl] at hsum
    -- `D * D - (D - k) * (D - k) = 2 * k * D - k^2`
    have halg : (D - k) * (D - k) + (2 * k * D - k ^ 2) = D * D := by
      zify [hkD, show k ^ 2 ≤ 2 * k * D by nlinarith]
      ring
    have hLsum : Lshape.card + (D - k) * (D - k) = D * D := hsum
    omega
  · -- Strong induction on `s = a + c_exp`
    set spanL := Submodule.span F (Lshape.image (fun p : Fin D × Fin D =>
      fun z : S => (z.1) ^ (p.1 : ℕ) * (z.1) ^ (q * (p.2 : ℕ))) : Set (S → F))
    suffices ∀ s (a b : Fin D), (a : ℕ) + (b : ℕ) ≤ s →
        (fun z : S => (z.1) ^ (a : ℕ) * (z.1) ^ (q * (b : ℕ))) ∈ spanL by
      intro a b; exact this ((a : ℕ) + (b : ℕ)) a b le_rfl
    intro s
    induction s with
    | zero =>
      intro a b hab
      apply Submodule.subset_span
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      show min (a : ℕ) (b : ℕ) < k
      omega
    | succ s ih =>
      intro a b hab
      by_cases hmin : min (a : ℕ) (b : ℕ) < k
      · apply Submodule.subset_span
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin⟩, rfl⟩
      · -- Both `a ≥ k` and `b ≥ k`: express `z^a z^{qb}` using `F(z, z^q) = 0`
        have ha_ge : k ≤ (a : ℕ) := (le_min_iff.mp (not_lt.mp hmin)).1
        have hb_ge : k ≤ (b : ℕ) := (le_min_iff.mp (not_lt.mp hmin)).2
        let lower : Finset (Fin (k + 1) × Fin (k + 1)) :=
          Finset.univ.erase (⟨k, by omega⟩, ⟨k, by omega⟩)
        have hrepr : (fun z : S => (z.1) ^ (a : ℕ) * (z.1) ^ (q * (b : ℕ))) =
            ∑ p ∈ lower,
              (-(c ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ * c p.1 p.2) •
              (fun z : S => (z.1) ^ ((a : ℕ) - k + (p.1 : ℕ)) *
                            (z.1) ^ (q * ((b : ℕ) - k + (p.2 : ℕ)))) := by
          funext ⟨z, hz⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hFz := hcurve z hz
          -- Rewrite `∑ i, ∑ j` as `∑ p ∈ univ` and split off `(k, k)`
          have hprod_sum : ∑ p : Fin (k + 1) × Fin (k + 1),
              c p.1 p.2 * z ^ (p.1 : ℕ) * z ^ (q * (p.2 : ℕ)) = 0 := by
            rw [Fintype.sum_prod_type]; exact hFz
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, by omega⟩, ⟨k, by omega⟩))] at hprod_sum
          have htop : c ⟨k, by omega⟩ ⟨k, by omega⟩ * z ^ k * z ^ (q * k) =
              - ∑ p ∈ lower, c p.1 p.2 * z ^ (p.1 : ℕ) * z ^ (q * (p.2 : ℕ)) :=
            eq_neg_of_add_eq_zero_left hprod_sum
          have hmul := congr_arg (fun x => (c ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ *
              (z ^ ((a : ℕ) - k) * z ^ (q * ((b : ℕ) - k))) * x) htop
          have hLHS : (c ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ *
              (z ^ ((a : ℕ) - k) * z ^ (q * ((b : ℕ) - k))) *
              (c ⟨k, by omega⟩ ⟨k, by omega⟩ * z ^ k * z ^ (q * k)) =
              z ^ (a : ℕ) * z ^ (q * (b : ℕ)) := by
            have ha_eq : (a : ℕ) - k + k = (a : ℕ) := Nat.sub_add_cancel ha_ge
            have hb_eq : q * ((b : ℕ) - k) + q * k = q * (b : ℕ) := by
              rw [← mul_add, Nat.sub_add_cancel hb_ge]
            calc (c ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ *
                  (z ^ ((a : ℕ) - k) * z ^ (q * ((b : ℕ) - k))) *
                  (c ⟨k, by omega⟩ ⟨k, by omega⟩ * z ^ k * z ^ (q * k))
                = ((c ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ * c ⟨k, by omega⟩ ⟨k, by omega⟩) *
                  ((z ^ ((a : ℕ) - k) * z ^ k) * (z ^ (q * ((b : ℕ) - k)) * z ^ (q * k))) := by ring
              _ = 1 * (z ^ (a : ℕ) * z ^ (q * (b : ℕ))) := by
                  rw [inv_mul_cancel₀ hckk, ← pow_add, ha_eq, ← pow_add, hb_eq]
              _ = _ := one_mul _
          rw [hLHS, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib] at hmul
          rw [hmul]
          apply Finset.sum_congr rfl
          intro p _
          have h1 : z ^ ((a : ℕ) - k) * z ^ (p.1 : ℕ) = z ^ ((a : ℕ) - k + (p.1 : ℕ)) :=
            (pow_add z _ _).symm
          have h2 : z ^ (q * ((b : ℕ) - k)) * z ^ (q * (p.2 : ℕ)) =
              z ^ (q * ((b : ℕ) - k + (p.2 : ℕ))) := by
            rw [← pow_add, ← mul_add]
          calc -((c ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ *
                (z ^ ((a : ℕ) - k) * z ^ (q * ((b : ℕ) - k))) *
                (c p.1 p.2 * z ^ (p.1 : ℕ) * z ^ (q * (p.2 : ℕ))))
              = -(c ⟨k, by omega⟩ ⟨k, by omega⟩)⁻¹ * c p.1 p.2 *
                ((z ^ ((a : ℕ) - k) * z ^ (p.1 : ℕ)) *
                 (z ^ (q * ((b : ℕ) - k)) * z ^ (q * (p.2 : ℕ)))) := by ring
            _ = _ := by rw [h1, h2]
        rw [hrepr]
        apply Submodule.sum_mem
        intro p hp
        apply Submodule.smul_mem
        have hp_ne : p ≠ (⟨k, by omega⟩, ⟨k, by omega⟩) := (Finset.mem_erase.mp hp).1
        have hp_lt : (p.1 : ℕ) + (p.2 : ℕ) < 2 * k := by
          have h1 : (p.1 : ℕ) ≤ k := Nat.lt_succ_iff.mp p.1.isLt
          have h2 : (p.2 : ℕ) ≤ k := Nat.lt_succ_iff.mp p.2.isLt
          by_contra hge
          apply hp_ne
          have h1e : (p.1 : ℕ) = k := by omega
          have h2e : (p.2 : ℕ) = k := by omega
          exact Prod.ext (Fin.ext h1e) (Fin.ext h2e)
        let a' : Fin D := ⟨(a : ℕ) - k + (p.1 : ℕ), by have := p.1.isLt; have := a.isLt; omega⟩
        let b' : Fin D := ⟨(b : ℕ) - k + (p.2 : ℕ), by have := p.2.isLt; have := b.isLt; omega⟩
        exact ih a' b' (by dsimp [a', b']; omega)

/-- Theorem 4(3) (Bézout-vs.-dimension uniqueness): An integer `δ ≥ 2` satisfies both
`2 k^2 + 1 ≤ δ` (automatic cross-curve Bézout `δ`-disjointness) and `δ ≤ k^2 + 2 k`
(reaching exponent `2δ`) if and only if `(k, δ) = (1, 3)`. -/
theorem bidegree_bezout_unique {k δ : ℕ} (hk : 1 ≤ k) (hδ : 2 ≤ δ) :
    (2 * k ^ 2 + 1 ≤ δ ∧ δ ≤ k ^ 2 + 2 * k) ↔ (k = 1 ∧ δ = 3) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hsq : ((k : ℤ) - 1) ^ 2 ≤ 0 := by nlinarith
    have hk1 : (k : ℤ) - 1 = 0 := by nlinarith
    have hk_eq : k = 1 := by omega
    subst hk_eq
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    omega

end FrobeniusBasics

end InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths
