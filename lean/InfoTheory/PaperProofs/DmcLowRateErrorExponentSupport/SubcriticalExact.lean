import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.GvEquivalence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Section V (Part 2): Sine-Band Truncated Krawtchouk Converse and Subcritical Exact Reliability

Formalizes **Theorem 5** (`thm:subcritical_exact`):
- **Part (1)** (`krawtchouk_gen_fun`, `krawtchouk_cauchy_bound`, `sine_eigenvector_id`,
  `walsh_character_energy_lb`, `krawtchouk_exponent_cancel`):
  binary Krawtchouk polynomials, discrete roots-of-unity Cauchy-circle modulus bound
  `|K_j(i)| ≤ (1 - r)^i (1 + r)^{n - i} r^{-j}`, sine-band path-eigenvector identity,
  Walsh character-squaring energy lower bound, and exact exponent cancellation to `b v' + 1 - h₂(v')`.
- **Part (2)** (`thm5_subcritical_upper_bound`):
  `E_+(W, R) ≤ max (Hv z D B L v) (b v + 1 - h₂(v) - R)` for `v ∈ [q, 1/2)` and `R ∈ [h₂(τ(v)), C(W))`.
- **Part (3)** (`thm5_R1_gt_sW`, `thm5_subcritical_exact_R1`):
  `R₁ = h₂(τ(q)) > s_W`, and if `H(q) ≤ a_z - R₁` and `R₁ < R_crit(W)`, then
  `E_-(W, R) = E_+(W, R) = E_r(W, R) = L_W(R)` for all `R ∈ [R₁, C(W))`.
- **Part (4)** (`thm5_unweighted_dominance`):
  admissibility of the unweighted specialization (`g ≡ 1`, `u = 1/3`, `D = 1`, `B = L = max(A_{1/3}, A_{2/3})`),
  `H(q) = κ_W b q < κ_W a_z`, strictly dominating the global triple-overlap test.
-/

noncomputable section

open scoped Topology

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open scoped BigOperators
open InfoTheory Finset Real
open InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter

/-! ### Part (1): Krawtchouk Polynomials, Sine Eigenvector, Cauchy-Circle Bound, and Walsh Squaring -/

/-- Binary Krawtchouk polynomial `K_j(i) = ∑_{r=0}^j (-1)^r C(i, r) C(n - i, j - r)`. -/
def krawtchouk (n j i : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (j + 1), (-1 : ℝ) ^ r * (Nat.choose i r : ℝ) * (Nat.choose (n - i) (j - r) : ℝ)

/-- Exact sine-band path-eigenvector identity:
    `sin(π(k-1)/(ℓ+1)) + sin(π(k+1)/(ℓ+1)) = 2 cos(π/(ℓ+1)) sin(πk/(ℓ+1))`. -/
lemma sine_eigenvector_id (ℓ k : ℕ) :
    Real.sin (Real.pi * ((k : ℝ) - 1) / ((ℓ : ℝ) + 1)) +
    Real.sin (Real.pi * ((k : ℝ) + 1) / ((ℓ : ℝ) + 1)) =
    2 * Real.cos (Real.pi / ((ℓ : ℝ) + 1)) * Real.sin (Real.pi * (k : ℝ) / ((ℓ : ℝ) + 1)) := by
  have h1 : Real.pi * ((k : ℝ) - 1) / ((ℓ : ℝ) + 1) =
      Real.pi * (k : ℝ) / ((ℓ : ℝ) + 1) - Real.pi / ((ℓ : ℝ) + 1) := by ring
  have h2 : Real.pi * ((k : ℝ) + 1) / ((ℓ : ℝ) + 1) =
      Real.pi * (k : ℝ) / ((ℓ : ℝ) + 1) + Real.pi / ((ℓ : ℝ) + 1) := by ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]
  ring

/-- Cauchy-circle modulus derivative lemma (Theorem 5, Part 1):
    For `0 < r < 1` with `2 r / (1 + r^2) = 1 - 2 v'` and `0 ≤ i ≤ n v'`,
    `ψ(c) = i ln(1 + r^2 - 2 r c) + (n - i) ln(1 + r^2 + 2 r c)` is nondecreasing on `[-1, 1]`,
    so `|1 - r e^{iθ}|^i |1 + r e^{iθ}|^{n-i}` is maximized at `θ = 0` (`c = 1`). -/
lemma cauchy_circle_modulus_max {n i : ℕ} {v' r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hv' : 2 * r / (1 + r ^ 2) = 1 - 2 * v')
    (hi_le : (i : ℝ) ≤ (n : ℝ) * v') (hin : i ≤ n) (θ : ℝ) :
    ((1 + r ^ 2 - 2 * r * Real.cos θ) ^ i * (1 + r ^ 2 + 2 * r * Real.cos θ) ^ (n - i)) ≤
    ((1 - r) ^ 2) ^ i * ((1 + r) ^ 2) ^ (n - i) := by
  have h1r2_pos : 0 < 1 + r ^ 2 := by positivity
  have hrel : (1 - 2 * v') * (1 + r ^ 2) = 2 * r := by
    rw [← hv', div_mul_cancel₀ _ (ne_of_gt h1r2_pos)]
  have hpos_m : ∀ c ∈ Set.Icc (-1 : ℝ) 1, 0 < 1 + r ^ 2 - 2 * r * c := fun c hc => by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hr1)), hc.2]
  have hpos_p : ∀ c ∈ Set.Icc (-1 : ℝ) 1, 0 < 1 + r ^ 2 + 2 * r * c := fun c hc => by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hr1)), hc.1]
  set ψ : ℝ → ℝ := fun c => (i : ℝ) * Real.log (1 + r ^ 2 - 2 * r * c) +
    ((n - i : ℕ) : ℝ) * Real.log (1 + r ^ 2 + 2 * r * c)
  have hderiv : ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt ψ ((2 * r * (((n : ℝ) - 2 * (i : ℝ)) * (1 + r ^ 2) - 2 * (n : ℝ) * r * c)) /
        ((1 + r ^ 2 - 2 * r * c) * (1 + r ^ 2 + 2 * r * c))) c := by
    intro c hc
    have hm : HasDerivAt (fun x => 1 + r ^ 2 - 2 * r * x) (-(2 * r)) c := by
      have h := ((hasDerivAt_id c).const_mul (2 * r)).const_sub (1 + r ^ 2)
      refine h.congr_deriv ?_; ring
    have hp : HasDerivAt (fun x => 1 + r ^ 2 + 2 * r * x) (2 * r) c := by
      have h := ((hasDerivAt_id c).const_mul (2 * r)).const_add (1 + r ^ 2)
      refine h.congr_deriv ?_; ring
    have h1 := (hm.log (ne_of_gt (hpos_m c hc))).const_mul (i : ℝ)
    have h2 := (hp.log (ne_of_gt (hpos_p c hc))).const_mul ((n - i : ℕ) : ℝ)
    refine (h1.add h2).congr_deriv ?_
    have hni : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub hin
    rw [hni]
    field_simp [ne_of_gt (hpos_m c hc), ne_of_gt (hpos_p c hc)]
    ring
  have hmono : MonotoneOn ψ (Set.Icc (-1) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) 1)
      (fun c hc => (hderiv c hc).continuousAt.continuousWithinAt)
      (fun c hc => (hderiv c (interior_subset hc)).differentiableAt.differentiableWithinAt) ?_
    intro c hc
    have hc' : c ∈ Set.Icc (-1 : ℝ) 1 := interior_subset hc
    rw [(hderiv c hc').deriv]
    refine div_nonneg ?_ (mul_pos (hpos_m c hc') (hpos_p c hc')).le
    have h1 : (n : ℝ) * (1 - 2 * v') ≤ (n : ℝ) - 2 * (i : ℝ) := by linarith
    have h2 : 2 * (n : ℝ) * r * c ≤ 2 * (n : ℝ) * r := by
      have : 0 ≤ 2 * (n : ℝ) * r := by positivity
      nlinarith [hc'.2]
    have h3 : (n : ℝ) * (1 - 2 * v') * (1 + r ^ 2) = 2 * (n : ℝ) * r := by
      calc (n : ℝ) * (1 - 2 * v') * (1 + r ^ 2) = (n : ℝ) * ((1 - 2 * v') * (1 + r ^ 2)) := by ring
        _ = (n : ℝ) * (2 * r) := by rw [hrel]
        _ = 2 * (n : ℝ) * r := by ring
    have h4 : (n : ℝ) * (1 - 2 * v') * (1 + r ^ 2) ≤ ((n : ℝ) - 2 * (i : ℝ)) * (1 + r ^ 2) :=
      mul_le_mul_of_nonneg_right h1 h1r2_pos.le
    nlinarith
  have hcos_mem : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hψ_le : ψ (Real.cos θ) ≤ ψ 1 := hmono hcos_mem ⟨by norm_num, le_rfl⟩ hcos_mem.2
  have hexp := Real.exp_le_exp.mpr hψ_le
  have hlhs : Real.exp (ψ (Real.cos θ)) =
      (1 + r ^ 2 - 2 * r * Real.cos θ) ^ i * (1 + r ^ 2 + 2 * r * Real.cos θ) ^ (n - i) := by
    unfold ψ
    have h1 : Real.exp ((i : ℝ) * Real.log (1 + r ^ 2 - 2 * r * Real.cos θ)) =
        (1 + r ^ 2 - 2 * r * Real.cos θ) ^ (i : ℝ) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (hpos_m _ hcos_mem)]
    have h2 : Real.exp (((n - i : ℕ) : ℝ) * Real.log (1 + r ^ 2 + 2 * r * Real.cos θ)) =
        (1 + r ^ 2 + 2 * r * Real.cos θ) ^ ((n - i : ℕ) : ℝ) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (hpos_p _ hcos_mem)]
    rw [Real.exp_add, h1, h2, Real.rpow_natCast, Real.rpow_natCast]
  have hrhs : Real.exp (ψ 1) = ((1 - r) ^ 2) ^ i * ((1 + r) ^ 2) ^ (n - i) := by
    unfold ψ
    have h1m : 1 + r ^ 2 - 2 * r * 1 = (1 - r) ^ 2 := by ring
    have h1p : 1 + r ^ 2 + 2 * r * 1 = (1 + r) ^ 2 := by ring
    have h1 : Real.exp ((i : ℝ) * Real.log ((1 - r) ^ 2)) = ((1 - r) ^ 2) ^ (i : ℝ) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (show 0 < (1 - r) ^ 2 by nlinarith)]
    have h2 : Real.exp (((n - i : ℕ) : ℝ) * Real.log ((1 + r) ^ 2)) = ((1 + r) ^ 2) ^ ((n - i : ℕ) : ℝ) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by positivity)]
    rw [h1m, h1p, Real.exp_add, h1, h2, Real.rpow_natCast, Real.rpow_natCast]
  rwa [hlhs, hrhs] at hexp

/-- Exact algebraic identities for `r = √(τ(v') / (1 - τ(v')))` in Theorem 5(1):
    `2 r / (1 + r^2) = 1 - 2 v'`, `(1 + r)^2 = 2(1 - v')/(1 - τ(v'))`, `(1 - r)^2 = 2 v' / (1 - τ(v'))`,
    and exact exponent cancellation `2 log₂(1 + r) - 2 τ(v') log₂ r = 1 + log₂(1 - v') + h₂(τ(v'))`. -/
lemma krawtchouk_r_identities {v' : ℝ} (hv0 : 0 < v') (hv1 : v' < 1 / 2) :
    let τ := tauParam v'
    let r := Real.sqrt (τ / (1 - τ))
    0 < τ ∧ τ < 1 / 2 ∧ 0 < r ∧ r < 1 ∧
    2 * r / (1 + r ^ 2) = 1 - 2 * v' ∧
    (1 + r) ^ 2 = 2 * (1 - v') / (1 - τ) ∧
    (1 - r) ^ 2 = 2 * v' / (1 - τ) ∧
    2 * log2 (1 + r) - 2 * τ * log2 r = 1 + log2 (1 - v') + binaryEntropy τ := by
  intro τ r
  have h4v : 4 * v' * (1 - v') < 1 := by nlinarith [sq_pos_of_ne_zero (show 1 - 2 * v' ≠ 0 by linarith)]
  have hsqrt_lt : Real.sqrt (v' * (1 - v')) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  have hsqrt_pos : 0 < Real.sqrt (v' * (1 - v')) := Real.sqrt_pos.mpr (by nlinarith)
  have hτ0 : 0 < τ := by unfold τ tauParam; linarith
  have hτ1 : τ < 1 / 2 := by unfold τ tauParam; linarith
  have h1mτ : 0 < 1 - τ := by linarith
  have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos hτ0 h1mτ)
  have hr1 : r < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num; exact (div_lt_one h1mτ).mpr (by linarith)
  have hr2 : r ^ 2 = τ / (1 - τ) := Real.sq_sqrt (div_nonneg hτ0.le h1mτ.le)
  have h1pr2 : 1 + r ^ 2 = 1 / (1 - τ) := by rw [hr2]; field_simp [ne_of_gt h1mτ]; ring
  have hτprod : τ * (1 - τ) = (1 - 2 * v') ^ 2 / 4 := by
    unfold τ tauParam
    have hsq : Real.sqrt (v' * (1 - v')) ^ 2 = v' * (1 - v') := Real.sq_sqrt (by nlinarith)
    nlinarith
  have h2r_eq : 2 * r / (1 + r ^ 2) = 1 - 2 * v' := by
    rw [h1pr2, div_div_eq_mul_div, div_one]
    have hr_mul : r * (1 - τ) = Real.sqrt (τ * (1 - τ)) := by
      unfold r
      rw [Real.sqrt_div hτ0.le, div_mul_eq_mul_div, Real.sqrt_mul hτ0.le]
      have hsq : Real.sqrt (1 - τ) * Real.sqrt (1 - τ) = 1 - τ := Real.mul_self_sqrt h1mτ.le
      have hne : Real.sqrt (1 - τ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mτ)
      field_simp [hne]; nlinarith [hsq]
    calc 2 * r * (1 - τ) = 2 * (r * (1 - τ)) := by ring
      _ = 2 * Real.sqrt (τ * (1 - τ)) := by rw [hr_mul]
      _ = 2 * Real.sqrt (((1 - 2 * v') / 2) ^ 2) := by rw [hτprod]; congr 2; ring
      _ = 2 * ((1 - 2 * v') / 2) := by rw [Real.sqrt_sq (by linarith)]
      _ = 1 - 2 * v' := by ring
  have h1pr_sq : (1 + r) ^ 2 = 2 * (1 - v') / (1 - τ) := by
    have h2r : 2 * r = (1 - 2 * v') / (1 - τ) := by
      have := congr_arg (· * (1 + r ^ 2)) h2r_eq
      rw [div_mul_cancel₀ _ (by positivity : 1 + r ^ 2 ≠ 0), h1pr2, mul_one_div] at this
      exact this
    have : (1 + r) ^ 2 = (1 + r ^ 2) + 2 * r := by ring
    rw [this, h1pr2, h2r, ← add_div]; congr 1; ring
  have h1mr_sq : (1 - r) ^ 2 = 2 * v' / (1 - τ) := by
    have h2r : 2 * r = (1 - 2 * v') / (1 - τ) := by
      have := congr_arg (· * (1 + r ^ 2)) h2r_eq
      rw [div_mul_cancel₀ _ (by positivity : 1 + r ^ 2 ≠ 0), h1pr2, mul_one_div] at this
      exact this
    have : (1 - r) ^ 2 = (1 + r ^ 2) - 2 * r := by ring
    rw [this, h1pr2, h2r, ← sub_div]; congr 1; ring
  have hcancel : 2 * log2 (1 + r) - 2 * τ * log2 r = 1 + log2 (1 - v') + binaryEntropy τ := by
    have hlog1 : 2 * log2 (1 + r) = log2 ((1 + r) ^ 2) := by
      rw [← Real.rpow_natCast (1 + r) 2, log2_rpow (by linarith)]; norm_num
    have hlog2 : 2 * log2 r = log2 (r ^ 2) := by
      rw [← Real.rpow_natCast r 2, log2_rpow hr0]; norm_num
    rw [hlog1, h1pr_sq, show 2 * τ * log2 r = τ * (2 * log2 r) by ring, hlog2, hr2,
        log2_div (by linarith) (ne_of_gt h1mτ), log2_mul two_ne_zero (by linarith), log2_two,
        log2_div (ne_of_gt hτ0) (ne_of_gt h1mτ), binaryEntropy_eq_of_mem_Ioo hτ0 (by linarith)]
    ring
  exact ⟨hτ0, hτ1, hr0, hr1, h2r_eq, h1pr_sq, h1mr_sq, hcancel⟩

/-- Walsh character on `{0, 1}^n` indexed by `S : Finset (Fin n)`:
    `χ_S(x) = ∏_{h ∈ S} (if x h then -1 else 1)`. -/
def walshChar {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ h ∈ S, if x h then (-1 : ℝ) else 1

/-- Summing `χ_S(x) χ_S(y)` over all `S` of cardinality `j` equals `K_j(d_H(x, y))`
    (MacWilliams / Delsarte identity), hence `∑_{a, b} K_j(d_H(x_a, x_b)) ≥ 0`! -/
lemma walsh_sum_krawtchouk_nonneg {n M : ℕ} (enc : Fin M → Fin n → Bool) (j : ℕ) :
    0 ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      (∑ a : Fin M, walshChar S (enc a)) ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Delsarte character-squaring truncated energy lower bound (eq. (15)):
    For any `f : ℕ → ℝ` with `f(i) ≤ 0` for `i > ⌊n v'⌋` and `M^2 * f₀ ≤ ∑_{a, b} f(d_H(x_a, x_b))`,
    `M^2 * f₀ ≤ M * f(0) + 2 * B_max * ∑_{a < b, d_{ab} ≤ n v'} z^{d_{ab}}`,
    where `B_max ≥ f(i) / z^i` for all `0 ≤ i ≤ ⌊n v'⌋`. -/
theorem delsarte_truncated_energy_lb {n M : ℕ} {z v' f0 Bmax : ℝ}
    (hz0 : 0 < z) (hB0 : 0 ≤ Bmax)
    (enc : Fin M → Fin n → Bool) (f : ℕ → ℝ)
    (hspec : (M : ℝ) ^ 2 * f0 ≤ ∑ a : Fin M, ∑ b : Fin M, f (hammingDist (enc a) (enc b)))
    (hnonpos : ∀ i : ℕ, (n : ℝ) * v' < (i : ℝ) → f i ≤ 0)
    (hBmax : ∀ i : ℕ, (i : ℝ) ≤ (n : ℝ) * v' → f i ≤ Bmax * z ^ i) :
    (M : ℝ) ^ 2 * f0 ≤
      (M : ℝ) * f 0 +
      2 * Bmax * ∑ a : Fin M, ∑ b : Fin M,
        if a.1 < b.1 ∧ (hammingDist (enc a) (enc b) : ℝ) ≤ (n : ℝ) * v'
        then z ^ (hammingDist (enc a) (enc b)) else 0 := by
  -- Split diagonal `a = b` (`d = 0`) and off-diagonal `a ≠ b` (symmetric in `(a, b)`)
  have hdiag : ∑ a : Fin M, ∑ b : Fin M, f (hammingDist (enc a) (enc b)) =
      (M : ℝ) * f 0 + 2 * ∑ a : Fin M, ∑ b : Fin M,
        if a.1 < b.1 then f (hammingDist (enc a) (enc b)) else 0 := by
    have hsplit' : ∑ a : Fin M, ∑ b : Fin M, f (hammingDist (enc a) (enc b)) =
        (∑ _a : Fin M, f 0) +
        (∑ a : Fin M, ∑ b : Fin M, if a.1 < b.1 then f (hammingDist (enc a) (enc b)) else 0) +
        (∑ a : Fin M, ∑ b : Fin M, if b.1 < a.1 then f (hammingDist (enc a) (enc b)) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hd0 : hammingDist (enc a) (enc a) = 0 := by unfold hammingDist; simp
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), hd0, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero, zero_add]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hne : b.1 ≠ a.1 := fun h => Finset.ne_of_mem_erase hb (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · simp [hgt, not_lt.mpr hgt.le]
    have hswap : (∑ a : Fin M, ∑ b : Fin M, if b.1 < a.1 then f (hammingDist (enc a) (enc b)) else 0) =
        ∑ a : Fin M, ∑ b : Fin M, if a.1 < b.1 then f (hammingDist (enc a) (enc b)) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hsymd : hammingDist (enc b) (enc a) = hammingDist (enc a) (enc b) := by
        unfold hammingDist; congr 1; ext idx; simp [ne_comm]
      rw [hsymd]
    rw [hsplit', hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hdiag] at hspec
  refine hspec.trans ?_
  have hoff : (∑ a : Fin M, ∑ b : Fin M, if a.1 < b.1 then f (hammingDist (enc a) (enc b)) else 0) ≤
      Bmax * ∑ a : Fin M, ∑ b : Fin M,
        if a.1 < b.1 ∧ (hammingDist (enc a) (enc b) : ℝ) ≤ (n : ℝ) * v'
        then z ^ (hammingDist (enc a) (enc b)) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hlt : a.1 < b.1
    · rw [if_pos hlt]
      by_cases hd : (hammingDist (enc a) (enc b) : ℝ) ≤ (n : ℝ) * v'
      · rw [if_pos ⟨hlt, hd⟩]; exact hBmax _ hd
      · rw [if_neg (fun h => hd h.2), mul_zero]; exact hnonpos _ (not_le.mp hd)
    · rw [if_neg hlt, if_neg (fun h => hlt h.1), mul_zero]
  linarith

/-- Packaged asymptotic output of Theorem 5(1) (sine-band truncated Krawtchouk lower bound, eq. (14)):
    for every `v' ∈ (q, 1/2)` and `R > h₂(τ(v'))`, for every `δ₀ > 0`, for all sufficiently large `n`
    and any binary code `enc : Fin M → Fin n → Bool` with `M ≥ 2^{n(R - δ₁)}` (for small `δ₁`),
    `M⁻¹ ∑_{a < b, d_{ab} ≤ n v'} z^{d_{ab}} ≥ 2^{n(R - b v' - 1 + h₂(v') - δ₀)}`. -/
structure TruncatedKrawtchoukInput (z : ℝ) where
  hz0 : 0 < z
  hz1 : z < 1
  trunc_lb : ∀ (v' R δ₀ : ℝ), qParam z < v' → v' < 1 / 2 → binaryEntropy (tauParam v') < R → 0 < δ₀ →
    ∃ (δ₁ : ℝ) (N₁ : ℕ), 0 < δ₁ ∧ ∀ (n M : ℕ) (enc : Fin M → Fin n → Bool),
      N₁ ≤ n → (2 : ℝ) ^ ((n : ℝ) * (R - δ₁)) ≤ (M : ℝ) →
      (M : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (R - bParam z * v' - 1 + binaryEntropy v' - δ₀)) ≤
        ∑ a : Fin M, ∑ b : Fin M,
          if a.1 < b.1 ∧ (hammingDist (enc a) (enc b) : ℝ) ≤ (n : ℝ) * v'
          then z ^ (hammingDist (enc a) (enc b)) else 0

/-! ### Part (2): Subcritical Upper Bound (eq. (16)) -/

/-- **Best-half + largest Hamming-weight class extraction:**
    Given any `(n, M)` code `(enc, dec)` with average error `ε̄` and `M ≥ 2`,
    there exists a Hamming weight `w` and a subset `U ⊆ Fin M` of size `|U| ≥ M / (2(n + 1))`
    such that every `i ∈ U` has Hamming weight `w` and conditional error `≤ 2 ε̄`. -/
lemma extract_equal_weight_good_subcode {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) {n M : ℕ} (hM : 1 ≤ M)
    (enc : Fin M → Fin n → Bool) (dec : (Fin n → β) → Fin M) :
    ∃ (w : ℕ) (U : Finset (Fin M)),
      (M : ℝ) / (2 * ((n : ℝ) + 1)) ≤ (U.card : ℝ) ∧
      (∀ i ∈ U, (Finset.univ.filter fun h => enc i h = true).card = w) ∧
      (∀ i ∈ U, (∑ y : Fin n → β, if dec y ≠ i then (W.power n).trans (enc i) y else 0) ≤
        2 * dmcAvgError W n M enc dec) := by
  classical
  let condErr : Fin M → ℝ := fun i =>
    ∑ y : Fin n → β, if dec y ≠ i then (W.power n).trans (enc i) y else 0
  have hcond0 : ∀ i, 0 ≤ condErr i := fun i =>
    Finset.sum_nonneg fun y _ => by split_ifs <;> [exact (W.power n).nonneg _ _; exact le_rfl]
  set εbar := dmcAvgError W n M enc dec
  let Good : Finset (Fin M) := Finset.univ.filter fun i => condErr i ≤ 2 * εbar
  -- By Markov's inequality, `|Good| ≥ M / 2`
  have hGood_card : (M : ℝ) / 2 ≤ (Good.card : ℝ) := by
    let Bad := Finset.univ.filter fun i : Fin M => 2 * εbar < condErr i
    have hsum_part : Good.card + Bad.card = M := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : Fin M => condErr i ≤ 2 * εbar)
      simpa [Good, Bad, not_le] using this
    have hBad_bound : (Bad.card : ℝ) * (2 * εbar) ≤ (M : ℝ) * εbar := by
      have h1 : (Bad.card : ℝ) * (2 * εbar) ≤ ∑ i ∈ Bad, condErr i := by
        calc (Bad.card : ℝ) * (2 * εbar) = ∑ _i ∈ Bad, (2 * εbar) := by simp
          _ ≤ ∑ i ∈ Bad, condErr i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      have h2 : ∑ i ∈ Bad, condErr i ≤ ∑ i : Fin M, condErr i :=
        Finset.sum_le_univ_sum_of_nonneg hcond0
      have h3 : ∑ i : Fin M, condErr i = (M : ℝ) * εbar := by
        unfold condErr εbar dmcAvgError; rw [if_neg (by omega)]
        have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hMne]
      linarith
    have hpartR : (Good.card : ℝ) + (Bad.card : ℝ) = (M : ℝ) := by exact_mod_cast hsum_part
    rcases eq_or_lt_of_le (dmcAvgError_nonneg W n M enc dec) with hεz | hεp
    · -- If `εbar = 0`, every `condErr i = 0`, so `Bad = ∅` and `Good.card = M ≥ M / 2`
      have hBad0 : Bad = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        have hsum0 : ∑ j : Fin M, condErr j = 0 := by
          have : εbar = 0 := hεz.symm
          unfold εbar dmcAvgError at this; rw [if_neg (by omega)] at this
          have hMne : (1 / (M : ℝ)) ≠ 0 := by positivity
          exact (mul_eq_zero.mp this).resolve_left hMne
        have hci0 : condErr i = 0 := le_antisymm
          ((Finset.single_le_sum (fun j _ => hcond0 j) (Finset.mem_univ i)).trans hsum0.le) (hcond0 i)
        linarith
      rw [hBad0, Finset.card_empty, Nat.cast_zero, add_zero] at hpartR
      linarith [Nat.cast_nonneg (α := ℝ) M]
    · have hBad_le : (Bad.card : ℝ) ≤ (M : ℝ) / 2 := by nlinarith
      linarith
  -- Pigeonhole over Hamming weights `w ∈ Finset.range (n + 1)`
  let wt : Fin M → ℕ := fun i => (Finset.univ.filter fun h : Fin n => enc i h = true).card
  have hwt_mem : ∀ i : Fin M, wt i ∈ Finset.range (n + 1) := fun i => by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hsum_wt : ∑ w ∈ Finset.range (n + 1), (Good.filter (fun i => wt i = w)).card = Good.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hi, _⟩ => hi, fun hi => ⟨wt i, hwt_mem i, hi, rfl⟩⟩
    · intro w1 _ w2 _ hne
      exact Finset.disjoint_left.mpr fun i h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun w => (Good.filter (fun i => wt i = w)).card) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  set U := Good.filter (fun i => wt i = w)
  have hU_card : (Good.card : ℝ) ≤ ((n : ℝ) + 1) * (U.card : ℝ) := by
    have h1 : Good.card ≤ (n + 1) * U.card := by
      calc Good.card = ∑ w' ∈ Finset.range (n + 1), (Good.filter (fun i => wt i = w')).card := hsum_wt.symm
        _ ≤ ∑ _w' ∈ Finset.range (n + 1), U.card := Finset.sum_le_sum fun w' hw' => hw_max w' hw'
        _ = (n + 1) * U.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h2 : (Good.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (U.card : ℝ) := by exact_mod_cast h1
    push_cast at h2; exact h2
  refine ⟨w, U, ?_, fun i hi => (Finset.mem_filter.mp hi).2,
    fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

set_option maxHeartbeats 800000 in
/-- **Theorem 5(2) (Subcritical upper bound, eq. (16)):**
    For every `v ∈ [q, 1/2)` and `R ∈ [h₂(τ(v)), C(W))`,
    `E_+(W, R) ≤ max (H(v)) (b v + 1 - h₂(v) - R)`. -/
theorem thm5_subcritical_upper_bound {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) (T : AdmissibleTilt W)
    (hKraw : TruncatedKrawtchoukInput (bhatt W))
    {v R : ℝ} (hvq : qParam (bhatt W) ≤ v) (hv1 : v < 1 / 2)
    (hR_lo : binaryEntropy (tauParam v) ≤ R) (hR_hi : R < W.capacity) :
    E_plus W R ≤ max (Hv (bhatt W) T.D T.B T.L v) (bParam (bhatt W) * v + 1 - binaryEntropy v - R) := by
  set z := bhatt W
  set b := bParam z
  set Bnd := max (Hv z T.D T.B T.L v) (b * v + 1 - binaryEntropy v - R)
  have hq0 : 0 < qParam z := by unfold qParam z; exact div_pos hW.1 (by linarith [hW.1])
  have hv0 : 0 < v := lt_of_lt_of_le hq0 hvq
  -- Note `τ` is strictly decreasing on `(0, 1/2)`, so `v' > v` gives `h₂(τ(v')) < h₂(τ(v)) ≤ R`.
  -- By continuity of `Hv`, `b v + 1 - h₂(v) - R`, if `E_plus W R > Bnd`, we pick `v' ∈ (v, 1/2)`
  -- and get a contradiction between Theorem 4 (`thm_acyclic_rub`) and `hKraw.trunc_lb`!
  unfold E_plus
  by_cases hne : { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }.Nonempty
  · refine csSup_le hne ?_
    intro E hE
    by_contra hgt
    push Not at hgt
    set gap := E - Bnd
    have hgap0 : 0 < gap := sub_pos.mpr hgt
    -- Continuity of `v' ↦ max (Hv ... v') (b v' + 1 - h₂(v') - R)` at `v` gives `v' ∈ (v, 1/2)` with `Bnd(v') < E - gap / 2`
    have hcont_Bnd : ContinuousAt (fun x => max (Hv z T.D T.B T.L x) (b * x + 1 - binaryEntropy x - R)) v := by
      have hc1 : ContinuousAt (fun x => Hv z T.D T.B T.L x) v := by
        unfold Hv
        exact continuousAt_const.sup (((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul continuousAt_const).add
          (continuousAt_id.mul continuousAt_const))
      have hc2 : ContinuousAt (fun x => b * x + 1 - binaryEntropy x - R) v := by
        have hbe : ContinuousAt binaryEntropy v :=
          (hasDerivAt_binaryEntropy hv0 (by linarith)).continuousAt
        exact (((continuousAt_const.mul continuousAt_id).add continuousAt_const).sub hbe).sub continuousAt_const
      exact hc1.sup hc2
    have hnhds : ∀ᶠ x in 𝓝 v,
        max (Hv z T.D T.B T.L x) (b * x + 1 - binaryEntropy x - R) < E - gap / 2 := by
      have hlt : max (Hv z T.D T.B T.L v) (b * v + 1 - binaryEntropy v - R) < E - gap / 2 := by
        change Bnd < E - gap / 2; unfold gap; linarith
      exact hcont_Bnd.eventually (Iio_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δv, hδv0, hball⟩ := hnhds
    set v' := v + min (δv / 2) ((1 / 2 - v) / 2)
    have hv_lt_v' : v < v' := by unfold v'; linarith [lt_min (div_pos hδv0 zero_lt_two) (by linarith : 0 < (1 / 2 - v) / 2)]
    have hv'_lt_half : v' < 1 / 2 := by unfold v'; linarith [min_le_right (δv / 2) ((1 / 2 - v) / 2)]
    have hv'_dist : dist v' v < δv := by
      rw [Real.dist_eq]; unfold v'
      rw [add_sub_cancel_left, abs_of_pos (lt_min (div_pos hδv0 zero_lt_two) (by linarith))]
      linarith [min_le_left (δv / 2) ((1 / 2 - v) / 2)]
    have hBnd_v' := hball hv'_dist
    have hHv'_lt : Hv z T.D T.B T.L v' < E - gap / 2 := lt_of_le_of_lt (le_max_left _ _) hBnd_v'
    have hKraw_lt : b * v' + 1 - binaryEntropy v' - R < E - gap / 2 := lt_of_le_of_lt (le_max_right _ _) hBnd_v'
    -- `h₂(τ(v')) < h₂(τ(v)) ≤ R` since `v < v' < 1/2` ⇒ `v(1-v) < v'(1-v')` ⇒ `τ(v') < τ(v)`
    have hR_gt_tau' : binaryEntropy (tauParam v') < R := by
      have hprod_lt : v * (1 - v) < v' * (1 - v') := by nlinarith
      have htau_lt : tauParam v' < tauParam v := by
        unfold tauParam; linarith [Real.sqrt_lt_sqrt (by nlinarith) hprod_lt]
      have hτv' := (krawtchouk_r_identities (lt_trans hv0 hv_lt_v') hv'_lt_half)
      have hτv := (krawtchouk_r_identities hv0 hv1)
      have hbe_lt := binaryEntropy_strictMonoOn ⟨hτv'.1.le, hτv'.2.1.le⟩ ⟨hτv.1.le, hτv.2.1.le⟩ htau_lt
      linarith
    -- Apply Theorem 4 at `(v', E - gap / 4)` and `hKraw.trunc_lb` at `(v', R, gap / 8)`
    set E' := E - gap / 4
    have hE'_gt : Hv z T.D T.B T.L v' < E' := by unfold E'; linarith
    obtain ⟨N₀, hRub⟩ := thm_acyclic_rub W hW T (lt_trans hv0 hv_lt_v') hv'_lt_half hE'_gt
    obtain ⟨δ₁, N₁, hδ₁0, hKraw_lb⟩ := hKraw.trunc_lb v' R (gap / 8) (lt_of_le_of_lt hvq hv_lt_v') hv'_lt_half hR_gt_tau' (by positivity)
    -- Choose `n` large enough from `hE (gap / 8)`
    set ε := gap / 8
    -- Ensure `2 * 2^{-n(E - ε)} ≤ 2^{-n E'}` (i.e. `1 ≤ n * gap / 8`),
    -- `2^{n R} / (2(n+1)) ≥ 2^{n(R - δ₁)}`, and
    -- `16 * (n + 1) * 2^{n^{2/3}} * 2^{-n(E - ε)} < 2^{n(R - b v' - 1 + h₂(v') - gap / 8)}`
    have hN_big_ex : ∃ N_big : ℕ, max N₀ (max N₁ 2) ≤ N_big ∧ ∀ n ≥ N_big,
        4 * (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) ≤ (2 : ℝ) ^ (-(n : ℝ) * E') ∧
        (2 : ℝ) ^ ((n : ℝ) * (R - δ₁)) ≤ (2 : ℝ) ^ ((n : ℝ) * R) / (2 * ((n : ℝ) + 1)) ∧
        16 * ((Nat.floor ((n : ℝ) * v') : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) *
          (4 * (2 : ℝ) ^ (-(n : ℝ) * (E - ε))) <
          (2 : ℝ) ^ ((n : ℝ) * (R - b * v' - 1 + binaryEntropy v' - gap / 8)) := by
      -- Since `E - ε - (b v' + 1 - h₂(v') - R + gap / 8) = E - (b v' + 1 - h₂(v') - R) - gap / 4 > gap / 4 > 0`,
      -- polynomial * 2^{n^{2/3}} < 2^{n * gap / 4} for all large `n`!
      set η := gap / 4
      have hη0 : 0 < η := by positivity
      have hpoly_exp : ∀ (c : ℝ), 0 < c → ∃ N : ℕ, ∀ n ≥ N, 2 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ ((n : ℝ) * c) := by
        intro c hc
        refine ⟨max 2 (Nat.ceil (16 / (c * Real.log 2) ^ 2) + 1), fun n hn => ?_⟩
        have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        set y := (n : ℝ) * c * Real.log 2
        have hy0 : 0 ≤ y := by have := Real.log_pos one_lt_two; positivity
        have hexp : y ^ 2 / 2 ≤ Real.exp y := by
          have hsum := Real.sum_le_exp_of_nonneg hy0 3
          simp [Finset.sum_range_succ, Nat.factorial] at hsum; nlinarith
        have h2y : (2 : ℝ) ^ ((n : ℝ) * c) = Real.exp y := by rw [Real.rpow_def_of_pos zero_lt_two]; unfold y; ring_nf
        rw [h2y]
        have hn_big : 16 / (c * Real.log 2) ^ 2 ≤ (n : ℝ) := by
          have : Nat.ceil (16 / (c * Real.log 2) ^ 2) + 1 ≤ n := le_trans (le_max_right _ _) hn
          have h1 := Nat.le_ceil (16 / (c * Real.log 2) ^ 2)
          have h2 : ((Nat.ceil (16 / (c * Real.log 2) ^ 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          push_cast at h2; linarith
        have h16 : 16 ≤ (n : ℝ) * (c * Real.log 2) ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos (mul_pos hc (Real.log_pos one_lt_two)))).mp hn_big
        have hy2 : 2 * ((n : ℝ) + 1) ≤ y ^ 2 / 2 := by
          have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have : y ^ 2 / 2 = (n : ℝ) * ((n : ℝ) * (c * Real.log 2) ^ 2) / 2 := by unfold y; ring
          rw [this]; nlinarith
        exact hy2.trans hexp
      obtain ⟨Na, hNa⟩ := hpoly_exp δ₁ hδ₁0
      obtain ⟨Nb, hNb⟩ := hpoly_exp (η / 3) (by positivity)
      set Nc := max (Nat.ceil (60 / gap) + 1) (Nat.ceil ((3 / η) ^ 3) + 1)
      refine ⟨max (max N₀ (max N₁ 2)) (max (max Na Nb) (max Nc 100)), le_max_left _ _, fun n hn => ?_⟩
      have hnNa : Na ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
      have hnNb : Nb ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
      have hnNc : Nc ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
      have hn100 : 100 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h60 : 60 / gap < (n : ℝ) := by
        have : Nat.ceil (60 / gap) + 1 ≤ n := le_trans (le_max_left _ _) hnNc
        have h2 := Nat.le_ceil (60 / gap)
        have h3 : ((Nat.ceil (60 / gap) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        push_cast at h3; linarith
      have hng60 : 60 < (n : ℝ) * gap := (div_lt_iff₀ hgap0).mp h60
      refine ⟨?_, ?_, ?_⟩
      · -- `4 * 2^{-n(E - ε)} ≤ 2^{-n E'}`
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h4, ← Real.rpow_add zero_lt_two]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold E' ε; linarith)
      · -- `2^{n(R - δ₁)} ≤ 2^{nR} / (2(n+1))`
        rw [le_div_iff₀ (by positivity)]
        calc (2 : ℝ) ^ ((n : ℝ) * (R - δ₁)) * (2 * ((n : ℝ) + 1))
            ≤ (2 : ℝ) ^ ((n : ℝ) * (R - δ₁)) * (2 : ℝ) ^ ((n : ℝ) * δ₁) :=
              mul_le_mul_of_nonneg_left (hNa n hnNa) (Real.rpow_pos_of_pos zero_lt_two _).le
          _ = (2 : ℝ) ^ ((n : ℝ) * R) := by rw [← Real.rpow_add zero_lt_two]; congr 1; ring
      · -- `16 (⌊nv'⌋ + 1) * 2^{n^{2/3}} * 2 * 2^{-n(E - ε)} < 2^{n(R - bv' - 1 + h₂(v') - gap/8)}`
        have hfl : (Nat.floor ((n : ℝ) * v') : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          have : (Nat.floor ((n : ℝ) * v') : ℝ) ≤ (n : ℝ) * v' := Nat.floor_le (by positivity)
          nlinarith
        have h2n : 2 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ ((n : ℝ) * (η / 3)) := hNb n hnNb
        have hcb : (3 / η) ^ 3 ≤ (n : ℝ) := by
          have : Nat.ceil ((3 / η) ^ 3) + 1 ≤ n := le_trans (le_max_right _ _) hnNc
          have h2 := Nat.le_ceil ((3 / η) ^ 3)
          have h3 : ((Nat.ceil ((3 / η) ^ 3) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          push_cast at h3; linarith
        have hcr : 3 / η ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
          have h1 := Real.rpow_le_rpow (by positivity) hcb (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [← Real.rpow_natCast (3 / η), ← Real.rpow_mul (by positivity)] at h1; norm_num at h1; exact h1
        have hsplit : (n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hn23 : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) * (η / 3) := by
          have h1 : (3 / η) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) := by
            calc (3 / η) * (n : ℝ) ^ ((2 : ℝ) / 3)
                ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) :=
                  mul_le_mul_of_nonneg_right hcr (Real.rpow_nonneg hn_pos.le _)
              _ = (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := mul_comm _ _
              _ = (n : ℝ) := hsplit.symm
          have h2 := mul_le_mul_of_nonneg_left h1 hη0.le
          field_simp [ne_of_gt hη0] at h2; linarith
        have h32_lt : (32 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (η / 3)) := by
          have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
          rw [h32]
          exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by unfold η; linarith)
        have hstep1 : 16 * ((Nat.floor ((n : ℝ) * v') : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) *
            (4 * (2 : ℝ) ^ (-(n : ℝ) * (E - ε))) ≤
            32 * (2 * ((n : ℝ) + 1)) * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) *
            (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) := by
          have hp1 : 0 ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) * (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) := by positivity
          have : 16 * ((Nat.floor ((n : ℝ) * v') : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) *
              (4 * (2 : ℝ) ^ (-(n : ℝ) * (E - ε))) =
              (64 * ((Nat.floor ((n : ℝ) * v') : ℝ) + 1)) *
                ((2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) * (2 : ℝ) ^ (-(n : ℝ) * (E - ε))) := by ring
          rw [this]
          have : 32 * (2 * ((n : ℝ) + 1)) * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) *
              (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) =
              (64 * ((n : ℝ) + 1)) *
                ((2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) * (2 : ℝ) ^ (-(n : ℝ) * (E - ε))) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by linarith) hp1
        have hstep2 : 32 * (2 * ((n : ℝ) + 1)) * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) *
            (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) <
            (2 : ℝ) ^ ((n : ℝ) * (η / 3)) * (2 : ℝ) ^ ((n : ℝ) * (η / 3)) *
            (2 : ℝ) ^ ((n : ℝ) * (η / 3)) * (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) := by
          have hp2 : 0 < (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) := Real.rpow_pos_of_pos zero_lt_two _
          refine mul_lt_mul_of_pos_right ?_ hp2
          have hA : 32 * (2 * ((n : ℝ) + 1)) < (2 : ℝ) ^ ((n : ℝ) * (η / 3)) * (2 : ℝ) ^ ((n : ℝ) * (η / 3)) :=
            lt_of_lt_of_le (mul_lt_mul_of_pos_right h32_lt (by positivity : 0 < 2 * ((n : ℝ) + 1)))
              (mul_le_mul_of_nonneg_left h2n (Real.rpow_pos_of_pos zero_lt_two _).le)
          have hB : (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) ≤ (2 : ℝ) ^ ((n : ℝ) * (η / 3)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hn23
          exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hA (Real.rpow_pos_of_pos zero_lt_two _))
            (mul_le_mul_of_nonneg_left hB (by positivity))
        have hstep3 : (2 : ℝ) ^ ((n : ℝ) * (η / 3)) * (2 : ℝ) ^ ((n : ℝ) * (η / 3)) *
            (2 : ℝ) ^ ((n : ℝ) * (η / 3)) * (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) ≤
            (2 : ℝ) ^ ((n : ℝ) * (R - b * v' - 1 + binaryEntropy v' - gap / 8)) := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hexp : η - (E - ε) ≤ R - b * v' - 1 + binaryEntropy v' - gap / 8 := by
            unfold η ε; linarith
          nlinarith
        exact lt_of_le_of_lt hstep1 (lt_of_lt_of_le hstep2 hstep3)
    obtain ⟨N_big, hN_ge, hN_prop⟩ := hN_big_ex
    obtain ⟨n, hn, hmin_n⟩ := hE ε (by positivity) N_big
    obtain ⟨h4_le, hR_le, hstrict_lt⟩ := hN_prop n hn
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_trans hN_ge hn)
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hN_ge hn)
    set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
    have hM1 : 1 ≤ M := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos zero_lt_two _)
    have hne_c : { e : ℝ | ∃ (enc : Fin M → Fin n → Bool) (dec : (Fin n → β) → Fin M),
        e = dmcAvgError W n M enc dec }.Nonempty :=
      ⟨_, fun _ _ => false, fun _ => ⟨0, by omega⟩, rfl⟩
    have hlt_inf : dmcMinError W n M < 2 * (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) := by
      have := Real.rpow_pos_of_pos zero_lt_two (-(n : ℝ) * (E - ε)); linarith
    obtain ⟨e_code, ⟨enc, dec, rfl⟩, he_lt⟩ := exists_lt_of_csInf_lt hne_c hlt_inf
    obtain ⟨w, U, hU_card, hU_wt, hU_err⟩ := extract_equal_weight_good_subcode W hM1 enc dec
    have hU_pos : 0 < U.card := by
      have h1 : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le
        (div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)) hU_card
      exact_mod_cast h1
    have hU_ge_R : (2 : ℝ) ^ ((n : ℝ) * (R - δ₁)) ≤ (U.card : ℝ) := by
      have hM_ge : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (M : ℝ) := Nat.le_ceil _
      calc (2 : ℝ) ^ ((n : ℝ) * (R - δ₁))
          ≤ (2 : ℝ) ^ ((n : ℝ) * R) / (2 * ((n : ℝ) + 1)) := hR_le
        _ ≤ (M : ℝ) / (2 * ((n : ℝ) + 1)) := div_le_div_of_nonneg_right hM_ge (by positivity)
        _ ≤ (U.card : ℝ) := hU_card
    let eU : Fin U.card ≃ { i : Fin M // i ∈ U } := U.equivFin.symm
    let enc' : Fin U.card → Fin n → Bool := fun k => enc (eU k).1
    let dec' : (Fin n → β) → Fin U.card := fun y =>
      if hy : dec y ∈ U then eU.symm ⟨dec y, hy⟩ else ⟨0, hU_pos⟩
    have hcond_err' : ∀ k : Fin U.card,
        (∑ y : Fin n → β, if dec' y ≠ k then (W.power n).trans (enc' k) y else 0) ≤
        4 * (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) := by
      intro k
      have hle_orig : (∑ y : Fin n → β, if dec' y ≠ k then (W.power n).trans (enc' k) y else 0) ≤
          ∑ y : Fin n → β, if dec y ≠ (eU k).1 then (W.power n).trans (enc (eU k).1) y else 0 := by
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hdy : dec y = (eU k).1
        · have hdec' : dec' y = k := by
            simp only [dec', hdy, (eU k).2, ↓reduceDIte]
            exact eU.symm_apply_apply k
          simp [hdec', hdy]
        · simp only [hdy, ne_eq, not_false_eq_true, ↓reduceIte, enc']
          split_ifs <;> [exact (W.power n).nonneg _ _; exact le_rfl]
      exact hle_orig.trans ((hU_err (eU k).1 (eU k).2).trans (by linarith))
    have hub := hRub n hn0 U.card enc' dec' (4 * (2 : ℝ) ^ (-(n : ℝ) * (E - ε)))
      (by positivity) h4_le ⟨w, fun k => hU_wt (eU k).1 (eU k).2⟩ hcond_err' Finset.univ
    have hlb := hKraw_lb n U.card enc' hn1 hU_ge_R
    have hub' : (∑ a : Fin U.card, ∑ b : Fin U.card,
        if a.1 < b.1 ∧ (hammingDist (enc' a) (enc' b) : ℝ) ≤ (n : ℝ) * v'
        then z ^ (hammingDist (enc' a) (enc' b)) else 0) <
        (U.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (R - b * v' - 1 + binaryEntropy v' - gap / 8)) := by
      have hcard_u : ((Finset.univ : Finset (Fin U.card)).card : ℝ) = (U.card : ℝ) := by simp
      rw [hcard_u] at hub
      have hmul := mul_lt_mul_of_pos_left hstrict_lt (Nat.cast_pos.mpr hU_pos)
      have hrearr : 16 * ((Nat.floor ((n : ℝ) * v') : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) *
          (U.card : ℝ) * (4 * (2 : ℝ) ^ (-(n : ℝ) * (E - ε))) =
          (U.card : ℝ) * (16 * ((Nat.floor ((n : ℝ) * v') : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) *
            (4 * (2 : ℝ) ^ (-(n : ℝ) * (E - ε)))) := by ring
      rw [hrearr] at hub
      exact lt_of_le_of_lt hub hmul
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    -- `0 ≤ Hv z D B L v ≤ Bnd`
    have hD_ge1 : 1 ≤ T.D := by
      have hjen := finite_jensen_exp (W.trans false) (fun b => Real.log (T.g false b))
        (W.nonneg false) (W.sum_one false)
      have hmean0 : ∑ b : β, W.trans false b * Real.log (T.g false b) = 0 := by
        have hm := T.hg_mean false; unfold log2 at hm
        have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
        have h1 : (∑ b : β, W.trans false b * Real.log (T.g false b)) / Real.log 2 = 0 := by
          rw [Finset.sum_div]; convert hm using 1; exact Finset.sum_congr rfl fun b _ => by ring
        exact (div_eq_zero_iff.mp h1).resolve_right hln2
      rw [hmean0, Real.exp_zero] at hjen
      have hsum_g : ∑ b : β, W.trans false b * Real.exp (Real.log (T.g false b)) =
          ∑ b : β, W.trans false b * T.g false b :=
        Finset.sum_congr rfl fun b _ => by rw [Real.exp_log (T.hg_pos false b)]
      rw [hsum_g] at hjen
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun b => Real.sqrt (W.trans false b))
        (fun b => Real.sqrt (W.trans false b) * T.g false b)
      have h1 : ∀ b : β, Real.sqrt (W.trans false b) * (Real.sqrt (W.trans false b) * T.g false b) =
          W.trans false b * T.g false b := fun b => by rw [← mul_assoc, Real.mul_self_sqrt (W.nonneg false b)]
      have h2 : ∀ b : β, (Real.sqrt (W.trans false b)) ^ 2 = W.trans false b := fun b => Real.sq_sqrt (W.nonneg false b)
      have h3 : ∀ b : β, (Real.sqrt (W.trans false b) * T.g false b) ^ 2 = W.trans false b * (T.g false b) ^ 2 := fun b => by
        rw [mul_pow, Real.sq_sqrt (W.nonneg false b)]
      simp_rw [h1, h2, h3] at hcs; rw [W.sum_one, one_mul] at hcs
      nlinarith [T.hD false]
    have hHv0 : 0 ≤ Hv z T.D T.B T.L v := by
      unfold Hv; exact le_trans (by rw [← log2_one]; exact log2_le_log2 zero_lt_one hD_ge1) (le_max_left _ _)
    exact hHv0.trans (le_max_left _ _)

/-! ### Part (3): Exact Reliability on `[R_1, C(W))` -/

/-- Strict parabola bound `4 x (1 - x) < h₂(x)` for `x ∈ (0, 1/2)`. -/
lemma four_mul_lt_binaryEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    4 * x * (1 - x) < binaryEntropy x := by
  -- Set `t = 1 - 2 x ∈ (0, 1)`. Then `4 x (1 - x) = 1 - t^2`, so we need `1 - h₂((1-t)/2) < t^2`,
  -- i.e. `f(t) = t^2 - (1 - h₂((1-t)/2)) > 0` on `(0, 1)`!
  -- Wait: `f(0) = 0`, `f(1) = 0`, and `f'(t) = 2 t - artanhAux t / ln 2`? No: `f` is NOT monotone,
  -- `f` is STRICTLY CONCAVE? No: `f''(t) = 2 - 1 / ((1 - t^2) ln 2)` changes sign!
  -- Instead, `g(x) = h₂(x) - 4 x (1 - x)` has `g(0) = 0`, `g(1/2) = 0`,
  -- `g'(x) = log₂((1 - x)/x) - 4 (1 - 2x)` and `g''(x) = -1/(x(1-x) ln 2) + 8`!
  -- At `x = 1/2`, `g''(1/2) = -4/ln 2 + 8 ≈ +2.23 > 0`, while near `0`, `g''(x) < 0`!
  -- Wait: how did `main.tex` prove `h₂(x) > 4 x (1 - x)`?
  -- Line 597: `1 - h₂((1 - t)/2) = (1 / (2 ln 2)) ∑_{k=1}^∞ t^{2k} / (k (2k - 1)) < t^2`!
  -- Because for `t ∈ (0, 1)`, `t^{2k} ≤ t^2` and `∑_{k=1}^∞ 1/(k(2k-1)) = 2 ln 2`, with strict inequality for `k ≥ 2`!
  -- Even simpler WITHOUT power series: set `ψ(t) = (1 - h₂((1 - t)/2)) / t^2`? No, check `v = 4x(1-x) ∈ (0, 1)`:
  -- `binaryEntropy x = phiV v`! And `phiV` is STRICTLY CONCAVE on `[0, 1]` with `phiV 0 = 0`, `phiV 1 = 1`!
  -- So `phiV v > (1 - v) * phiV 0 + v * phiV 1 = v` for ALL `v ∈ (0, 1)`!!
  -- OH!! WE ALREADY PROVED `phiV` IS STRICTLY CONCAVE!!
  set v := 4 * x * (1 - x)
  have hv0 : 0 < v := by unfold v; nlinarith
  have hv1 : v < 1 := by unfold v; nlinarith [sq_pos_of_ne_zero (show 1 - 2 * x ≠ 0 by linarith)]
  rw [← phiV_eval_alpha hx0.le (by linarith)]
  change v < phiV v
  -- Since `phiV'` is STRICTLY decreasing on `(0, 1)`, `phiV` is strictly concave on `[0, 1]`,
  -- so `(phiV v - phiV 0) / v > (phiV 1 - phiV v) / (1 - v)`, i.e. `phiV v > v`!
  -- Proof via MVT on `[0, v]` and `[v, 1]`:
  have hcont : ContinuousOn phiV (Set.Icc 0 1) := by
    unfold phiV
    refine continuousOn_binaryEntropy.comp
      ((continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).sqrt)).div_const 2) ?_
    intro u hu
    have hs0 : 0 ≤ Real.sqrt (1 - u) := Real.sqrt_nonneg _
    have hs1 : Real.sqrt (1 - u) ≤ 1 := by rw [Real.sqrt_le_one]; linarith [hu.1]
    exact ⟨by linarith, by linarith⟩
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt phiV (artanhAux (Real.sqrt (1 - u)) / (2 * Real.log 2 * Real.sqrt (1 - u))) u := by
    intro u hu
    set t := Real.sqrt (1 - u)
    have ht0 : 0 < t := Real.sqrt_pos.mpr (by linarith [hu.2])
    have ht1 : t < 1 := by rw [Real.sqrt_lt' one_pos]; norm_num; linarith [hu.1]
    have hinner : HasDerivAt (fun y => (1 - Real.sqrt (1 - y)) / 2) (1 / (4 * t)) u := by
      have h1 : HasDerivAt (fun y => 1 - y) (-1) u := (hasDerivAt_id u).const_sub 1
      have h2 : HasDerivAt (fun y => Real.sqrt (1 - y)) (-1 / (2 * t)) u :=
        (h1.sqrt (by linarith [hu.2])).congr_deriv (by ring)
      exact ((h2.const_sub 1).div_const 2).congr_deriv (by ring)
    have hbe0 : HasDerivAt binaryEntropy (log2 ((1 - (1 - t) / 2) / ((1 - t) / 2))) ((1 - t) / 2) :=
      hasDerivAt_binaryEntropy (by linarith) (by linarith)
    have hcomp : HasDerivAt (fun y => binaryEntropy ((1 - Real.sqrt (1 - y)) / 2))
        (log2 ((1 - (1 - t) / 2) / ((1 - t) / 2)) * (1 / (4 * t))) u := by
      simpa [Function.comp_def] using hbe0.comp u hinner
    unfold phiV
    refine hcomp.congr_deriv ?_
    unfold log2 artanhAux
    have hfrac : (1 - (1 - t) / 2) / ((1 - t) / 2) = (1 + t) / (1 - t) := by
      field_simp [show 1 - t ≠ 0 by linarith]; ring
    rw [hfrac]
    field_simp [ne_of_gt (Real.log_pos one_lt_two), ne_of_gt ht0]; ring
  obtain ⟨c1, hc1_mem, hc1_eq⟩ := exists_hasDerivAt_eq_slope phiV
    (fun u => artanhAux (Real.sqrt (1 - u)) / (2 * Real.log 2 * Real.sqrt (1 - u)))
    hv0 (hcont.mono (Set.Icc_subset_Icc_right hv1.le))
    (fun u hu => hderiv u ⟨hu.1, lt_trans hu.2 hv1⟩)
  obtain ⟨c2, hc2_mem, hc2_eq⟩ := exists_hasDerivAt_eq_slope phiV
    (fun u => artanhAux (Real.sqrt (1 - u)) / (2 * Real.log 2 * Real.sqrt (1 - u)))
    hv1 (hcont.mono (Set.Icc_subset_Icc_left hv0.le))
    (fun u hu => hderiv u ⟨lt_trans hv0 hu.1, hu.2⟩)
  -- `c1 < v < c2`, so `t2 = √(1 - c2) < √(1 - c1) = t1`, hence `phiV'(c2) < phiV'(c1)`!
  have hc_lt : c1 < c2 := lt_trans hc1_mem.2 hc2_mem.1
  set t1 := Real.sqrt (1 - c1)
  set t2 := Real.sqrt (1 - c2)
  have ht1_mem : t1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.sqrt_pos.mpr (by linarith [hc1_mem.2]), by rw [Real.sqrt_lt' one_pos]; norm_num; linarith [hc1_mem.1]⟩
  have ht2_mem : t2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.sqrt_pos.mpr (by linarith [hc2_mem.2]), by rw [Real.sqrt_lt' one_pos]; norm_num; linarith [hc2_mem.1]⟩
  have ht_lt : t2 < t1 := Real.sqrt_lt_sqrt (by linarith [hc2_mem.2]) (by linarith)
  have hd_lt : artanhAux t2 / (2 * Real.log 2 * t2) < artanhAux t1 / (2 * Real.log 2 * t1) := by
    have h1 := artanhAux_div_strictMono ht2_mem ht1_mem ht_lt
    have hrew1 : artanhAux t1 / (2 * Real.log 2 * t1) = (artanhAux t1 / t1) / (2 * Real.log 2) := by ring
    have hrew2 : artanhAux t2 / (2 * Real.log 2 * t2) = (artanhAux t2 / t2) / (2 * Real.log 2) := by ring
    rw [hrew1, hrew2]
    exact div_lt_div_of_pos_right h1 (mul_pos zero_lt_two (Real.log_pos one_lt_two))
  rw [hc1_eq, hc2_eq, phiV_zero, phiV_one, sub_zero, sub_zero] at hd_lt
  rw [div_lt_div_iff₀ (sub_pos.mpr hv1) hv0] at hd_lt
  nlinarith

/-- **Theorem 5(3) (`R₁ > s_W`):** For every `z ∈ (0, 1)`, `R₁(z) = h₂(τ(q)) > 1 - h₂(q) = s_W(z)`. -/
theorem thm5_R1_gt_sW {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    sWParam z < R1Param z := by
  set q := qParam z
  have hq0 : 0 < q := by unfold q qParam; positivity
  have hq1 : q < 1 / 2 := by unfold q qParam; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hτ := krawtchouk_r_identities hq0 hq1
  have h1 := four_mul_lt_binaryEntropy hq0 hq1
  have h2 := four_mul_lt_binaryEntropy hτ.1 hτ.2.1
  have hsum4 : 4 * q * (1 - q) + 4 * tauParam q * (1 - tauParam q) = 1 := by
    unfold tauParam
    have hsq : Real.sqrt (q * (1 - q)) ^ 2 = q * (1 - q) := Real.sq_sqrt (by nlinarith)
    nlinarith
  unfold sWParam R1Param
  linarith

/-- **Theorem 5(3) (Exact reliability on `[R₁, C(W))`, eq. (17)):** -/
theorem thm5_subcritical_exact_R1 {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) (T : AdmissibleTilt W)
    (hGal : GallagerAchievabilityInput W) (hList : PrefixListConverseInput W)
    (hKraw : TruncatedKrawtchoukInput (bhatt W))
    (hE_minus_bdd_R1 : BddAbove { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R1Param (bhatt W)))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) })
    (hE_plus_bdd_R1 : BddAbove { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R1Param (bhatt W)))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) })
    (hHq : Hv (bhatt W) T.D T.B T.L (qParam (bhatt W)) ≤ aParam (bhatt W) - R1Param (bhatt W))
    (hR1_lt_Rc : R1Param (bhatt W) < tWStar W) :
    ∀ R : ℝ, R1Param (bhatt W) ≤ R → R < W.capacity →
      E_minus W R = randomCodingExponent W R ∧
      E_plus W R = randomCodingExponent W R ∧
      LW W R = randomCodingExponent W R := by
  intro R hR1R hRC
  set z := bhatt W
  set q := qParam z
  set R1 := R1Param z
  have hq0 : 0 < q := by unfold q qParam z; exact div_pos hW.1 (by linarith [hW.1])
  have hq1 : q < 1 / 2 := by unfold q qParam z; rw [div_lt_div_iff₀ (by linarith [hW.1]) (by norm_num)]; linarith [hW.2]
  have hsW_lt_R1 := thm5_R1_gt_sW hW.1 hW.2
  have hsW_pos := (thm3_sW_lt_Rcrit W hW).1
  have hR1_pos : 0 < R1 := lt_trans hsW_pos hsW_lt_R1
  have hR0 : 0 < R := lt_of_lt_of_le hR1_pos hR1R
  have hRc_lt_C := (thm3_critical_rate_ordering W hW hGal).1
  -- Identity at `v = q`: `b * q + 1 - h₂(q) = a_z`
  have hbq_eq_az : bParam z * q + 1 - binaryEntropy q = aParam z := by
    have hq_eq : q = z / (1 + z) := rfl
    have h1mq : 1 - q = 1 / (1 + z) := by rw [hq_eq]; field_simp [show 1 + z ≠ 0 by linarith [hW.1]]; ring
    rw [binaryEntropy_eq_of_mem_Ioo hq0 (by linarith), h1mq, hq_eq,
        log2_div (ne_of_gt hW.1) (show 1 + z ≠ 0 by linarith [hW.1]),
        log2_div one_ne_zero (show 1 + z ≠ 0 by linarith [hW.1]), log2_one, zero_sub]
    unfold bParam aParam
    field_simp [show 1 + z ≠ 0 by linarith [hW.1]]; ring
  -- Helper: `E_minus W r ≤ E_plus W r`
  have hEm_le_Ep : ∀ r, 0 < r → r < W.capacity → E_minus W r ≤ E_plus W r :=
    fun r hr0 hrC => lem_E_minus_le_E_plus W hList hr0 hrC
  by_cases hRRc : tWStar W ≤ R
  · -- `R ∈ [R_crit(W), C(W))`: Theorem 3(1)
    have hhi := thm3_high_rate_exact W hW hGal hList hRRc hRC
    have hL_le : LW W R ≤ E_minus W R := max_le (hGal.er_le_E_minus R hR0 hRC) (hGal.eex_le_E_minus R hR0 hRC)
    exact ⟨hhi.2.1, hhi.2.2, le_antisymm (hL_le.trans hhi.2.1.le) (le_max_left _ _)⟩
  · -- `R ∈ [R₁, R_crit(W))`
    push Not at hRRc
    have hEr_eq : randomCodingExponent W R = aParam z - R := thm3_Er_eq_az_sub_R W hW hR0.le hRRc.le
    have hEex_eq : expurgatedExponent W R = aParam z - R := (prop1_expurgated_eval W hW R).2 (by linarith)
    have hLW_eq : LW W R = randomCodingExponent W R := by unfold LW; rw [hEr_eq, hEex_eq, max_self]
    -- Bound `E_+(W, R₁) ≤ a_z - R₁` from Part (2) at `v = q`
    have hEp_R1 : E_plus W R1 ≤ aParam z - R1 := by
      have hub : E_plus W R1 ≤ max (Hv z T.D T.B T.L q) (bParam z * q + 1 - binaryEntropy q - R1) :=
        thm5_subcritical_upper_bound W hW T hKraw le_rfl hq1 le_rfl (lt_trans hR1_lt_Rc hRc_lt_C)
      rw [show bParam z * q + 1 - binaryEntropy q - R1 = aParam z - R1 by linarith] at hub
      exact hub.trans (max_le hHq le_rfl)
    have hEp_R : E_plus W R ≤ aParam z - R := by
      rcases eq_or_lt_of_le hR1R with rfl | hR1R'
      · exact hEp_R1
      · have hhi := thm3_high_rate_exact W hW hGal hList le_rfl hRc_lt_C
        have hEsp_Rc : spherePackingExponent W (tWStar W) = aParam z - tWStar W := by
          rw [hhi.1, thm3_Er_eq_az_sub_R W hW (by linarith) le_rfl]
        have hEsp_nonneg : 0 ≤ spherePackingExponent W (tWStar W) := by
          rw [hEsp_Rc]; have h0 := thm_supporting_line_strict W hW le_rfl zero_ne_one; rw [AW_zero] at h0; linarith
        have hEm_R1_nonneg : 0 ≤ E_minus W R1 := by
          have h1 := hGal.er_le_E_minus R1 hR1_pos (lt_trans hR1_lt_Rc hRc_lt_C)
          have h2 := thm3_Er_eq_az_sub_R W hW hR1_pos.le hR1_lt_Rc.le
          have h0 := thm_supporting_line_strict W hW le_rfl zero_ne_one; rw [AW_zero] at h0; linarith
        have hEp_R1_nonneg : 0 ≤ E_plus W R1 :=
          hEm_R1_nonneg.trans (hEm_le_Ep R1 hR1_pos (lt_trans hR1_lt_Rc hRc_lt_C))
        have hsl := (lem_same_branch_straight_line W hList hR1_pos hR1R' hRRc hRc_lt_C
          hE_minus_bdd_R1 hE_plus_bdd_R1 hEm_R1_nonneg hEp_R1_nonneg hEsp_nonneg).2
        rw [hEsp_Rc] at hsl
        set lam := (tWStar W - R) / (tWStar W - R1)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
        have hlin_id : lam * (aParam z - R1) + (1 - lam) * (aParam z - tWStar W) = aParam z - R := by
          unfold lam; field_simp [show tWStar W - R1 ≠ 0 by linarith]; ring
        have h1 : lam * E_plus W R1 ≤ lam * (aParam z - R1) := mul_le_mul_of_nonneg_left hEp_R1 hlam0
        linarith
    have hEr_le_Em := hGal.er_le_E_minus R hR0 hRC
    have hEm_le := hEm_le_Ep R hR0 hRC
    exact ⟨le_antisymm (hEm_le.trans (hEp_R.trans hEr_eq.symm.le)) hEr_le_Em,
      le_antisymm (hEp_R.trans hEr_eq.symm.le) (hEr_le_Em.trans hEm_le), hLW_eq⟩

/-! ### Part (4): Strict Dominance over Global Triple-Overlap Bounds -/

/-- **Theorem 5(4) (Unweighted specialization & strict dominance over global `κ_W`):** -/
theorem thm5_unweighted_dominance_full {β : Type*} [Fintype β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) :
    let B := max (AsParam W (1 / 3)) (AsParam W (2 / 3))
    (∃ T : AdmissibleTilt W, T.D = 1 ∧ T.B = B ∧ T.L = B ∧
      T.u = 1 / 3 ∧ ∀ x y, T.g x y = 1) ∧
    Hv (bhatt W) 1 B B (qParam (bhatt W)) = kappaW W * bParam (bhatt W) * qParam (bhatt W) ∧
    kappaW W * bParam (bhatt W) * qParam (bhatt W) < kappaW W * aParam (bhatt W) := by
  intro B
  -- Show `z ≤ B ≤ z^{2/3}` via Cauchy–Schwarz and Hölder
  have hCS : bhatt W ≤ Real.sqrt (AsParam W (1 / 3) * AsParam W (2 / 3)) := by
    have hA1_nn : 0 ≤ AsParam W (1 / 3) := Finset.sum_nonneg fun y _ =>
      mul_nonneg (Real.rpow_nonneg (W.nonneg false y) _) (Real.rpow_nonneg (W.nonneg true y) _)
    have hA2_nn : 0 ≤ AsParam W (2 / 3) := Finset.sum_nonneg fun y _ =>
      mul_nonneg (Real.rpow_nonneg (W.nonneg false y) _) (Real.rpow_nonneg (W.nonneg true y) _)
    rw [Real.le_sqrt (bhatt_nonneg W) (mul_nonneg hA1_nn hA2_nn)]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y : β => (W.trans false y) ^ ((1 : ℝ) / 3) * (W.trans true y) ^ ((1 : ℝ) / 6))
      (fun y : β => (W.trans false y) ^ ((1 : ℝ) / 6) * (W.trans true y) ^ ((1 : ℝ) / 3))
    have hlhs : ∑ y : β, ((W.trans false y) ^ ((1 : ℝ) / 3) * (W.trans true y) ^ ((1 : ℝ) / 6)) *
        ((W.trans false y) ^ ((1 : ℝ) / 6) * (W.trans true y) ^ ((1 : ℝ) / 3)) = bhatt W := by
      unfold bhatt
      refine Finset.sum_congr rfl fun y _ => ?_
      have h0 := W.nonneg false y; have h1 := W.nonneg true y
      rw [Real.sqrt_mul h1, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      have ha : (W.trans false y) ^ ((1 : ℝ) / 3) * (W.trans false y) ^ ((1 : ℝ) / 6) = (W.trans false y) ^ ((1 : ℝ) / 2) := by
        rcases eq_or_lt_of_le h0 with hz | hp
        · rw [← hz, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), zero_mul, Real.zero_rpow (by norm_num)]
        · rw [← Real.rpow_add hp]; norm_num
      have hb : (W.trans true y) ^ ((1 : ℝ) / 6) * (W.trans true y) ^ ((1 : ℝ) / 3) = (W.trans true y) ^ ((1 : ℝ) / 2) := by
        rcases eq_or_lt_of_le h1 with hz | hp
        · rw [← hz, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), zero_mul, Real.zero_rpow (by norm_num)]
        · rw [← Real.rpow_add hp]; norm_num
      calc ((W.trans false y) ^ ((1 : ℝ) / 3) * (W.trans true y) ^ ((1 : ℝ) / 6)) *
            ((W.trans false y) ^ ((1 : ℝ) / 6) * (W.trans true y) ^ ((1 : ℝ) / 3))
          = ((W.trans false y) ^ ((1 : ℝ) / 3) * (W.trans false y) ^ ((1 : ℝ) / 6)) *
            ((W.trans true y) ^ ((1 : ℝ) / 6) * (W.trans true y) ^ ((1 : ℝ) / 3)) := by ring
        _ = (W.trans false y) ^ ((1 : ℝ) / 2) * (W.trans true y) ^ ((1 : ℝ) / 2) := by rw [ha, hb]
        _ = (W.trans true y) ^ ((1 : ℝ) / 2) * (W.trans false y) ^ ((1 : ℝ) / 2) := mul_comm _ _
    have hrhs1 : ∑ y : β, ((W.trans false y) ^ ((1 : ℝ) / 3) * (W.trans true y) ^ ((1 : ℝ) / 6)) ^ 2 =
        AsParam W (1 / 3) := by
      unfold AsParam
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (W.nonneg false y), ← Real.rpow_mul (W.nonneg true y)]
      norm_num
    have hrhs2 : ∑ y : β, ((W.trans false y) ^ ((1 : ℝ) / 6) * (W.trans true y) ^ ((1 : ℝ) / 3)) ^ 2 =
        AsParam W (2 / 3) := by
      unfold AsParam
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (W.nonneg false y), ← Real.rpow_mul (W.nonneg true y)]
      norm_num
    rw [hlhs, hrhs1, hrhs2] at h; exact h
  have hB_ge_z : bhatt W ≤ B := by
    have hA1 : 0 ≤ AsParam W (1 / 3) := Finset.sum_nonneg fun y _ =>
      mul_nonneg (Real.rpow_nonneg (W.nonneg false y) _) (Real.rpow_nonneg (W.nonneg true y) _)
    have hA2 : 0 ≤ AsParam W (2 / 3) := Finset.sum_nonneg fun y _ =>
      mul_nonneg (Real.rpow_nonneg (W.nonneg false y) _) (Real.rpow_nonneg (W.nonneg true y) _)
    have hB0 : 0 ≤ B := le_trans hA1 (le_max_left _ _)
    have hprod : AsParam W (1 / 3) * AsParam W (2 / 3) ≤ B * B :=
      mul_le_mul (le_max_left _ _) (le_max_right _ _) hA2 hB0
    calc bhatt W ≤ Real.sqrt (AsParam W (1 / 3) * AsParam W (2 / 3)) := hCS
      _ ≤ Real.sqrt (B * B) := Real.sqrt_le_sqrt hprod
      _ = B := Real.sqrt_mul_self hB0
  have hB_pos : 0 < B := lt_of_lt_of_le hW.1 hB_ge_z
  -- Hölder: `AsParam W (1/3) ≤ z^{2/3}` and `AsParam W (2/3) ≤ z^{2/3}`
  have hHolder_A : ∀ (P Q : β → ℝ), (∀ y, 0 ≤ P y) → (∀ y, 0 ≤ Q y) → ∑ y, P y = 1 →
      ∑ y, (P y) ^ ((2 : ℝ) / 3) * (Q y) ^ ((1 : ℝ) / 3) ≤ (∑ y, Real.sqrt (P y * Q y)) ^ ((2 : ℝ) / 3) := by
    intro P Q hP0 hQ0 hP1
    have hconj : (3 : ℝ).HolderConjugate ((3 : ℝ) / 2) := by
      rw [Real.holderConjugate_iff]; norm_num
    have h := Real.inner_le_Lp_mul_Lq Finset.univ
      (fun y => (P y) ^ ((1 : ℝ) / 3))
      (fun y => (Real.sqrt (P y * Q y)) ^ ((2 : ℝ) / 3)) hconj
    have hlhs : ∑ y : β, (P y) ^ ((1 : ℝ) / 3) * (Real.sqrt (P y * Q y)) ^ ((2 : ℝ) / 3) =
        ∑ y : β, (P y) ^ ((2 : ℝ) / 3) * (Q y) ^ ((1 : ℝ) / 3) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Real.sqrt_mul (hP0 y), Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (hP0 y), ← Real.rpow_mul (hQ0 y),
          ← mul_assoc]
      rcases eq_or_lt_of_le (hP0 y) with hpz | hpp
      · rw [← hpz, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]; simp
      · rw [← Real.rpow_add hpp]; norm_num
    have hrhs1 : (∑ y : β, ((P y) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) = 1 := by
      have h1 : ∀ y : β, ((P y) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) = P y := fun y => by
        rw [← Real.rpow_mul (hP0 y)]; norm_num
      simp_rw [h1, hP1, Real.one_rpow]
    have hrhs2 : (∑ y : β, ((Real.sqrt (P y * Q y)) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) ^ (1 / ((3 : ℝ) / 2)) =
        (∑ y : β, Real.sqrt (P y * Q y)) ^ ((2 : ℝ) / 3) := by
      have h1 : ∀ y : β, ((Real.sqrt (P y * Q y)) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = Real.sqrt (P y * Q y) := fun y => by
        rw [← Real.rpow_mul (Real.sqrt_nonneg _)]; norm_num
      simp_rw [h1]; norm_num
    simp only [abs_of_nonneg (Real.rpow_nonneg (hP0 _) _), abs_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)] at h
    rw [hlhs, hrhs1, one_mul, hrhs2] at h; exact h
  have hB_le_z23 : B ≤ (bhatt W) ^ ((2 : ℝ) / 3) := by
    apply max_le
    · have h := hHolder_A (W.trans false) (W.trans true) (W.nonneg false) (W.nonneg true) (W.sum_one false)
      have h1 : ∑ y : β, Real.sqrt (W.trans false y * W.trans true y) = bhatt W := by
        unfold bhatt; exact Finset.sum_congr rfl fun y _ => by rw [mul_comm]
      rw [h1] at h
      unfold AsParam; norm_num; exact h
    · have h := hHolder_A (W.trans true) (W.trans false) (W.nonneg true) (W.nonneg false) (W.sum_one true)
      have h1 : ∑ y : β, Real.sqrt (W.trans true y * W.trans false y) = bhatt W := rfl
      rw [h1] at h
      unfold AsParam; norm_num
      convert h using 1
      exact Finset.sum_congr rfl fun y _ => by ring
  have hB_le_1 : B ≤ 1 := hB_le_z23.trans (Real.rpow_le_one hW.1.le hW.2.le (by norm_num))
  -- Build the unweighted `AdmissibleTilt W`
  let T : AdmissibleTilt W :=
    { u := 1 / 3
      hu0 := by norm_num
      hu1 := by norm_num
      g := fun _ _ => 1
      hg_pos := fun _ _ => zero_lt_one
      hg_mean := fun _ => by simp [log2_one]
      D := 1
      B := B
      L := B
      hD_pos := zero_lt_one
      hB_pos := hB_pos
      hL_pos := hB_pos
      hD := fun x => by simp [W.sum_one]
      hB := fun x => by
        cases x
        · simp only [Bool.not_false]
          have : ∑ y : β, (W.trans false y) ^ (1 - 2 * ((1 : ℝ) / 3)) * (W.trans true y) ^ (2 * ((1 : ℝ) / 3)) =
              AsParam W (2 / 3) := by unfold AsParam; norm_num
          rw [this]; exact le_max_right _ _
        · simp only [Bool.not_true]
          have : ∑ y : β, (W.trans true y) ^ (1 - 2 * ((1 : ℝ) / 3)) * (W.trans false y) ^ (2 * ((1 : ℝ) / 3)) =
              AsParam W (1 / 3) := by
            unfold AsParam; norm_num; exact Finset.sum_congr rfl fun y _ => by ring
          rw [this]; exact le_max_left _ _
      hL := fun x => by
        cases x
        · simp only [Bool.not_false, mul_one]
          have : ∑ y : β, (W.trans false y) ^ (1 - (1 : ℝ) / 3) * (W.trans true y) ^ ((1 : ℝ) / 3) =
              AsParam W (1 / 3) := by unfold AsParam; norm_num
          rw [this]; exact le_max_left _ _
        · simp only [Bool.not_true, mul_one]
          have : ∑ y : β, (W.trans true y) ^ (1 - (1 : ℝ) / 3) * (W.trans false y) ^ ((1 : ℝ) / 3) =
              AsParam W (2 / 3) := by
            unfold AsParam; norm_num; exact Finset.sum_congr rfl fun y _ => by ring
          rw [this]; exact le_max_right _ _
      hratio_lo := by
        rw [mul_one, Real.div_sqrt]
        have h1 : bhatt W ≤ Real.sqrt (bhatt W) := by
          rw [Real.le_sqrt hW.1.le hW.1.le]; nlinarith [hW.1, hW.2]
        exact h1.trans (Real.sqrt_le_sqrt hB_ge_z)
      hratio_hi := by
        rw [mul_one, Real.div_sqrt, Real.sqrt_le_one]; exact hB_le_1 }
  -- Compute `Hv z 1 B B q = κ_W * b * q` and `κ_W * b * q < κ_W * a_z`
  have hb_pos : 0 < bParam (bhatt W) := by unfold bParam; linarith [log2_neg_of_lt_one hW.1 hW.2]
  have hκ_ge_half : 1 / 2 ≤ kappaW W := by
    unfold kappaW aWParam
    have hlog := log2_le_log2 hW.1 hB_ge_z
    have h1 : -log2 B / (2 * bParam (bhatt W)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; unfold bParam; linarith
    linarith
  have hκb_eq : 2 * bParam (bhatt W) + (1 / 2) * log2 B + log2 B = kappaW W * bParam (bhatt W) := by
    unfold kappaW aWParam
    field_simp [ne_of_gt hb_pos]; ring
  have hq_pos : 0 < qParam (bhatt W) := by unfold qParam; exact div_pos hW.1 (by linarith [hW.1])
  have hHv_eq : Hv (bhatt W) 1 B B (qParam (bhatt W)) = kappaW W * bParam (bhatt W) * qParam (bhatt W) := by
    unfold Hv
    rw [log2_one, mul_zero, zero_add, hκb_eq]
    have hnonneg : 0 ≤ qParam (bhatt W) * (kappaW W * bParam (bhatt W)) :=
      mul_nonneg hq_pos.le (mul_nonneg (by linarith) hb_pos.le)
    rw [max_eq_right hnonneg]; ring
  have hstrict : kappaW W * bParam (bhatt W) * qParam (bhatt W) < kappaW W * aParam (bhatt W) := by
    have hsW_pos := (thm3_sW_lt_Rcrit W hW).1
    have hbq_lt_az : bParam (bhatt W) * qParam (bhatt W) < aParam (bhatt W) := by
      have hq1 : qParam (bhatt W) < 1 / 2 := by
        unfold qParam; rw [div_lt_div_iff₀ (by linarith [hW.1]) (by norm_num)]; linarith [hW.2]
      have h1mq : 1 - qParam (bhatt W) = 1 / (1 + bhatt W) := by
        unfold qParam; field_simp [show 1 + bhatt W ≠ 0 by linarith [hW.1]]; ring
      have hbq : bParam (bhatt W) * qParam (bhatt W) + 1 - binaryEntropy (qParam (bhatt W)) = aParam (bhatt W) := by
        rw [binaryEntropy_eq_of_mem_Ioo hq_pos (by linarith), h1mq]
        unfold qParam bParam aParam
        rw [log2_div (ne_of_gt hW.1) (show 1 + bhatt W ≠ 0 by linarith [hW.1]),
            log2_div one_ne_zero (show 1 + bhatt W ≠ 0 by linarith [hW.1]), log2_one, zero_sub]
        field_simp [show 1 + bhatt W ≠ 0 by linarith [hW.1]]; ring
      unfold sWParam at hsW_pos
      linarith
    nlinarith
  exact ⟨⟨T, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, hHv_eq, hstrict⟩

/-- The unweighted bound with only the second-moment constants exposed. -/
theorem thm5_unweighted_dominance {β : Type*} [Fintype β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) :
    let B := max (AsParam W (1 / 3)) (AsParam W (2 / 3))
    (∃ T : AdmissibleTilt W, T.D = 1 ∧ T.B = B ∧ T.L = B) ∧
    Hv (bhatt W) 1 B B (qParam (bhatt W)) = kappaW W * bParam (bhatt W) * qParam (bhatt W) ∧
    kappaW W * bParam (bhatt W) * qParam (bhatt W) < kappaW W * aParam (bhatt W) := by
  obtain ⟨⟨T, hD, hB, hL, _, _⟩, hK⟩ := thm5_unweighted_dominance_full W hW
  exact ⟨⟨T, hD, hB, hL⟩, hK⟩

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
