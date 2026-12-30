import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Uniform Return Bounds and Binary Radial Monotonicity (Lemma 2)

Formalizes Lemma 2 (`lem:returns`):
- Part (a): Uniform `q`-ary return probability bound `Pr[∑ α_i U_i ∈ K] ≤ exp(-c₀ n)`
  for relative radii `t/n ∈ [θ₁, θ₂] ⊂ (0, 1 - 1/q)` and all `b ≥ 2`, `α_i ∈ F_q^×`.
- Part (b):
  - Binary radial nonincreasing convolution closure (`eq:binary-mono`):
    `Pr[∑_{i=1}^b U_i ∈ z + K] ≤ P_b`, `P_{b+1} ≤ P_b`, `P_b ≥ a`.
  - Long-return bound `P_b ≤ exp(-B + C (ln n)^2)` for `b ≥ L = O_δ(ln n)`.
  - Short-return bound `P_2 ≤ exp(-0.17 B + o(n))` (`eq:P2-bound`) via `F(x) ≥ 0` on `[0.1, 1/2]`.
-/

namespace InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve

open scoped BigOperators Classical
open Finset Filter Topology

section EntropyHelpers

/-- Binary entropy in nats `H_e(x) = -x ln x - (1 - x) ln (1 - x)`. -/
noncomputable def binEntNat (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

/-- Binary KL divergence in nats `D_e(x ‖ y) = x ln(x/y) + (1 - x) ln((1 - x)/(1 - y))`. -/
noncomputable def binKLNat (x y : ℝ) : ℝ :=
  x * Real.log (x / y) + (1 - x) * Real.log ((1 - x) / (1 - y))

/-- Pinsker's inequality for binary KL divergence: `2 (x - y)^2 ≤ D_e(x ‖ y)` for `x, y ∈ (0, 1)`. -/
lemma binKLNat_ge_two_sq {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    2 * (x - y) ^ 2 ≤ binKLNat x y := by
  -- Fix `x ∈ (0, 1)` and consider `h(t) = binKLNat x t - 2 (x - t)^2`.
  -- `h(x) = 0`, `h'(t) = (t - x) * (1 / (t (1 - t)) - 4) = (t - x) * (1 - 2t)^2 / (t (1 - t))`.
  -- Hence `h'(t) ≥ 0` for `t ≥ x` and `h'(t) ≤ 0` for `t ≤ x`, so `h(y) ≥ h(x) = 0`!
  let h : ℝ → ℝ := fun t => binKLNat x t - 2 * (x - t) ^ 2
  have hhx : h x = 0 := by simp [h, binKLNat]
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt h ((t - x) * (1 - 2 * t) ^ 2 / (t * (1 - t))) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun s => x * Real.log (x / s)) (-x / t) t := by
      have hlog : HasDerivAt (fun s => Real.log x - Real.log s) (-(1 / t)) t := by
        have := (hasDerivAt_const t (Real.log x)).sub (Real.hasDerivAt_log (ne_of_gt ht0))
        rw [zero_sub, ← one_div] at this; exact this
      have heq : (fun s => x * Real.log (x / s)) =ᶠ[nhds t] (fun s => x * (Real.log x - Real.log s)) := by
        filter_upwards [IsOpen.mem_nhds (isOpen_Ioi (a := (0 : ℝ))) ht0] with s hs
        rw [Real.log_div (ne_of_gt hx0) (ne_of_gt hs)]
      have hmul := (hlog.const_mul x).congr_of_eventuallyEq heq
      convert hmul using 1; ring
    have h2 : HasDerivAt (fun s => (1 - x) * Real.log ((1 - x) / (1 - s))) ((1 - x) / (1 - t)) t := by
      have hsub : HasDerivAt (fun s => 1 - s) (-1) t := by
        have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        rw [zero_sub] at this; exact this
      have hlog : HasDerivAt (fun s => Real.log (1 - x) - Real.log (1 - s)) (-((-1) / (1 - t))) t := by
        have := (hasDerivAt_const t (Real.log (1 - x))).sub (hsub.log (ne_of_gt ht1))
        rw [zero_sub] at this; exact this
      have heq : (fun s => (1 - x) * Real.log ((1 - x) / (1 - s))) =ᶠ[nhds t]
          (fun s => (1 - x) * (Real.log (1 - x) - Real.log (1 - s))) := by
        filter_upwards [IsOpen.mem_nhds (isOpen_Iio (a := (1 : ℝ))) ht.2] with s hs
        have hs' : s < 1 := hs
        rw [Real.log_div (by linarith) (by linarith)]
      have hmul := (hlog.const_mul (1 - x)).congr_of_eventuallyEq heq
      convert hmul using 1; ring
    have h3 : HasDerivAt (fun s => 2 * (x - s) ^ 2) (-4 * (x - t)) t := by
      have hs : HasDerivAt (fun s => x - s) (-1) t := by
        have := (hasDerivAt_const t x).sub (hasDerivAt_id t)
        rw [zero_sub] at this; exact this
      have hp := (hs.pow 2).const_mul 2
      convert hp using 1; ring
    have htot := (h1.add h2).sub h3
    convert htot using 1
    · ext s; rfl
    · field_simp [ne_of_gt ht0, ne_of_gt ht1]
      ring
  have hcont : ContinuousOn h (Set.Ioo 0 1) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
      (fun t => (t - x) * (1 - 2 * t) ^ 2 / (t * (1 - t))) hyx
      (hcont.mono (fun t ht => ⟨lt_of_lt_of_le hy0 ht.1, lt_of_le_of_lt ht.2 hx1⟩))
      (fun t ht => hderiv t ⟨lt_trans hy0 ht.1, lt_trans ht.2 hx1⟩)
    have hc0 : 0 < c := lt_trans hy0 hc.1
    have hc1 : 0 < 1 - c := by linarith [hc.2]
    have hle0 : (c - x) * (1 - 2 * c) ^ 2 / (c * (1 - c)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hc.2]) (sq_nonneg _))
        (by positivity)
    rw [hslope, hhx, zero_sub, div_nonpos_iff] at hle0
    rcases hle0 with ⟨h1, _⟩ | ⟨_, h2⟩
    · dsimp [h] at h1; linarith
    · linarith
  · simp [binKLNat]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
      (fun t => (t - x) * (1 - 2 * t) ^ 2 / (t * (1 - t))) hxy
      (hcont.mono (fun t ht => ⟨lt_of_lt_of_le hx0 ht.1, lt_of_le_of_lt ht.2 hy1⟩))
      (fun t ht => hderiv t ⟨lt_trans hx0 ht.1, lt_trans ht.2 hy1⟩)
    have hc0 : 0 < c := lt_trans hx0 hc.1
    have hc1 : 0 < 1 - c := by linarith [hc.2]
    have hge0 : 0 ≤ (c - x) * (1 - 2 * c) ^ 2 / (c * (1 - c)) :=
      div_nonneg (mul_nonneg (by linarith [hc.1]) (sq_nonneg _)) (by positivity)
    rw [hslope, hhx, sub_zero, div_nonneg_iff] at hge0
    rcases hge0 with ⟨h1, _⟩ | ⟨_, h2⟩
    · dsimp [h] at h1; linarith
    · linarith

/-- Elementary binomial peak lower bound (no Stirling needed!):
For `0 < t < n` and `θ = t / n`, `(n + 1) * C(n, t) * θ^t * (1 - θ)^{n - t} ≥ 1`. -/
lemma binom_peak_lower_bound (n t : ℕ) (ht0 : 0 < t) (htn : t < n) :
    let θ : ℝ := (t : ℝ) / (n : ℝ)
    1 ≤ ((n : ℝ) + 1) * ((n.choose t : ℝ) * θ ^ t * (1 - θ) ^ (n - t)) := by
  intro θ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_trans ht0 htn
  have hθ0 : 0 < θ := div_pos (by positivity) hn_pos
  have hθ1 : θ < 1 := by dsimp [θ]; rw [div_lt_one hn_pos]; exact_mod_cast htn
  -- `1 = (θ + (1 - θ))^n = ∑_{k=0}^n C(n, k) θ^k (1 - θ)^{n - k}`
  have hsum1 : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - k) = 1 := by
    calc ∑ k ∈ range (n + 1), (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - k)
        = ∑ k ∈ range (n + 1), θ ^ k * (1 - θ) ^ (n - k) * (n.choose k : ℝ) :=
          sum_congr rfl fun k _ => by ring
      _ = (θ + (1 - θ)) ^ n := (add_pow θ (1 - θ) n).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  -- Every term `k ≤ n` is `≤` the term at `k = t`!
  have hmax : ∀ k ∈ range (n + 1),
      (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - k) ≤
      (n.choose t : ℝ) * θ ^ t * (1 - θ) ^ (n - t) := by
    -- Helper: term `k` increases for `k < t` and decreases for `k ≥ t`.
    let T : ℕ → ℝ := fun k => (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - k)
    have hinc : ∀ k < t, T k ≤ T (k + 1) := by
      intro k hk
      dsimp [T]
      have hkn : k < n := lt_trans hk htn
      have hch : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq n k
      have h1 : (n - k : ℕ) = (n - (k + 1)) + 1 := by omega
      rw [h1, pow_succ (1 - θ), pow_succ θ]
      have hpos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
      have hmul : (n.choose k : ℝ) * θ ^ k * ((1 - θ) ^ (n - (k + 1)) * (1 - θ)) * ((k + 1 : ℕ) : ℝ) ≤
          (n.choose (k + 1) : ℝ) * (θ ^ k * θ) * (1 - θ) ^ (n - (k + 1)) * ((k + 1 : ℕ) : ℝ) := by
        have hrew : (n.choose (k + 1) : ℝ) * (θ ^ k * θ) * (1 - θ) ^ (n - (k + 1)) * ((k + 1 : ℕ) : ℝ) =
            (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - (k + 1)) * (((n - k : ℕ) : ℝ) * θ) := by
          have : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := hch
          linear_combination θ ^ k * θ * (1 - θ) ^ (n - (k + 1)) * this
        rw [hrew]
        have hcmp : (1 - θ) * ((k + 1 : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) * θ := by
          dsimp [θ]
          rw [Nat.cast_sub (le_of_lt hkn), Nat.cast_add, Nat.cast_one]
          have hkn' : (k : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hk
          field_simp [ne_of_gt hn_pos]
          nlinarith
        have hnn : 0 ≤ (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - (k + 1)) := by
          have : 0 ≤ 1 - θ := by linarith
          positivity
        nlinarith
      exact le_of_mul_le_mul_right hmul hpos
    have hdec : ∀ k, t ≤ k → k < n → T (k + 1) ≤ T k := by
      intro k htk hkn
      dsimp [T]
      have hch : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq n k
      have h1 : (n - k : ℕ) = (n - (k + 1)) + 1 := by omega
      rw [h1, pow_succ (1 - θ), pow_succ θ]
      have hpos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
      have hmul : (n.choose (k + 1) : ℝ) * (θ ^ k * θ) * (1 - θ) ^ (n - (k + 1)) * ((k + 1 : ℕ) : ℝ) ≤
          (n.choose k : ℝ) * θ ^ k * ((1 - θ) ^ (n - (k + 1)) * (1 - θ)) * ((k + 1 : ℕ) : ℝ) := by
        have hrew : (n.choose (k + 1) : ℝ) * (θ ^ k * θ) * (1 - θ) ^ (n - (k + 1)) * ((k + 1 : ℕ) : ℝ) =
            (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - (k + 1)) * (((n - k : ℕ) : ℝ) * θ) := by
          linear_combination θ ^ k * θ * (1 - θ) ^ (n - (k + 1)) * hch
        rw [hrew]
        have hcmp : ((n - k : ℕ) : ℝ) * θ ≤ (1 - θ) * ((k + 1 : ℕ) : ℝ) := by
          dsimp [θ]
          rw [Nat.cast_sub (le_of_lt hkn), Nat.cast_add, Nat.cast_one]
          have htk' : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htk
          have hkn' : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
          field_simp [ne_of_gt hn_pos]
          nlinarith
        have hnn : 0 ≤ (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - (k + 1)) := by
          have : 0 ≤ 1 - θ := by linarith
          positivity
        nlinarith
      exact le_of_mul_le_mul_right hmul hpos
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    by_cases hkt : k ≤ t
    · have hup : ∀ d, k + d ≤ t → T k ≤ T (k + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact (ih (by omega)).trans (hinc (k + d) (by omega))
      have h1 := hup (t - k) (by omega)
      rwa [Nat.add_sub_cancel' hkt] at h1
    · have htk : t ≤ k := by omega
      have hdn : ∀ d, t + d ≤ n → T (t + d) ≤ T t := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact (hdec (t + d) (by omega) (by omega)).trans (ih (by omega))
      have h1 := hdn (k - t) (by omega)
      rwa [Nat.add_sub_cancel' htk] at h1
  calc (1 : ℝ) = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - k) := hsum1.symm
    _ ≤ ∑ _k ∈ range (n + 1), ((n.choose t : ℝ) * θ ^ t * (1 - θ) ^ (n - t)) := sum_le_sum hmax
    _ = ((n : ℝ) + 1) * ((n.choose t : ℝ) * θ ^ t * (1 - θ) ^ (n - t)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl

end EntropyHelpers

section QaryReturns

/-- Hamming weight of a vector `y : Fin n → F`. -/
noncomputable def hammingWt {F : Type*} [Zero F] {n : ℕ} (y : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => y i ≠ 0)).card

/-- Hamming ball `K = {y ∈ F^n : wt(y) ≤ t}`. -/
noncomputable def hammingBall (F : Type*) [Fintype F] [Zero F] (n t : ℕ) : Finset (Fin n → F) :=
  Finset.univ.filter (fun y => hammingWt y ≤ t)

lemma hammingWt_zero {F : Type*} [Zero F] {n : ℕ} : hammingWt (0 : Fin n → F) = 0 := by
  simp [hammingWt]

lemma zero_mem_hammingBall {F : Type*} [Fintype F] [Zero F] (n t : ℕ) :
    (0 : Fin n → F) ∈ hammingBall F n t := by
  simp [hammingBall, hammingWt_zero]

lemma card_hammingBall_pos {F : Type*} [Fintype F] [Zero F] (n t : ℕ) :
    0 < (hammingBall F n t).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_hammingBall n t⟩

lemma hammingWt_smul_unit {F : Type*} [Field F] {n : ℕ} (c : Fˣ) (y : Fin n → F) :
    hammingWt ((c : F) • y) = hammingWt y := by
  unfold hammingWt
  congr 1
  ext i
  simp [Units.ne_zero]

/-- `b`-fold `q`-ary return probability `Pr[∑_{i=1}^b α_i U_i ∈ K]` for i.i.d. `U_i ~ Unif(K)`. -/
noncomputable def returnProbQ (F : Type*) [Field F] [Fintype F] (n t b : ℕ) (α : Fin b → Fˣ) : ℝ :=
  ((Finset.univ.filter (fun U : Fin b → ↥(hammingBall F n t) =>
      (∑ i : Fin b, (α i : F) • (U i).1) ∈ hammingBall F n t)).card : ℝ) /
    ((hammingBall F n t).card : ℝ) ^ b

/-- Shifted 2-fold return probability `Pr[U_1 + U_2 ∈ z + K]` for i.i.d. `U_1, U_2 ~ Unif(K)`. -/
noncomputable def shiftedReturnProb2 (F : Type*) [Field F] [Fintype F] (n t : ℕ) (z : Fin n → F) : ℝ :=
  ((Finset.univ.filter (fun p : ↥(hammingBall F n t) × ↥(hammingBall F n t) =>
      p.1.1 + p.2.1 - z ∈ hammingBall F n t)).card : ℝ) /
    ((hammingBall F n t).card : ℝ) ^ 2

/-- Reduction of `b`-fold return probability (`b ≥ 2`) to `sup_z Pr[U_1 + U_2 ∈ z + K]`. -/
lemma returnProbQ_le_sup_shifted2 (F : Type*) [Field F] [Fintype F] (n t b : ℕ) (hb : 2 ≤ b)
    (α : Fin b → Fˣ) (B : ℝ) (hB : ∀ z : Fin n → F, shiftedReturnProb2 F n t z ≤ B) :
    returnProbQ F n t b α ≤ B := by
  -- First remove scalars `α` by the bijection `U i ↦ (α i) • U i` on `hammingBall F n t`.
  have hno_alpha : returnProbQ F n t b α = returnProbQ F n t b (fun _ => 1) := by
    unfold returnProbQ
    congr 1
    norm_cast
    refine Finset.card_bij
      (fun U _ => fun i => (⟨(α i : F) • (U i).1, by
        have hmem := (U i).2
        simp only [hammingBall, mem_filter, mem_univ, true_and] at hmem ⊢
        rwa [hammingWt_smul_unit]⟩ : ↥(hammingBall F n t))) ?_ ?_ ?_
    · intro U hU
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa using (mem_filter.mp hU).2
    · intro U₁ _ U₂ _ h
      funext i
      have hi := congrArg Subtype.val (congrFun h i)
      exact Subtype.ext (by
        have := congrArg ((α i)⁻¹.val • ·) hi
        simpa [smul_smul] using this)
    · intro V hV
      refine ⟨fun i => ⟨(((α i)⁻¹ : Fˣ) : F) • (V i).1, by
        have hmem := (V i).2
        simp only [hammingBall, mem_filter, mem_univ, true_and] at hmem ⊢
        rwa [hammingWt_smul_unit]⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · have hsum : ∑ i : Fin b, (α i : F) • ((((α i)⁻¹ : Fˣ) : F) • (V i).1) = ∑ i : Fin b, (V i).1 := by
          refine sum_congr rfl fun i _ => by simp [smul_smul]
        rw [hsum]
        simpa using (mem_filter.mp hV).2
      · funext i; exact Subtype.ext (by simp [smul_smul])
  rw [hno_alpha]
  -- Split `Fin b` into `{0, 1}` and `{i | i ≠ 0 ∧ i ≠ 1}` (conditioning on the remaining `b - 2` draws).
  let i0 : Fin b := ⟨0, by omega⟩
  let i1 : Fin b := ⟨1, by omega⟩
  let Rest := {i : Fin b // i ≠ i0 ∧ i ≠ i1}
  let splitEquiv : (Fin b → ↥(hammingBall F n t)) ≃
      (↥(hammingBall F n t) × ↥(hammingBall F n t)) × (Rest → ↥(hammingBall F n t)) :=
    { toFun := fun U => ((U i0, U i1), fun r => U r.1)
      invFun := fun p i =>
        if h0 : i = i0 then p.1.1
        else if h1 : i = i1 then p.1.2
        else p.2 ⟨i, h0, h1⟩
      left_inv := fun U => by
        funext i
        dsimp
        split_ifs with h0 h1
        · subst h0; rfl
        · subst h1; rfl
        · rfl
      right_inv := fun ⟨⟨u0, u1⟩, r⟩ => by
        have hne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
        refine Prod.ext (Prod.ext (by simp) (by simp [hne])) ?_
        funext x; simp [x.2.1, x.2.2] }
  have hcard_rest : Fintype.card Rest = b - 2 := by
    have h1 : Fintype.card Rest = (Finset.univ.filter (fun i : Fin b => i ≠ i0 ∧ i ≠ i1)).card :=
      Fintype.card_subtype _
    have h2 : Finset.univ.filter (fun i : Fin b => i ≠ i0 ∧ i ≠ i1) =
        ((Finset.univ : Finset (Fin b)).erase i0).erase i1 := by
      ext i; simp [and_comm]
    have hi1_mem : i1 ∈ (Finset.univ : Finset (Fin b)).erase i0 :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i0, i1] at this, mem_univ _⟩
    rw [h1, h2, Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (mem_univ i0),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hsum_split : ∀ p : (↥(hammingBall F n t) × ↥(hammingBall F n t)) × (Rest → ↥(hammingBall F n t)),
      (∑ i : Fin b, (splitEquiv.symm p i).1) = p.1.1.1 + p.1.2.1 + ∑ r : Rest, (p.2 r).1 := by
    rintro ⟨⟨u0, u1⟩, f⟩
    have hne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    rw [← Finset.add_sum_erase _ _ (mem_univ i0)]
    have hi1_mem : i1 ∈ (Finset.univ : Finset (Fin b)).erase i0 := Finset.mem_erase.mpr ⟨hne, mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hi1_mem]
    have h0 : (splitEquiv.symm ((u0, u1), f) i0).1 = u0.1 := by simp [splitEquiv]
    have h1 : (splitEquiv.symm ((u0, u1), f) i1).1 = u1.1 := by simp [splitEquiv, hne]
    rw [h0, h1, ← add_assoc]
    congr 1
    refine Finset.sum_bij (fun i hi => (⟨i, by
        have h1' := Finset.mem_erase.mp hi
        have h2' := Finset.mem_erase.mp h1'.2
        exact ⟨h2'.1, h1'.1⟩⟩ : Rest))
      (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2.2, Finset.mem_erase.mpr ⟨r.2.1, mem_univ _⟩⟩, rfl⟩)
      (fun i hi => by
        have h1' := Finset.mem_erase.mp hi
        have h2' := Finset.mem_erase.mp h1'.2
        simp [splitEquiv, h2'.1, h1'.1])
  unfold returnProbQ
  have hcard_K_pos : (0 : ℝ) < (hammingBall F n t).card := by
    exact_mod_cast card_hammingBall_pos (F := F) n t
  rw [div_le_iff₀ (by positivity)]
  have hnum : ((Finset.univ.filter (fun U : Fin b → ↥(hammingBall F n t) =>
      (∑ i : Fin b, ((1 : Fˣ) : F) • (U i).1) ∈ hammingBall F n t)).card : ℝ) ≤
      B * ((hammingBall F n t).card : ℝ) ^ b := by
    have hbij : (Finset.univ.filter (fun U : Fin b → ↥(hammingBall F n t) =>
        (∑ i : Fin b, ((1 : Fˣ) : F) • (U i).1) ∈ hammingBall F n t)).card =
        ∑ f : Rest → ↥(hammingBall F n t),
          (Finset.univ.filter (fun p : ↥(hammingBall F n t) × ↥(hammingBall F n t) =>
            p.1.1 + p.2.1 - (-(∑ r : Rest, (f r).1)) ∈ hammingBall F n t)).card := by
      rw [Finset.card_filter, ← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type, Finset.sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [Finset.card_filter]
      refine sum_congr rfl fun p _ => ?_
      have h1 := hsum_split (p, f)
      simp only [Units.val_one, one_smul, sub_neg_eq_add, h1]
    rw [hbij, Nat.cast_sum]
    have hterm : ∀ f : Rest → ↥(hammingBall F n t),
        ((Finset.univ.filter (fun p : ↥(hammingBall F n t) × ↥(hammingBall F n t) =>
          p.1.1 + p.2.1 - (-(∑ r : Rest, (f r).1)) ∈ hammingBall F n t)).card : ℝ) ≤
        B * ((hammingBall F n t).card : ℝ) ^ 2 := by
      intro f
      have hf := hB (-(∑ r : Rest, (f r).1))
      unfold shiftedReturnProb2 at hf
      rwa [div_le_iff₀ (by positivity)] at hf
    calc ∑ f : Rest → ↥(hammingBall F n t), _
        ≤ ∑ _f : Rest → ↥(hammingBall F n t), (B * ((hammingBall F n t).card : ℝ) ^ 2) :=
          sum_le_sum fun f _ => hterm f
      _ = (Fintype.card (Rest → ↥(hammingBall F n t)) : ℝ) * (B * ((hammingBall F n t).card : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = B * ((hammingBall F n t).card : ℝ) ^ b := by
          rw [Fintype.card_fun, hcard_rest, Fintype.card_coe]
          push_cast
          rw [mul_comm, mul_assoc, ← pow_add, show 2 + (b - 2) = b by omega]
  exact hnum

/-- Product distribution `Q_θ` on `Fin n → F` putting mass `1 - θ` on `0` and `θ / (q - 1)` on each
nonzero symbol. -/
noncomputable def prodQ (F : Type*) [Fintype F] [Zero F] (n : ℕ) (θ : ℝ) (x : Fin n → F) : ℝ :=
  (1 - θ) ^ (n - hammingWt x) * (θ / ((Fintype.card F : ℝ) - 1)) ^ (hammingWt x)

/-- Single-coordinate Chernoff bound for `Y_1 + Y_2 - z` where `Y_1, Y_2 ~ Q_θ` are independent. -/
lemma shiftedReturnProb2_le_chernoff (F : Type*) [Field F] [Fintype F]
    (n t : ℕ) (ht0 : 0 < t) (htn : t < n)
    (hθ_lt : ((t : ℝ) / (n : ℝ)) < 1 - 1 / (Fintype.card F : ℝ)) (z : Fin n → F) :
    let q : ℝ := (Fintype.card F : ℝ)
    let θ : ℝ := (t : ℝ) / (n : ℝ)
    let p2 : ℝ := 2 * θ - (q / (q - 1)) * θ ^ 2
    shiftedReturnProb2 F n t z ≤ ((n : ℝ) + 1) ^ 2 * Real.exp (-(n : ℝ) * binKLNat θ p2) := by
  intro q θ p2
  have hq2 : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq1_pos : 0 < q - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2
    change 0 < (Fintype.card F : ℝ) - 1; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_trans ht0 htn
  have hθ0 : 0 < θ := div_pos (by positivity) hn_pos
  have hθ1 : θ < 1 := by dsimp [θ]; rw [div_lt_one hn_pos]; exact_mod_cast htn
  have hθ_ratio : θ / (q - 1) < 1 - θ := by
    rw [div_lt_iff₀ hq1_pos]
    have : θ * q < q - 1 := by
      have h1 := mul_lt_mul_of_pos_right hθ_lt hq_pos
      rw [sub_mul, one_mul, one_div, inv_mul_cancel₀ (ne_of_gt hq_pos)] at h1
      linarith
    linarith
  -- Step 1: Pointwise domination `1 / |K| ≤ (n + 1) * prodQ F n θ x` for all `x ∈ K`!
  have hK_ge : (n.choose t : ℝ) * (q - 1) ^ t ≤ ((hammingBall F n t).card : ℝ) := by
    -- Count vectors of exact weight `t` inside `hammingBall F n t`
    let WtT := (hammingBall F n t).filter (fun y => hammingWt y = t)
    have hle : WtT.card ≤ (hammingBall F n t).card := card_le_card (filter_subset _ _)
    have hcard_WtT : WtT.card = n.choose t * (Fintype.card F - 1) ^ t := by
      -- Partition `WtT` by support `S ∈ powersetCard t univ`
      have hbi : WtT = (Finset.univ.powersetCard t : Finset (Finset (Fin n))).biUnion
          (fun S => Finset.univ.filter (fun y : Fin n → F => Finset.univ.filter (fun i => y i ≠ 0) = S)) := by
        ext y
        have hwt_eq : hammingWt y = (Finset.univ.filter (fun i : Fin n => y i ≠ 0)).card := by
          unfold hammingWt; congr 1
        simp only [WtT, hammingBall, mem_filter, mem_univ, true_and, mem_biUnion,
          mem_powersetCard, subset_univ]
        constructor
        · rintro ⟨_, hwt⟩
          exact ⟨Finset.univ.filter (fun i => y i ≠ 0), hwt_eq ▸ hwt, rfl⟩
        · rintro ⟨S, hSc, hS⟩
          have hwt : hammingWt y = t := by rw [hwt_eq, hS, hSc]
          exact ⟨le_of_eq hwt, hwt⟩
      have hdisj : Set.PairwiseDisjoint ((Finset.univ.powersetCard t : Finset (Finset (Fin n))) : Set _)
          (fun S => Finset.univ.filter (fun y : Fin n → F => Finset.univ.filter (fun i => y i ≠ 0) = S)) := by
        intro S₁ _ S₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
        intro y h1 h2; exact hne (h1.symm.trans h2)
      rw [hbi, Finset.card_biUnion hdisj]
      have hfib : ∀ S ∈ (Finset.univ.powersetCard t : Finset (Finset (Fin n))),
          (Finset.univ.filter (fun y : Fin n → F => Finset.univ.filter (fun i => y i ≠ 0) = S)).card =
          (Fintype.card F - 1) ^ t := by
        intro S hS
        have hSc : S.card = t := (mem_powersetCard.mp hS).2
        have hbij : (Finset.univ.filter (fun y : Fin n → F => Finset.univ.filter (fun i => y i ≠ 0) = S)).card =
            Fintype.card (↥S → {c : F // c ≠ 0}) := by
          refine Finset.card_bij
            (fun y hy => fun i : ↥S => ⟨y i.1, by
              have h1 := (mem_filter.mp hy).2
              have hi : i.1 ∈ Finset.univ.filter (fun j => y j ≠ 0) := by rw [h1]; exact i.2
              exact (mem_filter.mp hi).2⟩)
            (fun _ _ => mem_univ _)
            (fun y₁ hy₁ y₂ hy₂ h => by
              funext i
              by_cases hi : i ∈ S
              · exact congrArg Subtype.val (congrFun h ⟨i, hi⟩)
              · have h1 : y₁ i = 0 := by
                  by_contra hne
                  have : i ∈ Finset.univ.filter (fun j => y₁ j ≠ 0) := mem_filter.mpr ⟨mem_univ _, hne⟩
                  rw [(mem_filter.mp hy₁).2] at this; exact hi this
                have h2 : y₂ i = 0 := by
                  by_contra hne
                  have : i ∈ Finset.univ.filter (fun j => y₂ j ≠ 0) := mem_filter.mpr ⟨mem_univ _, hne⟩
                  rw [(mem_filter.mp hy₂).2] at this; exact hi this
                rw [h1, h2])
            (fun f _ => ⟨fun i => if hi : i ∈ S then (f ⟨i, hi⟩).1 else 0,
              mem_filter.mpr ⟨mem_univ _, by
                ext i; simp only [mem_filter, mem_univ, true_and]
                by_cases hi : i ∈ S
                · simp [hi, (f ⟨i, hi⟩).2]
                · simp [hi]⟩,
              by funext i; ext; simp [i.2]⟩)
        rw [hbij, Fintype.card_fun, Fintype.card_coe, hSc]
        have hnz : Fintype.card {c : F // c ≠ 0} = Fintype.card F - 1 := by
          have h1 : Fintype.card {c : F // c = 0} = 1 := Fintype.card_unique
          have h2 : Fintype.card {c : F // ¬ c = 0} = Fintype.card F - Fintype.card {c : F // c = 0} :=
            Fintype.card_subtype_compl (fun c : F => c = 0)
          exact h2.trans (by rw [h1])
        rw [hnz]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
    have hcast : ((n.choose t * (Fintype.card F - 1) ^ t : ℕ) : ℝ) ≤ ((hammingBall F n t).card : ℝ) := by
      exact_mod_cast hcard_WtT ▸ hle
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one] at hcast
    exact hcast
  have hdom : ∀ x ∈ hammingBall F n t,
      1 / ((hammingBall F n t).card : ℝ) ≤ ((n : ℝ) + 1) * prodQ F n θ x := by
    intro x hx
    have hwt : hammingWt x ≤ t := (mem_filter.mp hx).2
    have hQ_ge : (1 - θ) ^ (n - t) * (θ / (q - 1)) ^ t ≤ prodQ F n θ x := by
      unfold prodQ
      have h1 : n - hammingWt x = (n - t) + (t - hammingWt x) := by omega
      have h2 : t = hammingWt x + (t - hammingWt x) := by omega
      have hpow : (θ / (q - 1)) ^ (t - hammingWt x) ≤ (1 - θ) ^ (t - hammingWt x) :=
        pow_le_pow_left₀ (by positivity) (le_of_lt hθ_ratio) _
      have hnn : 0 ≤ (1 - θ) ^ (n - t) * (θ / (q - 1)) ^ hammingWt x := by
        have : 0 ≤ 1 - θ := by linarith
        positivity
      calc (1 - θ) ^ (n - t) * (θ / (q - 1)) ^ t
          = (1 - θ) ^ (n - t) * (θ / (q - 1)) ^ hammingWt x * (θ / (q - 1)) ^ (t - hammingWt x) := by
            rw [mul_assoc, ← pow_add, ← h2]
        _ ≤ (1 - θ) ^ (n - t) * (θ / (q - 1)) ^ hammingWt x * (1 - θ) ^ (t - hammingWt x) :=
            mul_le_mul_of_nonneg_left hpow hnn
        _ = (1 - θ) ^ (n - hammingWt x) * (θ / (q - 1)) ^ hammingWt x := by
            rw [h1, pow_add]; ring
    have hpeak := binom_peak_lower_bound n t ht0 htn
    have hK_pos : (0 : ℝ) < (hammingBall F n t).card := by exact_mod_cast card_hammingBall_pos (F := F) n t
    rw [div_le_iff₀ hK_pos]
    have hprod_ge : (n.choose t : ℝ) * θ ^ t * (1 - θ) ^ (n - t) ≤
        ((hammingBall F n t).card : ℝ) * prodQ F n θ x := by
      have hrew : (n.choose t : ℝ) * θ ^ t * (1 - θ) ^ (n - t) =
          ((n.choose t : ℝ) * (q - 1) ^ t) * ((1 - θ) ^ (n - t) * (θ / (q - 1)) ^ t) := by
        have hmul : (q - 1) ^ t * (θ / (q - 1)) ^ t = θ ^ t := by
          rw [← mul_pow, mul_div_cancel₀ _ (ne_of_gt hq1_pos)]
        calc (n.choose t : ℝ) * θ ^ t * (1 - θ) ^ (n - t)
            = (n.choose t : ℝ) * ((q - 1) ^ t * (θ / (q - 1)) ^ t) * (1 - θ) ^ (n - t) := by rw [hmul]
          _ = ((n.choose t : ℝ) * (q - 1) ^ t) * ((1 - θ) ^ (n - t) * (θ / (q - 1)) ^ t) := by ring
      rw [hrew]
      have hnonneg : 0 ≤ (1 - θ) ^ (n - t) * (θ / (q - 1)) ^ t := by
        have : 0 ≤ 1 - θ := by linarith
        positivity
      exact mul_le_mul hK_ge hQ_ge hnonneg (le_of_lt hK_pos)
    have hstep := mul_le_mul_of_nonneg_left hprod_ge (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    linarith
  -- Step 2: Upper bound `shiftedReturnProb2` by `(n + 1)^2 * ∑_{x, y} prodQ x * prodQ y * 1_{x + y - z ∈ K}`!
  have hstep2 : shiftedReturnProb2 F n t z ≤
      ((n : ℝ) + 1) ^ 2 * ∑ x : Fin n → F, ∑ y : Fin n → F,
        if x + y - z ∈ hammingBall F n t then prodQ F n θ x * prodQ F n θ y else 0 := by
    unfold shiftedReturnProb2
    rw [div_eq_mul_inv, ← inv_pow, ← one_div]
    have hLHS : ((Finset.univ.filter (fun p : ↥(hammingBall F n t) × ↥(hammingBall F n t) =>
        p.1.1 + p.2.1 - z ∈ hammingBall F n t)).card : ℝ) * (1 / ((hammingBall F n t).card : ℝ)) ^ 2 =
        ∑ x ∈ hammingBall F n t, ∑ y ∈ hammingBall F n t,
          if x + y - z ∈ hammingBall F n t then
            (1 / ((hammingBall F n t).card : ℝ)) * (1 / ((hammingBall F n t).card : ℝ)) else 0 := by
      have hcard_eq : (Finset.univ.filter (fun p : ↥(hammingBall F n t) × ↥(hammingBall F n t) =>
          p.1.1 + p.2.1 - z ∈ hammingBall F n t)).card =
          ∑ x ∈ hammingBall F n t, ∑ y ∈ hammingBall F n t,
            if x + y - z ∈ hammingBall F n t then 1 else 0 := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        rw [← Finset.sum_attach (hammingBall F n t)]
        refine sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_attach (hammingBall F n t)]
        rfl
      rw [hcard_eq, Nat.cast_sum, Finset.sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [Nat.cast_sum, Finset.sum_mul]
      refine sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hLHS]
    calc ∑ x ∈ hammingBall F n t, ∑ y ∈ hammingBall F n t,
          (if x + y - z ∈ hammingBall F n t then
            (1 / ((hammingBall F n t).card : ℝ)) * (1 / ((hammingBall F n t).card : ℝ)) else 0)
        ≤ ∑ x ∈ hammingBall F n t, ∑ y ∈ hammingBall F n t,
          (if x + y - z ∈ hammingBall F n t then
            (((n : ℝ) + 1) * prodQ F n θ x) * (((n : ℝ) + 1) * prodQ F n θ y) else 0) := by
          refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
          split_ifs
          · have hQx : 0 ≤ prodQ F n θ x := by
              unfold prodQ
              have : 0 ≤ 1 - θ := by linarith
              positivity
            exact mul_le_mul (hdom x hx) (hdom y hy) (by positivity) (by positivity)
          · exact le_rfl
      _ ≤ ∑ x : Fin n → F, ∑ y : Fin n → F,
          (if x + y - z ∈ hammingBall F n t then
            (((n : ℝ) + 1) * prodQ F n θ x) * (((n : ℝ) + 1) * prodQ F n θ y) else 0) := by
          have hprodQ_nn : ∀ v : Fin n → F, 0 ≤ prodQ F n θ v := fun v => by
            unfold prodQ
            have h1 : 0 ≤ 1 - θ := by linarith
            have h2 : 0 < (Fintype.card F : ℝ) - 1 := hq1_pos
            positivity
          refine Finset.sum_le_univ_sum_of_nonneg (fun x => Finset.sum_nonneg fun y _ => by
            split_ifs
            · have h1 := hprodQ_nn x; have h2 := hprodQ_nn y; positivity
            · exact le_rfl) |> le_trans (Finset.sum_le_sum fun x _ =>
              Finset.sum_le_univ_sum_of_nonneg fun y => by
                split_ifs
                · have h1 := hprodQ_nn x; have h2 := hprodQ_nn y; positivity
                · exact le_rfl)
      _ = ((n : ℝ) + 1) ^ 2 * ∑ x : Fin n → F, ∑ y : Fin n → F,
          if x + y - z ∈ hammingBall F n t then prodQ F n θ x * prodQ F n θ y else 0 := by
          rw [Finset.mul_sum]; refine sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine sum_congr rfl fun y _ => by split_ifs <;> ring
  -- Step 3: Exponential Chernoff bound on `∑_{x, y} 1_{wt(x+y-z) ≤ t} prodQ x * prodQ y`!
  -- Let `s = (θ / p2) * ((1 - p2) / (1 - θ)) ∈ (0, 1)`. Then `1_{wt ≤ t} ≤ s^{wt - t}`,
  -- and the product expectation factors coordinate-by-coordinate!
  have hp2_bounds : θ < p2 ∧ p2 < 1 - 1 / q := by
    have hdiff1 : p2 - θ = θ * (1 - q / (q - 1) * θ) := by dsimp [p2]; ring
    have h1 : 0 < 1 - q / (q - 1) * θ := by
      have : q / (q - 1) * θ < 1 := by
        rw [div_mul_eq_mul_div, div_lt_one hq1_pos]
        have h := mul_lt_mul_of_pos_right hθ_lt hq_pos
        rw [sub_mul, one_mul, one_div, inv_mul_cancel₀ (ne_of_gt hq_pos)] at h; linarith
      linarith
    have hdiff2 : (1 - 1 / q) - p2 = (q / (q - 1)) * (θ - (q - 1) / q) ^ 2 := by
      dsimp [p2]; field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos]; ring
    have h2 : θ ≠ (q - 1) / q := by
      have : (q - 1) / q = 1 - 1 / q := by field_simp [ne_of_gt hq_pos]
      rw [this]; exact ne_of_lt hθ_lt
    exact ⟨by nlinarith, by
      have : 0 < (q / (q - 1)) * (θ - (q - 1) / q) ^ 2 :=
        mul_pos (div_pos hq_pos hq1_pos) (sq_pos_of_ne_zero (sub_ne_zero.mpr h2))
      linarith⟩
  have hp2_0 : 0 < p2 := lt_trans hθ0 hp2_bounds.1
  have hp2_1 : p2 < 1 := by
    have : 0 < 1 / q := by positivity
    linarith [hp2_bounds.2]
  let s : ℝ := (θ * (1 - p2)) / (p2 * (1 - θ))
  have hs0 : 0 < s := by
    dsimp [s]
    have : 0 < 1 - p2 := by linarith
    have : 0 < 1 - θ := by linarith
    positivity
  have hs1 : s < 1 := by
    dsimp [s]
    have hden : 0 < p2 * (1 - θ) := by
      have : 0 < 1 - θ := by linarith
      positivity
    rw [div_lt_one hden]; nlinarith [hp2_bounds.1]
  -- Coordinate-wise probability `q1(a) = if a = 0 then 1 - θ else θ / (q - 1)`
  let q1 : F → ℝ := fun a => if a = 0 then 1 - θ else θ / (q - 1)
  have hprodQ_eq : ∀ x : Fin n → F, prodQ F n θ x = ∏ i : Fin n, q1 (x i) := by
    intro x
    have hpart := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (fun i => x i ≠ 0) (fun i => q1 (x i))
    rw [← hpart]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i => x i ≠ 0), q1 (x i) = (θ / (q - 1)) ^ hammingWt x := by
      have : ∀ i ∈ Finset.univ.filter (fun i => x i ≠ 0), q1 (x i) = θ / (q - 1) := fun i hi => by
        simp [q1, (mem_filter.mp hi).2]
      rw [Finset.prod_congr rfl this, Finset.prod_const]; rfl
    have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ x i ≠ 0), q1 (x i) = (1 - θ) ^ (n - hammingWt x) := by
      have : ∀ i ∈ Finset.univ.filter (fun i => ¬ x i ≠ 0), q1 (x i) = 1 - θ := fun i hi => by
        simp [q1, not_not.mp (mem_filter.mp hi).2]
      rw [Finset.prod_congr rfl this, Finset.prod_const]
      congr 1
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => x i ≠ 0)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      change (Finset.univ.filter (fun i => ¬ x i ≠ 0)).card = n - (Finset.univ.filter (fun i => x i ≠ 0)).card
      omega
    rw [h1, h2, mul_comm]; rfl
  -- Single-coordinate bound: `∑ a b : F, q1 a * q1 b * (if a + b - c ≠ 0 then s else 1) ≤ (1 - p2) + p2 * s`!
  have hcoord : ∀ c : F,
      ∑ a : F, ∑ b : F, q1 a * q1 b * (if a + b - c ≠ 0 then s else 1) ≤ (1 - p2) + p2 * s := by
    intro c
    -- First compute `∑ a b, q1 a * q1 b = 1`
    have hq1_sum : ∑ a : F, q1 a = 1 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F))]
      have h0 : q1 0 = 1 - θ := by simp [q1]
      have hrest : ∀ a ∈ (Finset.univ : Finset F).erase 0, q1 a = θ / (q - 1) := fun a ha => by
        simp [q1, Finset.ne_of_mem_erase ha]
      rw [h0, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (mem_univ (0 : F)), Finset.card_univ]
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
      change (1 - θ) + (q - 1) * (θ / (q - 1)) = 1
      field_simp [ne_of_gt hq1_pos]; ring
    -- Compute `P_c := ∑_{a + b = c} q1 a * q1 b` and show `P_c ≤ 1 - p2`!
    have hPc : ∑ a : F, q1 a * q1 (c - a) ≤ 1 - p2 := by
      by_cases hc : c = 0
      · subst hc
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F))]
        have h0 : q1 0 * q1 (0 - 0) = (1 - θ) ^ 2 := by simp [q1, sq]
        have hrest : ∀ a ∈ (Finset.univ : Finset F).erase 0, q1 a * q1 (0 - a) = (θ / (q - 1)) ^ 2 := fun a ha => by
          have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
          have hna : 0 - a ≠ 0 := by simp [ha0]
          simp [q1, ha0, hna, sq]
        rw [h0, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (mem_univ (0 : F)), Finset.card_univ,
          Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
        change (1 - θ) ^ 2 + (q - 1) * (θ / (q - 1)) ^ 2 ≤ 1 - p2
        dsimp [p2]; field_simp [ne_of_gt hq1_pos]; linarith
      · -- For `c ≠ 0`: terms `a = 0` and `a = c` give `2(1 - θ)(θ/(q-1))`, remaining `q - 2` terms give `(θ/(q-1))^2`
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F))]
        have hc_mem : c ∈ (Finset.univ : Finset F).erase 0 := Finset.mem_erase.mpr ⟨hc, mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hc_mem]
        have h0 : q1 0 * q1 (c - 0) = (1 - θ) * (θ / (q - 1)) := by simp [q1, hc]
        have hc1 : q1 c * q1 (c - c) = (θ / (q - 1)) * (1 - θ) := by simp [q1, hc]
        have hrest : ∀ a ∈ ((Finset.univ : Finset F).erase 0).erase c,
            q1 a * q1 (c - a) = (θ / (q - 1)) ^ 2 := fun a ha => by
          have hac : a ≠ c := Finset.ne_of_mem_erase ha
          have ha0 : a ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
          have hca : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
          simp [q1, ha0, hca, sq]
        rw [h0, hc1, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hc_mem, Finset.card_erase_of_mem (mem_univ (0 : F)), Finset.card_univ,
          Nat.cast_sub (by omega : 1 ≤ Fintype.card F - 1), Nat.cast_sub (by omega : 1 ≤ Fintype.card F),
          Nat.cast_one]
        -- Total is `p2 / (q - 1)`, which is `< 1 - p2` since `p2 < 1 - 1/q`!
        have htot : (1 - θ) * (θ / (q - 1)) + ((θ / (q - 1)) * (1 - θ) + (q - 1 - 1) * (θ / (q - 1)) ^ 2) =
            p2 / (q - 1) := by
          dsimp [p2]; field_simp [ne_of_gt hq1_pos]; ring
        change (1 - θ) * (θ / (q - 1)) + ((θ / (q - 1)) * (1 - θ) + (q - 1 - 1) * (θ / (q - 1)) ^ 2) ≤ 1 - p2
        rw [htot, div_le_iff₀ hq1_pos]
        have h := mul_lt_mul_of_pos_right hp2_bounds.2 hq_pos
        field_simp [ne_of_gt hq_pos] at h; linarith
    -- Rewrite the double sum in terms of `∑ a, q1 a * q1 (c - a)`:
    have hsplit : ∑ a : F, ∑ b : F, q1 a * q1 b * (if a + b - c ≠ 0 then s else 1) =
        s + (1 - s) * ∑ a : F, q1 a * q1 (c - a) := by
      have hterm : ∀ a b : F, q1 a * q1 b * (if a + b - c ≠ 0 then s else 1) =
          s * (q1 a * q1 b) + (1 - s) * (if b = c - a then q1 a * q1 b else 0) := by
        intro a b
        have hiff : a + b - c = 0 ↔ b = c - a := by
          constructor
          · intro h; linear_combination h
          · intro h; rw [h]; abel
        by_cases h : b = c - a
        · have h0 : ¬ (a + b - c ≠ 0) := by rw [not_not]; exact hiff.mpr h
          simp [h, h0]; ring
        · have h1 : a + b - c ≠ 0 := fun h0 => h (hiff.mp h0)
          simp [h, h1]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · simp only [hq1_sum, mul_one]
      · congr 1
        refine sum_congr rfl fun a _ => by simp
    rw [hsplit]
    have h1s : 0 ≤ 1 - s := by linarith
    nlinarith [hPc]
  -- Combine coordinate-wise product with `1_{wt(x+y-z) ≤ t} ≤ s^{wt(x+y-z) - t}`!
  have hchernoff : ∑ x : Fin n → F, ∑ y : Fin n → F,
        (if x + y - z ∈ hammingBall F n t then prodQ F n θ x * prodQ F n θ y else 0) ≤
      Real.exp (-(n : ℝ) * binKLNat θ p2) := by
    have h1 : ∀ x y : Fin n → F,
        (if x + y - z ∈ hammingBall F n t then prodQ F n θ x * prodQ F n θ y else 0) ≤
        s⁻¹ ^ t * (prodQ F n θ x * prodQ F n θ y * s ^ hammingWt (x + y - z)) := by
      intro x y
      have hnn : 0 ≤ prodQ F n θ x * prodQ F n θ y := by
        unfold prodQ
        have : 0 ≤ 1 - θ := by linarith
        positivity
      split_ifs with hmem
      · have hwt : hammingWt (x + y - z) ≤ t := (mem_filter.mp hmem).2
        have hspow : s ^ t ≤ s ^ hammingWt (x + y - z) :=
          pow_le_pow_of_le_one (le_of_lt hs0) (le_of_lt hs1) hwt
        have hge1 : 1 ≤ s⁻¹ ^ t * s ^ hammingWt (x + y - z) := by
          have : s⁻¹ ^ t * s ^ t = 1 := by rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hs0), one_pow]
          nlinarith [pow_nonneg (inv_nonneg.mpr (le_of_lt hs0)) t]
        nlinarith
      · positivity
    have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n → F))) fun x _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n → F))) fun y _ => h1 x y
    simp_rw [← Finset.mul_sum] at hsum_le
    -- Factor `∑ x y, prodQ x * prodQ y * s^{wt(x+y-z)}` as `∏ i : Fin n, ∑ a b, q1 a * q1 b * (if a+b-z i ≠ 0 then s else 1)`!
    have hfact : ∑ x : Fin n → F, ∑ y : Fin n → F, prodQ F n θ x * prodQ F n θ y * s ^ hammingWt (x + y - z) =
        ∏ i : Fin n, ∑ a : F, ∑ b : F, q1 a * q1 b * (if a + b - z i ≠ 0 then s else 1) := by
      have hs_prod : ∀ w : Fin n → F, s ^ hammingWt w = ∏ i : Fin n, if w i ≠ 0 then s else 1 := by
        intro w
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => w i ≠ 0)]
        have ha : ∏ i ∈ Finset.univ.filter (fun i => w i ≠ 0), (if w i ≠ 0 then s else 1) = s ^ hammingWt w := by
          rw [Finset.prod_congr rfl (g := fun _ => s) (fun i hi => by simp [(mem_filter.mp hi).2]), Finset.prod_const]
          rfl
        have hb : ∏ i ∈ Finset.univ.filter (fun i => ¬ w i ≠ 0), (if w i ≠ 0 then s else 1) = 1 := by
          rw [Finset.prod_congr rfl (g := fun _ => (1 : ℝ)) (fun i hi => by simp [(mem_filter.mp hi).2]), Finset.prod_const_one]
        rw [ha, hb, mul_one]
      have hrew : ∀ x y : Fin n → F,
          prodQ F n θ x * prodQ F n θ y * s ^ hammingWt (x + y - z) =
          ∏ i : Fin n, (q1 (x i) * q1 (y i) * (if x i + y i - z i ≠ 0 then s else 1)) := by
        intro x y
        rw [hprodQ_eq x, hprodQ_eq y, hs_prod (x + y - z), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        rfl
      simp_rw [hrew]
      rw [← Fintype.sum_prod_type']
      let eProd : (Fin n → F × F) ≃ (Fin n → F) × (Fin n → F) :=
        { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
          invFun := fun p i => (p.1 i, p.2 i)
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have heq1 : ∑ p : (Fin n → F) × (Fin n → F),
            ∏ i : Fin n, q1 (p.1 i) * q1 (p.2 i) * (if p.1 i + p.2 i - z i ≠ 0 then s else 1) =
          ∑ f : Fin n → F × F,
            ∏ i : Fin n, q1 (f i).1 * q1 (f i).2 * (if (f i).1 + (f i).2 - z i ≠ 0 then s else 1) :=
        (Equiv.sum_comp eProd (fun p : (Fin n → F) × (Fin n → F) =>
          ∏ i : Fin n, q1 (p.1 i) * q1 (p.2 i) * (if p.1 i + p.2 i - z i ≠ 0 then s else 1))).symm
      rw [heq1, ← Fintype.prod_sum (fun (i : Fin n) (p : F × F) =>
        q1 p.1 * q1 p.2 * (if p.1 + p.2 - z i ≠ 0 then s else 1))]
      refine prod_congr rfl fun i _ => Fintype.sum_prod_type _
    have hprod_le : ∏ i : Fin n, (∑ a : F, ∑ b : F, q1 a * q1 b * (if a + b - z i ≠ 0 then s else 1)) ≤
        ((1 - p2) + p2 * s) ^ n := by
      have hq1_nn : ∀ a : F, 0 ≤ q1 a := fun a => by
        dsimp [q1]; split_ifs
        · linarith
        · exact div_nonneg (le_of_lt hθ0) (le_of_lt hq1_pos)
      have hstep : ∀ s_set : Finset (Fin n),
          ∏ i ∈ s_set, (∑ a : F, ∑ b : F, q1 a * q1 b * (if a + b - z i ≠ 0 then s else 1)) ≤
          ∏ _i ∈ s_set, ((1 - p2) + p2 * s) := fun s_set => by
        induction s_set using Finset.induction_on with
        | empty => simp
        | @insert i₀ t hi₀ ih =>
          rw [Finset.prod_insert hi₀, Finset.prod_insert hi₀]
          have hnn_term : ∀ i : Fin n, 0 ≤ ∑ a : F, ∑ b : F, q1 a * q1 b * (if a + b - z i ≠ 0 then s else 1) :=
            fun i => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
              mul_nonneg (mul_nonneg (hq1_nn a) (hq1_nn b)) (by split_ifs <;> positivity)
          exact mul_le_mul (hcoord (z i₀)) ih (Finset.prod_nonneg fun i _ => hnn_term i)
            (le_trans (hnn_term i₀) (hcoord (z i₀)))
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hstep Finset.univ
    -- Exact algebraic identity: `s⁻¹ ^ t * ((1 - p2) + p2 * s) ^ n = exp(-n * binKLNat θ p2)`!
    have hexact : s⁻¹ ^ t * ((1 - p2) + p2 * s) ^ n = Real.exp (-(n : ℝ) * binKLNat θ p2) := by
      have h1p2 : 0 < 1 - p2 := by linarith
      have h1θ : 0 < 1 - θ := by linarith
      have h1ps : (1 - p2) + p2 * s = (1 - p2) / (1 - θ) := by
        dsimp [s]; field_simp [ne_of_gt hp2_0, ne_of_gt h1θ]; ring
      rw [h1ps]
      have hposL : 0 < s⁻¹ ^ t * ((1 - p2) / (1 - θ)) ^ n := by positivity
      rw [← Real.exp_log hposL]
      congr 1
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_inv]
      have hlog_s : Real.log s = Real.log (θ / p2) - Real.log ((1 - θ) / (1 - p2)) := by
        dsimp [s]
        have h1θ : 0 < 1 - θ := by linarith
        have h1p : 0 < 1 - p2 := by linarith
        rw [show θ * (1 - p2) / (p2 * (1 - θ)) = (θ / p2) / ((1 - θ) / (1 - p2)) by
          field_simp [ne_of_gt hp2_0, ne_of_gt h1θ, ne_of_gt h1p]]
        rw [Real.log_div (by positivity) (by positivity)]
      have hlog_inv : Real.log ((1 - p2) / (1 - θ)) = -Real.log ((1 - θ) / (1 - p2)) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_s, hlog_inv]
      unfold binKLNat
      have ht_eq : (t : ℝ) = (n : ℝ) * θ := by dsimp [θ]; field_simp [ne_of_gt hn_pos]
      rw [ht_eq]
      ring
    calc ∑ x : Fin n → F, ∑ y : Fin n → F,
          (if x + y - z ∈ hammingBall F n t then prodQ F n θ x * prodQ F n θ y else 0)
        ≤ s⁻¹ ^ t * ∑ x : Fin n → F, ∑ y : Fin n → F,
            prodQ F n θ x * prodQ F n θ y * s ^ hammingWt (x + y - z) := hsum_le
      _ = s⁻¹ ^ t * ∏ i : Fin n, ∑ a : F, ∑ b : F, q1 a * q1 b * (if a + b - z i ≠ 0 then s else 1) := by
            rw [hfact]
      _ ≤ s⁻¹ ^ t * ((1 - p2) + p2 * s) ^ n := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = Real.exp (-(n : ℝ) * binKLNat θ p2) := hexact
  exact hstep2.trans (mul_le_mul_of_nonneg_left hchernoff (by positivity))

/-- **Lemma 2(a) (`eq:qary-return`):** Uniform `q`-ary return probability bound on any compact
interval `[θ₁, θ₂] ⊂ (0, 1 - 1/q)`. -/
theorem uniform_qary_return_bound (F : Type*) [Field F] [Fintype F]
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂)
    (hθ₂ : θ₂ < 1 - 1 / (Fintype.card F : ℝ)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ t : ℕ,
      θ₁ ≤ (t : ℝ) / (n : ℝ) → (t : ℝ) / (n : ℝ) ≤ θ₂ →
      ∀ b ≥ 2, ∀ α : Fin b → Fˣ,
        returnProbQ F n t b α ≤ Real.exp (-c₀ * (n : ℝ)) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq1_pos : 0 < q - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2
    change 0 < (Fintype.card F : ℝ) - 1; linarith
  -- Uniform lower bound `δ₀` on `p₂ - θ = θ (1 - (q/(q-1)) θ)` over `[θ₁, θ₂]`
  let δ₀ : ℝ := θ₁ * (1 - (q / (q - 1)) * θ₂)
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀]
    have h1 : (q / (q - 1)) * θ₂ < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hq1_pos]
      have h := mul_lt_mul_of_pos_right hθ₂ hq_pos
      field_simp [ne_of_gt hq_pos] at h; linarith
    exact mul_pos hθ₁ (by linarith)
  -- Take `c₀ = δ₀^2 > 0`; then `binKLNat θ p₂ ≥ 2 δ₀^2 = 2 c₀`, and `(n + 1)^2 ≤ exp(c₀ n)` for large `n`!
  let c₀ : ℝ := δ₀ ^ 2
  have hc₀_pos : 0 < c₀ := sq_pos_of_pos hδ₀_pos
  have hev : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) ^ 2 ≤ Real.exp (c₀ * (n : ℝ)) := by
    have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 / Real.exp (c₀ * (n : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ 2 / Real.exp x) atTop (nhds 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have h2 : Tendsto (fun n : ℕ => (c₀ * (n : ℝ)) ^ 2 / Real.exp (c₀ * (n : ℝ))) atTop (nhds 0) :=
        h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc₀_pos)
      have h3 : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2) / Real.exp (c₀ * (n : ℝ))) atTop (nhds 0) := by
        have := h2.const_mul (c₀ ^ 2)⁻¹
        simp only [mul_zero] at this
        refine this.congr fun n => ?_
        have hc0 : c₀ ≠ 0 := ne_of_gt hc₀_pos
        field_simp [hc0]
      -- Compare `(n + 1)^2 ≤ 4 n^2` for `n ≥ 1`
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ (by simpa using h3.const_mul 4)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsq : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hsq (le_of_lt (Real.exp_pos _))
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    exact le_of_lt ((div_lt_one (Real.exp_pos _)).mp hn)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  refine ⟨c₀, hc₀_pos, max N₁ 1, fun n hn t hlo hhi b hb α => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht0 : 0 < t := by
    by_contra h0; push_neg at h0
    have : t = 0 := by omega
    subst this; simp at hlo; linarith
  have htn : t < n := by
    have h1q : 0 < 1 / q := by positivity
    have hθ_lt1 : (t : ℝ) / (n : ℝ) < 1 := lt_of_le_of_lt hhi (lt_trans hθ₂ (by linarith))
    rw [div_lt_one hn_pos] at hθ_lt1
    exact_mod_cast hθ_lt1
  refine returnProbQ_le_sup_shifted2 F n t b hb α (Real.exp (-c₀ * (n : ℝ))) fun z => ?_
  have hch := shiftedReturnProb2_le_chernoff F n t ht0 htn (lt_of_le_of_lt hhi hθ₂) z
  set θ := (t : ℝ) / (n : ℝ)
  set p2 := 2 * θ - (q / (q - 1)) * θ ^ 2
  have hθ_lt1 : θ < 1 := by dsimp [θ]; rw [div_lt_one hn_pos]; exact_mod_cast htn
  have hp2_diff : δ₀ ≤ p2 - θ := by
    have h1 : p2 - θ = θ * (1 - (q / (q - 1)) * θ) := by dsimp [p2]; ring
    rw [h1]
    have h2 : 1 - (q / (q - 1)) * θ₂ ≤ 1 - (q / (q - 1)) * θ := by
      have : 0 < q / (q - 1) := div_pos hq_pos hq1_pos; nlinarith
    have h3 : 0 < 1 - (q / (q - 1)) * θ₂ := by
      have : (q / (q - 1)) * θ₂ < 1 := by
        rw [div_mul_eq_mul_div, div_lt_one hq1_pos]
        have h := mul_lt_mul_of_pos_right hθ₂ hq_pos
        field_simp [ne_of_gt hq_pos] at h; linarith
      linarith
    exact mul_le_mul hlo h2 (le_of_lt h3) (le_of_lt (lt_of_lt_of_le hθ₁ hlo))
  have hp2_lt1 : p2 < 1 := by
    have hdiff2 : (1 - 1 / q) - p2 = (q / (q - 1)) * (θ - (q - 1) / q) ^ 2 := by
      dsimp [p2]; field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos]; ring
    have : 0 ≤ (q / (q - 1)) * (θ - (q - 1) / q) ^ 2 := mul_nonneg (div_nonneg (le_of_lt hq_pos) (le_of_lt hq1_pos)) (sq_nonneg _)
    have : 0 < 1 / q := by positivity
    linarith
  have hKL : 2 * c₀ ≤ binKLNat θ p2 := by
    have hpin := binKLNat_ge_two_sq (lt_of_lt_of_le hθ₁ hlo) hθ_lt1 (by linarith) hp2_lt1
    have hsq : c₀ ≤ (θ - p2) ^ 2 := by dsimp [c₀]; nlinarith
    linarith
  have hpoly := hN₁ n (le_trans (le_max_left _ _) hn)
  calc shiftedReturnProb2 F n t z
      ≤ ((n : ℝ) + 1) ^ 2 * Real.exp (-(n : ℝ) * binKLNat θ p2) := hch
    _ ≤ Real.exp (c₀ * (n : ℝ)) * Real.exp (-(n : ℝ) * (2 * c₀)) := by
        refine mul_le_mul hpoly (Real.exp_le_exp.mpr (by nlinarith)) (by positivity) (by positivity)
    _ = Real.exp (-c₀ * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

end QaryReturns

section BinaryRadialMonotonicity

/-- A function `f : 𝔽_2^n → ℝ` is *radial nonincreasing* if it is nonnegative and decreases with
Hamming weight (which automatically forces it to depend only on Hamming weight). -/
def IsRadialNoninc {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ (∀ x y, hammingWt x ≤ hammingWt y → f y ≤ f x)

/-- Convolution `(f * g)(x) = ∑_{y ∈ 𝔽_2^n} f(y) g(x + y)` on `𝔽_2^n`. -/
def binConv {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) (x : Fin n → ZMod 2) : ℝ :=
  ∑ y : Fin n → ZMod 2, f y * g (x + y)

lemma binConv_nonneg {n : ℕ} {f g : (Fin n → ZMod 2) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : Fin n → ZMod 2) :
    0 ≤ binConv f g x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hf y) (hg (x + y))

/-- Coordinate permutation invariance of `binConv` when `f, g` are radial. -/
lemma binConv_comp_perm {n : ℕ} {f g : (Fin n → ZMod 2) → ℝ}
    (hf : ∀ x y, hammingWt x ≤ hammingWt y → f y ≤ f x)
    (hg : ∀ x y, hammingWt x ≤ hammingWt y → g y ≤ g x)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) :
    binConv f g (x ∘ σ) = binConv f g x := by
  have hwt_perm : ∀ v : Fin n → ZMod 2, hammingWt (v ∘ σ) = hammingWt v := by
    intro v
    unfold hammingWt
    refine Finset.card_bij (fun i _ => σ i)
      (fun i hi => by simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi)
      (fun _ _ _ _ h => σ.injective h)
      (fun j hj => ⟨σ.symm j, by simp only [mem_filter, mem_univ, true_and] at hj ⊢; simpa using hj, by simp⟩)
  have hf_eq : ∀ v, f (v ∘ σ) = f v := fun v =>
    le_antisymm (hf _ _ (le_of_eq (hwt_perm v).symm)) (hf _ _ (le_of_eq (hwt_perm v)))
  have hg_eq : ∀ v, g (v ∘ σ) = g v := fun v =>
    le_antisymm (hg _ _ (le_of_eq (hwt_perm v).symm)) (hg _ _ (le_of_eq (hwt_perm v)))
  unfold binConv
  let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := Equiv.arrowCongr σ (Equiv.refl (ZMod 2))
  rw [← Equiv.sum_comp e.symm]
  refine sum_congr rfl fun y _ => ?_
  have he : e.symm y = y ∘ σ := rfl
  have hadd : x ∘ σ + y ∘ σ = (x + y) ∘ σ := rfl
  rw [he, hadd, hf_eq, hg_eq]

/-- Flipping a `0` coordinate to `1` decreases `binConv f g` when `f, g` are radial nonincreasing. -/
lemma binConv_flip_one_le {n : ℕ} {f g : (Fin n → ZMod 2) → ℝ}
    (hf : IsRadialNoninc f) (hg : IsRadialNoninc g)
    (x : Fin n → ZMod 2) (i : Fin n) (hxi : x i = 0) :
    binConv f g (x + Pi.single i 1) ≤ binConv f g x := by
  let ei : Fin n → ZMod 2 := Pi.single i 1
  have hz2_add11 : ∀ a : ZMod 2, a + 1 + 1 = a := fun a => by fin_cases a <;> rfl
  have hz2_ne0 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := fun a h => by
    fin_cases a
    · exact absurd rfl h
    · rfl
  have hei2 : ∀ y : Fin n → ZMod 2, y + ei + ei = y := by
    intro y; funext j
    by_cases hji : j = i
    · subst hji; simp only [Pi.add_apply, ei, Pi.single_eq_same]; exact hz2_add11 (y j)
    · simp [ei, hji]
  -- Pair `y` with `y i = 0` and `y + ei`!
  have hsplit : ∀ h : (Fin n → ZMod 2) → ℝ,
      ∑ y : Fin n → ZMod 2, h y =
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → ZMod 2 => y i = 0), (h y + h (y + ei)) := by
    intro h
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin n → ZMod 2 => y i = 0),
      Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_bij (fun y _ => y + ei) ?_ ?_ ?_ (fun y _ => by rw [hei2])
    · intro y hy
      have hne : y i ≠ 0 := (mem_filter.mp hy).2
      have h1 : y i = 1 := hz2_ne0 (y i) hne
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [Pi.add_apply, ei, Pi.single_eq_same, h1]; decide
    · intro y₁ _ y₂ _ heq
      have := congrArg (· + ei) heq
      simpa [hei2] using this
    · intro y hy
      refine ⟨y + ei, mem_filter.mpr ⟨mem_univ _, ?_⟩, hei2 y⟩
      have h0 : y i = 0 := (mem_filter.mp hy).2
      simp [ei, h0]
  unfold binConv
  rw [hsplit (fun y => f y * g (x + y)), hsplit (fun y => f y * g (x + ei + y))]
  refine Finset.sum_le_sum fun y hy => ?_
  have hyi : y i = 0 := (mem_filter.mp hy).2
  have hxyi : (x + y) i = 0 := by simp [hxi, hyi]
  have hwt_inc : ∀ v : Fin n → ZMod 2, v i = 0 → hammingWt v ≤ hammingWt (v + ei) := by
    intro v hv
    unfold hammingWt
    refine card_le_card fun j hj => ?_
    have hjne : v j ≠ 0 := by
      simp only [mem_filter, mem_univ, true_and] at hj; exact hj
    have hji : j ≠ i := fun h => hjne (h ▸ hv)
    simp only [mem_filter, mem_univ, true_and]
    simpa [ei, hji] using hjne
  have hf_le : f (y + ei) ≤ f y := hf.2 _ _ (hwt_inc y hyi)
  have hg_le : g (x + y + ei) ≤ g (x + y) := hg.2 _ _ (hwt_inc (x + y) hxyi)
  have heq1 : x + ei + y = x + y + ei := by abel
  have heq2 : x + ei + (y + ei) = x + y := by rw [show x + ei + (y + ei) = x + y + ei + ei by abel, hei2]
  have heq3 : x + (y + ei) = x + y + ei := by abel
  rw [heq1, heq2, heq3]
  nlinarith

/-- **Closure of radial nonincreasing functions under binary convolution.** -/
theorem binConv_isRadialNoninc {n : ℕ} {f g : (Fin n → ZMod 2) → ℝ}
    (hf : IsRadialNoninc f) (hg : IsRadialNoninc g) :
    IsRadialNoninc (binConv f g) := by
  refine ⟨binConv_nonneg hf.1 hg.1, fun x y hxy => ?_⟩
  -- Permute coordinates so `supp x ⊆ supp y`, then flip `0 → 1` one coordinate at a time!
  -- First, any two vectors of equal weight are related by a permutation of `Fin n`.
  -- More directly: since `wt x ≤ wt y`, there is a permutation `σ` such that `∀ i, x (σ i) ≠ 0 → y i ≠ 0`!
  let Sx := Finset.univ.filter (fun i : Fin n => x i ≠ 0)
  let Sy := Finset.univ.filter (fun i : Fin n => y i ≠ 0)
  have hcard : Sx.card ≤ Sy.card := by
    have h1 : Sx.card = hammingWt x := by unfold hammingWt; congr 1; ext i; simp [Sx]
    have h2 : Sy.card = hammingWt y := by unfold hammingWt; congr 1; ext i; simp [Sy]
    omega
  -- Build a subset `T ⊆ Sy` of size `Sx.card`, then a permutation `σ` mapping `T` onto `Sx`!
  obtain ⟨T, hTSy, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hcomp_card : (Finset.univ \ T).card = (Finset.univ \ Sx).card := by
    simp [Finset.card_sdiff, hTcard]
  obtain ⟨e1⟩ := Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe, hTcard] : Fintype.card ↥T = Fintype.card ↥Sx)
  obtain ⟨e2⟩ := Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe, hcomp_card] : Fintype.card ↥(Finset.univ \ T) = Fintype.card ↥(Finset.univ \ Sx))
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i => if hi : i ∈ T then (e1 ⟨i, hi⟩).1 else (e2 ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩).1
      invFun := fun j => if hj : j ∈ Sx then (e1.symm ⟨j, hj⟩).1 else (e2.symm ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩).1
      left_inv := fun i => by
        dsimp only
        by_cases hi : i ∈ T
        · simp only [hi, ↓reduceDIte, (e1 ⟨i, hi⟩).2, Subtype.eta, Equiv.symm_apply_apply]
        · have hnot : (e2 ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩).1 ∉ Sx :=
            (mem_sdiff.mp (e2 ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩).2).2
          simp only [hi, ↓reduceDIte, hnot, Subtype.eta, Equiv.symm_apply_apply]
      right_inv := fun j => by
        dsimp only
        by_cases hj : j ∈ Sx
        · simp only [hj, ↓reduceDIte, (e1.symm ⟨j, hj⟩).2, Subtype.eta, Equiv.apply_symm_apply]
        · have hnot : (e2.symm ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩).1 ∉ T :=
            (mem_sdiff.mp (e2.symm ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩).2).2
          simp only [hj, ↓reduceDIte, hnot, Subtype.eta, Equiv.apply_symm_apply] }
  rw [← binConv_comp_perm hf.2 hg.2 σ x]
  set x' := x ∘ σ
  have hsupp : ∀ i : Fin n, x' i ≠ 0 → y i ≠ 0 := by
    intro i hi
    have hmem : σ i ∈ Sx := mem_filter.mpr ⟨mem_univ _, hi⟩
    have hiT : i ∈ T := by
      by_contra hnot
      have h1 : σ i = (e2 ⟨i, mem_sdiff.mpr ⟨mem_univ _, hnot⟩⟩).1 := by simp [σ, hnot]
      have h2 := (mem_sdiff.mp (e2 ⟨i, mem_sdiff.mpr ⟨mem_univ _, hnot⟩⟩).2).2
      exact h2 (h1 ▸ hmem)
    exact (mem_filter.mp (hTSy hiT)).2
  -- Now `y = x' + ∑_{i ∈ D} Pi.single i 1` where `D = {i | x' i = 0 ∧ y i ≠ 0}`!
  have hz2_ne0 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := fun a h => by
    fin_cases a
    · exact absurd rfl h
    · rfl
  let D := Finset.univ.filter (fun i : Fin n => x' i = 0 ∧ y i ≠ 0)
  have hy_eq : y = x' + ∑ i ∈ D, (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) := by
    funext i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.single_apply]
    by_cases hxi : x' i = 0
    · by_cases hyi : y i = 0
      · have hnot : i ∉ D := by simp [D, hyi]
        rw [Finset.sum_eq_zero (fun j hj => by rw [if_neg]; intro h; exact hnot (h ▸ hj))]
        simp [hxi, hyi]
      · have hmem : i ∈ D := mem_filter.mpr ⟨mem_univ _, hxi, hyi⟩
        rw [Finset.sum_eq_single i (fun j _ hji => if_neg hji.symm) (fun h => absurd hmem h)]
        have hy1 : y i = 1 := hz2_ne0 (y i) hyi
        simp [hxi, hy1]
    · have hyi : y i ≠ 0 := hsupp i hxi
      have hnot : i ∉ D := by simp [D, hxi]
      rw [Finset.sum_eq_zero (fun j hj => by rw [if_neg]; intro h; exact hnot (h ▸ hj))]
      have hx1 : x' i = 1 := hz2_ne0 (x' i) hxi
      have hy1 : y i = 1 := hz2_ne0 (y i) hyi
      simp [hx1, hy1]
  rw [hy_eq]
  have hflip_set : ∀ S : Finset (Fin n), (∀ i ∈ S, x' i = 0) →
      binConv f g (x' + ∑ i ∈ S, (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2)) ≤ binConv f g x' := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a T haT ih =>
      intro hS
      rw [Finset.sum_insert haT, show x' + (Pi.single a 1 + ∑ i ∈ T, Pi.single i 1) =
          (x' + ∑ i ∈ T, Pi.single i 1) + Pi.single a 1 by abel]
      have ha0 : (x' + ∑ i ∈ T, (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2)) a = 0 := by
        simp only [Pi.add_apply, Finset.sum_apply, Pi.single_apply, hS a (mem_insert_self a T), zero_add]
        exact Finset.sum_eq_zero fun j hj => if_neg (fun (h : a = j) => haT (h ▸ hj))
      exact (binConv_flip_one_le hf hg _ a ha0).trans (ih fun i hi => hS i (mem_insert_of_mem hi))
  exact hflip_set D (fun i hi => (mem_filter.mp hi).2.1)

/-- Binary `b`-fold return probability `P_b = Pr[∑_{i=1}^b U_i ∈ K]`. -/
noncomputable def binReturnProb (n t b : ℕ) : ℝ :=
  returnProbQ (ZMod 2) n t b (fun _ => 1)

/-- Binary shifted `b`-fold return probability `Pr[∑_{i=1}^b U_i ∈ z + K]`. -/
noncomputable def binShiftedReturnProb (n t b : ℕ) (z : Fin n → ZMod 2) : ℝ :=
  ((Finset.univ.filter (fun U : Fin b → ↥(hammingBall (ZMod 2) n t) =>
      (∑ i : Fin b, (U i).1) + z ∈ hammingBall (ZMod 2) n t)).card : ℝ) /
    ((hammingBall (ZMod 2) n t).card : ℝ) ^ b

/-- **Lemma 2(b) (`eq:binary-mono`):** Binary radial monotonicity:
`Pr[∑_{i=1}^b U_i ∈ z + K] ≤ P_b`, `P_{b+1} ≤ P_b`, and `P_b ≥ a`. -/
theorem binary_radial_monotonicity (n t : ℕ) :
    (∀ b z, binShiftedReturnProb n t b z ≤ binReturnProb n t b) ∧
    (∀ b, binReturnProb n t (b + 1) ≤ binReturnProb n t b) ∧
    (∀ b, ((hammingBall (ZMod 2) n t).card : ℝ) / (2 : ℝ) ^ n ≤ binReturnProb n t b) := by
  let K := hammingBall (ZMod 2) n t
  have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast card_hammingBall_pos (F := ZMod 2) n t
  let uK : (Fin n → ZMod 2) → ℝ := fun x => if x ∈ K then 1 / (K.card : ℝ) else 0
  let indK : (Fin n → ZMod 2) → ℝ := fun x => if x ∈ K then 1 else 0
  have huK_rad : IsRadialNoninc uK := by
    refine ⟨fun x => by dsimp [uK]; split_ifs <;> positivity, fun x y hxy => ?_⟩
    dsimp [uK]
    by_cases hy : y ∈ K
    · have hx : x ∈ K := by
        simp only [K, hammingBall, mem_filter, mem_univ, true_and] at hy ⊢; omega
      simp [hx, hy]
    · simp only [hy, ↓reduceIte]; split_ifs <;> positivity
  have hindK_rad : IsRadialNoninc indK := by
    refine ⟨fun x => by dsimp [indK]; split_ifs <;> positivity, fun x y hxy => ?_⟩
    dsimp [indK]
    by_cases hy : y ∈ K
    · have hx : x ∈ K := by
        simp only [K, hammingBall, mem_filter, mem_univ, true_and] at hy ⊢; omega
      simp [hx, hy]
    · simp only [hy, ↓reduceIte]; split_ifs <;> positivity
  -- Define `f_b(z) = binShiftedReturnProb n t b z` and show `f_0 = indK`, `f_{b+1} = binConv uK f_b`!
  have hconv_step : ∀ b z, binShiftedReturnProb n t (b + 1) z = binConv uK (binShiftedReturnProb n t b) z := by
    intro b z
    conv_lhs => unfold binShiftedReturnProb
    unfold binConv uK
    have hsplit : (Finset.univ.filter (fun U : Fin (b + 1) → ↥K => (∑ i, (U i).1) + z ∈ K)).card =
        ∑ y ∈ K, (Finset.univ.filter (fun V : Fin b → ↥K => (∑ i, (V i).1) + (z + y) ∈ K)).card := by
      let e : (Fin (b + 1) → ↥K) ≃ ↥K × (Fin b → ↥K) :=
        { toFun := fun U => (U 0, fun i => U i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun U => by funext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨a, V⟩ => by ext <;> simp }
      rw [Finset.card_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      rw [← Finset.sum_attach K]
      refine sum_congr rfl fun y _ => ?_
      rw [Finset.card_filter]
      refine sum_congr rfl fun V _ => ?_
      have hsum : (∑ i : Fin (b + 1), (e.symm (y, V) i).1) + z = (∑ i : Fin b, (V i).1) + (z + y.1) := by
        rw [Fin.sum_univ_succ]; simp [e]; abel
      rw [hsum]
    rw [hsplit, Nat.cast_sum, pow_succ, ← div_div, Finset.sum_div]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin n → ZMod 2 => y ∈ K)]
    have h0 : ∑ y ∈ Finset.univ.filter (fun y : Fin n → ZMod 2 => ¬ y ∈ K),
        (if y ∈ K then 1 / (K.card : ℝ) else 0) * binShiftedReturnProb n t b (z + y) = 0 :=
      sum_eq_zero fun y hy => by simp [(mem_filter.mp hy).2]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_div]
    refine sum_congr rfl fun y hy => ?_
    simp only [hy, ↓reduceIte]
    unfold binShiftedReturnProb; dsimp [K]; ring
  have hrad : ∀ b, IsRadialNoninc (binShiftedReturnProb n t b) := by
    intro b
    induction b with
    | zero =>
      have h0 : binShiftedReturnProb n t 0 = indK := by
        funext z
        unfold binShiftedReturnProb indK
        simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, pow_zero, div_one]
        dsimp [K]
        by_cases hz : z ∈ hammingBall (ZMod 2) n t
        · simp [hz]
        · simp [hz]
      rw [h0]; exact hindK_rad
    | succ b ih =>
      have hstep : binShiftedReturnProb n t (b + 1) = binConv uK (binShiftedReturnProb n t b) :=
        funext (hconv_step b)
      rw [hstep]
      exact binConv_isRadialNoninc huK_rad ih
  have hzero_eq : ∀ b, binShiftedReturnProb n t b 0 = binReturnProb n t b := by
    intro b; unfold binShiftedReturnProb binReturnProb returnProbQ; simp
  have h1 : ∀ b z, binShiftedReturnProb n t b z ≤ binReturnProb n t b := by
    intro b z
    rw [← hzero_eq b]
    exact (hrad b).2 0 z (by simp [hammingWt_zero])
  have h2 : ∀ b, binReturnProb n t (b + 1) ≤ binReturnProb n t b := by
    intro b
    rw [← hzero_eq (b + 1), hconv_step b 0]
    unfold binConv uK
    calc ∑ y : Fin n → ZMod 2, (if y ∈ K then 1 / (K.card : ℝ) else 0) * binShiftedReturnProb n t b (0 + y)
        ≤ ∑ y : Fin n → ZMod 2, (if y ∈ K then 1 / (K.card : ℝ) else 0) * binReturnProb n t b := by
          refine sum_le_sum fun y _ => ?_
          split_ifs
          · exact mul_le_mul_of_nonneg_left (h1 b (0 + y)) (by positivity)
          · simp
      _ = binReturnProb n t b := by
          rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
          field_simp [ne_of_gt hK_pos]
  have h3 : ∀ b, (K.card : ℝ) / (2 : ℝ) ^ n ≤ binReturnProb n t b := by
    intro b
    -- Average `binShiftedReturnProb n t b z` over all `z : Fin n → ZMod 2` equals `|K| / 2^n`!
    have havg : (∑ z : Fin n → ZMod 2, binShiftedReturnProb n t b z) = (K.card : ℝ) := by
      unfold binShiftedReturnProb
      rw [← Finset.sum_div]
      have hsum_z : ∑ z : Fin n → ZMod 2,
          ((Finset.univ.filter (fun U : Fin b → ↥K => (∑ i, (U i).1) + z ∈ K)).card : ℝ) =
          (K.card : ℝ) ^ b * (K.card : ℝ) := by
        simp_rw [Finset.card_filter, Nat.cast_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ U : Fin b → ↥K,
            ∑ z : Fin n → ZMod 2, ((if (∑ i, (U i).1) + z ∈ K then 1 else 0 : ℕ) : ℝ) = (K.card : ℝ) := by
          intro U
          let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := Equiv.addLeft (∑ i, (U i).1)
          have hinv : ∀ z : Fin n → ZMod 2, (∑ i, (U i).1) + e z = z := by
            intro z; funext r
            have h2 : ∀ a b : ZMod 2, a + (a + b) = b := fun a b => by fin_cases a <;> fin_cases b <;> rfl
            exact h2 ((∑ i, (U i).1) r) (z r)
          rw [← Equiv.sum_comp e]
          simp_rw [hinv, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl (fun U _ => hinner U), Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        push_cast; rfl
      rw [hsum_z]
      change ((K.card : ℝ) ^ b * (K.card : ℝ)) / (K.card : ℝ) ^ b = (K.card : ℝ)
      field_simp [ne_of_gt hK_pos]
    have hle : (∑ z : Fin n → ZMod 2, binShiftedReturnProb n t b z) ≤ (2 : ℝ) ^ n * binReturnProb n t b := by
      calc ∑ z : Fin n → ZMod 2, binShiftedReturnProb n t b z
          ≤ ∑ _z : Fin n → ZMod 2, binReturnProb n t b := sum_le_sum fun z _ => h1 b z
        _ = (2 : ℝ) ^ n * binReturnProb n t b := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, ZMod.card]
            push_cast; rfl
    rw [havg] at hle
    rwa [div_le_iff₀' (by positivity)]
  exact ⟨h1, h2, h3⟩

/-- Exponent function `F(x) = 2.17 H_e(x) - H_e(3x/2) - (3x/2) ln 3 - 0.17 ln 2` from Lemma 2(b). -/
noncomputable def shortReturnF (x : ℝ) : ℝ :=
  2.17 * binEntNat x - binEntNat (3 * x / 2) - (3 * x / 2) * Real.log 3 - 0.17 * Real.log 2

/-- **Lemma 2(b) endpoint certificate (`App. B`):** `F(1/10) > 0`, verified in exact rational
arithmetic via `e^{2000 F(1/10)} > 1`. -/
lemma shortReturnF_at_one_tenth_pos : 0 < shortReturnF (1 / 10) := by
  -- Multiply by 2000: `2000 F(1/10) = ln (10^434 * (10/9)^3906 * (3/20)^300 * (17/20)^1700 / (3^300 * 2^340))`!
  -- Actually even simpler: `10^434 * (10/9)^3906 * (3/20)^300 * (17/20)^1700 / (3^300 * 2^340) > 1`
  -- simplifies to `10^4340 * 17^1700 > 9^3906 * 20^2000 * 2^340`? Let's check:
  -- `2000 * 2.17 = 4340`. `4340 * (1/10) = 434`, `4340 * (9/10) = 3906`.
  -- `2000 * (3/20) = 300`, `2000 * (17/20) = 1700`. `2000 * 0.17 = 340`.
  -- So `e^{2000 F(1/10)} = (10)^434 * (10/9)^3906 * (3/20)^300 * (17/20)^1700 / (3^300 * 2^340)`.
  -- Cancel `3^300`! `(10)^434 * 10^3906 * 17^1700 / (9^3906 * 20^2000 * 2^340)`
  -- `= 10^4340 * 17^1700 / (9^3906 * 20^2000 * 2^340)`.
  -- Cancel `10^2000`: `10^2340 * 17^1700 / (9^3906 * 2^2340) = 5^2340 * 17^1700 / 9^3906`!
  -- WHOA! `5^2340 * 17^1700 > 9^3906`! And `gcd(2340, 1700, 3906) = 2`, so `5^1170 * 17^850 > 9^1953`!
  -- Even better: `norm_num` can verify `9^1953 < 5^1170 * 17^850` in milliseconds!
  -- Directly show `1000 * shortReturnF (1 / 10) = 1170 * log 5 + 850 * log 17 - 3906 * log 3 > 0`!
  suffices h : 0 < 1000 * shortReturnF (1 / 10) by linarith
  have hF_eq : 1000 * shortReturnF (1 / 10) = 1170 * Real.log 5 + 850 * Real.log 17 - 3906 * Real.log 3 := by
    unfold shortReturnF binEntNat
    have h1 : (1 - (1 / 10 : ℝ)) = 9 / 10 := by norm_num
    have h2 : (3 * (1 / 10 : ℝ) / 2) = 3 / 20 := by norm_num
    rw [h2, show (1 - (3 / 20 : ℝ)) = 17 / 20 by norm_num, h1]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num)]
    have h10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h20 : Real.log (20 : ℝ) = 2 * Real.log 2 + Real.log 5 := by
      have : (20 : ℝ) = 2 ^ 2 * 5 := by norm_num
      rw [this, Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; rfl
    have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; push_cast; rfl
    rw [h10, h20, h9]; ring
  have hlog3 : 12 * Real.log 3 - 19 * Real.log 2 ≤ 7153 / 524288 := by
    have h1 : Real.log ((531441 : ℝ) / 524288) ≤ 7153 / 524288 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 531441 / 524288 by norm_num)
      linarith
    have h2 : Real.log ((531441 : ℝ) / 524288) = 12 * Real.log 3 - 19 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (531441 : ℝ) = 3 ^ 12 by norm_num, show (524288 : ℝ) = 2 ^ 19 by norm_num,
        Real.log_pow, Real.log_pow]; push_cast; ring
    linarith
  have hlog5 : 7 * Real.log 2 - 3 * Real.log 5 ≤ 3 / 253 + 3 / 250 := by
    have h1 : Real.log ((256 : ℝ) / 253) ≤ 3 / 253 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 256 / 253 by norm_num); linarith
    have h2 : Real.log ((253 : ℝ) / 250) ≤ 3 / 250 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 253 / 250 by norm_num); linarith
    have h3 : Real.log ((256 : ℝ) / 253) + Real.log ((253 : ℝ) / 250) = 7 * Real.log 2 - 3 * Real.log 5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num),
        show (256 : ℝ) / 253 * (253 / 250) = 128 / 125 by norm_num,
        Real.log_div (by norm_num) (by norm_num),
        show (128 : ℝ) = 2 ^ 7 by norm_num, show (125 : ℝ) = 5 ^ 3 by norm_num,
        Real.log_pow, Real.log_pow]; push_cast; ring
    linarith
  have hlog17 : 1 / 289 ≤ 2 * Real.log 17 - 5 * Real.log 2 - 2 * Real.log 3 := by
    have h1 : Real.log ((288 : ℝ) / 289) ≤ -(1 / 289) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 288 / 289 by norm_num); linarith
    have h2 : Real.log ((288 : ℝ) / 289) = 5 * Real.log 2 + 2 * Real.log 3 - 2 * Real.log 17 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (288 : ℝ) = 2 ^ 5 * 3 ^ 2 by norm_num, show (289 : ℝ) = 17 ^ 2 by norm_num,
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring
    linarith
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  linarith

/-- **Lemma 2(b) analytic core:** `F(x) ≥ 0` for all `x ∈ [0.1, 1/2]`. -/
theorem shortReturnF_nonneg {x : ℝ} (hx0 : 1 / 10 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ shortReturnF x := by
  -- `F(1/2) = 0`, `F'(x) = 2.17 ln((1-x)/x) - (3/2) ln((2-3x)/(3x)) - (3/2) ln 3`, `F'(1/2) = 0`,
  -- `F''(x) = 2 (-0.67 + 1.755 x) / (x (1 - x) (2 - 3x))`, changing sign at `x_* = 0.67 / 1.755 ∈ (0.1, 0.5)`.
  let F' : ℝ → ℝ := fun t => 2.17 * Real.log ((1 - t) / t) - (3 / 2) * Real.log ((2 - 3 * t) / t)
  have hF_half : shortReturnF (1 / 2) = 0 := by
    unfold shortReturnF binEntNat
    have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    have h2 : (3 * (1 / 2 : ℝ) / 2) = 3 / 4 := by norm_num
    rw [h2, show (1 - (3 / 4 : ℝ)) = 1 / 4 by norm_num, h1]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; push_cast; rfl
    rw [h4]; ring
  have hF'_half : F' (1 / 2) = 0 := by
    dsimp [F']; norm_num
  have hderiv1 : ∀ t ∈ Set.Ioo (0 : ℝ) (2 / 3), HasDerivAt shortReturnF (F' t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h3t : 0 < 3 * t / 2 := by linarith
    have h23t : 0 < 1 - 3 * t / 2 := by linarith [ht.2]
    have hH : ∀ u : ℝ, 0 < u → u < 1 → HasDerivAt binEntNat (Real.log ((1 - u) / u)) u := by
      intro u hu0 hu1
      unfold binEntNat
      have h1 : HasDerivAt (fun s => -s * Real.log s) (-Real.log u - 1) u := by
        have := (hasDerivAt_id u).neg.mul (Real.hasDerivAt_log (ne_of_gt hu0))
        convert this using 1
        · ext s; simp
        · simp only [Pi.neg_apply, id_eq]; field_simp [ne_of_gt hu0]; ring
      have h2 : HasDerivAt (fun s => (1 - s) * Real.log (1 - s)) (-Real.log (1 - u) - 1) u := by
        have hs : HasDerivAt (fun s => 1 - s) (-1) u := by
          have := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
          rw [zero_sub] at this; exact this
        have := hs.mul (hs.log (by linarith))
        convert this using 1; field_simp [show 1 - u ≠ 0 by linarith]; ring
      have hsub := h1.sub h2
      convert hsub using 1
      rw [Real.log_div (by linarith) (ne_of_gt hu0)]; ring
    have hA := (hH t ht0 (by linarith)).const_mul 2.17
    have hB : HasDerivAt (fun s => binEntNat (3 * s / 2))
        (Real.log ((1 - 3 * t / 2) / (3 * t / 2)) * (3 / 2)) t := by
      have hlin : HasDerivAt (fun s => 3 * s / 2) (3 / 2) t := by
        have := (hasDerivAt_id t).const_mul (3 / 2 : ℝ)
        convert this using 1
        · ext s; simp; ring
        · ring
      exact (hH (3 * t / 2) h3t (by linarith [ht.2])).comp t hlin
    have hC : HasDerivAt (fun s => (3 * s / 2) * Real.log 3) ((3 / 2) * Real.log 3) t := by
      have := (hasDerivAt_id t).const_mul ((3 / 2) * Real.log 3)
      convert this using 1
      · ext s; simp; ring
      · ring
    have htot := ((hA.sub hB).sub hC).sub (hasDerivAt_const t (0.17 * Real.log 2))
    convert htot using 1
    · ext s; rfl
    · have hlog_comb : Real.log ((1 - 3 * t / 2) / (3 * t / 2)) + Real.log 3 = Real.log ((2 - 3 * t) / t) := by
        rw [← Real.log_mul (by positivity) (by norm_num)]
        congr 1; field_simp [ne_of_gt ht0]
      change 2.17 * Real.log ((1 - t) / t) - 3 / 2 * Real.log ((2 - 3 * t) / t) = _
      linarith
  have hderiv2 : ∀ t ∈ Set.Ioo (0 : ℝ) (2 / 3),
      HasDerivAt F' (2 * (-0.67 + 1.755 * t) / (t * (1 - t) * (2 - 3 * t))) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h23 : 0 < 2 - 3 * t := by linarith [ht.2]
    have h1 : HasDerivAt (fun s => 2.17 * Real.log ((1 - s) / s)) (2.17 * (-1 / (t * (1 - t)))) t := by
      have hs : HasDerivAt (fun s => Real.log (1 - s) - Real.log s) ((-1) / (1 - t) - t⁻¹) t := by
        have hsub : HasDerivAt (fun s => 1 - s) (-1) t := by
          have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
          rw [zero_sub] at this; exact this
        exact (hsub.log (ne_of_gt ht1)).sub (Real.hasDerivAt_log (ne_of_gt ht0))
      have heq : (fun s => 2.17 * Real.log ((1 - s) / s)) =ᶠ[nhds t]
          (fun s => 2.17 * (Real.log (1 - s) - Real.log s)) := by
        filter_upwards [IsOpen.mem_nhds (isOpen_Ioo (a := (0 : ℝ)) (b := 1)) ⟨ht0, by linarith [ht.2]⟩] with s hs
        rw [Real.log_div (by linarith [hs.2]) (ne_of_gt hs.1)]
      have hmul := (hs.const_mul 2.17).congr_of_eventuallyEq heq
      convert hmul using 1; field_simp [ne_of_gt ht0, ne_of_gt ht1]; ring
    have h2 : HasDerivAt (fun s => (3 / 2) * Real.log ((2 - 3 * s) / s))
        ((3 / 2) * (-2 / (t * (2 - 3 * t)))) t := by
      have hs : HasDerivAt (fun s => Real.log (2 - 3 * s) - Real.log s) ((-3) / (2 - 3 * t) - t⁻¹) t := by
        have hsub : HasDerivAt (fun s => 2 - 3 * s) (-3) t := by
          have := (hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_id t).const_mul 3)
          rw [mul_one, zero_sub] at this; exact this
        exact (hsub.log (ne_of_gt h23)).sub (Real.hasDerivAt_log (ne_of_gt ht0))
      have heq : (fun s => (3 / 2) * Real.log ((2 - 3 * s) / s)) =ᶠ[nhds t]
          (fun s => (3 / 2) * (Real.log (2 - 3 * s) - Real.log s)) := by
        filter_upwards [IsOpen.mem_nhds (isOpen_Ioo (a := (0 : ℝ)) (b := 2 / 3)) ht] with s hs
        rw [Real.log_div (by linarith [hs.2]) (ne_of_gt hs.1)]
      have hmul := (hs.const_mul (3 / 2)).congr_of_eventuallyEq heq
      convert hmul using 1; field_simp [ne_of_gt ht0, ne_of_gt h23]; ring
    have hsub := h1.sub h2
    convert hsub using 1
    have hden : t * (1 - t) * (2 - 3 * t) ≠ 0 := by positivity
    rw [div_eq_iff hden, sub_mul]
    have ht0' : t ≠ 0 := ne_of_gt ht0
    have ht1' : 1 - t ≠ 0 := ne_of_gt ht1
    have h23' : 2 - 3 * t ≠ 0 := ne_of_gt h23
    have h1eq : 2.17 * (-1 / (t * (1 - t))) * (t * (1 - t) * (2 - 3 * t)) = -2.17 * (2 - 3 * t) := by
      field_simp
    have h2eq : 3 / 2 * (-2 / (t * (2 - 3 * t))) * (t * (1 - t) * (2 - 3 * t)) = -3 * (1 - t) := by
      field_simp
    rw [h1eq, h2eq]; ring
  let xstar : ℝ := 0.67 / 1.755
  have hxstar0 : 0 < xstar := by dsimp [xstar]; norm_num
  have hxstar_gt : 1 / 10 < xstar := by dsimp [xstar]; norm_num
  have hxstar_lt : xstar < 1 / 2 := by dsimp [xstar]; norm_num
  -- On `[xstar, 1/2]`: `F'' ≥ 0`, so `F'` is increasing to `F'(1/2) = 0`, hence `F' ≤ 0`, so `F` is decreasing to `F(1/2) = 0`, hence `F ≥ 0`!
  have hF_right : ∀ t ∈ Set.Icc xstar (1 / 2), 0 ≤ shortReturnF t := by
    intro t ht
    have hF'_nonpos : ∀ u ∈ Set.Icc xstar (1 / 2), F' u ≤ 0 := by
      intro u hu
      rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
      · rw [hF'_half]
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F'
          (fun s => 2 * (-0.67 + 1.755 * s) / (s * (1 - s) * (2 - 3 * s))) hu_lt
          (fun s hs => (hderiv2 s ⟨lt_of_lt_of_le (lt_of_lt_of_le hxstar0 hu.1) hs.1, by linarith [hs.2]⟩).continuousAt.continuousWithinAt)
          (fun s hs => hderiv2 s ⟨lt_trans (lt_of_lt_of_le hxstar0 hu.1) hs.1, by linarith [hs.2]⟩)
        have hc0 : 0 < c := lt_trans (lt_of_lt_of_le hxstar0 hu.1) hc.1
        have hc1 : 0 < 1 - c := by linarith [hc.2]
        have hc2 : 0 < 2 - 3 * c := by linarith [hc.2]
        have hnum : 0 ≤ -0.67 + 1.755 * c := by
          have : 0.67 / 1.755 < c := lt_of_le_of_lt hu.1 hc.1
          linarith
        have hge0 : 0 ≤ 2 * (-0.67 + 1.755 * c) / (c * (1 - c) * (2 - 3 * c)) := by positivity
        rw [hslope, hF'_half, zero_sub, div_nonneg_iff] at hge0
        rcases hge0 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · rw [hF_half]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope shortReturnF F' ht_lt
        (fun s hs => (hderiv1 s ⟨lt_of_lt_of_le (lt_of_lt_of_le hxstar0 ht.1) hs.1, by linarith [hs.2]⟩).continuousAt.continuousWithinAt)
        (fun s hs => hderiv1 s ⟨lt_trans (lt_of_lt_of_le hxstar0 ht.1) hs.1, by linarith [hs.2]⟩)
      have hle0 := hF'_nonpos c ⟨le_trans ht.1 (le_of_lt hc.1), le_of_lt hc.2⟩
      rw [hslope, hF_half, zero_sub, div_nonpos_iff] at hle0
      rcases hle0 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  by_cases hxt : xstar ≤ x
  · exact hF_right x ⟨hxt, hx1⟩
  · -- On `[1/10, xstar]`: `F'' ≤ 0`, so `F` is concave on `[1/10, xstar]`, hence `F(x) ≥ min(F(1/10), F(xstar)) ≥ 0`!
    have hx_le : x ≤ xstar := le_of_not_ge hxt
    have hF_star : 0 ≤ shortReturnF xstar := hF_right xstar ⟨le_rfl, le_of_lt hxstar_lt⟩
    have hF_left : 0 ≤ shortReturnF (1 / 10) := le_of_lt shortReturnF_at_one_tenth_pos
    have hconc : ConcaveOn ℝ (Set.Icc (1 / 10 : ℝ) xstar) shortReturnF := by
      refine concaveOn_of_deriv2_nonpos (convex_Icc (1 / 10 : ℝ) xstar)
        (fun s hs => (hderiv1 s ⟨by linarith [hs.1], lt_trans (lt_of_le_of_lt hs.2 hxstar_lt) (by norm_num)⟩).continuousAt.continuousWithinAt)
        (fun s hs => (hderiv1 s ⟨by linarith [(interior_subset hs).1], lt_trans (lt_of_le_of_lt (interior_subset hs).2 hxstar_lt) (by norm_num)⟩).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          have hs0 : 0 < s := by linarith [hs.1]
          have hs_lt23 : s < 2 / 3 := by linarith [lt_trans hs.2 hxstar_lt]
          have h1 : deriv shortReturnF =ᶠ[nhds s] F' := by
            filter_upwards [IsOpen.mem_nhds (isOpen_Ioo (a := (0 : ℝ)) (b := 2 / 3)) ⟨hs0, hs_lt23⟩] with u hu
            exact (hderiv1 u hu).deriv
          exact ((hderiv2 s ⟨hs0, hs_lt23⟩).congr_of_eventuallyEq h1).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      rw [interior_Icc] at hs
      have hs0 : 0 < s := by linarith [hs.1]
      have hs_lt_half : s < 1 / 2 := lt_trans hs.2 hxstar_lt
      have hs_lt23 : s < 2 / 3 := by linarith
      have h1 : deriv shortReturnF =ᶠ[nhds s] F' := by
        filter_upwards [IsOpen.mem_nhds (isOpen_Ioo (a := (0 : ℝ)) (b := 2 / 3)) ⟨hs0, hs_lt23⟩] with u hu
        exact (hderiv1 u hu).deriv
      have hd2 : HasDerivAt (deriv shortReturnF) (2 * (-0.67 + 1.755 * s) / (s * (1 - s) * (2 - 3 * s))) s :=
        (hderiv2 s ⟨hs0, hs_lt23⟩).congr_of_eventuallyEq h1
      rw [Function.iterate_succ_apply', Function.iterate_one, hd2.deriv]
      have hs1 : 0 < 1 - s := by linarith
      have hs2 : 0 < 2 - 3 * s := by linarith
      have hnum : -0.67 + 1.755 * s ≤ 0 := by
        have : s < 0.67 / 1.755 := hs.2
        linarith
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    -- Write `x = a * (1/10) + b * xstar` with `a, b ≥ 0, a + b = 1`!
    let a : ℝ := (xstar - x) / (xstar - 1 / 10)
    let b : ℝ := (x - 1 / 10) / (xstar - 1 / 10)
    have hden : 0 < xstar - 1 / 10 := by linarith
    have ha : 0 ≤ a := div_nonneg (by linarith) (le_of_lt hden)
    have hb : 0 ≤ b := div_nonneg (by linarith) (le_of_lt hden)
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [ne_of_gt hden]; ring
    have hx_eq : a * (1 / 10 : ℝ) + b * xstar = x := by dsimp [a, b]; field_simp [ne_of_gt hden]; ring
    have hcomb := hconc.2 (Set.left_mem_Icc.mpr (le_of_lt hxstar_gt))
      (Set.right_mem_Icc.mpr (le_of_lt hxstar_gt)) ha hb hab
    simp only [smul_eq_mul] at hcomb
    rw [hx_eq] at hcomb
    have h1 : 0 ≤ a * shortReturnF (1 / 10) := mul_nonneg ha hF_left
    have h2 : 0 ≤ b * shortReturnF xstar := mul_nonneg hb hF_star
    exact le_trans (add_nonneg h1 h2) hcomb

/-- Binary Hamming ball upper bound: `|K| ≤ exp(n H_e(θ))` for `0 < t < n`, `θ = t / n ≤ 1/2`. -/
lemma card_binHammingBall_le_exp_ent (n t : ℕ) (ht0 : 0 < t) (ht2 : 2 * t ≤ n) :
    let θ : ℝ := (t : ℝ) / (n : ℝ)
    ((hammingBall (ZMod 2) n t).card : ℝ) ≤ Real.exp ((n : ℝ) * binEntNat θ) := by
  intro θ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hθ0 : 0 < θ := div_pos (by positivity) hn_pos
  have hθ_half : θ ≤ 1 / 2 := by
    dsimp [θ]; rw [div_le_iff₀ hn_pos]
    have : (2 : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht2
    linarith
  have hθ1 : θ < 1 := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  -- Sum `prodQ (ZMod 2) n θ x` over all `x : Fin n → ZMod 2` equals `1`, and on `K`, `prodQ x ≥ exp(-n H_e(θ))`!
  have hQ_sum : ∑ x : Fin n → ZMod 2, prodQ (ZMod 2) n θ x = 1 := by
    let q1 : ZMod 2 → ℝ := fun a => if a = 0 then 1 - θ else θ
    have hprodQ : ∀ x : Fin n → ZMod 2, prodQ (ZMod 2) n θ x = ∏ i : Fin n, q1 (x i) := by
      intro x
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (fun i => x i ≠ 0)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i => x i ≠ 0), q1 (x i) = θ ^ hammingWt x := by
        rw [Finset.prod_congr rfl (g := fun _ => θ) (fun i hi => by simp [q1, (mem_filter.mp hi).2]), Finset.prod_const]
        congr 1; unfold hammingWt; congr 1; ext i; simp
      have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ x i ≠ 0), q1 (x i) = (1 - θ) ^ (n - hammingWt x) := by
        rw [Finset.prod_congr rfl (g := fun _ => 1 - θ) (fun i hi => by simp [q1, not_not.mp (mem_filter.mp hi).2]), Finset.prod_const]
        congr 1
        have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => x i ≠ 0)
        simp only [Finset.card_univ, Fintype.card_fin] at hc
        have hw : (Finset.univ.filter (fun i => x i ≠ 0)).card = hammingWt x := by
          unfold hammingWt; congr 1; ext i; simp
        omega
      rw [h1, h2, mul_comm]; unfold prodQ
      simp only [ZMod.card, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one]
    simp_rw [hprodQ]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : ZMod 2) => q1 a)]
    have h1 : ∀ _i : Fin n, ∑ a : ZMod 2, q1 a = 1 := fun _ => by
      have : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [this, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
      simp [q1]
    exact Finset.prod_eq_one fun i _ => h1 i
  have hQ_lb : ∀ x ∈ hammingBall (ZMod 2) n t, Real.exp (-(n : ℝ) * binEntNat θ) ≤ prodQ (ZMod 2) n θ x := by
    intro x hx
    have hwt : hammingWt x ≤ t := (mem_filter.mp hx).2
    have h1 : (1 - θ) ^ (n - t) * θ ^ t ≤ prodQ (ZMod 2) n θ x := by
      unfold prodQ; simp only [ZMod.card, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one]
      have ha : n - hammingWt x = (n - t) + (t - hammingWt x) := by omega
      have hpow_t : θ ^ t = θ ^ hammingWt x * θ ^ (t - hammingWt x) := by
        rw [← pow_add, Nat.add_sub_cancel' hwt]
      rw [ha, pow_add (1 - θ), hpow_t]
      have hpow : θ ^ (t - hammingWt x) ≤ (1 - θ) ^ (t - hammingWt x) :=
        pow_le_pow_left₀ (le_of_lt hθ0) (by linarith) _
      calc (1 - θ) ^ (n - t) * (θ ^ hammingWt x * θ ^ (t - hammingWt x))
          = ((1 - θ) ^ (n - t) * θ ^ hammingWt x) * θ ^ (t - hammingWt x) := by ring
        _ ≤ ((1 - θ) ^ (n - t) * θ ^ hammingWt x) * (1 - θ) ^ (t - hammingWt x) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (1 - θ) ^ (n - t) * (1 - θ) ^ (t - hammingWt x) * θ ^ hammingWt x := by ring
    have hexp : Real.exp (-(n : ℝ) * binEntNat θ) = (1 - θ) ^ (n - t) * θ ^ t := by
      have hpos : 0 < (1 - θ) ^ (n - t) * θ ^ t := by positivity
      rw [← Real.exp_log hpos]
      congr 1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Nat.cast_sub (by omega : t ≤ n)]
      unfold binEntNat
      have ht_eq : (t : ℝ) = (n : ℝ) * θ := by dsimp [θ]; field_simp [ne_of_gt hn_pos]
      rw [ht_eq]; ring
    linarith
  have hle1 : ((hammingBall (ZMod 2) n t).card : ℝ) * Real.exp (-(n : ℝ) * binEntNat θ) ≤ 1 := by
    calc ((hammingBall (ZMod 2) n t).card : ℝ) * Real.exp (-(n : ℝ) * binEntNat θ)
        = ∑ _x ∈ hammingBall (ZMod 2) n t, Real.exp (-(n : ℝ) * binEntNat θ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ hammingBall (ZMod 2) n t, prodQ (ZMod 2) n θ x := sum_le_sum hQ_lb
      _ ≤ ∑ x : Fin n → ZMod 2, prodQ (ZMod 2) n θ x :=
          Finset.sum_le_univ_sum_of_nonneg fun x => by unfold prodQ; simp [ZMod.card]; positivity
      _ = 1 := hQ_sum
  have hpos : 0 < Real.exp ((n : ℝ) * binEntNat θ) := Real.exp_pos _
  have hmul : Real.exp (-(n : ℝ) * binEntNat θ) * Real.exp ((n : ℝ) * binEntNat θ) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

/-- Binary Hamming ball lower bound: `exp(n H_e(θ)) / (n + 1) ≤ |K|`. -/
lemma card_binHammingBall_ge_exp_ent (n t : ℕ) (ht0 : 0 < t) (htn : t < n) :
    let θ : ℝ := (t : ℝ) / (n : ℝ)
    Real.exp ((n : ℝ) * binEntNat θ) / ((n : ℝ) + 1) ≤ ((hammingBall (ZMod 2) n t).card : ℝ) := by
  intro θ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_trans ht0 htn
  have hθ0 : 0 < θ := div_pos (by positivity) hn_pos
  have hθ1 : θ < 1 := by dsimp [θ]; rw [div_lt_one hn_pos]; exact_mod_cast htn
  have h1θ : 0 < 1 - θ := by linarith
  have hpeak := binom_peak_lower_bound n t ht0 htn
  -- `|K| ≥ C(n, t)`
  have hK_ge : (n.choose t : ℝ) ≤ ((hammingBall (ZMod 2) n t).card : ℝ) := by
    let WtT := (hammingBall (ZMod 2) n t).filter (fun y => hammingWt y = t)
    have hle : WtT.card ≤ (hammingBall (ZMod 2) n t).card := card_le_card (filter_subset _ _)
    have hcard : WtT.card = n.choose t := by
      have hpc : ((Finset.univ : Finset (Fin n)).powersetCard t).card = n.choose t := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [← hpc]
      refine Finset.card_bij (fun y _ => Finset.univ.filter (fun i : Fin n => y i ≠ 0)) ?_ ?_ ?_
      · intro y hy
        refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
        have hwt : (Finset.univ.filter (fun i : Fin n => y i ≠ 0)).card = hammingWt y := by
          unfold hammingWt; congr 1; ext i; simp
        rw [hwt]; exact (mem_filter.mp hy).2
      · intro y₁ _ y₂ _ h
        funext i
        have hi : y₁ i ≠ 0 ↔ y₂ i ≠ 0 := by
          have := Finset.ext_iff.mp h i; simpa using this
        have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases hz2 (y₁ i) with h1 | h1 <;> rcases hz2 (y₂ i) with h2 | h2 <;> simp_all
      · intro S hS
        have hwtS : hammingWt (fun i : Fin n => if i ∈ S then (1 : ZMod 2) else 0) = S.card := by
          unfold hammingWt
          have : Finset.univ.filter (fun i : Fin n => (if i ∈ S then (1 : ZMod 2) else 0) ≠ 0) = S := by
            ext i; simp
          convert congrArg Finset.card this
        refine ⟨fun i => if i ∈ S then 1 else 0, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · rw [hwtS]; exact le_of_eq (mem_powersetCard.mp hS).2
        · rw [hwtS]; exact (mem_powersetCard.mp hS).2
        · ext i; simp
    exact_mod_cast hcard ▸ hle
  have hexp : Real.exp (-(n : ℝ) * binEntNat θ) = θ ^ t * (1 - θ) ^ (n - t) := by
    have hpos : 0 < θ ^ t * (1 - θ) ^ (n - t) := by positivity
    rw [← Real.exp_log hpos]
    congr 1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Nat.cast_sub (le_of_lt htn)]
    unfold binEntNat
    have ht_eq : (t : ℝ) = (n : ℝ) * θ := by dsimp [θ]; field_simp [ne_of_gt hn_pos]
    rw [ht_eq]; ring
  rw [div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ ((n : ℝ) + 1) * ((hammingBall (ZMod 2) n t).card : ℝ) * Real.exp (-(n : ℝ) * binEntNat θ) := by
    rw [hexp]
    have hmul := mul_le_mul_of_nonneg_right hK_ge (show 0 ≤ θ ^ t * (1 - θ) ^ (n - t) by positivity)
    have hstep := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    linarith [hpeak]
  have hmul : Real.exp (-(n : ℝ) * binEntNat θ) * Real.exp ((n : ℝ) * binEntNat θ) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos ((n : ℝ) * binEntNat θ)]

private lemma binary_P2_single (n m : ℕ) (hm0 : 0 < m) (hm2 : 2 * m < n) :
    let θ : ℝ := (m : ℝ) / (n : ℝ)
    binReturnProb n m 2 ≤
      ((n : ℝ) + 1) ^ 3 * Real.exp ((n : ℝ) * (binEntNat (3 * θ / 2) + (3 * θ / 2) * Real.log 3 - 2 * binEntNat θ)) := by
  intro θ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hθ0 : 0 < θ := div_pos (by positivity) hn_pos
  have hθ_half : θ < 1 / 2 := by
    dsimp [θ]; rw [div_lt_iff₀ hn_pos]
    have : (2 : ℝ) * (m : ℝ) < (n : ℝ) := by exact_mod_cast hm2
    linarith
  set p : ℝ := 3 * θ / 2
  have hp0 : 0 < p := by dsimp [p]; linarith
  have hp34 : p < 3 / 4 := by dsimp [p]; linarith
  have h1p : 0 < 1 - p := by linarith
  let K := hammingBall (ZMod 2) n m
  let Good := Finset.univ.filter (fun U : Fin 2 → ↥K => (∑ i : Fin 2, (U i).1) ∈ K)
  have hGood_card : (Good.card : ℝ) ≤ ∑ i ∈ range (3 * m / 2 + 1), (n.choose i : ℝ) * (3 : ℝ) ^ i := by
    let suppU (U : Fin 2 → ↥K) : Finset (Fin n) :=
      Finset.univ.filter (fun j : Fin n => (U 0).1 j ≠ 0 ∨ (U 1).1 j ≠ 0)
    have hsupp_le : ∀ U ∈ Good, (suppU U).card ≤ 3 * m / 2 := by
      intro U hU
      have h0 : hammingWt (U 0).1 ≤ m := (mem_filter.mp (U 0).2).2
      have h1 : hammingWt (U 1).1 ≤ m := (mem_filter.mp (U 1).2).2
      have h2 : hammingWt ((U 0).1 + (U 1).1) ≤ m := by
        have := (mem_filter.mp (mem_filter.mp hU).2).2
        simpa [Fin.sum_univ_two] using this
      have h2eq : 2 * (suppU U).card = hammingWt (U 0).1 + hammingWt (U 1).1 + hammingWt ((U 0).1 + (U 1).1) := by
        unfold suppU hammingWt
        simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases hz2 ((U 0).1 j) with ha | ha <;> rcases hz2 ((U 1).1 j) with hb | hb <;>
          simp [ha, hb, show (1 : ZMod 2) + 1 = 0 by decide]
      omega
    have hcard_S : ∀ S : Finset (Fin n),
        (Good.filter (fun U => suppU U = S)).card ≤ 3 ^ S.card := by
      intro S
      let T := {q : ZMod 2 × ZMod 2 // q ≠ (0, 0)}
      have hTcard : Fintype.card T = 3 := by decide
      have hinj : Function.Injective (fun U : ↥(Good.filter (fun U => suppU U = S)) =>
          fun j : ↥S => (⟨((U.1 0).1 j.1, (U.1 1).1 j.1), by
            have hS : suppU U.1 = S := (mem_filter.mp U.2).2
            have hj : j.1 ∈ suppU U.1 := hS.symm ▸ j.2
            have hne := (mem_filter.mp hj).2
            intro h0; rcases Prod.mk.inj h0 with ⟨ha, hb⟩; exact hne.elim (· ha) (· hb)⟩ : T)) := by
        intro U₁ U₂ h
        apply Subtype.ext; funext k; apply Subtype.ext; funext j
        by_cases hj : j ∈ S
        · have hj' := congrArg Subtype.val (congrFun h ⟨j, hj⟩)
          fin_cases k
          · exact (Prod.mk.inj hj').1
          · exact (Prod.mk.inj hj').2
        · have h1 : (U₁.1 0).1 j = 0 ∧ (U₁.1 1).1 j = 0 := by
            have hnot : j ∉ suppU U₁.1 := (mem_filter.mp U₁.2).2.symm ▸ hj
            simp [suppU] at hnot; exact hnot
          have h2 : (U₂.1 0).1 j = 0 ∧ (U₂.1 1).1 j = 0 := by
            have hnot : j ∉ suppU U₂.1 := (mem_filter.mp U₂.2).2.symm ▸ hj
            simp [suppU] at hnot; exact hnot
          fin_cases k
          · exact h1.1.trans h2.1.symm
          · exact h1.2.trans h2.2.symm
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_coe, Fintype.card_fun, hTcard] at hle
      exact hle
    have hpart : Good.card = ∑ i ∈ range (3 * m / 2 + 1),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
          (Good.filter (fun U => suppU U = S)).card := by
      have h1 : Good = (range (3 * m / 2 + 1)).biUnion (fun i =>
          ((Finset.univ : Finset (Fin n)).powersetCard i).biUnion (fun S =>
            Good.filter (fun U => suppU U = S))) := by
        ext U
        simp only [mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and, mem_filter]
        constructor
        · intro hU; exact ⟨(suppU U).card, Nat.lt_succ_of_le (hsupp_le U hU), suppU U, rfl, hU, rfl⟩
        · rintro ⟨_, _, _, _, hU, _⟩; exact hU
      conv_lhs => rw [h1]
      rw [Finset.card_biUnion]
      · refine sum_congr rfl fun i _ => Finset.card_biUnion (fun S₁ _ S₂ _ hne => ?_)
        simp only [Function.onFun, Finset.disjoint_left, mem_filter]
        intro U ha hb; exact hne (ha.2.symm.trans hb.2)
      · intro i₁ _ i₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, mem_biUnion, mem_powersetCard,
          subset_univ, true_and, mem_filter]
        rintro U ⟨S₁, hS1, _, hU1⟩ ⟨S₂, hS2, _, hU2⟩
        exact hne (by rw [← hS1, ← hU1, hU2, hS2])
    have hnat : Good.card ≤ ∑ i ∈ range (3 * m / 2 + 1), n.choose i * 3 ^ i := by
      rw [hpart]
      refine Finset.sum_le_sum fun i _ => ?_
      calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i, (Good.filter (fun U => suppU U = S)).card
          ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard i, 3 ^ i :=
            Finset.sum_le_sum fun S hS => by
              have := hcard_S S; rwa [(mem_powersetCard.mp hS).2] at this
        _ = n.choose i * 3 ^ i := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have hterm : ∀ i ∈ range (3 * m / 2 + 1),
      (n.choose i : ℝ) * (3 : ℝ) ^ i ≤ Real.exp ((n : ℝ) * (binEntNat p + p * Real.log 3)) := by
    intro i hi
    have hi_le : (i : ℝ) ≤ (n : ℝ) * p := by
      have h1 : i ≤ 3 * m / 2 := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have h2 : 2 * i ≤ 3 * m := by omega
      have h3 : (2 : ℝ) * (i : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast h2
      dsimp [p, θ]; field_simp [ne_of_gt hn_pos]; linarith
    have hbinom1 : (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) ≤ 1 := by
      have hi_lt : i ≤ 3 * m / 2 := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hi_mem : i ∈ range (n + 1) := mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun k => p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ))
        (fun k _ => by positivity) hi_mem
      have hsum : ∑ k ∈ range (n + 1), p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) = 1 := by
        rw [← add_pow p (1 - p) n, add_sub_cancel, one_pow]
      linarith
    have hrat_pos : 0 < p / (3 * (1 - p)) := by positivity
    have hrat_lt1 : p / (3 * (1 - p)) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hrpow_le : (p / (3 * (1 - p))) ^ ((n : ℝ) * p) ≤ (p / (3 * (1 - p))) ^ (i : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hrat_pos (le_of_lt hrat_lt1) hi_le
    have hprod_eq : (n.choose i : ℝ) * (3 : ℝ) ^ i * ((1 - p) ^ n * (p / (3 * (1 - p))) ^ (i : ℝ)) =
        (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) := by
      rw [Real.rpow_natCast, div_pow, mul_pow]
      have hi_lt : i ≤ 3 * m / 2 := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hin : i ≤ n := by omega
      have hsplit : (1 - p) ^ n = (1 - p) ^ (n - i) * (1 - p) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hin]
      rw [hsplit]
      field_simp [ne_of_gt h1p]
    have hle1 : (n.choose i : ℝ) * (3 : ℝ) ^ i * ((1 - p) ^ n * (p / (3 * (1 - p))) ^ ((n : ℝ) * p)) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hrpow_le (show 0 ≤ (n.choose i : ℝ) * (3 : ℝ) ^ i * (1 - p) ^ n by positivity)
      linarith [hprod_eq, hbinom1]
    have hexp : (1 - p) ^ n * (p / (3 * (1 - p))) ^ ((n : ℝ) * p) =
        Real.exp (-(n : ℝ) * (binEntNat p + p * Real.log 3)) := by
      have hpos : 0 < (1 - p) ^ n * (p / (3 * (1 - p))) ^ ((n : ℝ) * p) := by positivity
      rw [← Real.exp_log hpos]
      congr 1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hrat_pos,
        Real.log_div (ne_of_gt hp0) (by positivity), Real.log_mul (by norm_num) (ne_of_gt h1p)]
      unfold binEntNat; ring
    rw [hexp] at hle1
    have hmul : Real.exp (-(n : ℝ) * (binEntNat p + p * Real.log 3)) *
        Real.exp ((n : ℝ) * (binEntNat p + p * Real.log 3)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos ((n : ℝ) * (binEntNat p + p * Real.log 3))]
  have hGood_le : (Good.card : ℝ) ≤ ((n : ℝ) + 1) * Real.exp ((n : ℝ) * (binEntNat p + p * Real.log 3)) := by
    calc (Good.card : ℝ) ≤ ∑ i ∈ range (3 * m / 2 + 1), (n.choose i : ℝ) * (3 : ℝ) ^ i := hGood_card
      _ ≤ ∑ _i ∈ range (3 * m / 2 + 1), Real.exp ((n : ℝ) * (binEntNat p + p * Real.log 3)) := sum_le_sum hterm
      _ = ((3 * m / 2 + 1 : ℕ) : ℝ) * Real.exp ((n : ℝ) * (binEntNat p + p * Real.log 3)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * Real.exp ((n : ℝ) * (binEntNat p + p * Real.log 3)) := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
          have : 3 * m / 2 + 1 ≤ n + 1 := by omega
          exact_mod_cast this
  have hK_lb := card_binHammingBall_ge_exp_ent n m hm0 (by omega)
  have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast card_hammingBall_pos (F := ZMod 2) n m
  unfold binReturnProb returnProbQ
  dsimp only
  have hK_sq_lb : (Real.exp ((n : ℝ) * binEntNat θ) / ((n : ℝ) + 1)) ^ 2 ≤ (K.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hK_lb 2
  calc _ = (Good.card : ℝ) / (K.card : ℝ) ^ 2 := by
        congr 1; exact_mod_cast (show _ = Good.card by congr 1; ext U; simp [Good, K])
    _ ≤ (((n : ℝ) + 1) * Real.exp ((n : ℝ) * (binEntNat p + p * Real.log 3))) /
        (Real.exp ((n : ℝ) * binEntNat θ) / ((n : ℝ) + 1)) ^ 2 :=
        div_le_div₀ (by positivity) hGood_le (by positivity) hK_sq_lb
    _ = ((n : ℝ) + 1) ^ 3 * Real.exp ((n : ℝ) * (binEntNat p + p * Real.log 3 - 2 * binEntNat θ)) := by
        rw [div_pow, div_div_eq_mul_div, ← Real.exp_nat_mul]
        rw [show ((n : ℝ) + 1) * Real.exp ((n : ℝ) * (binEntNat p + p * Real.log 3)) * ((n : ℝ) + 1) ^ 2 /
            Real.exp ((2 : ℕ) * ((n : ℝ) * binEntNat θ)) =
            ((n : ℝ) + 1) ^ 3 * (Real.exp ((n : ℝ) * (binEntNat p + p * Real.log 3)) /
            Real.exp ((2 : ℕ) * ((n : ℝ) * binEntNat θ))) by ring, ← Real.exp_sub]
        congr 2; push_cast; ring

/-- **Lemma 2(b), short-return bound (`eq:P2-bound`):**
If `t_n / n → δ ∈ [0.1, 1/2)`, then `P_2 ≤ exp(-0.17 B + o(n))`, i.e., for every `ε > 0`,
eventually `binReturnProb n (t n) 2 ≤ exp(-0.17 * B_n + ε * n)`. -/
theorem binary_P2_bound (t : ℕ → ℕ) (δ : ℝ) (hδ0 : 1 / 10 ≤ δ) (hδ1 : δ < 1 / 2)
    (ht : Tendsto (fun n : ℕ => (t n : ℝ) / (n : ℝ)) atTop (nhds δ)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      let a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
      let B : ℝ := -Real.log a
      binReturnProb n (t n) 2 ≤ Real.exp (-0.17 * B + ε * (n : ℝ)) := by
  intro ε hε
  -- Pass to the limit `t n / n → δ ∈ [0.1, 1/2)` using `binary_P2_single`!
  -- By continuity of `shortReturnF` at `δ` (and `shortReturnF δ ≥ 0`), eventually `shortReturnF (t n / n) ≥ -ε / 2`
  -- and `(n + 1)^3 * (n + 1)^{0.17} ≤ exp((ε / 2) n)`!
  have hF_cont : ContinuousAt shortReturnF δ := by
    unfold shortReturnF
    have hH_cont : ∀ u : ℝ, 0 < u → u < 1 → ContinuousAt binEntNat u := fun u hu0 hu1 => by
      unfold binEntNat
      have hc1 : ContinuousAt (fun x : ℝ => -x * Real.log x) u :=
        continuousAt_id.neg.mul (Real.continuousAt_log (ne_of_gt hu0))
      have hc2 : ContinuousAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) u :=
        (continuousAt_const.sub continuousAt_id).mul
          ((continuousAt_const.sub continuousAt_id).log (show (1 : ℝ) - u ≠ 0 by linarith))
      exact hc1.sub hc2
    have hlin : ContinuousAt (fun x : ℝ => 3 * x / 2) δ :=
      (continuousAt_const.mul continuousAt_id).div_const 2
    have h1 : ContinuousAt (fun x : ℝ => 2.17 * binEntNat x) δ :=
      (hH_cont δ (by linarith) (by linarith)).const_mul 2.17
    have h2 : ContinuousAt (fun x : ℝ => binEntNat (3 * x / 2)) δ :=
      ContinuousAt.comp (g := binEntNat) (f := fun x : ℝ => 3 * x / 2)
        (hH_cont (3 * δ / 2) (by linarith) (by linarith)) hlin
    have h3 : ContinuousAt (fun x : ℝ => (3 * x / 2) * Real.log 3) δ :=
      hlin.mul continuousAt_const
    have h12 : ContinuousAt (fun x : ℝ => 2.17 * binEntNat x - binEntNat (3 * x / 2)) δ := h1.sub h2
    have h123 : ContinuousAt (fun x : ℝ => 2.17 * binEntNat x - binEntNat (3 * x / 2) - (3 * x / 2) * Real.log 3) δ := h12.sub h3
    exact h123.sub (continuousAt_const (y := 0.17 * Real.log 2))
  have hF_lim : Tendsto (fun n : ℕ => shortReturnF ((t n : ℝ) / (n : ℝ))) atTop (nhds (shortReturnF δ)) :=
    hF_cont.tendsto.comp ht
  have hF_ev : ∀ᶠ n : ℕ in atTop, -(ε / 2) < shortReturnF ((t n : ℝ) / (n : ℝ)) :=
    hF_lim.eventually (lt_mem_nhds (by linarith [shortReturnF_nonneg hδ0 (le_of_lt hδ1)]))
  have ht_ev : ∀ᶠ n : ℕ in atTop, 0 < t n ∧ 2 * t n < n := by
    have h1 := ht.eventually (Ioo_mem_nhds (by linarith : (0 : ℝ) < δ) hδ1)
    filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    refine ⟨?_, ?_⟩
    · by_contra h0; push_neg at h0
      have : t n = 0 := by omega
      rw [this] at hn; simp at hn
    · have h2 : (t n : ℝ) / (n : ℝ) < 1 / 2 := hn.2
      rw [div_lt_iff₀ hn_pos] at h2
      have : (2 : ℝ) * (t n : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this
  have hpoly_ev : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) ^ 4 ≤ Real.exp ((ε / 2) * (n : ℝ)) := by
    have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 4 / Real.exp ((ε / 2) * (n : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ 4 / Real.exp x) atTop (nhds 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
      have h2 := h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < ε / 2 by linarith))
      have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 / Real.exp ((ε / 2) * (n : ℝ))) atTop (nhds 0) := by
        have := h2.const_mul ((ε / 2) ^ 4)⁻¹
        simp only [mul_zero] at this
        refine this.congr fun n => ?_
        dsimp only [Function.comp_apply]
        have hne : ε / 2 ≠ 0 := by linarith
        field_simp [hne]
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ (by simpa using h3.const_mul 16)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpow : ((n : ℝ) + 1) ^ 4 ≤ 16 * (n : ℝ) ^ 4 := by
        have : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
        have := pow_le_pow_left₀ (by linarith) this 4
        linarith
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hpow (le_of_lt (Real.exp_pos _))
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    exact le_of_lt ((div_lt_one (Real.exp_pos _)).mp hn)
  filter_upwards [hF_ev, ht_ev, hpoly_ev, eventually_ge_atTop 1] with n hF ⟨ht0, ht2⟩ hpoly hn1
  intro a B
  set θ := (t n : ℝ) / (n : ℝ)
  have hP2 := binary_P2_single n (t n) ht0 ht2
  -- Relate `B = -ln (|K| / 2^n)` to `n (ln 2 - H_e(θ))`:
  -- Since `|K| ≥ exp(n H_e(θ)) / (n + 1)`, `B ≤ n (ln 2 - H_e(θ)) + ln (n + 1)`!
  have hB_le : B ≤ (n : ℝ) * (Real.log 2 - binEntNat θ) + Real.log ((n : ℝ) + 1) := by
    have hK_lb := card_binHammingBall_ge_exp_ent n (t n) ht0 (by omega)
    have ha_pos : 0 < a := by
      dsimp [a]; have : 0 < (hammingBall (ZMod 2) n (t n)).card := card_hammingBall_pos n (t n); positivity
    have hK_pos : (0 : ℝ) < (hammingBall (ZMod 2) n (t n)).card := by
      exact_mod_cast card_hammingBall_pos (F := ZMod 2) n (t n)
    have hlog_a : (n : ℝ) * binEntNat θ - Real.log ((n : ℝ) + 1) - (n : ℝ) * Real.log 2 ≤ Real.log a := by
      dsimp [a]
      rw [Real.log_div (ne_of_gt hK_pos) (by positivity), Real.log_pow]
      have hlogK := Real.log_le_log (by positivity) hK_lb
      rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp] at hlogK
      linarith
    dsimp [B]; linarith
  -- `((n + 1)^3) * exp(n * (H_e(3θ/2) + (3θ/2) ln 3 - 2 H_e(θ)))`
  -- `≤ (n + 1)^3 * exp(-0.17 n (ln 2 - H_e(θ)) + (ε/2) n)`
  -- `≤ (n + 1)^3 * (n + 1)^{0.17} * exp(-0.17 B + (ε/2) n) ≤ (n + 1)^4 * exp(-0.17 B + (ε/2) n) ≤ exp(-0.17 B + ε n)`!
  have hexp_diff : (n : ℝ) * (binEntNat (3 * θ / 2) + (3 * θ / 2) * Real.log 3 - 2 * binEntNat θ) ≤
      -0.17 * (n : ℝ) * (Real.log 2 - binEntNat θ) + (ε / 2) * (n : ℝ) := by
    unfold shortReturnF at hF
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  have hlogn_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1])
  have hB_exp : -0.17 * (n : ℝ) * (Real.log 2 - binEntNat θ) ≤ -0.17 * B + Real.log ((n : ℝ) + 1) := by
    linarith
  have hcomb : ((n : ℝ) + 1) ^ 3 * Real.exp ((n : ℝ) * (binEntNat (3 * θ / 2) + (3 * θ / 2) * Real.log 3 - 2 * binEntNat θ)) ≤
      ((n : ℝ) + 1) ^ 4 * Real.exp (-0.17 * B + (ε / 2) * (n : ℝ)) := by
    have h1 : Real.exp ((n : ℝ) * (binEntNat (3 * θ / 2) + (3 * θ / 2) * Real.log 3 - 2 * binEntNat θ)) ≤
        Real.exp (-0.17 * B + Real.log ((n : ℝ) + 1) + (ε / 2) * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-0.17 * B + Real.log ((n : ℝ) + 1) + (ε / 2) * (n : ℝ)) =
        ((n : ℝ) + 1) * Real.exp (-0.17 * B + (ε / 2) * (n : ℝ)) := by
      rw [show -0.17 * B + Real.log ((n : ℝ) + 1) + (ε / 2) * (n : ℝ) =
        Real.log ((n : ℝ) + 1) + (-0.17 * B + (ε / 2) * (n : ℝ)) by ring,
        Real.exp_add, Real.exp_log (by positivity)]
    calc ((n : ℝ) + 1) ^ 3 * Real.exp _
        ≤ ((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1) * Real.exp (-0.17 * B + (ε / 2) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (h2 ▸ h1) (by positivity)
      _ = ((n : ℝ) + 1) ^ 4 * Real.exp (-0.17 * B + (ε / 2) * (n : ℝ)) := by ring
  calc binReturnProb n (t n) 2
      ≤ ((n : ℝ) + 1) ^ 4 * Real.exp (-0.17 * B + (ε / 2) * (n : ℝ)) := hP2.trans hcomb
    _ ≤ Real.exp ((ε / 2) * (n : ℝ)) * Real.exp (-0.17 * B + (ε / 2) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = Real.exp (-0.17 * B + ε * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

set_option maxHeartbeats 800000 in
/-- Finite `L`-fold binary return bound via Bernoulli-`θ` product domination:
for `0 < t`, `2t < n`, `θ = t/n`, and any `L ≥ 1`,
`P_L ≤ a * (n + 1)^L * (1 + (1 - 2θ)^L)^n`. -/
lemma binary_returnProb_le_bern_mix (n t L : ℕ) (ht0 : 0 < t) (ht2 : 2 * t < n) :
    let θ : ℝ := (t : ℝ) / (n : ℝ)
    let a : ℝ := ((hammingBall (ZMod 2) n t).card : ℝ) / (2 : ℝ) ^ n
    binReturnProb n t L ≤ a * ((n : ℝ) + 1) ^ L * (1 + (1 - 2 * θ) ^ L) ^ n := by
  intro θ a
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hθ0 : 0 < θ := div_pos (by positivity) hn_pos
  have hθ_half : θ < 1 / 2 := by
    dsimp [θ]; rw [div_lt_iff₀ hn_pos]
    have : (2 : ℝ) * (t : ℝ) < (n : ℝ) := by exact_mod_cast ht2
    linarith
  have h1θ : 0 < 1 - θ := by linarith
  -- Pointwise domination `1 / |K| ≤ (n + 1) * prodQ (ZMod 2) n θ x` for `x ∈ K`
  have hdom : ∀ x ∈ hammingBall (ZMod 2) n t,
      1 / ((hammingBall (ZMod 2) n t).card : ℝ) ≤ ((n : ℝ) + 1) * prodQ (ZMod 2) n θ x := by
    intro x hx
    have hK_lb := card_binHammingBall_ge_exp_ent n t ht0 (by omega)
    have hK_pos : (0 : ℝ) < (hammingBall (ZMod 2) n t).card := by
      exact_mod_cast card_hammingBall_pos (F := ZMod 2) n t
    have hwt : hammingWt x ≤ t := (mem_filter.mp hx).2
    have hQ_ge : Real.exp (-(n : ℝ) * binEntNat θ) ≤ prodQ (ZMod 2) n θ x := by
      have h1 : (1 - θ) ^ (n - t) * θ ^ t ≤ prodQ (ZMod 2) n θ x := by
        unfold prodQ; simp only [ZMod.card, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one]
        have ha : n - hammingWt x = (n - t) + (t - hammingWt x) := by omega
        have hpow_t : θ ^ t = θ ^ hammingWt x * θ ^ (t - hammingWt x) := by
          rw [← pow_add, Nat.add_sub_cancel' hwt]
        rw [ha, pow_add (1 - θ), hpow_t]
        have hpow : θ ^ (t - hammingWt x) ≤ (1 - θ) ^ (t - hammingWt x) :=
          pow_le_pow_left₀ (le_of_lt hθ0) (by linarith) _
        calc (1 - θ) ^ (n - t) * (θ ^ hammingWt x * θ ^ (t - hammingWt x))
            = ((1 - θ) ^ (n - t) * θ ^ hammingWt x) * θ ^ (t - hammingWt x) := by ring
          _ ≤ ((1 - θ) ^ (n - t) * θ ^ hammingWt x) * (1 - θ) ^ (t - hammingWt x) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (1 - θ) ^ (n - t) * (1 - θ) ^ (t - hammingWt x) * θ ^ hammingWt x := by ring
      have hexp : Real.exp (-(n : ℝ) * binEntNat θ) = (1 - θ) ^ (n - t) * θ ^ t := by
        have hpos : 0 < (1 - θ) ^ (n - t) * θ ^ t := by positivity
        rw [← Real.exp_log hpos]; congr 1
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
          Nat.cast_sub (by omega : t ≤ n)]
        unfold binEntNat
        have ht_eq : (t : ℝ) = (n : ℝ) * θ := by dsimp [θ]; field_simp [ne_of_gt hn_pos]
        rw [ht_eq]; ring
      linarith
    rw [div_le_iff₀ hK_pos]
    have hmul : Real.exp (-(n : ℝ) * binEntNat θ) * Real.exp ((n : ℝ) * binEntNat θ) = 1 := by
      rw [← Real.exp_add]; simp
    have h1 : 1 ≤ ((n : ℝ) + 1) * ((hammingBall (ZMod 2) n t).card : ℝ) * Real.exp (-(n : ℝ) * binEntNat θ) := by
      rw [div_le_iff₀ (by positivity)] at hK_lb
      nlinarith [Real.exp_pos (-(n : ℝ) * binEntNat θ)]
    nlinarith [mul_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity) hK_pos]
  -- 1D `L`-fold Bernoulli convolution: `∑_{u : Fin L → ZMod 2, ∑ u = c} ∏ q1 (u r) = if c = 0 then (1 + (1-2θ)^L)/2 else (1 - (1-2θ)^L)/2`
  let q1 : ZMod 2 → ℝ := fun c => if c = 0 then 1 - θ else θ
  have h1D : ∀ (k : ℕ) (c : ZMod 2),
      ∑ u ∈ (Finset.univ : Finset (Fin k → ZMod 2)).filter (fun u => ∑ r, u r = c),
        ∏ r : Fin k, q1 (u r) =
      if c = 0 then (1 + (1 - 2 * θ) ^ k) / 2 else (1 - (1 - 2 * θ) ^ k) / 2 := by
    intro k
    induction k with
    | zero =>
      intro c
      rw [Finset.sum_filter]
      simp only [Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_zero, pow_zero]
      have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hz2 c with rfl | rfl
      · simp
      · have h01 : (0 : ZMod 2) ≠ 1 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp [h01, h10]
    | succ k ih =>
      intro c
      let e : (Fin (k + 1) → ZMod 2) ≃ ZMod 2 × (Fin k → ZMod 2) :=
        { toFun := fun u => (u 0, fun r => u r.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun u => by funext r; refine Fin.cases ?_ ?_ r <;> simp
          right_inv := fun ⟨a, v⟩ => by ext <;> simp }
      rw [Finset.sum_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hterm : ∀ (a : ZMod 2) (v : Fin k → ZMod 2),
          (if (∑ r : Fin (k + 1), e.symm (a, v) r) = c then ∏ r : Fin (k + 1), q1 (e.symm (a, v) r) else 0) =
          q1 a * (if (∑ r : Fin k, v r) = c - a then ∏ r : Fin k, q1 (v r) else 0) := by
        intro a v
        rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
        simp only [e, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ]
        have hiff : a + ∑ r : Fin k, v r = c ↔ ∑ r : Fin k, v r = c - a := by
          constructor
          · intro h; linear_combination h
          · intro h; rw [h]; abel
        by_cases h : ∑ r : Fin k, v r = c - a
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_filter, ih]
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
      have h00 : (0 : ZMod 2) - 0 = 0 := rfl
      have h01 : (0 : ZMod 2) - 1 ≠ 0 := by decide
      have h10 : (1 : ZMod 2) - 0 ≠ 0 := by decide
      have h11 : (1 : ZMod 2) - 1 = 0 := by decide
      have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
      have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hz2 c with rfl | rfl <;> simp [q1, pow_succ, h00, h01, h10, h11, h1ne0] <;> ring
  -- Point mass bound for `L`-fold product convolution on `Fin n → ZMod 2`
  have hpoint : ∀ y : Fin n → ZMod 2,
      ∑ U ∈ (Finset.univ : Finset (Fin L → Fin n → ZMod 2)).filter (fun U => ∑ r, U r = y),
        ∏ r : Fin L, prodQ (ZMod 2) n θ (U r) ≤
      ((1 + (1 - 2 * θ) ^ L) / 2) ^ n := by
    intro y
    have hprodQ : ∀ x : Fin n → ZMod 2, prodQ (ZMod 2) n θ x = ∏ i : Fin n, q1 (x i) := by
      intro x
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (fun i => x i ≠ 0)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i => x i ≠ 0), q1 (x i) = θ ^ hammingWt x := by
        rw [Finset.prod_congr rfl (g := fun _ => θ) (fun i hi => by simp [q1, (mem_filter.mp hi).2]), Finset.prod_const]
        congr 1; unfold hammingWt; congr 1; ext i; simp
      have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ x i ≠ 0), q1 (x i) = (1 - θ) ^ (n - hammingWt x) := by
        rw [Finset.prod_congr rfl (g := fun _ => 1 - θ) (fun i hi => by simp [q1, not_not.mp (mem_filter.mp hi).2]), Finset.prod_const]
        congr 1
        have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => x i ≠ 0)
        simp only [Finset.card_univ, Fintype.card_fin] at hc
        have hw : (Finset.univ.filter (fun i => x i ≠ 0)).card = hammingWt x := by
          unfold hammingWt; congr 1; ext i; simp
        omega
      rw [h1, h2, mul_comm]; unfold prodQ
      simp only [ZMod.card, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one]
    -- Factor across coordinates `i : Fin n`!
    let swap : (Fin L → Fin n → ZMod 2) ≃ (Fin n → Fin L → ZMod 2) := Equiv.piComm _
    rw [Finset.sum_filter, ← Equiv.sum_comp swap.symm]
    have hrew : ∀ V : Fin n → Fin L → ZMod 2,
        (if (∑ r : Fin L, swap.symm V r) = y then ∏ r : Fin L, prodQ (ZMod 2) n θ (swap.symm V r) else 0) =
        ∏ i : Fin n, (if (∑ r : Fin L, V i r) = y i then ∏ r : Fin L, q1 (V i r) else 0) := by
      intro V
      have hcond : (∑ r : Fin L, swap.symm V r) = y ↔ ∀ i : Fin n, (∑ r : Fin L, V i r) = y i := by
        constructor
        · intro h i; have := congrFun h i; simpa [swap] using this
        · intro h; funext i; simpa [swap] using h i
      by_cases hc : ∀ i : Fin n, (∑ r : Fin L, V i r) = y i
      · rw [if_pos (hcond.mpr hc)]
        simp_rw [hprodQ]
        rw [Finset.prod_comm]
        refine prod_congr rfl fun i _ => by rw [if_pos (hc i)]; rfl
      · rw [if_neg (fun h => hc (hcond.mp h))]
        push_neg at hc
        rcases hc with ⟨i₀, hi₀⟩
        exact (Finset.prod_eq_zero (mem_univ i₀) (if_neg hi₀)).symm
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (i : Fin n) (u : Fin L → ZMod 2) =>
      if (∑ r : Fin L, u r) = y i then ∏ r : Fin L, q1 (u r) else 0)]
    have hcoord_le : ∀ i : Fin n,
        ∑ u : Fin L → ZMod 2, (if (∑ r : Fin L, u r) = y i then ∏ r : Fin L, q1 (u r) else 0) ≤
        (1 + (1 - 2 * θ) ^ L) / 2 := by
      intro i
      rw [← Finset.sum_filter, h1D L (y i)]
      have hpow_nonneg : 0 ≤ (1 - 2 * θ) ^ L := pow_nonneg (by linarith) L
      split_ifs <;> linarith
    have hstep : ∀ s : Finset (Fin n),
        ∏ i ∈ s, (∑ u : Fin L → ZMod 2, (if (∑ r : Fin L, u r) = y i then ∏ r : Fin L, q1 (u r) else 0)) ≤
        ∏ _i ∈ s, ((1 + (1 - 2 * θ) ^ L) / 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.prod_insert hat]
        have hnn1 : 0 ≤ ∑ u : Fin L → ZMod 2, (if (∑ r : Fin L, u r) = y a then ∏ r : Fin L, q1 (u r) else 0) :=
          Finset.sum_nonneg fun u _ => by
            split_ifs
            · exact Finset.prod_nonneg fun r _ => by dsimp [q1]; split_ifs <;> linarith
            · exact le_rfl
        have hnn2 : 0 ≤ ∏ i ∈ t, (∑ u : Fin L → ZMod 2, (if (∑ r : Fin L, u r) = y i then ∏ r : Fin L, q1 (u r) else 0)) :=
          Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun u _ => by
            split_ifs
            · exact Finset.prod_nonneg fun r _ => by dsimp [q1]; split_ifs <;> linarith
            · exact le_rfl
        exact mul_le_mul (hcoord_le a) ih hnn2 (le_trans hnn1 (hcoord_le a))
    have hfin := hstep Finset.univ
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hfin
    exact hfin
  -- Combine `hdom` and `hpoint`!
  let K := hammingBall (ZMod 2) n t
  unfold binReturnProb returnProbQ
  dsimp only
  have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast card_hammingBall_pos (F := ZMod 2) n t
  have hrew : ((Finset.univ.filter (fun U : Fin L → ↥K =>
      (∑ i : Fin L, ((fun _ : Fin L => (1 : (ZMod 2)ˣ)) i : ZMod 2) • (U i).1) ∈ K)).card : ℝ) / (K.card : ℝ) ^ L =
      ∑ U : Fin L → ↥K, if (∑ r : Fin L, (U r).1) ∈ K then ∏ _r : Fin L, (1 / (K.card : ℝ)) else 0 := by
    simp only [Units.val_one, one_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_filter, Nat.cast_sum, Finset.sum_div]
    refine sum_congr rfl fun U _ => by split_ifs <;> simp [inv_pow, div_eq_mul_inv]
  calc _ = ∑ U : Fin L → ↥K, (if (∑ r : Fin L, (U r).1) ∈ K then ∏ _r : Fin L, (1 / (K.card : ℝ)) else 0) := by
        simpa [K] using hrew
    _ ≤ ∑ U : Fin L → ↥K, (if (∑ r : Fin L, (U r).1) ∈ K then
          ∏ r : Fin L, (((n : ℝ) + 1) * prodQ (ZMod 2) n θ (U r).1) else 0) := by
        refine sum_le_sum fun U _ => ?_
        split_ifs
        · have hstep : ∀ s : Finset (Fin L),
              ∏ _r ∈ s, (1 / (K.card : ℝ)) ≤ ∏ r ∈ s, (((n : ℝ) + 1) * prodQ (ZMod 2) n θ (U r).1) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a t hat ih =>
              rw [Finset.prod_insert hat, Finset.prod_insert hat]
              exact mul_le_mul (hdom (U a).1 (U a).2) ih (by positivity)
                (le_trans (by positivity) (hdom (U a).1 (U a).2))
          exact hstep Finset.univ
        · exact le_rfl
    _ = ((n : ℝ) + 1) ^ L * ∑ U : Fin L → ↥K,
          if (∑ r : Fin L, (U r).1) ∈ K then ∏ r : Fin L, prodQ (ZMod 2) n θ (U r).1 else 0 := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun U _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        split_ifs <;> ring
    _ ≤ ((n : ℝ) + 1) ^ L * ∑ U : Fin L → Fin n → ZMod 2,
          if (∑ r : Fin L, U r) ∈ K then ∏ r : Fin L, prodQ (ZMod 2) n θ (U r) else 0 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        let f : (Fin L → ↥K) → (Fin L → Fin n → ZMod 2) := fun U r => (U r).1
        have hfinj : Function.Injective f := fun U₁ U₂ h => funext fun r => Subtype.ext (congrFun h r)
        have hsub : Finset.univ.image f ⊆ (Finset.univ : Finset (Fin L → Fin n → ZMod 2)) := subset_univ _
        calc ∑ U : Fin L → ↥K, (if (∑ r : Fin L, (U r).1) ∈ K then ∏ r : Fin L, prodQ (ZMod 2) n θ (U r).1 else 0)
            = ∑ V ∈ Finset.univ.image f, (if (∑ r : Fin L, V r) ∈ K then ∏ r : Fin L, prodQ (ZMod 2) n θ (V r) else 0) :=
              (Finset.sum_image (f := fun V : Fin L → Fin n → ZMod 2 =>
                if (∑ r : Fin L, V r) ∈ K then ∏ r : Fin L, prodQ (ZMod 2) n θ (V r) else 0)
                (fun _ _ _ _ h => hfinj h)).symm
          _ ≤ ∑ V : Fin L → Fin n → ZMod 2, (if (∑ r : Fin L, V r) ∈ K then ∏ r : Fin L, prodQ (ZMod 2) n θ (V r) else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun V _ _ => by
                split_ifs
                · exact Finset.prod_nonneg fun r _ => by unfold prodQ; simp [ZMod.card]; positivity
                · exact le_rfl)
    _ = ((n : ℝ) + 1) ^ L * ∑ y ∈ K,
          ∑ U ∈ (Finset.univ : Finset (Fin L → Fin n → ZMod 2)).filter (fun U => ∑ r, U r = y),
            ∏ r : Fin L, prodQ (ZMod 2) n θ (U r) := by
        congr 1
        rw [← Finset.sum_filter]
        have hpart : (Finset.univ : Finset (Fin L → Fin n → ZMod 2)).filter (fun U => (∑ r, U r) ∈ K) =
            K.biUnion (fun y => Finset.univ.filter (fun U => ∑ r, U r = y)) := by
          ext U; simp
        rw [hpart, Finset.sum_biUnion]
        intro y₁ _ y₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
        intro U h1 h2; exact hne (h1.symm.trans h2)
    _ ≤ ((n : ℝ) + 1) ^ L * ∑ _y ∈ K, ((1 + (1 - 2 * θ) ^ L) / 2) ^ n :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => hpoint y) (by positivity)
    _ = a * ((n : ℝ) + 1) ^ L * (1 + (1 - 2 * θ) ^ L) ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul, div_pow]
        dsimp [a, K]; ring

/-- **Lemma 2(b), long-return bound:**
If `t_n / n → δ ∈ (0, 1/2)`, there exist `C₁, C₂ > 0` such that for all sufficiently large `n`
and all `b ≥ ⌈C₁ ln n⌉`, `P_b ≤ exp(-B + C₂ (ln n)^2)`. -/
theorem binary_long_return_bound (t : ℕ → ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (ht : Tendsto (fun n : ℕ => (t n : ℝ) / (n : ℝ)) atTop (nhds δ)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ n : ℕ in atTop,
      let a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
      let B : ℝ := -Real.log a
      ∀ b : ℕ, C₁ * Real.log (n : ℝ) ≤ (b : ℝ) →
        binReturnProb n (t n) b ≤ Real.exp (-B + C₂ * (Real.log (n : ℝ)) ^ 2) := by
  -- Pick `δ_lo = δ / 2 > 0`; eventually `t n / n ∈ (δ / 2, 1/2)`, so `0 < 1 - 2θ < 1 - δ < 1`.
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_lt1 : 1 - δ < 1 := by linarith
  have hlog_neg : Real.log (1 - δ) < 0 := Real.log_neg h1δ_pos h1δ_lt1
  let C₁ : ℝ := 2 / (-Real.log (1 - δ))
  have hC₁_pos : 0 < C₁ := div_pos (by norm_num) (by linarith)
  let C₂ : ℝ := 2 * C₁ + 4
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; linarith
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, ?_⟩
  have ht_ev := ht.eventually (Ioo_mem_nhds (by linarith : δ / 2 < δ) hδ1)
  filter_upwards [ht_ev, eventually_ge_atTop 3] with n hn hn3
  intro a B b hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    exact lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h3
  have ht0 : 0 < t n := by
    by_contra h0; push_neg at h0
    have : t n = 0 := by omega
    rw [this] at hn; simp at hn; linarith
  have ht2 : 2 * t n < n := by
    have h := hn.2; rw [div_lt_iff₀ hn_pos] at h
    exact_mod_cast (show (2 : ℝ) * (t n : ℝ) < (n : ℝ) by linarith)
  let L : ℕ := Nat.ceil (C₁ * Real.log (n : ℝ))
  have hLb : L ≤ b := Nat.ceil_le.mpr hb
  -- By monotonicity of `P_b`, `P_b ≤ P_L`!
  have hmono : binReturnProb n (t n) b ≤ binReturnProb n (t n) L := by
    have hstep := (binary_radial_monotonicity n (t n)).2.1
    have hdec : ∀ d, binReturnProb n (t n) (L + d) ≤ binReturnProb n (t n) L := by
      intro d
      induction d with
      | zero => simp
      | succ d ih => exact (hstep (L + d)).trans ih
    have h1 := hdec (b - L)
    rwa [Nat.add_sub_cancel' hLb] at h1
  have hmix := binary_returnProb_le_bern_mix n (t n) L ht0 ht2
  set θ := (t n : ℝ) / (n : ℝ)
  -- Show `(1 - 2θ)^L ≤ n^{-2}`, so `(1 + (1 - 2θ)^L)^n ≤ exp(1)`!
  have h12θ_le : 1 - 2 * θ ≤ 1 - δ := by linarith [hn.1]
  have h12θ_pos : 0 < 1 - 2 * θ := by linarith [hn.2]
  have hpow_le : (1 - 2 * θ) ^ L ≤ ((n : ℝ) ^ 2)⁻¹ := by
    have h1 : (1 - 2 * θ) ^ L ≤ (1 - δ) ^ L := pow_le_pow_left₀ (le_of_lt h12θ_pos) h12θ_le L
    have hL_ge : C₁ * Real.log (n : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
    have h2 : (1 - δ) ^ L ≤ Real.exp (-2 * Real.log (n : ℝ)) := by
      rw [show (1 - δ) ^ L = Real.exp ((L : ℝ) * Real.log (1 - δ)) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1δ_pos]; ring]
      apply Real.exp_le_exp.mpr
      have hmul : C₁ * Real.log (n : ℝ) * (-Real.log (1 - δ)) = 2 * Real.log (n : ℝ) := by
        dsimp [C₁]; field_simp [ne_of_lt hlog_neg]
      nlinarith [hlog_neg]
    have h3 : Real.exp (-2 * Real.log (n : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
      rw [neg_mul, Real.exp_neg, show 2 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 2) by
        rw [Real.log_pow]; push_cast; rfl, Real.exp_log (by positivity)]
    linarith
  have hexp_1n : (1 + (1 - 2 * θ) ^ L) ^ n ≤ Real.exp 1 := by
    have h1 : 1 + (1 - 2 * θ) ^ L ≤ Real.exp (((n : ℝ) ^ 2)⁻¹) :=
      (by linarith : 1 + (1 - 2 * θ) ^ L ≤ 1 + ((n : ℝ) ^ 2)⁻¹).trans (by
        have := Real.add_one_le_exp (((n : ℝ) ^ 2)⁻¹); linarith)
    calc (1 + (1 - 2 * θ) ^ L) ^ n
        ≤ (Real.exp (((n : ℝ) ^ 2)⁻¹)) ^ n := pow_le_pow_left₀ (by positivity) h1 n
      _ = Real.exp ((n : ℝ) * ((n : ℝ) ^ 2)⁻¹) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [← div_eq_mul_inv, div_le_one (by positivity)]
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          nlinarith
  -- Bound `(n + 1)^L * exp 1 ≤ exp(C₂ (ln n)^2)`!
  have ha_eq : a = Real.exp (-B) := by
    dsimp [B]; rw [neg_neg, Real.exp_log (by
      dsimp [a]; have : 0 < (hammingBall (ZMod 2) n (t n)).card := card_hammingBall_pos n (t n); positivity)]
  have hL_le : (L : ℝ) ≤ C₁ * Real.log (n : ℝ) + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ C₁ * Real.log (n : ℝ) by positivity)
    linarith
  have hlogn1 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
    have h1 : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      nlinarith
    calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; push_cast; rfl
  have hpoly : ((n : ℝ) + 1) ^ L * Real.exp 1 ≤ Real.exp (C₂ * (Real.log (n : ℝ)) ^ 2) := by
    have hpos : 0 < ((n : ℝ) + 1) ^ L * Real.exp 1 := by positivity
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos 1)), Real.log_pow, Real.log_exp]
    dsimp [C₂]
    nlinarith [hlogn_gt1, hL_le, hlogn1]
  calc binReturnProb n (t n) b
      ≤ binReturnProb n (t n) L := hmono
    _ ≤ a * ((n : ℝ) + 1) ^ L * (1 + (1 - 2 * θ) ^ L) ^ n := hmix
    _ ≤ a * (((n : ℝ) + 1) ^ L * Real.exp 1) := by
        rw [mul_assoc]
        have ha_nn : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) n)
        have hpow_nn : 0 ≤ ((n : ℝ) + 1) ^ L := pow_nonneg (by linarith) L
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_1n hpow_nn) ha_nn
    _ ≤ Real.exp (-B) * Real.exp (C₂ * (Real.log (n : ℝ)) ^ 2) := by
        rw [ha_eq]
        exact mul_le_mul_of_nonneg_left hpoly (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-B + C₂ * (Real.log (n : ℝ)) ^ 2) := (Real.exp_add _ _).symm

end BinaryRadialMonotonicity

end InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve
