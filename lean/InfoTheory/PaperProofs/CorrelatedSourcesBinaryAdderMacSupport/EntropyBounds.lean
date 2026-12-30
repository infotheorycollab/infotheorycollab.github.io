import InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMacSupport.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

/-!
# Analytic Entropy Bounds, Lemma 1 (`lem:quad-entropy`), and Lemma 7 (`lem:wyner-max`)

Proves:
- Exact derivative / MVT Taylor upper and lower bounds for `b(z) = h₂((1 - z) / 2)`.
- Strict monotonicity and concavity of `φ(z) = b(√z)` on `[0, 1]`.
- **Lemma 1 (`lem:quad-entropy`)**: Single-slot unconditional and independent-input
  quadratic entropy bounds for the binary adder MAC.
- **Lemma 7 (`lem:wyner-max`)**: Extremality of the symmetric Wyner auxiliary
  `H(U, V | T) ≤ K(r) = 2 b(√r)` for every finite Markov chain `U — T — V`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMac

/-! ### 1. Auxiliary Function `gEnt(z) = ((1-z) ln(1-z) + (1+z) ln(1+z)) / 2` -/

/-- Auxiliary convex entropy-deficit function `g(z) = ((1-z) ln(1-z) + (1+z) ln(1+z)) / 2`. -/
noncomputable def gEnt (z : ℝ) : ℝ :=
  ((1 - z) * Real.log (1 - z) + (1 + z) * Real.log (1 + z)) / 2

lemma gEnt_zero : gEnt 0 = 0 := by simp [gEnt]

lemma gEnt_one : gEnt 1 = Real.log 2 := by
  unfold gEnt
  norm_num

lemma gEnt_even (z : ℝ) : gEnt (-z) = gEnt z := by
  unfold gEnt
  have h1 : 1 - -z = 1 + z := by ring
  have h2 : 1 + -z = 1 - z := by ring
  rw [h1, h2, add_comm]

lemma bEnt_eq_one_sub_L_gEnt {z : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1) :
    bEnt z = 1 - L_const * gEnt z := by
  unfold bEnt binaryEntropy negPLogP log2 L_const gEnt
  have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
  have hsub : 1 - (1 - z) / 2 = (1 + z) / 2 := by ring
  rw [hsub]
  have h1 : (if (1 - z) / 2 ≤ 0 then (0 : ℝ)
      else -((1 - z) / 2) * (Real.log ((1 - z) / 2) / Real.log 2)) =
      (1 - z) / 2 - ((1 - z) * Real.log (1 - z)) / (2 * Real.log 2) := by
    rcases eq_or_lt_of_le (show 0 ≤ 1 - z by linarith) with h | h
    · have : 1 - z = 0 := h.symm
      simp [this]
    · have hnot : ¬ (1 - z) / 2 ≤ 0 := by linarith
      simp only [hnot, ↓reduceIte]
      rw [Real.log_div (ne_of_gt h) (by norm_num : (2 : ℝ) ≠ 0)]
      field_simp [hlog]
      ring
  have h2 : (if (1 + z) / 2 ≤ 0 then (0 : ℝ)
      else -((1 + z) / 2) * (Real.log ((1 + z) / 2) / Real.log 2)) =
      (1 + z) / 2 - ((1 + z) * Real.log (1 + z)) / (2 * Real.log 2) := by
    rcases eq_or_lt_of_le (show 0 ≤ 1 + z by linarith) with h | h
    · have : 1 + z = 0 := h.symm
      simp [this]
    · have hnot : ¬ (1 + z) / 2 ≤ 0 := by linarith
      simp only [hnot, ↓reduceIte]
      rw [Real.log_div (ne_of_gt h) (by norm_num : (2 : ℝ) ≠ 0)]
      field_simp [hlog]
      ring
  rw [h1, h2]
  field_simp [hlog]
  ring

lemma hasDerivAt_gEnt {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) :
    HasDerivAt gEnt ((Real.log (1 + z) - Real.log (1 - z)) / 2) z := by
  have h1m : 1 - z ≠ 0 := by linarith
  have h1p : 1 + z ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)
  have hd2 : HasDerivAt (fun x : ℝ => 1 + x) 1 z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_add (hasDerivAt_id z)
  have hlog1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - z)) z := hd1.log h1m
  have hlog2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + z)) z := hd2.log h1p
  have hm1 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - z) + (1 - z) * (-1 / (1 - z))) z := hd1.fun_mul hlog1
  have hm2 : HasDerivAt (fun x : ℝ => (1 + x) * Real.log (1 + x))
      (1 * Real.log (1 + z) + (1 + z) * (1 / (1 + z))) z := hd2.fun_mul hlog2
  have hsum : HasDerivAt gEnt
      (((-1) * Real.log (1 - z) + (1 - z) * (-1 / (1 - z)) +
        (1 * Real.log (1 + z) + (1 + z) * (1 / (1 + z)))) / 2) z :=
    (hm1.fun_add hm2).div_const 2
  convert hsum using 1
  field_simp [h1m, h1p]
  ring

lemma hasDerivAt_gEnt' {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) :
    HasDerivAt (fun x => (Real.log (1 + x) - Real.log (1 - x)) / 2) (1 / (1 - z ^ 2)) z := by
  have h1m : 1 - z ≠ 0 := by linarith
  have h1p : 1 + z ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)
  have hd2 : HasDerivAt (fun x : ℝ => 1 + x) 1 z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_add (hasDerivAt_id z)
  have hlog1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - z)) z := hd1.log h1m
  have hlog2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + z)) z := hd2.log h1p
  have hsub := (hlog2.fun_sub hlog1).div_const 2
  convert hsub using 1
  have hsq : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
  rw [hsq]
  field_simp [h1m, h1p]
  ring

lemma continuousOn_gEnt : ContinuousOn gEnt (Set.Icc (-1) 1) := by
  have hc1 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have hc2 : Continuous (fun x : ℝ => (1 + x) * Real.log (1 + x)) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  exact ((hc1.add hc2).div_const 2).continuousOn

lemma continuousOn_bEnt : ContinuousOn bEnt (Set.Icc (-1) 1) := by
  have hcont : ContinuousOn (fun z => 1 - L_const * gEnt z) (Set.Icc (-1) 1) :=
    continuousOn_const.sub (continuousOn_const.mul continuousOn_gEnt)
  exact hcont.congr (fun z hz => bEnt_eq_one_sub_L_gEnt hz.1 hz.2)

/-! ### 2. Taylor Upper and Lower Bounds on `gEnt` and `bEnt` -/

/-- Helper: if `f 0 = 0`, `f' 0 = 0`, and `f'' ≥ 0` on `[0, c]`, then `f ≥ 0` on `[0, c]`. -/
private lemma nonneg_of_second_deriv_nonneg_Icc {f f' f'' : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (h1 : ∀ x ∈ Set.Icc (0 : ℝ) c, HasDerivAt f (f' x) x)
    (h2 : ∀ x ∈ Set.Icc (0 : ℝ) c, HasDerivAt f' (f'' x) x)
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) c, 0 ≤ f'' x) :
    ∀ x ∈ Set.Icc (0 : ℝ) c, 0 ≤ f x := by
  have hmono' : MonotoneOn f' (Set.Icc 0 c) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
      (fun x hx => (h2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (h2 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(h2 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
        exact hnn x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hf'_nn : ∀ x ∈ Set.Icc (0 : ℝ) c, 0 ≤ f' x := fun x hx => by
    rw [← hf'0]; exact hmono' ⟨le_rfl, hc⟩ hx hx.1
  have hmono : MonotoneOn f (Set.Icc 0 c) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
      (fun x hx => (h1 x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (h1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(h1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
        exact hf'_nn x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  intro x hx
  rw [← hf0]
  exact hmono ⟨le_rfl, hc⟩ hx hx.1

lemma gEnt_ge_quad {z : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1) : z ^ 2 / 2 ≤ gEnt z := by
  suffices h : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 / 2 ≤ gEnt x by
    by_cases hz : 0 ≤ z
    · exact h z ⟨hz, hz1⟩
    · have := h (-z) ⟨by linarith, by linarith⟩
      rwa [gEnt_even, neg_sq] at this
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [gEnt_one]; linarith [log_two_bounds.1]
  · have h := nonneg_of_second_deriv_nonneg_Icc hx.1
      (f := fun t => gEnt t - t ^ 2 / 2)
      (f' := fun t => (Real.log (1 + t) - Real.log (1 - t)) / 2 - t)
      (f'' := fun t => 1 / (1 - t ^ 2) - 1)
      (by simp [gEnt_zero]) (by simp)
      (fun t ht => by
        have h1 := hasDerivAt_gEnt (z := t) (by linarith [ht.1]) (by linarith [ht.2, hx1])
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        exact h1.fun_sub h2)
      (fun t ht => (hasDerivAt_gEnt' (z := t) (by linarith [ht.1]) (by linarith [ht.2, hx1])).fun_sub (hasDerivAt_id t))
      (fun t ht => by
        have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have hle : 1 - t ^ 2 ≤ 1 := by nlinarith [ht.1]
        have : 1 ≤ 1 / (1 - t ^ 2) := (one_le_div hden).mpr hle
        linarith)
      x ⟨hx.1, le_rfl⟩
    linarith

lemma gEnt_ge_quartic {z : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1) :
    z ^ 2 / 2 + z ^ 4 / 12 ≤ gEnt z := by
  suffices h : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 / 2 + x ^ 4 / 12 ≤ gEnt x by
    by_cases hz : 0 ≤ z
    · exact h z ⟨hz, hz1⟩
    · have := h (-z) ⟨by linarith, by linarith⟩
      rw [gEnt_even] at this
      convert this using 1; ring
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [gEnt_one]; linarith [log_two_bounds.1]
  · have h := nonneg_of_second_deriv_nonneg_Icc hx.1
      (f := fun t => gEnt t - (t ^ 2 / 2 + t ^ 4 / 12))
      (f' := fun t => (Real.log (1 + t) - Real.log (1 - t)) / 2 - (t + t ^ 3 / 3))
      (f'' := fun t => 1 / (1 - t ^ 2) - (1 + t ^ 2))
      (by simp [gEnt_zero]) (by simp)
      (fun t ht => by
        have h1 := hasDerivAt_gEnt (z := t) (by linarith [ht.1]) (by linarith [ht.2, hx1])
        have ha : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        have hb : HasDerivAt (fun s : ℝ => s ^ 4 / 12) (t ^ 3 / 3) t := by
          convert (hasDerivAt_pow 4 t).div_const 12 using 1; ring
        exact h1.fun_sub (ha.fun_add hb))
      (fun t ht => by
        have h1 := hasDerivAt_gEnt' (z := t) (by linarith [ht.1]) (by linarith [ht.2, hx1])
        have hb : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
          convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
        exact h1.fun_sub ((hasDerivAt_id t).fun_add hb))
      (fun t ht => by
        have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        rw [sub_nonneg, le_div_iff₀ hden]
        nlinarith [sq_nonneg (t ^ 2)])
      x ⟨hx.1, le_rfl⟩
    linarith

lemma gEnt_ge_sextic {z : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1) :
    z ^ 2 / 2 + z ^ 4 / 12 + z ^ 6 / 30 ≤ gEnt z := by
  suffices h : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 / 2 + x ^ 4 / 12 + x ^ 6 / 30 ≤ gEnt x by
    by_cases hz : 0 ≤ z
    · exact h z ⟨hz, hz1⟩
    · have := h (-z) ⟨by linarith, by linarith⟩
      rw [gEnt_even] at this
      convert this using 1; ring
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [gEnt_one]; linarith [log_two_bounds.1]
  · have h := nonneg_of_second_deriv_nonneg_Icc hx.1
      (f := fun t => gEnt t - (t ^ 2 / 2 + t ^ 4 / 12 + t ^ 6 / 30))
      (f' := fun t => (Real.log (1 + t) - Real.log (1 - t)) / 2 - (t + t ^ 3 / 3 + t ^ 5 / 5))
      (f'' := fun t => 1 / (1 - t ^ 2) - (1 + t ^ 2 + t ^ 4))
      (by simp [gEnt_zero]) (by simp)
      (fun t ht => by
        have h1 := hasDerivAt_gEnt (z := t) (by linarith [ht.1]) (by linarith [ht.2, hx1])
        have ha : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        have hb : HasDerivAt (fun s : ℝ => s ^ 4 / 12) (t ^ 3 / 3) t := by
          convert (hasDerivAt_pow 4 t).div_const 12 using 1; ring
        have hc : HasDerivAt (fun s : ℝ => s ^ 6 / 30) (t ^ 5 / 5) t := by
          convert (hasDerivAt_pow 6 t).div_const 30 using 1; ring
        exact h1.fun_sub ((ha.fun_add hb).fun_add hc))
      (fun t ht => by
        have h1 := hasDerivAt_gEnt' (z := t) (by linarith [ht.1]) (by linarith [ht.2, hx1])
        have hb : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
          convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
        have hc : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (t ^ 4) t := by
          convert (hasDerivAt_pow 5 t).div_const 5 using 1; ring
        exact h1.fun_sub (((hasDerivAt_id t).fun_add hb).fun_add hc))
      (fun t ht => by
        have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        rw [sub_nonneg, le_div_iff₀ hden]
        have : (1 + t ^ 2 + t ^ 4) * (1 - t ^ 2) = 1 - t ^ 6 := by ring
        rw [this]
        have : 0 ≤ t ^ 6 := by positivity
        linarith)
      x ⟨hx.1, le_rfl⟩
    linarith

lemma gEnt_le_quartic_tail {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    gEnt z ≤ z ^ 2 / 2 + z ^ 4 / (12 * (1 - z ^ 2)) := by
  have hden_z : 0 < 1 - z ^ 2 := by nlinarith
  have h := nonneg_of_second_deriv_nonneg_Icc hz0
    (f := fun t => t ^ 2 / 2 + t ^ 4 / (12 * (1 - z ^ 2)) - gEnt t)
    (f' := fun t => t + t ^ 3 / (3 * (1 - z ^ 2)) - (Real.log (1 + t) - Real.log (1 - t)) / 2)
    (f'' := fun t => 1 + t ^ 2 / (1 - z ^ 2) - 1 / (1 - t ^ 2))
    (by simp [gEnt_zero]) (by simp)
    (fun t ht => by
      have ha : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      have hb : HasDerivAt (fun s : ℝ => s ^ 4 / (12 * (1 - z ^ 2)))
          (t ^ 3 / (3 * (1 - z ^ 2))) t := by
        convert (hasDerivAt_pow 4 t).div_const (12 * (1 - z ^ 2)) using 1
        field_simp [ne_of_gt hden_z]; ring
      exact (ha.fun_add hb).fun_sub (hasDerivAt_gEnt (by linarith [ht.1]) (by linarith [ht.2])))
    (fun t ht => by
      have hb : HasDerivAt (fun s : ℝ => s ^ 3 / (3 * (1 - z ^ 2)))
          (t ^ 2 / (1 - z ^ 2)) t := by
        convert (hasDerivAt_pow 3 t).div_const (3 * (1 - z ^ 2)) using 1
        field_simp [ne_of_gt hden_z]; ring
      exact ((hasDerivAt_id t).fun_add hb).fun_sub (hasDerivAt_gEnt' (by linarith [ht.1]) (by linarith [ht.2])))
    (fun t ht => by
      have hden_t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hle : 1 - z ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h1 : 1 / (1 - t ^ 2) = 1 + t ^ 2 / (1 - t ^ 2) := by
        field_simp [ne_of_gt hden_t]; ring
      rw [h1]
      have h2 : t ^ 2 / (1 - t ^ 2) ≤ t ^ 2 / (1 - z ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg t) hden_z hle
      linarith)
    z ⟨hz0, le_rfl⟩
  linarith

lemma gEnt_le_sextic_tail {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    gEnt z ≤ z ^ 2 / 2 + z ^ 4 / 12 + z ^ 6 / (30 * (1 - z ^ 2)) := by
  have hden_z : 0 < 1 - z ^ 2 := by nlinarith
  have h := nonneg_of_second_deriv_nonneg_Icc hz0
    (f := fun t => t ^ 2 / 2 + t ^ 4 / 12 + t ^ 6 / (30 * (1 - z ^ 2)) - gEnt t)
    (f' := fun t => t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - z ^ 2)) -
      (Real.log (1 + t) - Real.log (1 - t)) / 2)
    (f'' := fun t => 1 + t ^ 2 + t ^ 4 / (1 - z ^ 2) - 1 / (1 - t ^ 2))
    (by simp [gEnt_zero]) (by simp)
    (fun t ht => by
      have ha : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      have hb : HasDerivAt (fun s : ℝ => s ^ 4 / 12) (t ^ 3 / 3) t := by
        convert (hasDerivAt_pow 4 t).div_const 12 using 1; ring
      have hc : HasDerivAt (fun s : ℝ => s ^ 6 / (30 * (1 - z ^ 2)))
          (t ^ 5 / (5 * (1 - z ^ 2))) t := by
        convert (hasDerivAt_pow 6 t).div_const (30 * (1 - z ^ 2)) using 1
        field_simp [ne_of_gt hden_z]; ring
      exact ((ha.fun_add hb).fun_add hc).fun_sub (hasDerivAt_gEnt (by linarith [ht.1]) (by linarith [ht.2])))
    (fun t ht => by
      have hb : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
      have hc : HasDerivAt (fun s : ℝ => s ^ 5 / (5 * (1 - z ^ 2)))
          (t ^ 4 / (1 - z ^ 2)) t := by
        convert (hasDerivAt_pow 5 t).div_const (5 * (1 - z ^ 2)) using 1
        field_simp [ne_of_gt hden_z]; ring
      exact (((hasDerivAt_id t).fun_add hb).fun_add hc).fun_sub
        (hasDerivAt_gEnt' (by linarith [ht.1]) (by linarith [ht.2])))
    (fun t ht => by
      have hden_t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hle : 1 - z ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h1 : 1 / (1 - t ^ 2) = 1 + t ^ 2 + t ^ 4 / (1 - t ^ 2) := by
        field_simp [ne_of_gt hden_t]; ring
      rw [h1]
      have h2 : t ^ 4 / (1 - t ^ 2) ≤ t ^ 4 / (1 - z ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hden_z hle
      linarith)
    z ⟨hz0, le_rfl⟩
  linarith

/-! ### 3. Consequences for `bEnt`, `H_dsbs`, `K_dsbs`, `F_env`, `G_env` -/

lemma bEnt_le_quad {z : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1) :
    bEnt z ≤ 1 - (L_const / 2) * z ^ 2 := by
  rw [bEnt_eq_one_sub_L_gEnt hz0 hz1]
  have := gEnt_ge_quad hz0 hz1
  nlinarith [L_const_pos]

lemma bEnt_le_quartic {z : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1) :
    bEnt z ≤ 1 - (L_const / 2) * z ^ 2 - (L_const / 12) * z ^ 4 := by
  rw [bEnt_eq_one_sub_L_gEnt hz0 hz1]
  have := gEnt_ge_quartic hz0 hz1
  nlinarith [L_const_pos]

lemma bEnt_le_sextic {z : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1) :
    bEnt z ≤ 1 - (L_const / 2) * z ^ 2 - (L_const / 12) * z ^ 4 - (L_const / 30) * z ^ 6 := by
  rw [bEnt_eq_one_sub_L_gEnt hz0 hz1]
  have := gEnt_ge_sextic hz0 hz1
  nlinarith [L_const_pos]

lemma bEnt_ge_quartic_tail {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    1 - (L_const / 2) * z ^ 2 - (L_const / (12 * (1 - z ^ 2))) * z ^ 4 ≤ bEnt z := by
  rw [bEnt_eq_one_sub_L_gEnt (by linarith) (le_of_lt hz1)]
  have := gEnt_le_quartic_tail hz0 hz1
  have heq : L_const * (z ^ 2 / 2 + z ^ 4 / (12 * (1 - z ^ 2))) =
      (L_const / 2) * z ^ 2 + (L_const / (12 * (1 - z ^ 2))) * z ^ 4 := by ring
  nlinarith [L_const_pos]

lemma bEnt_ge_sextic_tail {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    1 - (L_const / 2) * z ^ 2 - (L_const / 12) * z ^ 4 - (L_const / (30 * (1 - z ^ 2))) * z ^ 6 ≤ bEnt z := by
  rw [bEnt_eq_one_sub_L_gEnt (by linarith) (le_of_lt hz1)]
  have := gEnt_le_sextic_tail hz0 hz1
  have heq : L_const * (z ^ 2 / 2 + z ^ 4 / 12 + z ^ 6 / (30 * (1 - z ^ 2))) =
      (L_const / 2) * z ^ 2 + (L_const / 12) * z ^ 4 + (L_const / (30 * (1 - z ^ 2))) * z ^ 6 := by ring
  nlinarith [L_const_pos]

lemma bEnt_le_one {z : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1) : bEnt z ≤ 1 := by
  have := bEnt_le_quad hz0 hz1
  have hnn : 0 ≤ (L_const / 2) * z ^ 2 := mul_nonneg (by linarith [L_const_pos]) (sq_nonneg z)
  linarith

lemma bEnt_nonneg {z : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1) : 0 ≤ bEnt z := by
  unfold bEnt binaryEntropy
  exact add_nonneg (negPLogP_nonneg (by linarith)) (negPLogP_nonneg (by linarith))

lemma gEnt_monoOn : MonotoneOn gEnt (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (continuousOn_gEnt.mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩))
    (fun x hx => by
      rw [interior_Icc] at hx
      exact (hasDerivAt_gEnt (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_)
  rw [interior_Icc] at hx
  rw [(hasDerivAt_gEnt (by linarith [hx.1]) hx.2).deriv]
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have h2 : 1 - x ≤ 1 + x := by linarith [hx.1]
  have hlog : Real.log (1 - x) ≤ Real.log (1 + x) := Real.log_le_log h1 h2
  linarith

lemma bEnt_antiOn : AntitoneOn bEnt (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [bEnt_eq_one_sub_L_gEnt (by linarith [hx.1]) hx.2,
    bEnt_eq_one_sub_L_gEnt (by linarith [hy.1]) hy.2]
  have hg : gEnt x ≤ gEnt y := gEnt_monoOn hx hy hxy
  nlinarith [L_const_pos]

/-! ### 4. Monotonicity and Concavity of `φ(z) = b(√z)` on `[0, 1]` -/

/-- `φ(z) := b(√z)` on `[0, 1]`. -/
noncomputable def phiEnt (z : ℝ) : ℝ := bEnt (Real.sqrt z)

lemma phiEnt_antiOn : AntitoneOn phiEnt (Set.Icc 0 1) := by
  intro x hx y hy hxy
  unfold phiEnt
  refine bEnt_antiOn ⟨Real.sqrt_nonneg x, Real.sqrt_le_one.mpr hx.2⟩
    ⟨Real.sqrt_nonneg y, Real.sqrt_le_one.mpr hy.2⟩ (Real.sqrt_le_sqrt hxy)

/-- Auxiliary: `2u / (1 - u²) ≥ log((1 + u)/(1 - u))` for `u ∈ [0, 1)`. -/
private lemma two_mul_div_ge_log_ratio {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log (1 + u) - Real.log (1 - u) ≤ 2 * u / (1 - u ^ 2) := by
  let ψ : ℝ → ℝ := fun t => 2 * t / (1 - t ^ 2) - (Real.log (1 + t) - Real.log (1 - t))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt ψ (4 * t ^ 2 / (1 - t ^ 2) ^ 2) t := by
    intro t ht
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have h1m : 1 - t ≠ 0 := by linarith [ht.2]
    have h1p : 1 + t ≠ 0 := by linarith [ht.1]
    have hnum : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hden_d : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        convert hasDerivAt_pow 2 t using 1; ring
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub hp using 1; ring
    have hq := hnum.fun_div hden_d hden
    have hl := hasDerivAt_gEnt' (z := t) (by linarith [ht.1]) (by linarith [ht.2, hu1])
    have hlog : HasDerivAt (fun s => Real.log (1 + s) - Real.log (1 - s)) (2 / (1 - t ^ 2)) t := by
      have h2 := hl.const_mul 2
      convert h2 using 1
      · ext s; ring
      · ring
    have hsub := hq.fun_sub hlog
    convert hsub using 1
    field_simp [hden]
    ring
  have hmono : MonotoneOn ψ (Set.Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv]
        positivity)
  have h0 : ψ 0 = 0 := by simp [ψ]
  have hge : 0 ≤ ψ u := by rw [← h0]; exact hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  dsimp only [ψ] at hge
  linarith

lemma phiEnt_concaveOn : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) phiEnt := by
  let h : ℝ → ℝ := fun z => gEnt (Real.sqrt z)
  have hcont : ContinuousOn h (Set.Icc 0 1) :=
    continuousOn_gEnt.comp Real.continuous_sqrt.continuousOn
      (fun z hz => ⟨by linarith [Real.sqrt_nonneg z], Real.sqrt_le_one.mpr hz.2⟩)
  have hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt h ((Real.log (1 + Real.sqrt z) - Real.log (1 - Real.sqrt z)) / (4 * Real.sqrt z)) z := by
    intro z hz
    have hsqpos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz.1
    have hsq1 : Real.sqrt z < 1 := by
      rw [Real.sqrt_lt' one_pos]; linarith [hz.2]
    have hg := hasDerivAt_gEnt (by linarith : -1 < Real.sqrt z) hsq1
    have hs := Real.hasDerivAt_sqrt (ne_of_gt hz.1)
    have hcomp := hg.comp z hs
    have hval : (Real.log (1 + Real.sqrt z) - Real.log (1 - Real.sqrt z)) / 2 * (1 / (2 * Real.sqrt z)) =
        (Real.log (1 + Real.sqrt z) - Real.log (1 - Real.sqrt z)) / (4 * Real.sqrt z) := by
      field_simp [ne_of_gt hsqpos]; ring
    rw [hval] at hcomp
    exact hcomp
  have hderiv_mono : MonotoneOn (fun z => (Real.log (1 + Real.sqrt z) - Real.log (1 - Real.sqrt z)) / (4 * Real.sqrt z))
      (Set.Ioo (0 : ℝ) 1) := by
    let q : ℝ → ℝ := fun u => (Real.log (1 + u) - Real.log (1 - u)) / (4 * u)
    have hq_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt q ((2 * u / (1 - u ^ 2) - (Real.log (1 + u) - Real.log (1 - u))) / (4 * u ^ 2)) u := by
      intro u hu
      have hlog : HasDerivAt (fun s => Real.log (1 + s) - Real.log (1 - s)) (2 / (1 - u ^ 2)) u := by
        have h2 := (hasDerivAt_gEnt' (by linarith [hu.1]) hu.2).const_mul 2
        convert h2 using 1
        · ext s; ring
        · ring
      have hden : HasDerivAt (fun s : ℝ => 4 * s) 4 u := by
        simpa using (hasDerivAt_id u).const_mul 4
      have hdiv := hlog.fun_div hden (by linarith [hu.1])
      convert hdiv using 1
      have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
      have hu0 : u ≠ 0 := ne_of_gt hu.1
      field_simp [h1u, hu0]
    have hq_mono : MonotoneOn q (Set.Ioo 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
        (fun u hu => (hq_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu => by
          rw [interior_Ioo] at hu
          exact (hq_deriv u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Ioo] at hu
          rw [(hq_deriv u hu).deriv]
          have hnum := two_mul_div_ge_log_ratio (le_of_lt hu.1) hu.2
          exact div_nonneg (by linarith) (by positivity))
    intro x hx y hy hxy
    have hx' : Real.sqrt x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.sqrt_pos.mpr hx.1, (Real.sqrt_lt' one_pos).mpr (by linarith [hx.2])⟩
    have hy' : Real.sqrt y ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.sqrt_pos.mpr hy.1, (Real.sqrt_lt' one_pos).mpr (by linarith [hy.2])⟩
    exact hq_mono hx' hy' (Real.sqrt_le_sqrt hxy)
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) h := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) hcont
      (fun z hz => by
        rw [interior_Icc] at hz
        exact (hderiv z hz).differentiableAt.differentiableWithinAt)
      ?_
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    exact hderiv_mono hx hy hxy
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun z => 1 - L_const * h z) := by
    have h1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun _ : ℝ => (1 : ℝ)) := concaveOn_const 1 (convex_Icc 0 1)
    have h2 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z => L_const * h z) :=
      hconv.smul (le_of_lt L_const_pos)
    have h3 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun z => -(L_const * h z)) := h2.neg
    have h4 := h1.add h3
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    simpa [sub_eq_add_neg] using h4.2 hx hy ha hb hab
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have heq : ∀ z ∈ Set.Icc (0 : ℝ) 1, phiEnt z = 1 - L_const * h z := fun z hz => by
    unfold phiEnt
    exact bEnt_eq_one_sub_L_gEnt (by linarith [Real.sqrt_nonneg z]) (Real.sqrt_le_one.mpr hz.2)
  rw [heq x hx, heq y hy, heq (a • x + b • y) (convex_Icc 0 1 hx hy ha hb hab)]
  exact hconc.2 hx hy ha hb hab

/-! ### 5. Lemma 1 (`lem:quad-entropy`): Single-Slot Quadratic Entropy Bounds -/

/-- Exact chain-rule identity for binary adder output entropy:
    `H(Y) = b(s) + ((1 + s) / 2) * b((p_+ - p_-) / (p_+ + p_-))` (with second term `0` if `s = -1`). -/
lemma entropy_addFin3_chain (P : ProbDist (Bool × Bool)) :
    let Y := P.map (fun x => addFin3 x.1 x.2)
    let s := expect P (fun x => sign x.1 * sign x.2)
    let p_plus := P.pmf (true, true)
    let p_minus := P.pmf (false, false)
    shannonEntropy Y = bEnt s +
      if p_plus + p_minus = 0 then 0
      else ((1 + s) / 2) * bEnt ((p_plus - p_minus) / (p_plus + p_minus)) := by
  dsimp only
  set p_pp := P.pmf (true, true)
  set p_mm := P.pmf (false, false)
  set p_pm := P.pmf (true, false)
  set p_mp := P.pmf (false, true)
  have hsum : p_pp + p_pm + p_mp + p_mm = 1 := by
    have h1 := P.sum_one
    rw [Fintype.sum_prod_type] at h1
    simp only [Fintype.sum_bool] at h1
    linarith
  have hs : expect P (fun x => sign x.1 * sign x.2) = p_pp + p_mm - p_pm - p_mp := by
    unfold expect
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, sign_true, sign_false]
    ring
  have hp0 : (1 - expect P (fun x => sign x.1 * sign x.2)) / 2 = p_pm + p_mp := by linarith
  have hp1 : (1 + expect P (fun x => sign x.1 * sign x.2)) / 2 = p_pp + p_mm := by linarith
  have hYpmf : ∀ y : Fin 3, (P.map (fun x => addFin3 x.1 x.2)).pmf y =
      match y with
      | ⟨0, _⟩ => p_mm
      | ⟨1, _⟩ => p_pm + p_mp
      | ⟨2, _⟩ => p_pp := by
    intro y
    unfold ProbDist.map
    dsimp only
    rw [Fintype.sum_prod_type]
    fin_cases y <;> simp [Fintype.sum_bool, addFin3, p_pp, p_mm, p_pm, p_mp] <;> ring
  have hHY : shannonEntropy (P.map (fun x => addFin3 x.1 x.2)) =
      negPLogP p_mm + negPLogP (p_pm + p_mp) + negPLogP p_pp := by
    unfold shannonEntropy
    rw [Fin.sum_univ_three]
    simp only [hYpmf]
  rw [hHY]
  have hb : bEnt (expect P (fun x => sign x.1 * sign x.2)) =
      negPLogP (p_pm + p_mp) + negPLogP (p_pp + p_mm) := by
    unfold bEnt binaryEntropy
    rw [hp0]
    have hsub : 1 - (p_pm + p_mp) = p_pp + p_mm := by linarith
    rw [hsub]
  simp only [hb, hp1]
  have hpp0 : 0 ≤ p_pp := P.nonneg (true, true)
  have hmm0 : 0 ≤ p_mm := P.nonneg (false, false)
  by_cases hzero : p_pp + p_mm = 0
  · have h1 : p_pp = 0 := by linarith
    have h2 : p_mm = 0 := by linarith
    simp [hzero, h1, h2, negPLogP_zero]
  · simp only [hzero, ↓reduceIte]
    have hpos : 0 < p_pp + p_mm := lt_of_le_of_ne (by linarith) (Ne.symm hzero)
    have hq1 : (1 - (p_pp - p_mm) / (p_pp + p_mm)) / 2 = p_mm / (p_pp + p_mm) := by
      field_simp [hzero]; ring
    have hq2 : 1 - p_mm / (p_pp + p_mm) = p_pp / (p_pp + p_mm) := by
      field_simp [hzero]; ring
    unfold bEnt binaryEntropy
    rw [hq1, hq2]
    have hmul : ∀ a b : ℝ, 0 ≤ a → 0 < b →
        negPLogP a = b * negPLogP (a / b) + (a / b) * negPLogP b := by
      intro a b ha hb
      unfold negPLogP
      rcases eq_or_lt_of_le ha with rfl | hapos
      · simp
      · have hab : 0 < a / b := div_pos hapos hb
        have hnot1 : ¬ a ≤ 0 := not_le.mpr hapos
        have hnot2 : ¬ a / b ≤ 0 := not_le.mpr hab
        have hnot3 : ¬ b ≤ 0 := not_le.mpr hb
        simp only [hnot1, hnot2, hnot3, ↓reduceIte]
        rw [log2_div_pos hapos hb]
        field_simp [ne_of_gt hb]
        ring
    have h1 := hmul p_mm (p_pp + p_mm) hmm0 hpos
    have h2 := hmul p_pp (p_pp + p_mm) hpp0 hpos
    have hsum_div : p_mm / (p_pp + p_mm) + p_pp / (p_pp + p_mm) = 1 := by
      field_simp [hzero]; ring
    have hcomb : (p_mm / (p_pp + p_mm)) * negPLogP (p_pp + p_mm) +
        (p_pp / (p_pp + p_mm)) * negPLogP (p_pp + p_mm) = negPLogP (p_pp + p_mm) := by
      rw [← add_mul, hsum_div, one_mul]
    linarith

/-- **Lemma 1, Part 1 (`lem:quad-entropy`)**: Unconditional single-slot quadratic entropy bound. -/
theorem quad_entropy_uncond (P : ProbDist (Bool × Bool)) :
    let Y := P.map (fun x => addFin3 x.1 x.2)
    let s := expect P (fun x => sign x.1 * sign x.2)
    shannonEntropy Y ≤ F_env s ∧ F_env s ≤ 3 / 2 + s / 2 - (L_const / 2) * s ^ 2 := by
  dsimp only
  set s := expect P (fun x => sign x.1 * sign x.2)
  have hs_abs : -1 ≤ s ∧ s ≤ 1 := by
    constructor
    · calc (-1 : ℝ) = expect P (fun _ => -1) := (expect_const P (-1)).symm
        _ ≤ s := expect_mono P (fun x => by cases x.1 <;> cases x.2 <;> norm_num [sign])
    · calc s ≤ expect P (fun _ => 1) := expect_mono P (fun x => by cases x.1 <;> cases x.2 <;> norm_num [sign])
        _ = 1 := expect_const P 1
  constructor
  · rw [entropy_addFin3_chain P]
    unfold F_env
    split_ifs with h
    · have h1 : 0 ≤ (1 + s) / 2 := by linarith [hs_abs.1]
      linarith
    · have hpp0 : 0 ≤ P.pmf (true, true) := P.nonneg (true, true)
      have hmm0 : 0 ≤ P.pmf (false, false) := P.nonneg (false, false)
      have hpos : 0 < P.pmf (true, true) + P.pmf (false, false) :=
        lt_of_le_of_ne (by linarith) (Ne.symm h)
      have hratio0 : -1 ≤ (P.pmf (true, true) - P.pmf (false, false)) /
          (P.pmf (true, true) + P.pmf (false, false)) := by
        rw [le_div_iff₀ hpos]; linarith
      have hratio1 : (P.pmf (true, true) - P.pmf (false, false)) /
          (P.pmf (true, true) + P.pmf (false, false)) ≤ 1 := by
        rw [div_le_iff₀ hpos]; linarith
      have hb1 : bEnt ((P.pmf (true, true) - P.pmf (false, false)) /
          (P.pmf (true, true) + P.pmf (false, false))) ≤ 1 := bEnt_le_one hratio0 hratio1
      have h1s : 0 ≤ (1 + s) / 2 := by linarith [hs_abs.1]
      nlinarith
  · unfold F_env
    have hb := bEnt_le_quad hs_abs.1 hs_abs.2
    linarith

/-- Helper identity: for `u ∈ [0, 1]`, `b(u²) + ((1+u²)/2) b(2u/(1+u²)) = 2 b(u) - (1-u²)/2`. -/
lemma G_env_eq_chain {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    bEnt (u ^ 2) + ((1 + u ^ 2) / 2) * bEnt (2 * u / (1 + u ^ 2)) =
      2 * bEnt u - (1 - u ^ 2) / 2 := by
  let P₁ : ProbDist Bool := ProbDist.bernoulli ((1 + u) / 2) (by linarith) (by linarith)
  let P := P₁.prod P₁
  have hs : expect P (fun x => sign x.1 * sign x.2) = u ^ 2 := by
    unfold expect P ProbDist.prod P₁ ProbDist.bernoulli
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, sign_true, sign_false, ↓reduceIte, Bool.false_eq_true]
    ring
  have hpp : P.pmf (true, true) = ((1 + u) / 2) ^ 2 := by
    simp [P, ProbDist.prod, P₁, ProbDist.bernoulli]; ring
  have hmm : P.pmf (false, false) = ((1 - u) / 2) ^ 2 := by
    simp [P, ProbDist.prod, P₁, ProbDist.bernoulli]; ring
  have hsum_pm : P.pmf (true, true) + P.pmf (false, false) = (1 + u ^ 2) / 2 := by
    rw [hpp, hmm]; ring
  have hdiff_pm : P.pmf (true, true) - P.pmf (false, false) = u := by
    rw [hpp, hmm]; ring
  have hchain := entropy_addFin3_chain P
  simp only [hs, hsum_pm, hdiff_pm] at hchain
  have hne : (1 + u ^ 2) / 2 ≠ 0 := by positivity
  simp only [hne, ↓reduceIte] at hchain
  have hrat : u / ((1 + u ^ 2) / 2) = 2 * u / (1 + u ^ 2) := by field_simp
  rw [hrat] at hchain
  -- Now compute `shannonEntropy (P.map addFin3)` directly as `H(P) - (1 - u²)/2`:
  have hHP : shannonEntropy P = 2 * bEnt u := by
    rw [shannonEntropy_prod]
    have hP1 : shannonEntropy P₁ = bEnt u := by
      unfold shannonEntropy P₁ ProbDist.bernoulli bEnt binaryEntropy
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      have h1 : 1 - (1 + u) / 2 = (1 - u) / 2 := by ring
      have h2 : 1 - (1 - u) / 2 = (1 + u) / 2 := by ring
      rw [h1, h2, add_comm]
    rw [hP1]; ring
  have hHY : shannonEntropy (P.map (fun x => addFin3 x.1 x.2)) =
      shannonEntropy P - (1 - u ^ 2) / 2 := by
    have hpm : P.pmf (true, false) = (1 - u ^ 2) / 4 := by
      simp [P, ProbDist.prod, P₁, ProbDist.bernoulli]; ring
    have hmp : P.pmf (false, true) = (1 - u ^ 2) / 4 := by
      simp [P, ProbDist.prod, P₁, ProbDist.bernoulli]; ring
    have hYpmf : shannonEntropy (P.map (fun x => addFin3 x.1 x.2)) =
        negPLogP (P.pmf (false, false)) + negPLogP (P.pmf (true, false) + P.pmf (false, true)) +
        negPLogP (P.pmf (true, true)) := by
      unfold shannonEntropy ProbDist.map
      rw [Fin.sum_univ_three]
      simp [Fintype.sum_prod_type, Fintype.sum_bool, addFin3, add_comm]
    have hPsum : shannonEntropy P =
        negPLogP (P.pmf (true, true)) + negPLogP (P.pmf (true, false)) +
        negPLogP (P.pmf (false, true)) + negPLogP (P.pmf (false, false)) := by
      unfold shannonEntropy
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      ring
    rw [hYpmf, hPsum, hpm, hmp]
    set q := (1 - u ^ 2) / 4
    have hq0 : 0 ≤ q := by dsimp only [q]; nlinarith [hu0, hu1]
    have h2q : q + q = 2 * q := by ring
    rw [h2q]
    have hkey : negPLogP (2 * q) = 2 * negPLogP q - 2 * q := by
      rcases eq_or_lt_of_le hq0 with h | hqpos
      · have : q = 0 := h.symm; simp [this, negPLogP_zero]
      · unfold negPLogP
        have hnot1 : ¬ 2 * q ≤ 0 := by linarith
        have hnot2 : ¬ q ≤ 0 := by linarith
        simp only [hnot1, hnot2, ↓reduceIte]
        rw [log2_mul_pos (by norm_num) hqpos]
        have hlog2_2 : log2 2 = 1 := by unfold log2; exact div_self (ne_of_gt log2_pos)
        rw [hlog2_2]; ring
    rw [hkey]; dsimp only [q]; ring
  linarith

/-- **Lemma 1, Part 2 (`lem:quad-entropy`)**: Independent-input single-slot quadratic entropy bound. -/
theorem quad_entropy_indep (P₁ P₂ : ProbDist Bool) :
    let P := P₁.prod P₂
    let Y := P.map (fun x => addFin3 x.1 x.2)
    let t := expect P₁ sign * expect P₂ sign
    shannonEntropy Y ≤ 3 / 2 + (1 / 2 - L_const) * t - (L_const / 6) * t ^ 2 ∧
    (0 ≤ t → shannonEntropy Y ≤ G_env t) := by
  dsimp only
  set a := expect P₁ sign
  set b' := expect P₂ sign
  set t := a * b'
  have ha_abs : -1 ≤ a ∧ a ≤ 1 := by
    constructor
    · calc (-1 : ℝ) = expect P₁ (fun _ => -1) := (expect_const P₁ (-1)).symm
        _ ≤ a := expect_mono P₁ (fun x => by cases x <;> norm_num [sign])
    · calc a ≤ expect P₁ (fun _ => 1) := expect_mono P₁ (fun x => by cases x <;> norm_num [sign])
        _ = 1 := expect_const P₁ 1
  have hb_abs : -1 ≤ b' ∧ b' ≤ 1 := by
    constructor
    · calc (-1 : ℝ) = expect P₂ (fun _ => -1) := (expect_const P₂ (-1)).symm
        _ ≤ b' := expect_mono P₂ (fun x => by cases x <;> norm_num [sign])
    · calc b' ≤ expect P₂ (fun _ => 1) := expect_mono P₂ (fun x => by cases x <;> norm_num [sign])
        _ = 1 := expect_const P₂ 1
  have ht_abs : -1 ≤ t ∧ t ≤ 1 := by
    constructor <;> nlinarith [ha_abs.1, ha_abs.2, hb_abs.1, hb_abs.2]
  have hs_eq : expect (P₁.prod P₂) (fun x => sign x.1 * sign x.2) = t := by
    unfold expect ProbDist.prod
    rw [Fintype.sum_prod_type]
    simp only [t, a, b', expect, Fintype.sum_bool, sign_true, sign_false]
    ring
  have hG : 0 ≤ t → shannonEntropy ((P₁.prod P₂).map (fun x => addFin3 x.1 x.2)) ≤ G_env t := by
    intro ht0
    have hchain := entropy_addFin3_chain (P₁.prod P₂)
    simp only [hs_eq] at hchain
    have hP1t : P₁.pmf true = (1 + a) / 2 := by
      have h1 := P₁.sum_one; rw [Fintype.sum_bool] at h1
      have h2 : a = P₁.pmf true - P₁.pmf false := by
        unfold a expect; rw [Fintype.sum_bool]; simp [sign]; ring
      linarith
    have hP1f : P₁.pmf false = (1 - a) / 2 := by
      have h1 := P₁.sum_one; rw [Fintype.sum_bool] at h1; linarith
    have hP2t : P₂.pmf true = (1 + b') / 2 := by
      have h1 := P₂.sum_one; rw [Fintype.sum_bool] at h1
      have h2 : b' = P₂.pmf true - P₂.pmf false := by
        unfold b' expect; rw [Fintype.sum_bool]; simp [sign]; ring
      linarith
    have hP2f : P₂.pmf false = (1 - b') / 2 := by
      have h1 := P₂.sum_one; rw [Fintype.sum_bool] at h1; linarith
    have hsum_pm : (P₁.prod P₂).pmf (true, true) + (P₁.prod P₂).pmf (false, false) = (1 + t) / 2 := by
      simp only [ProbDist.prod, hP1t, hP1f, hP2t, hP2f, t]; ring
    have hdiff_pm : (P₁.prod P₂).pmf (true, true) - (P₁.prod P₂).pmf (false, false) = (a + b') / 2 := by
      simp only [ProbDist.prod, hP1t, hP1f, hP2t, hP2f]; ring
    simp only [hsum_pm, hdiff_pm] at hchain
    have hne : (1 + t) / 2 ≠ 0 := by linarith
    simp only [hne, ↓reduceIte] at hchain
    have hrat : (a + b') / 2 / ((1 + t) / 2) = (a + b') / (1 + t) := by
      field_simp [show 1 + t ≠ 0 by linarith]
    rw [hrat] at hchain
    -- Use `|a + b'| ≥ 2 √t` since `t = a * b' ≥ 0` implies `a` and `b'` have the same sign:
    have hamgm : 2 * Real.sqrt t ≤ |a + b'| := by
      have hsq : (2 * Real.sqrt t) ^ 2 ≤ (a + b') ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ht0]
        have : (a + b') ^ 2 - 4 * (a * b') = (a - b') ^ 2 := by ring
        nlinarith [sq_nonneg (a - b')]
      have h1 : 0 ≤ 2 * Real.sqrt t := by positivity
      nlinarith [sq_abs (a + b'), abs_nonneg (a + b')]
    have hab_le : |a + b'| ≤ 1 + t := by
      rw [abs_le]
      constructor <;> nlinarith [ha_abs.1, ha_abs.2, hb_abs.1, hb_abs.2]
    have h1t_pos : 0 < 1 + t := by linarith
    have hdiv_ge : 2 * Real.sqrt t / (1 + t) ≤ |(a + b') / (1 + t)| := by
      rw [abs_div, abs_of_pos h1t_pos]
      exact div_le_div_of_nonneg_right hamgm (le_of_lt h1t_pos)
    have hdiv_le1 : |(a + b') / (1 + t)| ≤ 1 := by
      rw [abs_div, abs_of_pos h1t_pos, div_le_one h1t_pos]
      exact hab_le
    have hb_even_abs : bEnt ((a + b') / (1 + t)) = bEnt |(a + b') / (1 + t)| := by
      rcases le_or_gt 0 ((a + b') / (1 + t)) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, bEnt_even]
    have hb_le : bEnt ((a + b') / (1 + t)) ≤ bEnt (2 * Real.sqrt t / (1 + t)) := by
      rw [hb_even_abs]
      exact bEnt_antiOn ⟨by positivity, le_trans hdiv_ge hdiv_le1⟩ ⟨abs_nonneg _, hdiv_le1⟩ hdiv_ge
    have hGeq := G_env_eq_chain (Real.sqrt_nonneg t) (Real.sqrt_le_one.mpr ht_abs.2)
    rw [Real.sq_sqrt ht0] at hGeq
    unfold G_env
    rw [hchain]
    nlinarith [show 0 ≤ (1 + t) / 2 by linarith]
  refine ⟨?_, hG⟩
  by_cases ht0 : 0 ≤ t
  · have h1 := hG ht0
    unfold G_env at h1
    have hsq : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht_abs.2
    have hb := bEnt_le_quartic (by linarith [Real.sqrt_nonneg t]) hsq
    have hsq2 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0
    have hsq4 : (Real.sqrt t) ^ 4 = t ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
    rw [hsq2, hsq4] at hb
    linarith
  · push_neg at ht0
    have h1 := (quad_entropy_uncond (P₁.prod P₂)).1
    have h2 := (quad_entropy_uncond (P₁.prod P₂)).2
    rw [hs_eq] at h1 h2
    have hL : (1.44269504 : ℝ) < L_const := L_const_bounds.1
    nlinarith [ht_abs.1]

/-- Combined statement of **Lemma 1 (`lem:quad-entropy`)**. -/
theorem quad_entropy_bounds :
    (∀ P : ProbDist (Bool × Bool),
      let Y := P.map (fun x => addFin3 x.1 x.2)
      let s := expect P (fun x => sign x.1 * sign x.2)
      shannonEntropy Y ≤ F_env s ∧ F_env s ≤ 3 / 2 + s / 2 - (L_const / 2) * s ^ 2) ∧
    (∀ P₁ P₂ : ProbDist Bool,
      let P := P₁.prod P₂
      let Y := P.map (fun x => addFin3 x.1 x.2)
      let t := expect P₁ sign * expect P₂ sign
      shannonEntropy Y ≤ 3 / 2 + (1 / 2 - L_const) * t - (L_const / 6) * t ^ 2 ∧
      (0 ≤ t → shannonEntropy Y ≤ G_env t)) :=
  ⟨quad_entropy_uncond, quad_entropy_indep⟩

/-! ### 6. Lemma 7 (`lem:wyner-max`): Extremality of the Symmetric Wyner Auxiliary -/

/-- Helper: conditional distribution of `X` given `T = t` (for `P_T(t) > 0`). -/
noncomputable def condProbBool {τ : Type*} [Fintype τ] (P : ProbDist (Bool × τ)) (t : τ)
    (ht : 0 < P.snd.pmf t) : ProbDist Bool where
  pmf := fun x => P.pmf (x, t) / P.snd.pmf t
  nonneg := fun x => div_nonneg (P.nonneg (x, t)) (le_of_lt ht)
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt ht)

lemma condEntropy_eq_sum_cond {α τ : Type*} [Fintype α] [Fintype τ]
    (P : ProbDist (α × τ)) :
    condEntropy P = ∑ t : τ, if h : 0 < P.snd.pmf t then
      P.snd.pmf t * shannonEntropy
        ⟨fun a => P.pmf (a, t) / P.snd.pmf t,
         fun a => div_nonneg (P.nonneg (a, t)) (le_of_lt h),
         by rw [← Finset.sum_div]; exact div_self (ne_of_gt h)⟩
      else 0 := by
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : 0 < P.snd.pmf t
  · simp only [ht, ↓reduceDIte]
    rw [Finset.mul_sum]
    have hterm : ∀ a : α, negPLogP (P.pmf (a, t)) =
        P.snd.pmf t * negPLogP (P.pmf (a, t) / P.snd.pmf t) +
        (P.pmf (a, t) / P.snd.pmf t) * negPLogP (P.snd.pmf t) := by
      intro a
      unfold negPLogP
      rcases eq_or_lt_of_le (P.nonneg (a, t)) with h0 | hapos
      · rw [← h0]; simp
      · have hab : 0 < P.pmf (a, t) / P.snd.pmf t := div_pos hapos ht
        simp only [not_le.mpr hapos, not_le.mpr hab, not_le.mpr ht, ↓reduceIte]
        rw [log2_div_pos hapos ht]
        field_simp [ne_of_gt ht]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    have hsum : ∑ a : α, P.pmf (a, t) = P.snd.pmf t := rfl
    rw [hsum, div_self (ne_of_gt ht), one_mul]
    ring
  · simp only [ht, ↓reduceDIte]
    have ht0 : P.snd.pmf t = 0 := le_antisymm (le_of_not_gt ht) (P.snd.nonneg t)
    have ha0 : ∀ a : α, P.pmf (a, t) = 0 := fun a => by
      have hle : P.pmf (a, t) ≤ P.snd.pmf t :=
        Finset.single_le_sum (fun x _ => P.nonneg (x, t)) (Finset.mem_univ a)
      linarith [P.nonneg (a, t)]
    simp [ht0, ha0, negPLogP_zero]

/-- If `condMutualInfo Q = 0` on `α × β × γ`, then `Q.pmf (a, b, c) = (condIndepDist Q).pmf (a, b, c)`. -/
lemma pmf_eq_condIndep_of_cmi_zero {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Q : ProbDist (α × β × γ)) (hcmi : condMutualInfo Q = 0) :
    ∀ a b c, Q.pmf (a, b, c) = (condIndepDist Q).pmf (a, b, c) := by
  classical
  have hkl : klDivergence Q (condIndepDist Q) = 0 := by
    rw [← condMutualInfo_eq_klDivergence Q]; exact hcmi
  have hac : AbsCont Q (condIndepDist Q) := by
    intro ⟨a, b, c⟩ h0
    by_contra hne
    have hpos : 0 < Q.pmf (a, b, c) := lt_of_le_of_ne (Q.nonneg _) (Ne.symm hne)
    -- `condIndepDist Q` is positive whenever `Q.pmf (a, b, c) > 0`:
    have hPxz : 0 < (Q.map (fun t => (t.1, t.2.2))).pmf (a, c) := by
      unfold ProbDist.map; dsimp only
      have hle : Q.pmf (a, b, c) ≤ ∑ x : α × β × γ, if (x.1, x.2.2) = (a, c) then Q.pmf x else 0 := by
        simpa using Finset.single_le_sum (f := fun x : α × β × γ => if (x.1, x.2.2) = (a, c) then Q.pmf x else 0)
          (fun x _ => by split_ifs <;> [exact Q.nonneg _; exact le_rfl]) (Finset.mem_univ (a, b, c))
      convert lt_of_lt_of_le hpos hle
    have hPyz : 0 < (Q.map (fun t => (t.2.1, t.2.2))).pmf (b, c) := by
      unfold ProbDist.map; dsimp only
      have hle : Q.pmf (a, b, c) ≤ ∑ x : α × β × γ, if (x.2.1, x.2.2) = (b, c) then Q.pmf x else 0 := by
        simpa using Finset.single_le_sum (f := fun x : α × β × γ => if (x.2.1, x.2.2) = (b, c) then Q.pmf x else 0)
          (fun x _ => by split_ifs <;> [exact Q.nonneg _; exact le_rfl]) (Finset.mem_univ (a, b, c))
      convert lt_of_lt_of_le hpos hle
    have hPz : 0 < (Q.map (fun t => t.2.2)).pmf c := by
      unfold ProbDist.map; dsimp only
      have hle : Q.pmf (a, b, c) ≤ ∑ x : α × β × γ, if x.2.2 = c then Q.pmf x else 0 := by
        simpa using Finset.single_le_sum (f := fun x : α × β × γ => if x.2.2 = c then Q.pmf x else 0)
          (fun x _ => by split_ifs <;> [exact Q.nonneg _; exact le_rfl]) (Finset.mem_univ (a, b, c))
      convert lt_of_lt_of_le hpos hle
    unfold condIndepDist at h0
    dsimp only at h0
    simp only [ne_of_gt hPz, ↓reduceIte] at h0
    have hpos' : 0 < (Q.map (fun t => (t.1, t.2.2))).pmf (a, c) *
        (Q.map (fun t => (t.2.1, t.2.2))).pmf (b, c) / (Q.map (fun t => t.2.2)).pmf c :=
      div_pos (mul_pos hPxz hPyz) hPz
    linarith
  have hpinsk := pinsker_inequality Q (condIndepDist Q) hac
  rw [hkl, mul_zero] at hpinsk
  have htv0 : tvDistance Q (condIndepDist Q) = 0 := by nlinarith [sq_nonneg (tvDistance Q (condIndepDist Q))]
  unfold tvDistance at htv0
  have hsum0 : ∑ x : α × β × γ, |Q.pmf x - (condIndepDist Q).pmf x| = 0 := by linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => abs_nonneg _)).mp hsum0
  intro a b c
  have h1 := hall (a, b, c) (Finset.mem_univ _)
  exact sub_eq_zero.mp (abs_eq_zero.mp h1)

/-- **Lemma 7 (`lem:wyner-max`)**: For `(U, V) ~ DSBS((1-r)/2)` (`r ∈ [0, 1)`) and every finite
    auxiliary random variable `T` satisfying the Markov chain `U — T — V`,
    `H(U, V | T) ≤ K(r) = 2 b(√r)`. -/
theorem wyner_aux_max {τ : Type*} [Fintype τ] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (J : ProbDist ((Bool × Bool) × τ))
    (hUV : J.fst = dsbs r (by linarith) (le_of_lt hr1))
    (hMarkov : IsMarkovChain (J.map (fun z => (z.1.1, z.2, z.1.2)))) :
    condEntropy J ≤ K_dsbs r := by
  classical
  -- Unpack Markov chain: `condMutualInfo Q = 0` for `Q = J.map (fun z => (z.1.1, z.1.2, z.2))`.
  set Q : ProbDist (Bool × Bool × τ) := J.map (fun z => (z.1.1, z.1.2, z.2))
  have hcmi : condMutualInfo Q = 0 := by
    unfold IsMarkovChain at hMarkov
    rw [map_comp_eq] at hMarkov
    exact hMarkov
  have hind := pmf_eq_condIndep_of_cmi_zero Q hcmi
  have hQpmf : ∀ u v t, Q.pmf (u, v, t) = J.pmf ((u, v), t) := fun u v t => by
    unfold Q ProbDist.map; dsimp only
    rw [Finset.sum_eq_single ((u, v), t)]
    · simp
    · intro x _ hne
      have : (x.1.1, x.1.2, x.2) ≠ (u, v, t) := by
        intro h; apply hne
        rcases x with ⟨⟨u', v'⟩, t'⟩
        simp only [Prod.mk.injEq] at h
        rw [h.1, h.2.1, h.2.2]
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Define `P_T = J.snd`, `P_UT = J.map (u, t)`, `P_VT = J.map (v, t)`:
  set P_T : ProbDist τ := J.snd
  set P_UT : ProbDist (Bool × τ) := J.map (fun z => (z.1.1, z.2))
  set P_VT : ProbDist (Bool × τ) := J.map (fun z => (z.1.2, z.2))
  have hPT_eq : (Q.map (fun x => x.2.2)) = P_T := by
    have h1 : Q.map (fun x => x.2.2) = J.map Prod.snd := by
      unfold Q; rw [map_comp_eq]; rfl
    rw [h1]
    unfold P_T ProbDist.snd ProbDist.map; congr; funext t
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun uv _ => ?_
    rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPUT_eq : (Q.map (fun x => (x.1, x.2.2))) = P_UT := by
    rw [map_comp_eq]; rfl
  have hPVT_eq : (Q.map (fun x => (x.2.1, x.2.2))) = P_VT := by
    rw [map_comp_eq]; rfl
  have hPUT_snd : P_UT.snd = P_T := by
    have h1 : P_UT.snd = P_UT.map Prod.snd := by
      unfold ProbDist.snd ProbDist.map; congr; funext t
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, show P_UT.map Prod.snd = Q.map (fun x => x.2.2) from by
      unfold P_UT Q; rw [map_comp_eq, map_comp_eq]; rfl, hPT_eq]
  have hPVT_snd : P_VT.snd = P_T := by
    have h1 : P_VT.snd = P_VT.map Prod.snd := by
      unfold ProbDist.snd ProbDist.map; congr; funext t
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, show P_VT.map Prod.snd = Q.map (fun x => x.2.2) from by
      unfold P_VT Q; rw [map_comp_eq, map_comp_eq]; rfl, hPT_eq]
  -- For each `t` with `P_T(t) > 0`, conditional law `(U, V) | T = t` is `P_{U|t} × P_{V|t}`,
  -- so `H(U, V | T) = H(U | T) + H(V | T)`:
  have hH_split : condEntropy J = condEntropy P_UT + condEntropy P_VT := by
    have hQJ : shannonEntropy Q = shannonEntropy J := by
      let e : (Bool × Bool) × τ ≃ Bool × Bool × τ := Equiv.prodAssoc Bool Bool τ
      exact shannonEntropy_map_equiv e J
    unfold condEntropy
    unfold condMutualInfo at hcmi
    rw [hPUT_eq, hPVT_eq, hPT_eq, hQJ] at hcmi
    rw [hPUT_snd, hPVT_snd]
    linarith
  -- Conditional means `a(t) = E[U | T = t]` and `b'(t) = E[V | T = t]`:
  let a : τ → ℝ := fun t =>
    if h : 0 < P_T.pmf t then expect (condProbBool P_UT t (by rwa [hPUT_snd])) sign else 0
  let b' : τ → ℝ := fun t =>
    if h : 0 < P_T.pmf t then expect (condProbBool P_VT t (by rwa [hPVT_snd])) sign else 0
  have ha_abs : ∀ t, a t ^ 2 ∈ Set.Icc (0 : ℝ) 1 := fun t => by
    refine ⟨sq_nonneg _, ?_⟩
    dsimp only [a]
    split_ifs with h
    · set P := condProbBool P_UT t (by rwa [hPUT_snd])
      have hlo : -1 ≤ expect P sign := by
        calc (-1 : ℝ) = expect P (fun _ => -1) := (expect_const P (-1)).symm
          _ ≤ expect P sign := expect_mono P (fun x => by cases x <;> norm_num [sign])
      have hhi : expect P sign ≤ 1 := by
        calc expect P sign ≤ expect P (fun _ => 1) := expect_mono P (fun x => by cases x <;> norm_num [sign])
          _ = 1 := expect_const P 1
      nlinarith
    · norm_num
  have hb_abs : ∀ t, b' t ^ 2 ∈ Set.Icc (0 : ℝ) 1 := fun t => by
    refine ⟨sq_nonneg _, ?_⟩
    dsimp only [b']
    split_ifs with h
    · set P := condProbBool P_VT t (by rwa [hPVT_snd])
      have hlo : -1 ≤ expect P sign := by
        calc (-1 : ℝ) = expect P (fun _ => -1) := (expect_const P (-1)).symm
          _ ≤ expect P sign := expect_mono P (fun x => by cases x <;> norm_num [sign])
      have hhi : expect P sign ≤ 1 := by
        calc expect P sign ≤ expect P (fun _ => 1) := expect_mono P (fun x => by cases x <;> norm_num [sign])
          _ = 1 := expect_const P 1
      nlinarith
    · norm_num
  -- Express `H(U | T)` and `H(V | T)` via `phiEnt (a t ^ 2)` and `phiEnt (b' t ^ 2)`:
  have hshannon_bool : ∀ P : ProbDist Bool, shannonEntropy P = phiEnt ((expect P sign) ^ 2) := by
    intro P
    set m := expect P sign
    have hm1 : P.pmf true = (1 + m) / 2 := by
      have h1 := P.sum_one; rw [Fintype.sum_bool] at h1
      have h2 : m = P.pmf true - P.pmf false := by
        unfold m expect; rw [Fintype.sum_bool]; simp [sign]; ring
      linarith
    have hm0 : P.pmf false = (1 - m) / 2 := by
      have h1 := P.sum_one; rw [Fintype.sum_bool] at h1; linarith
    have hH : shannonEntropy P = bEnt m := by
      unfold shannonEntropy bEnt binaryEntropy
      rw [Fintype.sum_bool, hm1, hm0]
      have hsub : 1 - (1 - m) / 2 = (1 + m) / 2 := by ring
      rw [hsub, add_comm]
    rw [hH]
    unfold phiEnt
    rw [Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 m with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, bEnt_even]
  have hH_expr : condEntropy J / 2 =
      ∑ t : τ, P_T.pmf t * ((phiEnt (a t ^ 2) + phiEnt (b' t ^ 2)) / 2) := by
    rw [hH_split, condEntropy_eq_sum_cond P_UT, condEntropy_eq_sum_cond P_VT]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : 0 < P_T.pmf t
    · have ht1 : 0 < P_UT.snd.pmf t := by rwa [hPUT_snd]
      have ht2 : 0 < P_VT.snd.pmf t := by rwa [hPVT_snd]
      simp only [ht1, ht2, ↓reduceDIte]
      have h1 := hshannon_bool (condProbBool P_UT t ht1)
      have h2 := hshannon_bool (condProbBool P_VT t ht2)
      have ha_t : a t = expect (condProbBool P_UT t ht1) sign := by simp [a, ht]
      have hb_t : b' t = expect (condProbBool P_VT t ht2) sign := by simp [b', ht]
      rw [ha_t, hb_t, ← h1, ← h2]
      simp only [hPUT_snd, hPVT_snd, condProbBool]
      ring
    · have ht0 : P_T.pmf t = 0 := le_antisymm (le_of_not_gt ht) (P_T.nonneg t)
      have ht1 : ¬ 0 < P_UT.snd.pmf t := by rwa [hPUT_snd]
      have ht2 : ¬ 0 < P_VT.snd.pmf t := by rwa [hPVT_snd]
      simp [ht1, ht2, ht0]
  -- Apply Jensen's inequality (concavity of `phiEnt` on `[0, 1]`):
  have hjensen1 : ∑ t : τ, P_T.pmf t * ((phiEnt (a t ^ 2) + phiEnt (b' t ^ 2)) / 2) ≤
      ∑ t : τ, P_T.pmf t * phiEnt ((a t ^ 2 + b' t ^ 2) / 2) := by
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (P_T.nonneg t)
    have h2 := phiEnt_concaveOn.2 (ha_abs t) (hb_abs t)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h2
    have harg : (1 / 2 : ℝ) * a t ^ 2 + (1 / 2 : ℝ) * b' t ^ 2 = (a t ^ 2 + b' t ^ 2) / 2 := by ring
    rw [harg] at h2
    linarith
  have hjensen2 : ∑ t : τ, P_T.pmf t * phiEnt ((a t ^ 2 + b' t ^ 2) / 2) ≤
      phiEnt (∑ t : τ, P_T.pmf t * ((a t ^ 2 + b' t ^ 2) / 2)) := by
    have h := phiEnt_concaveOn.le_map_sum (t := Finset.univ)
      (w := fun t => P_T.pmf t) (p := fun t => (a t ^ 2 + b' t ^ 2) / 2)
      (fun t _ => P_T.nonneg t) P_T.sum_one
      (fun t _ => ⟨by linarith [(ha_abs t).1, (hb_abs t).1], by linarith [(ha_abs t).2, (hb_abs t).2]⟩)
    simpa only [smul_eq_mul] using h
  -- Compute `∑ P_T(t) a(t) b'(t) = E[U V] = r`:
  have hcorr : ∑ t : τ, P_T.pmf t * (a t * b' t) = r := by
    have hUV_exp : expect J (fun z => sign z.1.1 * sign z.1.2) = r := by
      have h1 : expect J (fun z => sign z.1.1 * sign z.1.2) =
          expect J.fst (fun uv => sign uv.1 * sign uv.2) := by
        unfold expect ProbDist.fst
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun uv _ => ?_
        rw [Finset.sum_mul]
      rw [h1, hUV]
      unfold expect dsbs
      rw [Fintype.sum_prod_type]
      simp [sign]
      ring
    rw [← hUV_exp]
    unfold expect
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : 0 < P_T.pmf t
    · have hterm : ∀ u v, J.pmf ((u, v), t) =
          P_UT.pmf (u, t) * P_VT.pmf (v, t) / P_T.pmf t := fun u v => by
        rw [← hQpmf u v t, hind u v t]
        unfold condIndepDist
        dsimp only
        rw [hPUT_eq, hPVT_eq, hPT_eq]
        simp only [ne_of_gt ht, ↓reduceIte]
      have hsum_uv : ∑ uv : Bool × Bool, J.pmf (uv, t) * (sign uv.1 * sign uv.2) =
          P_T.pmf t * (a t * b' t) := by
        rw [Fintype.sum_prod_type]
        have ha_eq : a t = (∑ u : Bool, P_UT.pmf (u, t) * sign u) / P_T.pmf t := by
          simp only [a, ht, ↓reduceDIte, expect, condProbBool, hPUT_snd]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ => by ring
        have hb_eq : b' t = (∑ v : Bool, P_VT.pmf (v, t) * sign v) / P_T.pmf t := by
          simp only [b', ht, ↓reduceDIte, expect, condProbBool, hPVT_snd]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun v _ => by ring
        rw [ha_eq, hb_eq]
        simp_rw [hterm]
        have hne : P_T.pmf t ≠ 0 := ne_of_gt ht
        have h1 : ∀ u v : Bool, P_UT.pmf (u, t) * P_VT.pmf (v, t) / P_T.pmf t *
            (sign u * sign v) = (P_UT.pmf (u, t) * sign u * (P_VT.pmf (v, t) * sign v)) / P_T.pmf t :=
          fun u v => by ring
        simp_rw [h1, ← Finset.sum_div]
        rw [← Finset.sum_mul_sum]
        field_simp [hne]
      exact hsum_uv.symm
    · have ht0 : P_T.pmf t = 0 := le_antisymm (le_of_not_gt ht) (P_T.nonneg t)
      have hall0 : ∀ uv, J.pmf (uv, t) = 0 := fun uv => by
        have hle : J.pmf (uv, t) ≤ P_T.pmf t :=
          Finset.single_le_sum (fun x _ => J.nonneg (x, t)) (Finset.mem_univ uv)
        linarith [J.nonneg (uv, t)]
      simp [ht0, hall0]
  -- AM-GM: `r = ∑ P_T(t) a(t) b'(t) ≤ ∑ P_T(t) (a(t)^2 + b'(t)^2)/2 ≤ 1`:
  have hamgm : r ≤ ∑ t : τ, P_T.pmf t * ((a t ^ 2 + b' t ^ 2) / 2) := by
    rw [← hcorr]
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (P_T.nonneg t)
    nlinarith [sq_nonneg (a t - b' t)]
  have hle1 : ∑ t : τ, P_T.pmf t * ((a t ^ 2 + b' t ^ 2) / 2) ≤ 1 := by
    calc ∑ t : τ, P_T.pmf t * ((a t ^ 2 + b' t ^ 2) / 2)
        ≤ ∑ t : τ, P_T.pmf t * 1 := Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (by linarith [(ha_abs t).2, (hb_abs t).2]) (P_T.nonneg t)
      _ = 1 := by simp [P_T.sum_one]
  have hmono : phiEnt (∑ t : τ, P_T.pmf t * ((a t ^ 2 + b' t ^ 2) / 2)) ≤ phiEnt r :=
    phiEnt_antiOn ⟨hr0, le_of_lt hr1⟩ ⟨le_trans hr0 hamgm, hle1⟩ hamgm
  have hfinal : condEntropy J / 2 ≤ phiEnt r :=
    le_trans (le_of_eq hH_expr) (le_trans hjensen1 (le_trans hjensen2 hmono))
  unfold K_dsbs
  unfold phiEnt at hfinal
  linarith

end InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMac
