import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type-2 AM--GM Elimination (Lemma 2, `lem:type2-amgm`)

Proves Lemma 2 (`lem:type2-amgm`) of `paper/dna-random-access-sharp-bounds/main.tex`:
for `f(u) = u / (1 - u)` on `[0, 1)`, `p ∈ [0, 1)`, and `x_1, ..., x_m ≥ 0` with
`r = ∑ x_ℓ < 1 - p`,
```
2 (f(p + r) - f(p) - ∑ f(x_ℓ)) ≥ 2 (1/(1-p)^2 - 1) r + 3 (r^2 - ∑ x_ℓ^2) + ψ(p) r
```
where `ψ(p) = 0` if `(1 - p)^3 ≤ 2/3` and
`ψ(p) = -(√3 (1 - p)^(3/2) - √2)^2 / (1 - p)^2` otherwise.
-/

noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
open Finset

/-- The odds function `f(u) = u / (1 - u)` on `[0, 1)`. -/
def odds (u : ℝ) : ℝ := u / (1 - u)

/-- The Type-2 penalty function `ψ(p)` from Lemma 2 (`lem:type2-amgm`). -/
def psi (p : ℝ) : ℝ :=
  if (1 - p) ^ 3 ≤ 2 / 3 then 0
  else -((Real.sqrt (3 * (1 - p) ^ 3) - Real.sqrt 2) ^ 2) / (1 - p) ^ 2

/-- Equivalence of `√(3 (1 - p)^3)` with the printed form `√3 * (1 - p)^(3/2)` for `p ≤ 1`. -/
lemma sqrt_three_cube_eq_rpow {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (3 * a ^ 3) = Real.sqrt 3 * a ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast a 3, ← Real.rpow_mul ha]
  norm_num

/-- `ψ(p)` in the printed form using `√3 * (1 - p)^(3/2)`. -/
lemma psi_eq_printed {p : ℝ} (hp : p < 1) :
    psi p = if (1 - p) ^ 3 ≤ 2 / 3 then 0
      else -((Real.sqrt 3 * (1 - p) ^ ((3 : ℝ) / 2) - Real.sqrt 2) ^ 2) / (1 - p) ^ 2 := by
  unfold psi
  rw [sqrt_three_cube_eq_rpow (by linarith)]

lemma psi_nonpos (p : ℝ) : psi p ≤ 0 := by
  unfold psi
  split
  · exact le_rfl
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)

lemma amgm_type2 {a r : ℝ} (ha : 0 < a) (hr : r < a) :
    -((Real.sqrt (3 * a ^ 3) - Real.sqrt 2) ^ 2) / a ^ 2 ≤
      (2 / (a ^ 2 * (a - r)) - 3) * r := by
  let X := Real.sqrt (3 * a ^ 3)
  let Y := Real.sqrt 2
  have hx : X ^ 2 = 3 * a ^ 3 := Real.sq_sqrt (by positivity)
  have hy : Y ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have ht := sub_pos.mpr hr
  have he : ((2 / (a ^ 2 * (a - r)) - 3) * r + (X - Y) ^ 2 / a ^ 2) * (a ^ 3 * (a - r)) =
      (X * (a - r) - Y * a) ^ 2 := by
    field_simp
    ring_nf
    simp only [hx, hy]
    ring
  have hn : 0 ≤ (2 / (a ^ 2 * (a - r)) - 3) * r + (X - Y) ^ 2 / a ^ 2 := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < a ^ 3 * (a - r) by positivity)
    rw [he]
    exact sq_nonneg _
  rw [neg_div]
  change -((X - Y) ^ 2 / a ^ 2) ≤ _
  linarith

lemma odds_shift {p r : ℝ} (hp : p < 1) (hr : r < 1 - p) :
    2 * (odds (p + r) - odds p) =
      2 * (1 / (1 - p) ^ 2) * r + 2 / ((1 - p) ^ 2 * (1 - p - r)) * r ^ 2 := by
  have h1 := sub_pos.mpr hp
  have h2 := sub_pos.mpr hr
  unfold odds
  rw [← sub_sub]
  field_simp
  ring

lemma odds_upper {u c : ℝ} (hu : u < 1) (hc : 2 / (1 - u) ≤ c) :
    2 * odds u ≤ 2 * u + c * u ^ 2 := by
  have hd := sub_pos.mpr hu
  calc
    2 * odds u = 2 * u + 2 / (1 - u) * u ^ 2 := by unfold odds; field_simp; ring
    _ ≤ 2 * u + c * u ^ 2 := by linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg u)]

lemma sum_odds_upper {ι : Type*} [Fintype ι] (x : ι → ℝ) (c : ℝ)
    (hu : ∀ i, x i < 1) (hc : ∀ i, 2 / (1 - x i) ≤ c) :
    2 * (∑ i, odds (x i)) ≤ 2 * (∑ i, x i) + c * (∑ i, (x i) ^ 2) := by
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => odds_upper (hu i) (hc i)

/-- **Lemma 2 (`lem:type2-amgm`):** Type-2 AM--GM Elimination. -/
theorem lem_type2_amgm {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hr : (∑ i, x i) < 1 - p) :
    let r := ∑ i, x i
    2 * (odds (p + r) - odds p - ∑ i, odds (x i)) ≥
      2 * (1 / (1 - p) ^ 2 - 1) * r + 3 * (r ^ 2 - ∑ i, x i ^ 2) + psi p * r := by
  intro r
  let A := (1 - p) ^ 2 * (1 - p - r)
  have hr0 : 0 ≤ r := sum_nonneg fun i _ => hx i
  have hr1 : r < 1 - p := hr
  have ha := sub_pos.mpr hp'
  have ht := sub_pos.mpr hr1
  have hA : 0 < A := mul_pos (sq_pos_of_pos ha) ht
  have hxle (i : ι) : x i ≤ r := single_le_sum (fun j _ => hx j) (mem_univ i)
  have hu (i : ι) : x i < 1 := by linarith [hxle i]
  have hA1 (i : ι) : A ≤ 1 - x i := by
    have hh : (1 - p) ^ 2 ≤ 1 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hh ht.le).trans (by linarith [hxle i])
  have hc (i : ι) : 2 / (1 - x i) ≤ 2 / A :=
    div_le_div_of_nonneg_left (by norm_num) hA (hA1 i)
  have hshift : 2 * (odds (p + r) - odds p) = 2 * (1 / (1 - p) ^ 2) * r + 2 / A * r ^ 2 :=
    odds_shift hp' hr1
  rw [mul_sub 2 (odds (p + r) - odds p), hshift]
  by_cases small : A ≤ 2 / 3
  · have h3 : 3 ≤ 2 / A := (le_div_iff₀ hA).mpr (by linarith)
    have hsq : (∑ i, x i ^ 2) ≤ r ^ 2 := by
      calc
        ∑ i, x i ^ 2 ≤ ∑ i, r * x i := sum_le_sum fun i _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hxle i) (hx i)
        _ = r ^ 2 := by rw [← mul_sum, sq]
    have hs := sum_odds_upper x (2 / A) hu hc
    have hpsi := mul_nonpos_of_nonpos_of_nonneg (psi_nonpos p) hr0
    have hd := mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr hsq)
    change 2 * (∑ i, odds (x i)) ≤ 2 * r + (2 / A) * (∑ i, (x i) ^ 2) at hs
    linarith only [hs, hpsi, hd]
  · have h3 : 2 / A ≤ 3 := (div_le_iff₀ hA).mpr (by linarith)
    have hs := sum_odds_upper x 3 hu (fun i => (hc i).trans h3)
    have hlarge : ¬ (1 - p) ^ 3 ≤ 2 / 3 := by
      have hh : A ≤ (1 - p) ^ 3 := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ hr0) (sq_nonneg _)
      linarith
    have hpsi : psi p ≤ (2 / A - 3) * r := by
      rw [psi, ite_eq_right hlarge]
      exact amgm_type2 ha hr1
    have hd := mul_mul_le_mul_of_nonneg_right_aux hpsi hr0
    change 2 * (∑ i, odds (x i)) ≤ 2 * r + 3 * (∑ i, (x i) ^ 2) at hs
    linarith only [hs, hd]
  where
    mul_mul_le_mul_of_nonneg_right_aux {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
      mul_le_mul_of_nonneg_right h hc

end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
