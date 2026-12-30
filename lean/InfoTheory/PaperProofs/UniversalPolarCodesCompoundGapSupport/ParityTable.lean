import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.CodeModel

/-!
# Two-bit tables (Lemma 4(2), the finite core)

A *table* is a nonnegative function on `𝔽₂ × 𝔽₂`: the unnormalized joint
posterior of `(X_i, X_j)` given the outputs off `{i, j}`. With total mass
`Z` and Fourier coefficients `X_I, X_J, X_IJ` (the moments `mZ, mI, mJ,
mIJ`), this file proves the two facts behind the parity-counting step:

* `pairMass_le`: any set of at most two cells carries mass at most
  `5Z/8 + (X_I² + X_J² + X_IJ²)/Z` (a `χ²` bound; `χ² = α² + β² + E²`);
* `arg_ge`: some cell carries mass at least `Z - err_i - err_j`, where
  `err_i`, `err_j` are the smaller marginal masses (unnormalized bit MAP
  errors);
* `two_tables`: for a sum of two tables, the total mass minus the four
  MAP errors is at most the two-cell bound of the sum.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace ParityTable

open CodeModel

set_option linter.unusedSectionVars false

/-- A table on two bits. -/
abbrev Tab := ZMod 2 × ZMod 2 → ℝ

/-- Total mass. -/
def tZ (T : Tab) : ℝ := ∑ x, T x

/-- Coefficient of `(-1)^{x_i}`. -/
noncomputable def tI (T : Tab) : ℝ := ∑ x, sgn x.1 * T x

/-- Coefficient of `(-1)^{x_j}`. -/
noncomputable def tJ (T : Tab) : ℝ := ∑ x, sgn x.2 * T x

/-- Coefficient of `(-1)^{x_i + x_j}`. -/
noncomputable def tIJ (T : Tab) : ℝ := ∑ x, sgn x.1 * sgn x.2 * T x

/-- The `χ²` numerator `X_I² + X_J² + X_IJ²`. -/
noncomputable def tQ (T : Tab) : ℝ := tI T ^ 2 + tJ T ^ 2 + tIJ T ^ 2

/-- Smaller marginal mass of the first bit. -/
def errI (T : Tab) : ℝ := min (T (0, 0) + T (0, 1)) (T (1, 0) + T (1, 1))

/-- Smaller marginal mass of the second bit. -/
def errJ (T : Tab) : ℝ := min (T (0, 0) + T (1, 0)) (T (0, 1) + T (1, 1))

/-- Relabel both bits by fixed shifts. -/
def relab (T : Tab) (a b : ZMod 2) : Tab := fun x => T (x.1 + a, x.2 + b)

/-- Exchange the two bits. -/
def swapT (T : Tab) : Tab := fun x => T (x.2, x.1)

/-- Mass of the set `{p, q}`. -/
noncomputable def pm (T : Tab) (p q : ZMod 2 × ZMod 2) : ℝ := if p = q then T p else T p + T q

def Nonneg (T : Tab) : Prop := ∀ x, 0 ≤ T x

theorem tab_sum (f : Tab) : ∑ x, f x = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type, zmod2_sum, zmod2_sum, zmod2_sum]
  ring

theorem tZ_eq (T : Tab) : tZ T = T (0, 0) + T (0, 1) + T (1, 0) + T (1, 1) := tab_sum T

theorem tI_eq (T : Tab) : tI T = T (0, 0) + T (0, 1) - T (1, 0) - T (1, 1) := by
  unfold tI; rw [tab_sum]; simp only [sgn_zero, sgn_one]; ring

theorem tJ_eq (T : Tab) : tJ T = T (0, 0) - T (0, 1) + T (1, 0) - T (1, 1) := by
  unfold tJ; rw [tab_sum]; simp only [sgn_zero, sgn_one]; ring

theorem tIJ_eq (T : Tab) : tIJ T = T (0, 0) - T (0, 1) - T (1, 0) + T (1, 1) := by
  unfold tIJ; rw [tab_sum]; simp only [sgn_zero, sgn_one]; ring

theorem tZ_nonneg {T : Tab} (h : Nonneg T) : 0 ≤ tZ T := Finset.sum_nonneg fun x _ => h x

theorem errI_nonneg {T : Tab} (h : Nonneg T) : 0 ≤ errI T :=
  le_min (add_nonneg (h _) (h _)) (add_nonneg (h _) (h _))

theorem errJ_nonneg {T : Tab} (h : Nonneg T) : 0 ≤ errJ T :=
  le_min (add_nonneg (h _) (h _)) (add_nonneg (h _) (h _))

theorem abs_tI_le {T : Tab} (h : Nonneg T) : |tI T| ≤ tZ T := by
  rw [tI_eq, tZ_eq, abs_le]
  have := h (0, 0); have := h (0, 1); have := h (1, 0); have := h (1, 1)
  constructor <;> linarith

theorem abs_tJ_le {T : Tab} (h : Nonneg T) : |tJ T| ≤ tZ T := by
  rw [tJ_eq, tZ_eq, abs_le]
  have := h (0, 0); have := h (0, 1); have := h (1, 0); have := h (1, 1)
  constructor <;> linarith

theorem tQ_nonneg (T : Tab) : 0 ≤ tQ T := by unfold tQ; positivity

/-- **Parseval on `𝔽₂²`.** -/
theorem parseval (T : Tab) : ∑ x, (T x - tZ T / 4) ^ 2 = tQ T / 4 := by
  rw [tab_sum, tQ, tI_eq, tJ_eq, tIJ_eq, tZ_eq]
  ring

/-- **Two-cell `χ²` bound.** -/
theorem pairMass_le {T : Tab} (hZ : 0 < tZ T) (p q : ZMod 2 × ZMod 2) :
    pm T p q ≤ 5 / 8 * tZ T + tQ T / tZ T := by
  have hpar := parseval T
  set Z := tZ T
  set Q := tQ T
  have hsq : ∀ x, 0 ≤ (T x - Z / 4) ^ 2 := fun x => sq_nonneg _
  unfold pm
  split_ifs with hpq
  · have h1 : (T p - Z / 4) ^ 2 ≤ Q / 4 := by
      rw [← hpar]
      exact Finset.single_le_sum (fun x _ => hsq x) (Finset.mem_univ p)
    set d := T p - Z / 4
    have key : (d - 3 / 8 * Z) * Z ≤ Q := by nlinarith [sq_nonneg (d - Z / 8)]
    have : d - 3 / 8 * Z ≤ Q / Z := (le_div_iff₀ hZ).mpr key
    have e : T p = Z / 4 + d := by simp only [d]; ring
    linarith
  · have h1 : (T p - Z / 4) ^ 2 + (T q - Z / 4) ^ 2 ≤ Q / 4 := by
      have e := Finset.sum_pair hpq (f := fun x => (T x - Z / 4) ^ 2)
      have hle : ∑ x ∈ ({p, q} : Finset _), (T x - Z / 4) ^ 2 ≤ ∑ x, (T x - Z / 4) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hsq x)
      rw [e, hpar] at hle
      exact hle
    have hs : 2 * ((T p - Z / 4) + (T q - Z / 4)) ^ 2 ≤ Q := by
      nlinarith [sq_nonneg ((T p - Z / 4) - (T q - Z / 4))]
    have key : (((T p - Z / 4) + (T q - Z / 4)) - Z / 8) * Z ≤ Q := by
      nlinarith [sq_nonneg (((T p - Z / 4) + (T q - Z / 4)) - Z / 4)]
    have : ((T p - Z / 4) + (T q - Z / 4)) - Z / 8 ≤ Q / Z := (le_div_iff₀ hZ).mpr key
    linarith

/-- The cell of the two marginal majorities. -/
noncomputable def arg (T : Tab) : ZMod 2 × ZMod 2 :=
  (if T (1, 0) + T (1, 1) ≤ T (0, 0) + T (0, 1) then 0 else 1,
    if T (0, 1) + T (1, 1) ≤ T (0, 0) + T (1, 0) then 0 else 1)

/-- **Majority cell.** -/
theorem arg_ge {T : Tab} (h : Nonneg T) : tZ T - errI T - errJ T ≤ T (arg T) := by
  rw [tZ_eq]
  have := h (0, 0); have := h (0, 1); have := h (1, 0); have := h (1, 1)
  unfold arg errI errJ
  split_ifs with h1 h2 h2
  · rw [min_eq_right h1, min_eq_right h2]; linarith
  · rw [min_eq_right h1, min_eq_left (le_of_lt (not_le.mp h2))]; linarith
  · rw [min_eq_left (le_of_lt (not_le.mp h1)), min_eq_right h2]; linarith
  · rw [min_eq_left (le_of_lt (not_le.mp h1)), min_eq_left (le_of_lt (not_le.mp h2))]; linarith

theorem pm_add_ge {TD TE : Tab} (hD : Nonneg TD) (hE : Nonneg TE) (p q : ZMod 2 × ZMod 2) :
    TD p + TE q ≤ pm (TD + TE) p q := by
  unfold pm
  split_ifs with h
  · subst h; simp
  · simp only [Pi.add_apply]; linarith [hE p, hD q]

theorem tZ_add (TD TE : Tab) : tZ (TD + TE) = tZ TD + tZ TE := by
  unfold tZ; simp only [Pi.add_apply, Finset.sum_add_distrib]

theorem nonneg_add {TD TE : Tab} (hD : Nonneg TD) (hE : Nonneg TE) : Nonneg (TD + TE) :=
  fun x => add_nonneg (hD x) (hE x)

/-- **Two tables.** -/
theorem two_tables {TD TE : Tab} (hD : Nonneg TD) (hE : Nonneg TE) :
    tZ (TD + TE) - (errI TD + errJ TD + errI TE + errJ TE) ≤
      5 / 8 * tZ (TD + TE) + tQ (TD + TE) / tZ (TD + TE) := by
  have hz := tZ_nonneg (nonneg_add hD hE)
  rcases hz.lt_or_eq with hz | hz
  · have h1 := arg_ge hD
    have h2 := arg_ge hE
    have h3 := pm_add_ge hD hE (arg TD) (arg TE)
    have h4 := pairMass_le hz (arg TD) (arg TE)
    rw [tZ_add] at hz ⊢
    rw [tZ_add] at h4
    linarith
  · rw [← hz]
    simp only [mul_zero, div_zero, add_zero, sub_nonpos]
    have := errI_nonneg hD; have := errJ_nonneg hD; have := errI_nonneg hE
    have := errJ_nonneg hE
    linarith

theorem errI_relab (T : Tab) (a b : ZMod 2) : errI (relab T a b) = errI T := by
  unfold errI relab
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [add_zero, zero_add, show (1 : ZMod 2) + 1 = 0 by decide]
  · rw [add_comm (T (0, 1)), add_comm (T (1, 1))]
  · rw [min_comm]
  · rw [min_comm, add_comm (T (1, 1)), add_comm (T (0, 1))]

theorem errJ_relab (T : Tab) (a b : ZMod 2) : errJ (relab T a b) = errJ T := by
  unfold errJ relab
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [add_zero, zero_add, show (1 : ZMod 2) + 1 = 0 by decide]
  · rw [min_comm]
  · rw [add_comm (T (1, 0)), add_comm (T (1, 1))]
  · rw [min_comm, add_comm (T (1, 1)), add_comm (T (1, 0))]

theorem errI_swap (T : Tab) : errI (swapT T) = errJ T := rfl

theorem relab_nonneg {T : Tab} (h : Nonneg T) (a b : ZMod 2) : Nonneg (relab T a b) :=
  fun x => h _

/-- `χ²` numerator against the local covariance:
`(X_I² + X_J² + X_IJ²)/Z ≤ 3 X_I²/Z + X_J²/Z + 2 Z k²`. -/
theorem tQ_div_le {T : Tab} (h : Nonneg T) :
    tQ T / tZ T ≤ 3 * (tI T ^ 2 / tZ T) + tJ T ^ 2 / tZ T +
      2 * (tZ T * (tIJ T / tZ T - tI T / tZ T * (tJ T / tZ T)) ^ 2) := by
  set Z := tZ T
  rcases (tZ_nonneg h).lt_or_eq with hZ | hZ
  · have hb : |tJ T / Z| ≤ 1 := by
      rw [abs_div, abs_of_pos hZ, div_le_one hZ]; exact abs_tJ_le h
    set α := tI T / Z
    set β := tJ T / Z
    set E := tIJ T / Z
    have hZ' : Z ≠ 0 := hZ.ne'
    have eI : tI T = α * Z := (div_mul_cancel₀ _ hZ').symm
    have eJ : tJ T = β * Z := (div_mul_cancel₀ _ hZ').symm
    have eE : tIJ T = E * Z := (div_mul_cancel₀ _ hZ').symm
    have hq : tQ T / Z = Z * (α ^ 2 + β ^ 2 + E ^ 2) := by
      unfold tQ; rw [eI, eJ, eE]; field_simp
    have h1 : tI T ^ 2 / Z = Z * α ^ 2 := by rw [eI]; field_simp
    have h2 : tJ T ^ 2 / Z = Z * β ^ 2 := by rw [eJ]; field_simp
    rw [hq, h1, h2]
    have hb2 : β ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg β]
    have : E ^ 2 ≤ 2 * (E - α * β) ^ 2 + 2 * α ^ 2 := by
      nlinarith [sq_nonneg (E - 2 * α * β), sq_nonneg α, mul_le_mul_of_nonneg_left hb2 (sq_nonneg α)]
    nlinarith [mul_le_mul_of_nonneg_left this hZ.le]
  · have h0 : Z = 0 := hZ.symm
    rw [h0]; simp

end ParityTable
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
