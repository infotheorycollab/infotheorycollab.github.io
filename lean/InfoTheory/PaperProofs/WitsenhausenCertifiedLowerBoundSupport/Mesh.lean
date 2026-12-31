import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Residue Mesh Discretization (Lemma 4)

Formalization of **Lemma 4 (`lem:mesh`)**:
For a residue mesh `0 = r_0 < r_1 < ... < r_N = d / 2` with `q = max_j (r_{j+1} - r_j) ≤ 1`
and `(n + 1/2) d ≤ σ²`, any concave, nondecreasing, positively 1-homogeneous functional `G`
on positive chain weights satisfies
`∫_0^{d/2} G(w(r)) dr ≥ (1 + q² / 4)⁻¹ ∑_j c_j G(w(r_j))`
and each weight satisfies
`∑_j c_j w_i(r_j) ≤ (1 + q² / 4) ∫_0^{d/2} w_i(r) dr`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound

open MeasureTheory Finset Real
open scoped BigOperators

/-- Trapezoid quadrature weight `c_j` for a mesh `r : Fin (N + 1) → ℝ`. -/
def trapWeight {N : ℕ} (hN : 0 < N) (r : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : ℝ :=
  if h0 : j.1 = 0 then (r ⟨1, by omega⟩ - r ⟨0, by omega⟩) / 2
  else if hlast : j.1 = N then (r ⟨N, by omega⟩ - r ⟨N - 1, by omega⟩) / 2
  else (r ⟨j.1 + 1, by omega⟩ - r ⟨j.1 - 1, by omega⟩) / 2

/-- Trapezoid sum identity: summing `(r_{j+1} - r_j)(f(r_j) + f(r_{j+1})) / 2` over `j ∈ Fin N`
equals `∑ j : Fin (N + 1), trapWeight r j * f (r j)`. -/
lemma sum_trapezoid_eq {N : ℕ} (hN : 0 < N) (r : Fin (N + 1) → ℝ) (f : Fin (N + 1) → ℝ) :
    ∑ j : Fin N, (r j.succ - r j.castSucc) * (f j.castSucc + f j.succ) / 2 =
      ∑ j : Fin (N + 1), trapWeight hN r j * f j := by
  have hsplit : ∑ j : Fin N, (r j.succ - r j.castSucc) * (f j.castSucc + f j.succ) / 2 =
      ∑ j : Fin N, ((r j.succ - r j.castSucc) / 2) * f j.castSucc +
      ∑ j : Fin N, ((r j.succ - r j.castSucc) / 2) * f j.succ := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => by ring
  rw [hsplit]
  -- Rewrite first sum as sum over j : Fin (N+1) with j.1 < N, second with j.1 > 0
  have h1 : ∑ j : Fin N, ((r j.succ - r j.castSucc) / 2) * f j.castSucc =
      ∑ j : Fin (N + 1), if h : j.1 < N then
        ((r ⟨j.1 + 1, by omega⟩ - r j) / 2) * f j else 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false, add_zero]
    rfl
  have h2 : ∑ j : Fin N, ((r j.succ - r j.castSucc) / 2) * f j.succ =
      ∑ j : Fin (N + 1), if h : 0 < j.1 then
        ((r j - r ⟨j.1 - 1, by omega⟩) / 2) * f j else 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
      Nat.succ_pos, Nat.add_sub_cancel]
    rfl
  rw [h1, h2, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold trapWeight
  by_cases hj0 : j.1 = 0
  · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
    simp only [hj0, hN, ↓reduceDIte, lt_self_iff_false, add_zero]
    rw [show r j = r ⟨0, by omega⟩ from congrArg r hjeq]
  · by_cases hjl : j.1 = N
    · have hjeq : j = ⟨N, by omega⟩ := Fin.ext hjl
      have hne0 : N ≠ 0 := hN.ne'
      simp only [hj0, hjl, hN, hne0, ↓reduceDIte, lt_self_iff_false, zero_add]
      rw [show r j = r ⟨N, by omega⟩ from congrArg r hjeq]
    · have hjpos : 0 < j.1 := by omega
      have hjN : j.1 < N := by omega
      simp only [hj0, hjl, hjpos, hjN, ↓reduceDIte]
      ring

/-- Elementary exponential bound: `exp z ≤ 1 + z + z²` for `|z| ≤ 1`. -/
lemma exp_le_one_add_add_sq {z : ℝ} (hz : |z| ≤ 1) :
    Real.exp z ≤ 1 + z + z ^ 2 := by
  have h1 := Real.exp_bound (x := z) (n := 2) hz (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h1
  have h2 := (abs_le.mp h1).2
  -- |exp z - (1 + z)| ≤ |z|^2 * (3 / (2 * 2)) = (3/4) z^2
  have h3 : |z| ^ 2 = z ^ 2 := sq_abs z
  rw [h3] at h2
  norm_num at h2
  nlinarith [sq_nonneg z]

/-- Pointwise chord domination on a single mesh cell `[a, b]`:
`(1 - θ) w_i(a) + θ w_i(b) ≤ (1 + q² / 4) w_i(r)` for `r = (1 - θ) a + θ b ∈ [a, b]`. -/
lemma chainW_chord_le {σ d q a b r : ℝ} {n : ℕ} {i : ℤ}
    (hσ : 0 < σ) (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : b ≤ d / 2)
    (hr1 : a ≤ r) (hr2 : r ≤ b) (hab : a < b)
    (hq : b - a ≤ q) (hq1 : q ≤ 1)
    (hbound : ((n : ℝ) + 1 / 2) * d ≤ σ ^ 2)
    (hi : i ∈ chainIdx n) :
    let θ := (r - a) / (b - a)
    (1 - θ) * chainW σ d a i + θ * chainW σ d b i ≤
      (1 + q ^ 2 / 4) * chainW σ d r i := by
  intro θ
  have hba : 0 < b - a := sub_pos.mpr hab
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hr1) hba.le
  have hθ1 : θ ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hr2 a)
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hxr : |chainX d r i| ≤ σ ^ 2 := by
    unfold chainX
    have hi1 : (-(n : ℝ)) ≤ (i : ℝ) := by
      exact_mod_cast (mem_Icc.mp hi).1
    have hi2 : (i : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (mem_Icc.mp hi).2
    rw [abs_le]
    constructor <;> nlinarith
  have hratio : ∀ ρ ∈ ({a, b} : Set ℝ),
      chainW σ d ρ i / chainW σ d r i ≤
        1 + (-chainX d r i * (ρ - r) / σ ^ 2) + (-chainX d r i * (ρ - r) / σ ^ 2) ^ 2 := by
    intro ρ hρ
    unfold chainW
    rw [← Real.exp_sub]
    have hdiff : -(chainX d ρ i) ^ 2 / (2 * σ ^ 2) - -(chainX d r i) ^ 2 / (2 * σ ^ 2) =
        -chainX d r i * (ρ - r) / σ ^ 2 - (ρ - r) ^ 2 / (2 * σ ^ 2) := by
      unfold chainX; field_simp; ring
    rw [hdiff]
    have hstep1 : Real.exp (-chainX d r i * (ρ - r) / σ ^ 2 - (ρ - r) ^ 2 / (2 * σ ^ 2)) ≤
        Real.exp (-chainX d r i * (ρ - r) / σ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [div_nonneg (sq_nonneg (ρ - r)) (by positivity : 0 ≤ 2 * σ ^ 2)])
    refine hstep1.trans (exp_le_one_add_add_sq ?_)
    have hδ : |ρ - r| ≤ q := by
      rcases hρ with rfl | rfl
      · rw [abs_of_nonpos (sub_nonpos.mpr hr1)]; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hr2)]; linarith
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hσ)]
    rw [div_le_one (sq_pos_of_pos hσ)]
    calc |chainX d r i| * |ρ - r| ≤ σ ^ 2 * 1 :=
          mul_le_mul hxr (hδ.trans hq1) (abs_nonneg _) (sq_nonneg σ)
      _ = σ ^ 2 := mul_one _
  have hwa := hratio a (Set.mem_insert a _)
  have hwb := hratio b (Set.mem_insert_of_mem a (Set.mem_singleton b))
  have hwr_pos : 0 < chainW σ d r i := Real.exp_pos _
  rw [div_le_iff₀ hwr_pos] at hwa hwb
  have hcomb : (1 - θ) * chainW σ d a i + θ * chainW σ d b i ≤
      ((1 - θ) * (1 + (-chainX d r i * (a - r) / σ ^ 2) + (-chainX d r i * (a - r) / σ ^ 2) ^ 2) +
       θ * (1 + (-chainX d r i * (b - r) / σ ^ 2) + (-chainX d r i * (b - r) / σ ^ 2) ^ 2)) *
        chainW σ d r i := by
    have := add_le_add (mul_le_mul_of_nonneg_left hwa h1θ) (mul_le_mul_of_nonneg_left hwb hθ0)
    linarith
  refine hcomb.trans (mul_le_mul_of_nonneg_right ?_ hwr_pos.le)
  have hmean : (1 - θ) * (a - r) + θ * (b - r) = 0 := by
    dsimp only [θ]; field_simp; ring
  have hvar : (1 - θ) * (a - r) ^ 2 + θ * (b - r) ^ 2 = (r - a) * (b - r) := by
    dsimp only [θ]; field_simp; ring
  have hvar_le : (r - a) * (b - r) ≤ q ^ 2 / 4 := by
    have : 4 * ((r - a) * (b - r)) ≤ (b - a) ^ 2 := by nlinarith [sq_nonneg ((r - a) - (b - r))]
    have : (b - a) ^ 2 ≤ q ^ 2 := by nlinarith
    linarith
  have hsimp : (1 - θ) * (1 + (-chainX d r i * (a - r) / σ ^ 2) + (-chainX d r i * (a - r) / σ ^ 2) ^ 2) +
      θ * (1 + (-chainX d r i * (b - r) / σ ^ 2) + (-chainX d r i * (b - r) / σ ^ 2) ^ 2) =
      1 + (-chainX d r i / σ ^ 2) * ((1 - θ) * (a - r) + θ * (b - r)) +
        (chainX d r i / σ ^ 2) ^ 2 * ((1 - θ) * (a - r) ^ 2 + θ * (b - r) ^ 2) := by ring
  rw [hsimp, hmean, mul_zero, add_zero, hvar]
  have hx2 : (chainX d r i / σ ^ 2) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    have : (chainX d r i) ^ 2 = |chainX d r i| ^ 2 := (sq_abs _).symm
    rw [this]
    nlinarith [abs_nonneg (chainX d r i)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hr2)]

/-- **Lemma 4 (`lem:mesh`)**, part 1: residue mesh lower bound for any concave, nondecreasing,
positively 1-homogeneous functional `G` on positive chain weights. -/
theorem residue_mesh_G_bound {N : ℕ} (hN : 0 < N) {σ d q : ℝ} {n : ℕ}
    (hσ : 0 < σ) (hd : 0 ≤ d)
    (r : Fin (N + 1) → ℝ) (hr0 : r ⟨0, by omega⟩ = 0) (hrN : r ⟨N, by omega⟩ = d / 2)
    (hrmono : StrictMono r)
    (hq : ∀ j : Fin N, r j.succ - r j.castSucc ≤ q) (hq1 : q ≤ 1)
    (hbound : ((n : ℝ) + 1 / 2) * d ≤ σ ^ 2)
    (G : (ℤ → ℝ) → ℝ)
    (hG_mono : ∀ w w', (∀ i ∈ chainIdx n, 0 < w i) → (∀ i ∈ chainIdx n, 0 < w' i) →
      (∀ i ∈ chainIdx n, w i ≤ w' i) → G w ≤ G w')
    (hG_hom : ∀ c > 0, ∀ w, (∀ i ∈ chainIdx n, 0 < w i) →
      G (fun i => c * w i) = c * G w)
    (hG_conc : ∀ w₁ w₂ θ, (∀ i ∈ chainIdx n, 0 < w₁ i) → (∀ i ∈ chainIdx n, 0 < w₂ i) →
      0 ≤ θ → θ ≤ 1 → (1 - θ) * G w₁ + θ * G w₂ ≤ G (fun i => (1 - θ) * w₁ i + θ * w₂ i))
    (hint : ∀ j : Fin N, IntervalIntegrable (fun t => G (chainW σ d t)) volume (r j.castSucc) (r j.succ)) :
    (1 / (1 + q ^ 2 / 4)) * ∑ j : Fin (N + 1), trapWeight hN r j * G (chainW σ d (r j)) ≤
      ∫ t in (0 : ℝ)..(d / 2), G (chainW σ d t) := by
  have hc_pos : 0 < 1 + q ^ 2 / 4 := by positivity
  rw [one_div, inv_mul_le_iff₀ hc_pos, ← sum_trapezoid_eq hN r (fun j => G (chainW σ d (r j)))]
  -- Split integral 0..(d/2) over the N cells
  have hsum_int : ∫ t in (0 : ℝ)..(d / 2), G (chainW σ d t) =
      ∑ j : Fin N, ∫ t in r j.castSucc..r j.succ, G (chainW σ d t) := by
    have := intervalIntegral.sum_integral_adjacent_intervals_Ico (m := 0) (n := N) (Nat.zero_le N)
      (f := fun t => G (chainW σ d t))
      (μ := volume)
      (a := fun k => if h : k ≤ N then r ⟨k, Nat.lt_succ_of_le h⟩ else d / 2)
      ?_
    · rw [Finset.sum_Ico_eq_sum_range, tsub_zero] at this
      simp only [zero_add] at this
      have h0 : (if h : 0 ≤ N then r ⟨0, Nat.lt_succ_of_le h⟩ else d / 2) = 0 := by
        rw [dif_pos (Nat.zero_le N)]; exact hr0
      have hlast : (if h : N ≤ N then r ⟨N, Nat.lt_succ_of_le h⟩ else d / 2) = d / 2 := by
        rw [dif_pos le_rfl]; exact hrN
      rw [h0, hlast] at this
      rw [← this]
      refine (Finset.sum_nbij' (fun j : Fin N => j.1)
        (fun k => if h : k < N then ⟨k, h⟩ else ⟨0, hN⟩) ?_ ?_ ?_ ?_ ?_).symm
      · intro j _; exact mem_range.mpr j.2
      · intro k hk; exact mem_univ _
      · intro j _; simp [j.2]
      · intro k hk; simp [mem_range.mp hk]
      · intro j _
        rw [dite_eq_left (Nat.le_of_lt j.2), dite_eq_left (Nat.succ_le_of_lt j.2)]
        rfl
    · intro k hk
      rw [Set.mem_Ico] at hk
      rw [dite_eq_left hk.2.le, dite_eq_left (Nat.succ_le_of_lt hk.2)]
      exact hint ⟨k, hk.2⟩
  rw [hsum_int, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hab : r j.castSucc < r j.succ := hrmono j.castSucc_lt_succ
  have ha0 : 0 ≤ r j.castSucc := by
    rw [← hr0]; exact hrmono.monotone (Fin.zero_le _)
  have hb_le : r j.succ ≤ d / 2 := by
    rw [← hrN]; exact hrmono.monotone (Fin.le_last _)
  -- On [a, b], (1 - θ) G(w(a)) + θ G(w(b)) ≤ (1 + q^2 / 4) G(w(t))
  set a := r j.castSucc
  set b := r j.succ
  have hlin_int : IntervalIntegrable (fun t =>
      (1 - (t - a) / (b - a)) * G (chainW σ d a) + ((t - a) / (b - a)) * G (chainW σ d b))
      volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hlin_val : ∫ t in a..b,
      ((1 - (t - a) / (b - a)) * G (chainW σ d a) + ((t - a) / (b - a)) * G (chainW σ d b)) =
      (b - a) * (G (chainW σ d a) + G (chainW σ d b)) / 2 := by
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun x =>
          (x - (x - a) ^ 2 / (2 * (b - a))) * G (chainW σ d a) +
          ((x - a) ^ 2 / (2 * (b - a))) * G (chainW σ d b))
          ((1 - (t - a) / (b - a)) * G (chainW σ d a) + ((t - a) / (b - a)) * G (chainW σ d b)) t := by
      intro t _
      have hsq : HasDerivAt (fun x => (x - a) ^ 2 / (2 * (b - a))) ((t - a) / (b - a)) t := by
        have h1 : HasDerivAt (fun x => (x - a) ^ 2) (2 * (t - a)) t := by
          have hcomp := (hasDerivAt_pow 2 (t - a)).comp t ((hasDerivAt_id t).sub_const a)
          simpa [Function.comp_def] using hcomp
        convert h1.div_const (2 * (b - a)) using 1
        have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
        field_simp
      have h1 : HasDerivAt (fun x => x - (x - a) ^ 2 / (2 * (b - a))) (1 - (t - a) / (b - a)) t :=
        (hasDerivAt_id t).sub hsq
      exact (h1.mul_const _).add (hsq.mul_const _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlin_int]
    have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp; ring
  rw [← hlin_val, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab.le hlin_int ((hint j).const_mul _) fun t ht => ?_
  set θ := (t - a) / (b - a)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hab).le
  have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right ht.2 a)
  have hwpos : ∀ ρ i, 0 < chainW σ d ρ i := fun ρ i => Real.exp_pos _
  have hbar_pos : ∀ i ∈ chainIdx n, 0 < (1 - θ) * chainW σ d a i + θ * chainW σ d b i := fun i _ => by
    rcases eq_or_lt_of_le hθ0 with h0 | hpos
    · rw [← h0]; simp [hwpos]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hθ1) (hwpos a i).le)
        (mul_pos hpos (hwpos b i))
  calc (1 - θ) * G (chainW σ d a) + θ * G (chainW σ d b)
      ≤ G (fun i => (1 - θ) * chainW σ d a i + θ * chainW σ d b i) :=
        hG_conc (chainW σ d a) (chainW σ d b) θ (fun i _ => hwpos a i) (fun i _ => hwpos b i) hθ0 hθ1
    _ ≤ G (fun i => (1 + q ^ 2 / 4) * chainW σ d t i) :=
        hG_mono _ _ hbar_pos (fun i _ => mul_pos hc_pos (hwpos t i)) fun i hi =>
          chainW_chord_le hσ hd ha0 hb_le ht.1 ht.2 hab (hq j) hq1 hbound hi
    _ = (1 + q ^ 2 / 4) * G (chainW σ d t) :=
        hG_hom (1 + q ^ 2 / 4) hc_pos (chainW σ d t) (fun i _ => hwpos t i)

/-- **Lemma 4 (`lem:mesh`)**, part 2: trapezoid weight upper bound for each `i ∈ chainIdx n`. -/
theorem residue_mesh_weight_bound {N : ℕ} (hN : 0 < N) {σ d q : ℝ} {n : ℕ}
    (hσ : 0 < σ) (hd : 0 ≤ d)
    (r : Fin (N + 1) → ℝ) (hr0 : r ⟨0, by omega⟩ = 0) (hrN : r ⟨N, by omega⟩ = d / 2)
    (hrmono : StrictMono r)
    (hq : ∀ j : Fin N, r j.succ - r j.castSucc ≤ q) (hq1 : q ≤ 1)
    (hbound : ((n : ℝ) + 1 / 2) * d ≤ σ ^ 2)
    {i : ℤ} (hi : i ∈ chainIdx n) :
    ∑ j : Fin (N + 1), trapWeight hN r j * chainW σ d (r j) i ≤
      (1 + q ^ 2 / 4) * ∫ t in (0 : ℝ)..(d / 2), chainW σ d t i := by
  have hc_pos : 0 < 1 + q ^ 2 / 4 := by positivity
  have hcont : Continuous (fun t => chainW σ d t i) := by
    unfold chainW chainX; fun_prop
  have h := residue_mesh_G_bound hN hσ hd r hr0 hrN hrmono hq hq1 hbound
    (G := fun w => w i)
    (fun _ _ _ _ hle => hle i hi)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => le_rfl)
    (fun j => hcont.intervalIntegrable _ _)
  rw [one_div, inv_mul_le_iff₀ hc_pos] at h
  exact h

end InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound
