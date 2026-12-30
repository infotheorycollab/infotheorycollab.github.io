import Mathlib.Data.Rat.Floor
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Defs
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.HighDimSharpness

/-!
# Appendix B (`app:riemann`) & Theorem 3 (`thm:computable`): Effective Computability of `c_d(α)`

Part 1 (this file):
- Elementary computable rational bounds on `ballVol d`: `(2 / d)^d ≤ ballVol d ≤ 2^d` (from
  `[-1/d, 1/d]^d ⊆ B_2^d(1) ⊆ [-1, 1]^d`).
- Computable integer bisection `ratRpowApprox` approximating `(x : ℝ)^(p / q)` for `x : ℚ`, `x ≥ 0`,
  `p, q : ℕ` (`q ≥ 1`) to any prescribed rational error `η > 0`.
- Rational cubical step functions `CubeStep d`, their exact piecewise-multilinear convolution,
  explicit `ℓ^∞`-Lipschitz constant `Λ_H`, and certified Riemann-sum evaluation `evalR1Step`
  approximating `R_1(f, g)` to any prescribed rational error `η > 0` (Appendix B).
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

open InfoTheory InfoTheory.Problems.RenyiEntropyPowerSharp

/-! ## Elementary Rational Bounds on `ballVol d` -/

lemma ballVol_le_two_pow (d : ℕ) : ballVol d ≤ (2 : ℝ) ^ d := by
  have hsub : euclidBall d 1 ⊆ Set.univ.pi fun _ : Fin d => Icc (-1 : ℝ) 1 := by
    intro x hx i _
    have hsq : (x i) ^ 2 ≤ 1 ^ 2 :=
      le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)) hx
    exact ⟨by nlinarith, by nlinarith⟩
  have hvol_cube : volume (Set.univ.pi fun _ : Fin d => Icc (-1 : ℝ) 1) = ENNReal.ofReal ((2 : ℝ) ^ d) := by
    change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) (Set.univ.pi fun _ => Icc (-1 : ℝ) 1) = _
    rw [Measure.pi_pi]
    have h1 : volume (Icc (-1 : ℝ) 1) = ENNReal.ofReal 2 := by
      rw [Real.volume_Icc]; norm_num
    simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  have hle : volume (euclidBall d 1) ≤ ENNReal.ofReal ((2 : ℝ) ^ d) :=
    hvol_cube ▸ measure_mono hsub
  unfold ballVol
  rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

lemma two_div_d_pow_le_ballVol {d : ℕ} (hd : 1 ≤ d) : ((2 : ℝ) / (d : ℝ)) ^ d ≤ ballVol d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsub : (Set.univ.pi fun _ : Fin d => Icc (-(1 / (d : ℝ))) (1 / (d : ℝ))) ⊆ euclidBall d 1 := by
    intro x hx
    change euclidNormSq x ≤ 1 ^ 2
    unfold euclidNormSq
    have hterm : ∀ i : Fin d, (x i) ^ 2 ≤ (1 / (d : ℝ)) ^ 2 := fun i => by
      have hi := hx i trivial
      have habs : |x i| ≤ 1 / (d : ℝ) := abs_le.mpr hi
      rw [← sq_abs (x i)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc ∑ i : Fin d, (x i) ^ 2 ≤ ∑ _i : Fin d, (1 / (d : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = (d : ℝ) * (1 / (d : ℝ)) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 / (d : ℝ) := by field_simp [hd_pos.ne']
      _ ≤ 1 ^ 2 := by rw [one_pow, div_le_one hd_pos]; exact_mod_cast hd
  have hvol_cube : volume (Set.univ.pi fun _ : Fin d => Icc (-(1 / (d : ℝ))) (1 / (d : ℝ))) =
      ENNReal.ofReal (((2 : ℝ) / (d : ℝ)) ^ d) := by
    change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
    have h1 : volume (Icc (-(1 / (d : ℝ))) (1 / (d : ℝ))) = ENNReal.ofReal (2 / (d : ℝ)) := by
      rw [Real.volume_Icc]; congr 1; ring
    simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 / (d : ℝ))]
  have hle : ENNReal.ofReal (((2 : ℝ) / (d : ℝ)) ^ d) ≤ volume (euclidBall d 1) :=
    hvol_cube ▸ measure_mono hsub
  unfold ballVol
  rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 / (d : ℝ)) ^ d)]
  exact ENNReal.toReal_mono (euclidBall_measure_lt_top d zero_le_one).ne hle

/-! ## Computable Rational Power Approximation via Integer Search/Bisection -/

/-- Computable binary search on `[lo, hi]` finding the largest `k ∈ [lo, hi]` with `k^q ≤ M` (as a `ℚ` inequality). -/
def natBisectPow (target : ℚ) (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, hi => if ((hi : ℚ) ^ q ≤ target) then hi else lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then
      if ((hi : ℚ) ^ q ≤ target) then hi else lo
    else
      let mid := (lo + hi) / 2
      if ((mid : ℚ) ^ q ≤ target) then natBisectPow target q fuel mid hi
      else natBisectPow target q fuel lo mid

lemma natBisectPow_spec (target : ℚ) (q : ℕ) :
    ∀ (fuel lo hi : ℕ), lo ≤ hi → hi - lo ≤ 2 ^ fuel →
      ((lo : ℚ) ^ q ≤ target) → target < ((hi + 1 : ℕ) : ℚ) ^ q →
      let k := natBisectPow target q fuel lo hi
      ((k : ℚ) ^ q ≤ target) ∧ target < ((k + 1 : ℕ) : ℚ) ^ q := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hle hdiff hlo hhi
    simp only [natBisectPow]
    split_ifs with h2
    · exact ⟨h2, hhi⟩
    · have hhi_eq : hi = lo + 1 ∨ hi = lo := by omega
      rcases hhi_eq with rfl | rfl
      · exact ⟨hlo, lt_of_not_ge h2⟩
      · exact ⟨hlo, hhi⟩
  | succ fuel ih =>
    intro lo hi hle hdiff hlo hhi
    simp only [natBisectPow]
    split_ifs with h1 h2
    · exact ⟨h2, hhi⟩
    · have hhi_eq : hi = lo + 1 ∨ hi = lo := by omega
      rcases hhi_eq with rfl | rfl
      · exact ⟨hlo, lt_of_not_ge h2⟩
      · exact ⟨hlo, hhi⟩
    · set mid := (lo + hi) / 2
      have hpow2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      exact ih mid hi (by omega) (by omega) (by assumption) hhi
    · set mid := (lo + hi) / 2
      have hpow2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      refine ih lo mid (by omega) (by omega) hlo ?_
      have hlt : target < (mid : ℚ) ^ q := lt_of_not_ge (by assumption)
      have hmono : (mid : ℚ) ^ q ≤ ((mid + 1 : ℕ) : ℚ) ^ q :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ mid) q
      exact lt_of_lt_of_le hlt hmono

/-- Computable approximation to `(x : ℝ)^(p / q)` for `x : ℚ` (`x ≥ 0`), `p, q : ℕ` (`q ≥ 1`),
and precision `η : ℚ` (`η > 0`), with certified error `|ratRpowApprox x p q η - x^(p/q)| ≤ η`. -/
def ratRpowApprox (x : ℚ) (p q : ℕ) (η : ℚ) : ℚ :=
  if x ≤ 0 then 0
  else
    let S : ℕ := max 1 (Nat.ceil (1 / η))
    let target : ℚ := x ^ p * (S : ℚ) ^ q
    let hi : ℕ := Nat.ceil target + 1
    let k : ℕ := natBisectPow target q (hi + 1) 0 hi
    (k : ℚ) / (S : ℚ)

lemma ratRpowApprox_spec {x : ℚ} (hx : 0 ≤ x) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {η : ℚ} (hη : 0 < η) :
    |((ratRpowApprox x p q η : ℚ) : ℝ) - ((x : ℝ) ^ ((p : ℝ) / (q : ℝ)))| ≤ (η : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hη_pos : (0 : ℝ) < (η : ℝ) := Rat.cast_pos.mpr hη
  unfold ratRpowApprox
  split_ifs with hx0
  · have hx_eq : x = 0 := le_antisymm hx0 hx
    subst hx_eq
    simp only [Rat.cast_zero, Real.zero_rpow (div_pos hp_pos hq_pos).ne', sub_zero, abs_zero]
    exact hη_pos.le
  · push Not at hx0
    set S : ℕ := max 1 (Nat.ceil (1 / η))
    set target : ℚ := x ^ p * (S : ℚ) ^ q
    set hi : ℕ := Nat.ceil target + 1
    have hS1 : 1 ≤ S := le_max_left 1 _
    have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS1
    have hS_ge : (1 : ℝ) / (η : ℝ) ≤ (S : ℝ) := by
      have h1 : (Nat.ceil (1 / η) : ℚ) ≤ (S : ℚ) := by exact_mod_cast le_max_right 1 (Nat.ceil (1 / η))
      have h2 : (1 / η : ℚ) ≤ (Nat.ceil (1 / η) : ℚ) := Nat.le_ceil _
      have h3 : (1 / η : ℚ) ≤ (S : ℚ) := h2.trans h1
      exact_mod_cast h3
    have htarget_nn : 0 ≤ target := mul_nonneg (pow_nonneg hx p) (pow_nonneg (Nat.cast_nonneg S) q)
    have hlo : ((0 : ℕ) : ℚ) ^ q ≤ target := by
      rw [Nat.cast_zero, zero_pow (by omega)]; exact htarget_nn
    have hhi : target < ((hi + 1 : ℕ) : ℚ) ^ q := by
      have h1 : target ≤ (Nat.ceil target : ℚ) := Nat.le_ceil target
      have h2 : (Nat.ceil target : ℚ) < ((hi + 1 : ℕ) : ℚ) := by
        dsimp only [hi]; exact_mod_cast (by omega : Nat.ceil target < Nat.ceil target + 1 + 1)
      have h3 : (1 : ℚ) ≤ ((hi + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ hi + 1)
      have h4 : ((hi + 1 : ℕ) : ℚ) ≤ ((hi + 1 : ℕ) : ℚ) ^ q := le_self_pow₀ h3 (by omega)
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h4)
    have hdiff : hi - 0 ≤ 2 ^ (hi + 1) := by
      rw [Nat.sub_zero]; exact (lt_trans (Nat.lt_succ_self hi) (Nat.lt_two_pow_self (n := hi + 1))).le
    have ⟨hk_lo, hk_hi⟩ := natBisectPow_spec target q (hi + 1) 0 hi (Nat.zero_le hi) hdiff hlo hhi
    set k := natBisectPow target q (hi + 1) 0 hi
    -- Cast inequalities to `ℝ`: `(k / S)^q ≤ x^p < ((k + 1) / S)^q`, so `k / S ≤ x^(p/q) ≤ (k + 1) / S`!
    have hk_lo_R : ((k : ℝ) / (S : ℝ)) ^ q ≤ (x : ℝ) ^ p := by
      dsimp only [target] at hk_lo
      have h1 : ((k : ℝ)) ^ q ≤ (x : ℝ) ^ p * (S : ℝ) ^ q := by exact_mod_cast hk_lo
      rw [div_pow, div_le_iff₀ (pow_pos hS_pos q)]; exact h1
    have hk_hi_R : (x : ℝ) ^ p < (((k + 1 : ℕ) : ℝ) / (S : ℝ)) ^ q := by
      dsimp only [target] at hk_hi
      have h1 : (x : ℝ) ^ p * (S : ℝ) ^ q < ((k + 1 : ℕ) : ℝ) ^ q := by exact_mod_cast hk_hi
      rw [div_pow, lt_div_iff₀ (pow_pos hS_pos q)]; exact h1
    have hxp_eq : ((x : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (x : ℝ) ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Rat.cast_nonneg.mpr hx),
        div_mul_cancel₀ _ hq_pos.ne', Real.rpow_natCast]
    have hle_left : (k : ℝ) / (S : ℝ) ≤ (x : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
      by_contra hgt; push Not at hgt
      have hpow := pow_lt_pow_left₀ hgt (Real.rpow_nonneg (Rat.cast_nonneg.mpr hx) _) (by omega : q ≠ 0)
      rw [hxp_eq] at hpow; linarith
    have hle_right : (x : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) / (S : ℝ) := by
      by_contra hgt; push Not at hgt
      have hpow := pow_lt_pow_left₀ hgt (by positivity) (by omega : q ≠ 0)
      rw [hxp_eq] at hpow; linarith
    have hinv_S : (1 : ℝ) / (S : ℝ) ≤ (η : ℝ) := by
      rw [div_le_iff₀ hS_pos]
      have h1 := (div_le_iff₀ hη_pos).mp hS_ge
      linarith
    have hdiff_eq : ((k + 1 : ℕ) : ℝ) / (S : ℝ) - (k : ℝ) / (S : ℝ) = 1 / (S : ℝ) := by
      push_cast; field_simp [hS_pos.ne']; ring
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, abs_le]
    constructor <;> linarith

/-! ## Appendix B: Rational Cubical Step Functions & Certified Riemann-Sum Evaluation -/

/-- A normalized nonnegative rational step function on the uniform `N^d` cubical grid on `[-R, R]^d`. -/
structure CubeStep (d : ℕ) where
  R : ℚ
  hR : 0 < R
  N : ℕ
  hN : 1 ≤ N
  w : (Fin d → Fin N) → ℚ
  hw_nn : ∀ i, 0 ≤ w i
  hw_sum : (2 * R / (N : ℚ)) ^ d * ∑ i : Fin d → Fin N, w i = 1

/-- Side length `h = 2R / N` of each grid cube. -/
def CubeStep.h {d : ℕ} (s : CubeStep d) : ℚ := 2 * s.R / (s.N : ℚ)

lemma CubeStep.h_pos {d : ℕ} (s : CubeStep d) : 0 < s.h :=
  div_pos (mul_pos (by norm_num) s.hR) (Nat.cast_pos.mpr s.hN)

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- The `i`-th half-open grid cube `∏_ℓ [-R + i_ℓ h, -R + (i_ℓ + 1) h)` in `ℝ^d`. -/
noncomputable def gridCell {d : ℕ} (R : ℚ) (N : ℕ) (i : Fin d → Fin N) : Set (Fin d → ℝ) :=
  Set.univ.pi fun ℓ =>
    Ico (-(R : ℝ) + (i ℓ : ℝ) * (2 * (R : ℝ) / (N : ℝ)))
        (-(R : ℝ) + ((i ℓ : ℝ) + 1) * (2 * (R : ℝ) / (N : ℝ)))

lemma gridCell_measurableSet {d : ℕ} (R : ℚ) (N : ℕ) (i : Fin d → Fin N) :
    MeasurableSet (gridCell R N i) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma gridCell_disjoint {d : ℕ} {R : ℚ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N)
    {i j : Fin d → Fin N} (hij : i ≠ j) :
    Disjoint (gridCell R N i) (gridCell R N j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have ⟨ℓ, hℓ⟩ : ∃ ℓ, i ℓ ≠ j ℓ := Function.ne_iff.mp hij
  have h1 := hxi ℓ trivial
  have h2 := hxj ℓ trivial
  have hh : (0 : ℝ) < 2 * (R : ℝ) / (N : ℝ) :=
    div_pos (mul_pos (by norm_num) (Rat.cast_pos.mpr hR)) (Nat.cast_pos.mpr hN)
  rcases lt_or_gt_of_ne hℓ with hlt | hgt
  · have hle : ((i ℓ : ℕ) : ℝ) + 1 ≤ ((j ℓ : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : -(R : ℝ) + (((i ℓ : ℕ) : ℝ) + 1) * (2 * (R : ℝ) / (N : ℝ)) ≤
        -(R : ℝ) + ((j ℓ : ℕ) : ℝ) * (2 * (R : ℝ) / (N : ℝ)) := by nlinarith
    linarith [h1.2, h2.1]
  · have hle : ((j ℓ : ℕ) : ℝ) + 1 ≤ ((i ℓ : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have : -(R : ℝ) + (((j ℓ : ℕ) : ℝ) + 1) * (2 * (R : ℝ) / (N : ℝ)) ≤
        -(R : ℝ) + ((i ℓ : ℕ) : ℝ) * (2 * (R : ℝ) / (N : ℝ)) := by nlinarith
    linarith [h1.1, h2.2]

lemma gridCell_volume {d : ℕ} {R : ℚ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin d → Fin N) :
    volume (gridCell R N i) = ENNReal.ofReal ((2 * (R : ℝ) / (N : ℝ)) ^ d) := by
  have hh : (0 : ℝ) ≤ 2 * (R : ℝ) / (N : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr hR.le)) (Nat.cast_nonneg N)
  change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) (gridCell R N i) = _
  unfold gridCell
  rw [Measure.pi_pi]
  have h1 : ∀ ℓ : Fin d,
      volume (Ico (-(R : ℝ) + (i ℓ : ℝ) * (2 * (R : ℝ) / (N : ℝ)))
                  (-(R : ℝ) + ((i ℓ : ℝ) + 1) * (2 * (R : ℝ) / (N : ℝ)))) =
      ENNReal.ofReal (2 * (R : ℝ) / (N : ℝ)) := fun ℓ => by
    rw [Real.volume_Ico]; congr 1; ring
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hh]

/-- Real-valued density function of a `CubeStep d`. -/
noncomputable def CubeStep.pdf {d : ℕ} (s : CubeStep d) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d → Fin s.N, (s.w i : ℝ) * (gridCell s.R s.N i).indicator (1 : (Fin d → ℝ) → ℝ) x

lemma CubeStep.pdf_nonneg {d : ℕ} (s : CubeStep d) (x : Fin d → ℝ) : 0 ≤ s.pdf x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Rat.cast_nonneg.mpr (s.hw_nn i))
    (Set.indicator_nonneg (fun _ _ => zero_le_one) x)

lemma CubeStep.pdf_measurable {d : ℕ} (s : CubeStep d) : Measurable s.pdf :=
  Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (measurable_const.indicator (gridCell_measurableSet s.R s.N i))

lemma CubeStep.pdf_integrable {d : ℕ} (s : CubeStep d) : Integrable s.pdf :=
  integrable_finset_sum' _ _ fun i _ =>
    (integrable_indicator_iff (gridCell_measurableSet s.R s.N i)).mpr
      (integrableOn_const (by rw [gridCell_volume s.hR s.hN i]; exact ENNReal.ofReal_ne_top))
      |>.const_mul (s.w i : ℝ)

lemma CubeStep.pdf_integral_one {d : ℕ} (s : CubeStep d) : ∫ x, s.pdf x = 1 := by
  unfold CubeStep.pdf
  rw [integral_finset_sum' Finset.univ
    (fun i x => (s.w i : ℝ) * (gridCell s.R s.N i).indicator (1 : (Fin d → ℝ) → ℝ) x) fun i _ =>
    ((integrable_indicator_iff (gridCell_measurableSet s.R s.N i)).mpr
      (integrableOn_const (C := (1 : ℝ)) (by rw [gridCell_volume s.hR s.hN i]; exact ENNReal.ofReal_ne_top))).const_mul _]
  have hterm : ∀ i : Fin d → Fin s.N,
      ∫ x, (s.w i : ℝ) * (gridCell s.R s.N i).indicator (1 : (Fin d → ℝ) → ℝ) x =
      (s.w i : ℝ) * (2 * (s.R : ℝ) / (s.N : ℝ)) ^ d := fun i => by
    rw [integral_const_mul, integral_indicator_one (gridCell_measurableSet s.R s.N i),
      Measure.real, gridCell_volume s.hR s.hN i, ENNReal.toReal_ofReal (by
        exact pow_nonneg (div_nonneg (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr s.hR.le))
          (Nat.cast_nonneg s.N)) d)]
  simp_rw [hterm]
  rw [← Finset.sum_mul, mul_comm]
  have hcast : ((2 * (s.R : ℝ) / (s.N : ℝ)) ^ d) * ∑ i : Fin d → Fin s.N, (s.w i : ℝ) =
      (((2 * s.R / (s.N : ℚ)) ^ d * ∑ i : Fin d → Fin s.N, s.w i : ℚ) : ℝ) := by
    push_cast; rfl
  rw [hcast, s.hw_sum, Rat.cast_one]

/-- Convert a `CubeStep d` to a `Density d`. -/
noncomputable def CubeStep.toDensity {d : ℕ} (s : CubeStep d) : Density d where
  pdf := s.pdf
  nonneg := s.pdf_nonneg
  integrable := s.pdf_integrable
  integral_one := s.pdf_integral_one

lemma CubeStep.pdf_rpow_eq {d : ℕ} (s : CubeStep d) {α : ℝ} (hα : 0 < α) (x : Fin d → ℝ) :
    (s.pdf x) ^ α =
    ∑ i : Fin d → Fin s.N, ((s.w i : ℝ) ^ α) * (gridCell s.R s.N i).indicator (1 : (Fin d → ℝ) → ℝ) x := by
  by_cases hex : ∃ i : Fin d → Fin s.N, x ∈ gridCell s.R s.N i
  · obtain ⟨i0, hi0⟩ := hex
    have hother : ∀ i, i ≠ i0 → x ∉ gridCell s.R s.N i := fun i hne hx =>
      Set.disjoint_left.mp (gridCell_disjoint s.hR s.hN hne) hx hi0
    have hpdf : s.pdf x = (s.w i0 : ℝ) := by
      unfold CubeStep.pdf
      rw [Finset.sum_eq_single i0]
      · simp [Set.indicator_of_mem hi0]
      · intro i _ hne; simp [Set.indicator_of_notMem (hother i hne)]
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [hpdf, Finset.sum_eq_single i0]
    · simp [Set.indicator_of_mem hi0]
    · intro i _ hne; simp [Set.indicator_of_notMem (hother i hne)]
    · intro h; exact absurd (Finset.mem_univ i0) h
  · push Not at hex
    have hpdf : s.pdf x = 0 := by
      unfold CubeStep.pdf
      exact Finset.sum_eq_zero fun i _ => by simp [Set.indicator_of_notMem (hex i)]
    rw [hpdf, Real.zero_rpow hα.ne']
    exact (Finset.sum_eq_zero fun i _ => by simp [Set.indicator_of_notMem (hex i)]).symm

lemma CubeStep.integral_rpow {d : ℕ} (s : CubeStep d) {α : ℝ} (hα : 0 < α) :
    renyiNormPow α s.toDensity = ((s.h : ℝ) ^ d) * ∑ i : Fin d → Fin s.N, (s.w i : ℝ) ^ α := by
  unfold renyiNormPow
  change ∫ x, (s.pdf x) ^ α = _
  simp_rw [s.pdf_rpow_eq hα]
  rw [integral_finset_sum' Finset.univ
    (fun i x => ((s.w i : ℝ) ^ α) * (gridCell s.R s.N i).indicator (1 : (Fin d → ℝ) → ℝ) x) fun i _ =>
    ((integrable_indicator_iff (gridCell_measurableSet s.R s.N i)).mpr
      (integrableOn_const (C := (1 : ℝ)) (by rw [gridCell_volume s.hR s.hN i]; exact ENNReal.ofReal_ne_top))).const_mul _]
  have hh_cast : (s.h : ℝ) = 2 * (s.R : ℝ) / (s.N : ℝ) := by unfold CubeStep.h; push_cast; rfl
  have hterm : ∀ i : Fin d → Fin s.N,
      ∫ x, ((s.w i : ℝ) ^ α) * (gridCell s.R s.N i).indicator (1 : (Fin d → ℝ) → ℝ) x =
      ((s.w i : ℝ) ^ α) * (s.h : ℝ) ^ d := fun i => by
    rw [integral_const_mul, integral_indicator_one (gridCell_measurableSet s.R s.N i),
      Measure.real, gridCell_volume s.hR s.hN i, ← hh_cast,
      ENNReal.toReal_ofReal (pow_nonneg (Rat.cast_nonneg.mpr s.h_pos.le) d)]
  simp_rw [hterm]
  rw [← Finset.sum_mul, mul_comm]

lemma CubeStep.hasFiniteRenyiEntropy {d : ℕ} (s : CubeStep d) {α : ℝ} (hα : 0 < α) :
    HasFiniteRenyiEntropy α s.toDensity := by
  change Integrable (fun x => (s.pdf x) ^ α)
  have heq : (fun x => (s.pdf x) ^ α) =
      fun x => ∑ i : Fin d → Fin s.N,
        ((s.w i : ℝ) ^ α) * (gridCell s.R s.N i).indicator (1 : (Fin d → ℝ) → ℝ) x :=
    funext (s.pdf_rpow_eq hα)
  rw [heq]
  exact integrable_finset_sum' _ _ fun i _ =>
    ((integrable_indicator_iff (gridCell_measurableSet s.R s.N i)).mpr
      (integrableOn_const (C := (1 : ℝ)) (by rw [gridCell_volume s.hR s.hN i]; exact ENNReal.ofReal_ne_top))).const_mul _

/-! ### Exact Piecewise-Multilinear Convolution Formula -/

private lemma integral_indicator_Ico_conv (a b h x : ℝ) (hh : 0 < h) :
    ∫ y : ℝ, (Ico a (a + h)).indicator (1 : ℝ → ℝ) y *
             (Ico b (b + h)).indicator (1 : ℝ → ℝ) (x - y) =
    max 0 (h - |x - (a + b + h)|) := by
  have hprod : ∀ y : ℝ,
      (Ico a (a + h)).indicator (1 : ℝ → ℝ) y * (Ico b (b + h)).indicator (1 : ℝ → ℝ) (x - y) =
      (Ico a (a + h) ∩ Ioc (x - (b + h)) (x - b)).indicator (1 : ℝ → ℝ) y := fun y => by
    by_cases h1 : y ∈ Ico a (a + h) <;> by_cases h2 : x - y ∈ Ico b (b + h)
    · have h2' : y ∈ Ioc (x - (b + h)) (x - b) := ⟨by linarith [h2.2], by linarith [h2.1]⟩
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem (Set.mem_inter h1 h2')]
    · have h2' : y ∉ Ioc (x - (b + h)) (x - b) := fun hm => h2 ⟨by linarith [hm.2], by linarith [hm.1]⟩
      have hnot : y ∉ Ico a (a + h) ∩ Ioc (x - (b + h)) (x - b) := fun hm => h2' hm.2
      simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem hnot]
    · have hnot : y ∉ Ico a (a + h) ∩ Ioc (x - (b + h)) (x - b) := fun hm => h1 hm.1
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem hnot]
    · have hnot : y ∉ Ico a (a + h) ∩ Ioc (x - (b + h)) (x - b) := fun hm => h1 hm.1
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem hnot]
  simp_rw [hprod]
  have hmeas : MeasurableSet (Ico a (a + h) ∩ Ioc (x - (b + h)) (x - b)) :=
    measurableSet_Ico.inter measurableSet_Ioc
  rw [integral_indicator_one hmeas, Measure.real]
  set lo := max a (x - (b + h))
  set hi := min (a + h) (x - b)
  have hsub1 : Ioo lo hi ⊆ Ico a (a + h) ∩ Ioc (x - (b + h)) (x - b) := fun y hy =>
    ⟨⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hy.1), lt_of_lt_of_le hy.2 (min_le_left _ _)⟩,
     ⟨lt_of_le_of_lt (le_max_right _ _) hy.1, le_of_lt (lt_of_lt_of_le hy.2 (min_le_right _ _))⟩⟩
  have hsub2 : Ico a (a + h) ∩ Ioc (x - (b + h)) (x - b) ⊆ Icc lo hi := fun y hy =>
    ⟨max_le hy.1.1 hy.2.1.le, le_min hy.1.2.le hy.2.2⟩
  have hvol_eq : volume (Ico a (a + h) ∩ Ioc (x - (b + h)) (x - b)) = ENNReal.ofReal (hi - lo) := by
    apply le_antisymm
    · exact (measure_mono hsub2).trans (by rw [Real.volume_Icc])
    · exact (by rw [Real.volume_Ioo] : ENNReal.ofReal (hi - lo) = volume (Ioo lo hi)) ▸ measure_mono hsub1
  rw [hvol_eq, ENNReal.toReal_ofReal', max_comm]
  congr 1
  dsimp only [lo, hi]
  rcases le_total x (a + b + h) with hle | hge
  · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]; ring

/-- Exact rational convolution evaluator `(f * g)(x)` for two `CubeStep d` on the same grid `(R, N)`. -/
def convRat {d : ℕ} (f g : CubeStep d) (x : Fin d → ℚ) : ℚ :=
  ∑ i : Fin d → Fin f.N, ∑ j : Fin d → Fin g.N,
    f.w i * g.w j * ∏ ℓ : Fin d,
      max 0 (f.h - |x ℓ - (-2 * f.R + ((i ℓ : ℚ) + (j ℓ : ℚ) + 1) * f.h)|)

/-- Real-valued exact convolution formula for `CubeStep d` pairs with matching `(R, N)`. -/
lemma CubeStep.conv_pdf_eq {d : ℕ} (f g : CubeStep d) (hR : f.R = g.R) (hN : f.N = g.N)
    (x : Fin d → ℝ) :
    (convDensityD f.toDensity g.toDensity).pdf x =
    ∑ i : Fin d → Fin f.N, ∑ j : Fin d → Fin g.N,
      (f.w i : ℝ) * (g.w j : ℝ) * ∏ ℓ : Fin d,
        max 0 ((f.h : ℝ) - |x ℓ - (-2 * (f.R : ℝ) + ((i ℓ : ℝ) + (j ℓ : ℝ) + 1) * (f.h : ℝ))|) := by
  have hh_cast : (f.h : ℝ) = 2 * (f.R : ℝ) / (f.N : ℝ) := by unfold CubeStep.h; push_cast; rfl
  have hh_pos : (0 : ℝ) < (f.h : ℝ) := Rat.cast_pos.mpr f.h_pos
  have hcell_int : ∀ (i : Fin d → Fin f.N) (j : Fin d → Fin g.N),
      ∫ y : Fin d → ℝ,
        (gridCell f.R f.N i).indicator (1 : (Fin d → ℝ) → ℝ) y *
        (gridCell g.R g.N j).indicator (1 : (Fin d → ℝ) → ℝ) (x - y) =
      ∏ ℓ : Fin d,
        max 0 ((f.h : ℝ) - |x ℓ - (-2 * (f.R : ℝ) + ((i ℓ : ℝ) + (j ℓ : ℝ) + 1) * (f.h : ℝ))|) := by
    intro i j
    have hpt : ∀ y : Fin d → ℝ,
        (gridCell f.R f.N i).indicator (1 : (Fin d → ℝ) → ℝ) y *
        (gridCell g.R g.N j).indicator (1 : (Fin d → ℝ) → ℝ) (x - y) =
        ∏ ℓ : Fin d,
          ((Ico (-(f.R : ℝ) + (i ℓ : ℝ) * (f.h : ℝ)) (-(f.R : ℝ) + (i ℓ : ℝ) * (f.h : ℝ) + (f.h : ℝ))).indicator (1 : ℝ → ℝ) (y ℓ) *
           (Ico (-(f.R : ℝ) + (j ℓ : ℝ) * (f.h : ℝ)) (-(f.R : ℝ) + (j ℓ : ℝ) * (f.h : ℝ) + (f.h : ℝ))).indicator (1 : ℝ → ℝ) (x ℓ - y ℓ)) := by
      intro y
      rw [Finset.prod_mul_distrib]
      have h1 : (gridCell f.R f.N i).indicator (1 : (Fin d → ℝ) → ℝ) y =
          ∏ ℓ : Fin d, (Ico (-(f.R : ℝ) + (i ℓ : ℝ) * (f.h : ℝ)) (-(f.R : ℝ) + (i ℓ : ℝ) * (f.h : ℝ) + (f.h : ℝ))).indicator (1 : ℝ → ℝ) (y ℓ) := by
        by_cases hm : y ∈ gridCell f.R f.N i
        · rw [Set.indicator_of_mem hm, Pi.one_apply]
          symm; refine Finset.prod_eq_one fun ℓ _ => ?_
          have hℓ := hm ℓ trivial
          rw [Set.indicator_of_mem]; · rfl
          rw [← hh_cast] at hℓ; exact ⟨hℓ.1, by linarith [hℓ.2]⟩
        · rw [Set.indicator_of_notMem hm]
          have ⟨ℓ0, hℓ0⟩ : ∃ ℓ0 : Fin d, y ℓ0 ∉ Ico (-(f.R : ℝ) + (i ℓ0 : ℝ) * (f.h : ℝ))
              (-(f.R : ℝ) + (i ℓ0 : ℝ) * (f.h : ℝ) + (f.h : ℝ)) := by
            by_contra hall; push Not at hall
            exact hm fun ℓ _ => by rw [← hh_cast]; exact ⟨(hall ℓ).1, by linarith [(hall ℓ).2]⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ ℓ0) (by rw [Set.indicator_of_notMem hℓ0])).symm
      have h2 : (gridCell g.R g.N j).indicator (1 : (Fin d → ℝ) → ℝ) (x - y) =
          ∏ ℓ : Fin d, (Ico (-(f.R : ℝ) + (j ℓ : ℝ) * (f.h : ℝ)) (-(f.R : ℝ) + (j ℓ : ℝ) * (f.h : ℝ) + (f.h : ℝ))).indicator (1 : ℝ → ℝ) (x ℓ - y ℓ) := by
        have hg_cast : 2 * (f.R : ℝ) / (g.N : ℝ) = (f.h : ℝ) := by rw [← hN, ← hh_cast]
        by_cases hm : x - y ∈ gridCell g.R g.N j
        · rw [Set.indicator_of_mem hm, Pi.one_apply]
          symm; refine Finset.prod_eq_one fun ℓ _ => ?_
          have hℓ := hm ℓ trivial
          dsimp only [Pi.sub_apply] at hℓ
          rw [← hR, hg_cast] at hℓ
          rw [Set.indicator_of_mem]; · rfl
          exact ⟨hℓ.1, by linarith [hℓ.2]⟩
        · rw [Set.indicator_of_notMem hm]
          have ⟨ℓ0, hℓ0⟩ : ∃ ℓ0 : Fin d, x ℓ0 - y ℓ0 ∉ Ico (-(f.R : ℝ) + (j ℓ0 : ℝ) * (f.h : ℝ))
              (-(f.R : ℝ) + (j ℓ0 : ℝ) * (f.h : ℝ) + (f.h : ℝ)) := by
            by_contra hall; push Not at hall
            exact hm fun ℓ _ => by
              change x ℓ - y ℓ ∈ _
              rw [← hR, hg_cast]; exact ⟨(hall ℓ).1, by linarith [(hall ℓ).2]⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ ℓ0) (by rw [Set.indicator_of_notMem hℓ0])).symm
      rw [h1, h2]
    simp_rw [hpt]
    change ∫ y : Fin d → ℝ, (∏ ℓ : Fin d,
      ((Ico (-(f.R : ℝ) + (i ℓ : ℝ) * (f.h : ℝ)) (-(f.R : ℝ) + (i ℓ : ℝ) * (f.h : ℝ) + (f.h : ℝ))).indicator (1 : ℝ → ℝ) (y ℓ) *
       (Ico (-(f.R : ℝ) + (j ℓ : ℝ) * (f.h : ℝ)) (-(f.R : ℝ) + (j ℓ : ℝ) * (f.h : ℝ) + (f.h : ℝ))).indicator (1 : ℝ → ℝ) (x ℓ - y ℓ)))
      ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ)) = _
    rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun ℓ t =>
      (Ico (-(f.R : ℝ) + (i ℓ : ℝ) * (f.h : ℝ)) (-(f.R : ℝ) + (i ℓ : ℝ) * (f.h : ℝ) + (f.h : ℝ))).indicator (1 : ℝ → ℝ) t *
      (Ico (-(f.R : ℝ) + (j ℓ : ℝ) * (f.h : ℝ)) (-(f.R : ℝ) + (j ℓ : ℝ) * (f.h : ℝ) + (f.h : ℝ))).indicator (1 : ℝ → ℝ) (x ℓ - t))]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    rw [integral_indicator_Ico_conv _ _ (f.h : ℝ) (x ℓ) hh_pos]
    congr 3; ring
  dsimp only [convDensityD, densityConv, CubeStep.toDensity]
  have hexpand : ∀ y : Fin d → ℝ, f.pdf y * g.pdf (x - y) =
      ∑ i : Fin d → Fin f.N, ∑ j : Fin d → Fin g.N,
        ((f.w i : ℝ) * (g.w j : ℝ)) *
          ((gridCell f.R f.N i).indicator (1 : (Fin d → ℝ) → ℝ) y *
           (gridCell g.R g.N j).indicator (1 : (Fin d → ℝ) → ℝ) (x - y)) := fun y => by
    unfold CubeStep.pdf
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [show (fun y : Fin d → ℝ => f.pdf y * g.pdf (x - y)) = _ from funext hexpand]
  have hint_term : ∀ (i : Fin d → Fin f.N) (j : Fin d → Fin g.N),
      Integrable (fun y : Fin d → ℝ =>
        ((f.w i : ℝ) * (g.w j : ℝ)) *
          ((gridCell f.R f.N i).indicator (1 : (Fin d → ℝ) → ℝ) y *
           (gridCell g.R g.N j).indicator (1 : (Fin d → ℝ) → ℝ) (x - y))) := fun i j => by
    refine Integrable.const_mul ?_ _
    refine Integrable.mono'
      ((integrable_indicator_iff (gridCell_measurableSet f.R f.N i)).mpr
        (integrableOn_const (C := (1 : ℝ)) (by rw [gridCell_volume f.hR f.hN i]; exact ENNReal.ofReal_ne_top))) ?_ ?_
    · exact ((measurable_const.indicator (gridCell_measurableSet f.R f.N i)).mul
        ((measurable_const.indicator (gridCell_measurableSet g.R g.N j)).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul]
      by_cases h1 : y ∈ gridCell f.R f.N i <;> by_cases h2 : x - y ∈ gridCell g.R g.N j <;> simp [h1, h2]
  rw [integral_finset_sum' _ _ fun i _ => integrable_finset_sum' _ _ fun j _ => hint_term i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum' _ _ fun j _ => hint_term i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, hcell_int i j]

lemma convRat_eq {d : ℕ} (f g : CubeStep d) (hR : f.R = g.R) (hN : f.N = g.N)
    (x : Fin d → ℚ) :
    ((convRat f g x : ℚ) : ℝ) = (convDensityD f.toDensity g.toDensity).pdf (fun ℓ => (x ℓ : ℝ)) := by
  rw [CubeStep.conv_pdf_eq f g hR hN]
  unfold convRat
  push_cast
  rfl

/-! ### Support, Boundedness, and `ℓ^∞`-Lipschitz Bounds for `H = f * g` and `H^α` -/

/-- Rational upper bound `M_max = ∑_i f.w i` (even simpler than `max_i`, and strictly positive!). -/
def CubeStep.wMax {d : ℕ} (s : CubeStep d) : ℚ :=
  ∑ i : Fin d → Fin s.N, s.w i

lemma CubeStep.wMax_pos {d : ℕ} (s : CubeStep d) : 0 < s.wMax := by
  unfold CubeStep.wMax
  have hsum := s.hw_sum
  have hh_pos : 0 < (2 * s.R / (s.N : ℚ)) ^ d := pow_pos s.h_pos d
  by_contra hle; push Not at hle
  have : (2 * s.R / (s.N : ℚ)) ^ d * ∑ i : Fin d → Fin s.N, s.w i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hh_pos.le hle
  linarith

lemma CubeStep.pdf_le_wMax {d : ℕ} (s : CubeStep d) (x : Fin d → ℝ) :
    s.pdf x ≤ (s.wMax : ℝ) := by
  unfold CubeStep.pdf CubeStep.wMax
  push_cast
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (gridCell s.R s.N i).indicator (1 : (Fin d → ℝ) → ℝ) x ≤ 1 := by
    by_cases h : x ∈ gridCell s.R s.N i <;> simp [h]
  exact mul_le_of_le_one_right (Rat.cast_nonneg.mpr (s.hw_nn i)) h1

lemma CubeStep.conv_le_wMax {d : ℕ} (f g : CubeStep d) (x : Fin d → ℝ) :
    (convDensityD f.toDensity g.toDensity).pdf x ≤ (f.wMax : ℝ) := by
  dsimp only [convDensityD, CubeStep.toDensity]
  have hle : ∀ y : Fin d → ℝ, f.pdf y * g.pdf (x - y) ≤ (f.wMax : ℝ) * g.pdf (x - y) := fun y =>
    mul_le_mul_of_nonneg_right (f.pdf_le_wMax y) (g.pdf_nonneg (x - y))
  have hint_g : Integrable (fun y : Fin d → ℝ => g.pdf (x - y)) :=
    g.pdf_integrable.comp_sub_left x
  have hint_fg : Integrable (fun y : Fin d → ℝ => f.pdf y * g.pdf (x - y)) := by
    refine Integrable.mono' (hint_g.const_mul (f.wMax : ℝ))
      ((f.pdf_measurable.mul (g.pdf_measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (f.pdf_nonneg y) (g.pdf_nonneg (x - y)))]
    exact hle y
  calc ∫ y, f.pdf y * g.pdf (x - y)
      ≤ ∫ y, (f.wMax : ℝ) * g.pdf (x - y) := integral_mono hint_fg (hint_g.const_mul _) hle
    _ = (f.wMax : ℝ) * ∫ y, g.pdf (x - y) := integral_const_mul _ _
    _ = (f.wMax : ℝ) * ∫ y, g.pdf y := by
        rw [MeasureTheory.integral_sub_left_eq_self g.pdf volume x]
    _ = (f.wMax : ℝ) := by rw [g.pdf_integral_one, mul_one]

lemma CubeStep.conv_eq_zero_outside {d : ℕ} (f g : CubeStep d) (hR : f.R = g.R) (hN : f.N = g.N)
    {x : Fin d → ℝ} (hx : ∃ ℓ : Fin d, 2 * (f.R : ℝ) < |x ℓ|) :
    (convDensityD f.toDensity g.toDensity).pdf x = 0 := by
  rw [CubeStep.conv_pdf_eq f g hR hN]
  obtain ⟨ℓ0, hℓ0⟩ := hx
  have hh_cast : (f.h : ℝ) = 2 * (f.R : ℝ) / (f.N : ℝ) := by unfold CubeStep.h; push_cast; rfl
  have hh_pos : (0 : ℝ) < (f.h : ℝ) := Rat.cast_pos.mpr f.h_pos
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hfac0 : max 0 ((f.h : ℝ) - |x ℓ0 - (-2 * (f.R : ℝ) + ((i ℓ0 : ℝ) + (j ℓ0 : ℝ) + 1) * (f.h : ℝ))|) = 0 := by
    rw [max_eq_left_iff]
    set c := -2 * (f.R : ℝ) + ((i ℓ0 : ℝ) + (j ℓ0 : ℝ) + 1) * (f.h : ℝ)
    have hc_abs : |c| ≤ 2 * (f.R : ℝ) - (f.h : ℝ) := by
      have hi1 : (0 : ℝ) ≤ (i ℓ0 : ℝ) := Nat.cast_nonneg _
      have hj1 : (0 : ℝ) ≤ (j ℓ0 : ℝ) := Nat.cast_nonneg _
      have hi2 : (i ℓ0 : ℝ) + 1 ≤ (f.N : ℝ) := by exact_mod_cast (i ℓ0).isLt
      have hj2 : (j ℓ0 : ℝ) + 1 ≤ (f.N : ℝ) := by
        have hlt : (j ℓ0 : ℕ) + 1 ≤ f.N := by have := (j ℓ0).isLt; omega
        exact_mod_cast hlt
      have hNh : (f.N : ℝ) * (f.h : ℝ) = 2 * (f.R : ℝ) := by
        rw [hh_cast, mul_div_cancel₀ _ (Nat.cast_pos.mpr f.hN).ne']
      rw [abs_le]
      constructor <;> nlinarith
    have htri : |x ℓ0| - |c| ≤ |x ℓ0 - c| := abs_sub_abs_le_abs_sub (x ℓ0) c
    linarith
  rw [Finset.prod_eq_zero (Finset.mem_univ ℓ0) hfac0, mul_zero]

private lemma fin_prod_le_pow {n : ℕ} (f : Fin n → ℝ) (h : ℝ)
    (hf : ∀ i : Fin n, 0 ≤ f i ∧ f i ≤ h) :
    ∏ i : Fin n, f i ≤ h ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact mul_le_mul (hf 0).2 (ih (fun i => f i.succ) (fun i => hf i.succ))
      (Finset.prod_nonneg fun i _ => (hf i.succ).1) (le_trans (hf 0).1 (hf 0).2)

private lemma abs_max_zero_sub_le (a b : ℝ) : |max (0 : ℝ) a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb, abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _

private lemma abs_prod_sub_prod_le {d : ℕ} (a b : Fin d → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (ha : ∀ ℓ, 0 ≤ a ℓ ∧ a ℓ ≤ h) (hb : ∀ ℓ, 0 ≤ b ℓ ∧ b ℓ ≤ h)
    (δ : ℝ) (hδ : ∀ ℓ, |a ℓ - b ℓ| ≤ δ) :
    |∏ ℓ : Fin d, a ℓ - ∏ ℓ : Fin d, b ℓ| ≤ (d : ℝ) * h ^ (d - 1) * δ := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    set pa := ∏ i : Fin n, a i.succ
    set pb := ∏ i : Fin n, b i.succ
    have hpa : |pa| ≤ h ^ n := by
      dsimp only [pa]
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (ha i.succ).1)]
      exact fin_prod_le_pow (fun i => a i.succ) h (fun i => ha i.succ)
    have hpb : |pb| ≤ h ^ n := by
      dsimp only [pb]
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (hb i.succ).1)]
      exact fin_prod_le_pow (fun i => b i.succ) h (fun i => hb i.succ)
    have hdiff : a 0 * pa - b 0 * pb = (a 0 - b 0) * pa + b 0 * (pa - pb) := by ring
    rw [hdiff]
    have hstep := ih (fun i => a i.succ) (fun i => b i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ) (fun i => hδ i.succ)
    have h1 : |(a 0 - b 0) * pa| ≤ h ^ n * δ := by
      rw [abs_mul, mul_comm]; exact mul_le_mul hpa (hδ 0) (abs_nonneg _) (pow_nonneg hh n)
    have h2 : |b 0 * (pa - pb)| ≤ (n : ℝ) * h ^ n * δ := by
      rw [abs_mul, abs_of_nonneg (hb 0).1]
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
      · simp [pa, pb]
      · have hpow : h * h ^ (n - 1) = h ^ n := by
          conv_rhs => rw [← Nat.sub_add_cancel hn_pos]
          rw [pow_succ, mul_comm]
        calc b 0 * |pa - pb| ≤ h * ((n : ℝ) * h ^ (n - 1) * δ) :=
              mul_le_mul (hb 0).2 hstep (abs_nonneg _) hh
          _ = (n : ℝ) * (h * h ^ (n - 1)) * δ := by ring
          _ = (n : ℝ) * h ^ n * δ := by rw [hpow]
    have hadd : ((n + 1 : ℕ) : ℝ) * h ^ (n + 1 - 1) * δ = h ^ n * δ + (n : ℝ) * h ^ n * δ := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
    rw [hadd]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma CubeStep.conv_lipschitz {d : ℕ} (f g : CubeStep d) (hR : f.R = g.R) (hN : f.N = g.N)
    (x y : Fin d → ℝ) (δ : ℝ) (hδ : ∀ ℓ : Fin d, |x ℓ - y ℓ| ≤ δ) :
    |(convDensityD f.toDensity g.toDensity).pdf x - (convDensityD f.toDensity g.toDensity).pdf y| ≤
    ((d : ℝ) / (f.h : ℝ) ^ (d + 1)) * δ := by
  rw [CubeStep.conv_pdf_eq f g hR hN x, CubeStep.conv_pdf_eq f g hR hN y]
  have hh_pos : (0 : ℝ) < (f.h : ℝ) := Rat.cast_pos.mpr f.h_pos
  have hterm : ∀ (i : Fin d → Fin f.N) (j : Fin d → Fin g.N),
      |∏ ℓ : Fin d, max 0 ((f.h : ℝ) - |x ℓ - (-2 * (f.R : ℝ) + ((i ℓ : ℝ) + (j ℓ : ℝ) + 1) * (f.h : ℝ))|) -
       ∏ ℓ : Fin d, max 0 ((f.h : ℝ) - |y ℓ - (-2 * (f.R : ℝ) + ((i ℓ : ℝ) + (j ℓ : ℝ) + 1) * (f.h : ℝ))|)| ≤
      (d : ℝ) * (f.h : ℝ) ^ (d - 1) * δ := fun i j => by
    refine abs_prod_sub_prod_le _ _ (f.h : ℝ) hh_pos.le
      (fun ℓ => ⟨le_max_left _ _, max_le hh_pos.le (by linarith [abs_nonneg (x ℓ - (-2 * (f.R : ℝ) + ((i ℓ : ℝ) + (j ℓ : ℝ) + 1) * (f.h : ℝ)))])⟩)
      (fun ℓ => ⟨le_max_left _ _, max_le hh_pos.le (by linarith [abs_nonneg (y ℓ - (-2 * (f.R : ℝ) + ((i ℓ : ℝ) + (j ℓ : ℝ) + 1) * (f.h : ℝ)))])⟩)
      δ (fun ℓ => ?_)
    set c := -2 * (f.R : ℝ) + ((i ℓ : ℝ) + (j ℓ : ℝ) + 1) * (f.h : ℝ)
    have h1 : |max (0 : ℝ) ((f.h : ℝ) - |x ℓ - c|) - max 0 ((f.h : ℝ) - |y ℓ - c|)| ≤
        |((f.h : ℝ) - |x ℓ - c|) - ((f.h : ℝ) - |y ℓ - c|)| := abs_max_zero_sub_le _ _
    have h2 : |((f.h : ℝ) - |x ℓ - c|) - ((f.h : ℝ) - |y ℓ - c|)| = abs (|y ℓ - c| - |x ℓ - c|) := by
      congr 1; ring
    have h3 : abs (|y ℓ - c| - |x ℓ - c|) ≤ |(y ℓ - c) - (x ℓ - c)| := abs_abs_sub_abs_le_abs_sub _ _
    have h4 : |(y ℓ - c) - (x ℓ - c)| = |x ℓ - y ℓ| := by rw [← abs_neg]; congr 1; ring
    exact h1.trans (by rw [h2]; exact h3.trans (by rw [h4]; exact hδ ℓ))
  -- Triangle inequality over the double sum + `(∑ f.w) * (∑ g.w) = h^(-2d)`!
  have hsum_f : ∑ i : Fin d → Fin f.N, (f.w i : ℝ) = ((f.h : ℝ) ^ d)⁻¹ := by
    have h1 := f.hw_sum
    have h2 : ((f.h : ℝ) ^ d) * ∑ i : Fin d → Fin f.N, (f.w i : ℝ) = 1 := by
      have : ((f.h : ℝ) ^ d) * ∑ i : Fin d → Fin f.N, (f.w i : ℝ) =
          (((2 * f.R / (f.N : ℚ)) ^ d * ∑ i : Fin d → Fin f.N, f.w i : ℚ) : ℝ) := by
        unfold CubeStep.h; push_cast; rfl
      rw [this, h1, Rat.cast_one]
    exact eq_inv_of_mul_eq_one_right h2
  have hsum_g : ∑ j : Fin d → Fin g.N, (g.w j : ℝ) = ((f.h : ℝ) ^ d)⁻¹ := by
    have h1 := g.hw_sum
    have hh_eq : (g.h : ℝ) = (f.h : ℝ) := by unfold CubeStep.h; rw [hR, hN]
    have h2 : ((f.h : ℝ) ^ d) * ∑ j : Fin d → Fin g.N, (g.w j : ℝ) = 1 := by
      rw [← hh_eq]
      have : ((g.h : ℝ) ^ d) * ∑ j : Fin d → Fin g.N, (g.w j : ℝ) =
          (((2 * g.R / (g.N : ℚ)) ^ d * ∑ j : Fin d → Fin g.N, g.w j : ℚ) : ℝ) := by
        unfold CubeStep.h; push_cast; rfl
      rw [this, h1, Rat.cast_one]
    exact eq_inv_of_mul_eq_one_right h2
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin d → Fin f.N, |∑ j : Fin d → Fin g.N, _ - ∑ j : Fin d → Fin g.N, _|
      ≤ ∑ i : Fin d → Fin f.N, ∑ j : Fin d → Fin g.N,
          ((f.w i : ℝ) * (g.w j : ℝ)) * ((d : ℝ) * (f.h : ℝ) ^ (d - 1) * δ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (f.hw_nn i)) (Rat.cast_nonneg.mpr (g.hw_nn j)))]
        exact mul_le_mul_of_nonneg_left (hterm i j) (mul_nonneg (Rat.cast_nonneg.mpr (f.hw_nn i)) (Rat.cast_nonneg.mpr (g.hw_nn j)))
    _ = (∑ i : Fin d → Fin f.N, (f.w i : ℝ)) * (∑ j : Fin d → Fin g.N, (g.w j : ℝ)) *
          ((d : ℝ) * (f.h : ℝ) ^ (d - 1) * δ) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
    _ = ((f.h : ℝ) ^ d)⁻¹ * ((f.h : ℝ) ^ d)⁻¹ * ((d : ℝ) * (f.h : ℝ) ^ (d - 1) * δ) := by
        rw [hsum_f, hsum_g]
    _ = ((d : ℝ) / (f.h : ℝ) ^ (d + 1)) * δ := by
        rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
        · simp
        · set hr : ℝ := (f.h : ℝ)
          have hpow : hr ^ (d - 1) * hr = hr ^ d := by
            conv_rhs => rw [← Nat.sub_add_cancel hd_pos]
            rw [pow_succ]
          have hne : hr ≠ 0 := hh_pos.ne'
          field_simp [hne]
          rw [pow_succ, ← hpow]; ring

/-! ### Certified Riemann-Sum Evaluators for `∫ f^α`, `∫ (f * g)^α`, and `R_1(f, g)` -/

/-- Power Lipschitz lemma: for `α > 1` and `0 ≤ a, b ≤ M`, `|a^α - b^α| ≤ α * M^(α - 1) * |a - b|`. -/
lemma abs_rpow_sub_rpow_le {α M a b : ℝ} (hα : 1 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haM : a ≤ M) (hbM : b ≤ M) :
    |a ^ α - b ^ α| ≤ α * M ^ (α - 1) * |a - b| := by
  have hM : 0 ≤ M := le_trans ha haM
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (a ^ α), abs_sub_comm a b]
    exact this hb ha hbM haM (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hderiv : ∀ x ∈ Icc a b, HasDerivAt (fun t : ℝ => t ^ α) (α * x ^ (α - 1)) x := fun x hx =>
    Real.hasDerivAt_rpow_const (Or.inr (by linarith : (1 : ℝ) ≤ α))
  have hcont : ContinuousOn (fun t : ℝ => t ^ α) (Icc a b) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ α) (fun t => α * t ^ (α - 1))
    hlt hcont (fun x hx => hderiv x (Ioo_subset_Icc_self hx))
  have hba : b ^ α - a ^ α = α * c ^ (α - 1) * (b - a) := by
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have := congrArg (· * (b - a)) hmv
    rw [div_mul_cancel₀ _ hne] at this
    exact this.symm
  rw [abs_sub_comm (a ^ α), abs_sub_comm a b, hba,
    abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (le_trans ha hc.1.le) _)) (by linarith)),
    abs_of_nonneg (by linarith : 0 ≤ b - a)]
  have hcM : c ^ (α - 1) ≤ M ^ (α - 1) :=
    Real.rpow_le_rpow (le_trans ha hc.1.le) (le_trans hc.2.le hbM) (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcM (by linarith)) (by linarith)

/-- Computable rational evaluator for `∫ (f x)^(p/q)` to within `η > 0`. -/
def evalNormPowStep {d : ℕ} (f : CubeStep d) (p q : ℕ) (η : ℚ) : ℚ :=
  let card : ℕ := f.N ^ d
  let η_each : ℚ := η / ((f.h ^ d) * (card : ℚ))
  f.h ^ d * ∑ i : Fin d → Fin f.N, ratRpowApprox (f.w i) p q η_each

lemma evalNormPowStep_spec {d : ℕ} (f : CubeStep d) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {η : ℚ} (hη : 0 < η) :
    |((evalNormPowStep f p q η : ℚ) : ℝ) - renyiNormPow ((p : ℝ) / (q : ℝ)) f.toDensity| ≤ (η : ℝ) := by
  have hα_pos : (0 : ℝ) < (p : ℝ) / (q : ℝ) := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)
  rw [f.integral_rpow hα_pos]
  unfold evalNormPowStep
  set card : ℕ := f.N ^ d
  have hcard_pos : (0 : ℚ) < (card : ℚ) := Nat.cast_pos.mpr (pow_pos f.hN d)
  have hh_pos : (0 : ℚ) < f.h ^ d := pow_pos f.h_pos d
  set η_each : ℚ := η / (f.h ^ d * (card : ℚ))
  have hη_each_pos : 0 < η_each := div_pos hη (mul_pos hh_pos hcard_pos)
  push_cast
  rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (Rat.cast_nonneg.mpr f.h_pos.le) d),
    ← Finset.sum_sub_distrib]
  calc (f.h : ℝ) ^ d * |∑ i : Fin d → Fin f.N, (((ratRpowApprox (f.w i) p q η_each : ℚ) : ℝ) - (f.w i : ℝ) ^ ((p : ℝ) / (q : ℝ)))|
      ≤ (f.h : ℝ) ^ d * ∑ i : Fin d → Fin f.N, |((ratRpowApprox (f.w i) p q η_each : ℚ) : ℝ) - (f.w i : ℝ) ^ ((p : ℝ) / (q : ℝ))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg (Rat.cast_nonneg.mpr f.h_pos.le) d)
    _ ≤ (f.h : ℝ) ^ d * ∑ _i : Fin d → Fin f.N, (η_each : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ratRpowApprox_spec (f.hw_nn i) hp hq hη_each_pos)
          (pow_nonneg (Rat.cast_nonneg.mpr f.h_pos.le) d)
    _ = (f.h : ℝ) ^ d * ((card : ℝ) * (η_each : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    _ = (η : ℝ) := by
        dsimp only [η_each]
        push_cast
        have h1 : (f.h : ℝ) ^ d ≠ 0 := (pow_pos (Rat.cast_pos.mpr f.h_pos) d).ne'
        have h2 : (card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pow_pos f.hN d)).ne'
        field_simp [h1, h2]

/-- Computable rational Riemann-sum evaluator for `∫ (f * g)^(p/q)` on `[-2R, 2R]^d` to within `η > 0`. -/
def evalNormPowConv {d : ℕ} (f g : CubeStep d) (p q : ℕ) (η : ℚ) : ℚ :=
  let R2 : ℚ := 2 * f.R
  let V_H : ℚ := (4 * f.R) ^ d
  let M_max : ℚ := max 1 f.wMax
  let Λ_H : ℚ := (d : ℚ) / (f.h ^ (d + 1))
  let Λ_Ha : ℚ := ((p : ℚ) / (q : ℚ)) * M_max ^ p * Λ_H
  -- Choose `M ≥ 1` so `(1/2) * V_H * Λ_Ha * (4R / M) ≤ η / 2`!
  let M : ℕ := max 1 (Nat.ceil (4 * f.R * V_H * Λ_Ha / η))
  let μ : ℚ := 4 * f.R / (M : ℚ)
  let η_bis : ℚ := η / (2 * V_H)
  μ ^ d * ∑ m : Fin d → Fin M,
    ratRpowApprox (convRat f g (fun ℓ => -R2 + ((m ℓ : ℚ) + 1 / 2) * μ)) p q η_bis

lemma evalNormPowConv_spec {d : ℕ} (f g : CubeStep d) (hR : f.R = g.R) (hN : f.N = g.N)
    {p q : ℕ} (hq : 1 ≤ q) (hpq : q < p) {η : ℚ} (hη : 0 < η) :
    |((evalNormPowConv f g p q η : ℚ) : ℝ) -
      renyiNormPow ((p : ℝ) / (q : ℝ)) (convDensityD f.toDensity g.toDensity)| ≤ (η : ℝ) := by
  have hp : 1 ≤ p := by omega
  have hα_gt1 : (1 : ℝ) < (p : ℝ) / (q : ℝ) := (one_lt_div (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast hpq)
  have hα_pos : (0 : ℝ) < (p : ℝ) / (q : ℝ) := by linarith
  set α : ℝ := (p : ℝ) / (q : ℝ)
  set H := convDensityD f.toDensity g.toDensity
  set R2 : ℚ := 2 * f.R
  set V_H : ℚ := (4 * f.R) ^ d
  set M_max : ℚ := max 1 f.wMax
  set Λ_H : ℚ := (d : ℚ) / (f.h ^ (d + 1))
  set Λ_Ha : ℚ := ((p : ℚ) / (q : ℚ)) * M_max ^ p * Λ_H
  set M : ℕ := max 1 (Nat.ceil (4 * f.R * V_H * Λ_Ha / η))
  set μ : ℚ := 4 * f.R / (M : ℚ)
  set η_bis : ℚ := η / (2 * V_H)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hR2_pos : 0 < R2 := mul_pos (by norm_num) f.hR
  have hVH_pos : 0 < V_H := pow_pos (mul_pos (by norm_num) f.hR) d
  have hμ_pos : 0 < μ := div_pos (mul_pos (by norm_num) f.hR) (Nat.cast_pos.mpr hM1)
  have hη_bis_pos : 0 < η_bis := div_pos hη (mul_pos (by norm_num) hVH_pos)
  have hMmax_ge1 : (1 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast le_max_left (1 : ℚ) f.wMax
  have hMmax_ge : (f.wMax : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast le_max_right (1 : ℚ) f.wMax
  -- `H^α` is `Λ_Ha`-Lipschitz in `ℓ^∞`!
  have hHa_lip : ∀ x y : Fin d → ℝ, ∀ δ : ℝ, (∀ ℓ, |x ℓ - y ℓ| ≤ δ) →
      |(H.pdf x) ^ α - (H.pdf y) ^ α| ≤ (Λ_Ha : ℝ) * δ := fun x y δ hδ => by
    have hx_le : H.pdf x ≤ (M_max : ℝ) := (f.conv_le_wMax g x).trans hMmax_ge
    have hy_le : H.pdf y ≤ (M_max : ℝ) := (f.conv_le_wMax g y).trans hMmax_ge
    have h1 := abs_rpow_sub_rpow_le hα_gt1 (H.nonneg x) (H.nonneg y) hx_le hy_le
    have h2 := f.conv_lipschitz g hR hN x y δ hδ
    have hpow_le : (M_max : ℝ) ^ (α - 1) ≤ (M_max : ℝ) ^ p := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hMmax_ge1 ?_
      have : α ≤ (p : ℝ) := div_le_self (Nat.cast_nonneg p) (by exact_mod_cast hq)
      linarith
    have hΛ_eq : (Λ_Ha : ℝ) = α * (M_max : ℝ) ^ p * ((d : ℝ) / (f.h : ℝ) ^ (d + 1)) := by
      dsimp only [Λ_Ha, Λ_H, α]; push_cast; rfl
    rw [hΛ_eq]
    calc |(H.pdf x) ^ α - (H.pdf y) ^ α|
        ≤ α * (M_max : ℝ) ^ (α - 1) * |H.pdf x - H.pdf y| := h1
      _ ≤ α * (M_max : ℝ) ^ p * (((d : ℝ) / (f.h : ℝ) ^ (d + 1)) * δ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hα_pos.le) h2 (abs_nonneg _) (by positivity)
      _ = α * (M_max : ℝ) ^ p * ((d : ℝ) / (f.h : ℝ) ^ (d + 1)) * δ := by ring
  -- Partition `[-2R, 2R)^d` into `M^d` cells `gridCell R2 M m`!
  set Q : Set (Fin d → ℝ) := Set.univ.pi fun _ => Ico (-(R2 : ℝ)) (R2 : ℝ)
  have hH_zero_out : ∀ x, x ∉ Q → (H.pdf x) ^ α = 0 := fun x hx => by
    have ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin d, x ℓ ∉ Ico (-(R2 : ℝ)) (R2 : ℝ) := by
      by_contra hall; push Not at hall; exact hx fun ℓ _ => hall ℓ
    by_cases hgt : (R2 : ℝ) < |x ℓ|
    · have h0 : H.pdf x = 0 := f.conv_eq_zero_outside g hR hN ⟨ℓ, by
        have : (R2 : ℝ) = 2 * (f.R : ℝ) := by dsimp only [R2]; push_cast; rfl
        linarith⟩
      rw [h0, Real.zero_rpow hα_pos.ne']
    · -- Only remaining case: `x ℓ = R2` (measure-zero boundary)! We handle `Q` vs `Icc` below via `ae`!
      push Not at hgt
      -- Wait: if `x ℓ = R2`, `H.pdf x = 0` TOO because `Ico` is half-open? Even better: `H` is continuous & `= 0` for `|x ℓ| > R2`!
      have h0 : H.pdf x = 0 := by
        -- Actually `|x ℓ| = R2` implies `x ℓ = R2` (since `x ℓ ∈ Ico (-R2) R2` failed and `|x ℓ| ≤ R2`).
        have hR2_eq : (R2 : ℝ) = 2 * (f.R : ℝ) := by dsimp only [R2]; push_cast; rfl
        have hxeq : x ℓ = 2 * (f.R : ℝ) := by
          have := abs_le.mp hgt
          by_contra hne
          have hlt : x ℓ < (R2 : ℝ) := lt_of_le_of_ne this.2 (fun heq => hne (heq.trans hR2_eq))
          exact hℓ ⟨this.1, hlt⟩
        rw [CubeStep.conv_pdf_eq f g hR hN]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        have hh_cast : (f.h : ℝ) = 2 * (f.R : ℝ) / (f.N : ℝ) := by unfold CubeStep.h; push_cast; rfl
        have hNh : (f.N : ℝ) * (f.h : ℝ) = 2 * (f.R : ℝ) := by
          rw [hh_cast, mul_div_cancel₀ _ (Nat.cast_pos.mpr f.hN).ne']
        have hi2 : (i ℓ : ℝ) + 1 ≤ (f.N : ℝ) := by exact_mod_cast (i ℓ).isLt
        have hj2 : (j ℓ : ℝ) + 1 ≤ (f.N : ℝ) := by
          have hlt' : (j ℓ : ℕ) + 1 ≤ f.N := by have := (j ℓ).isLt; omega
          exact_mod_cast hlt'
        have hfac0 : max 0 ((f.h : ℝ) - |x ℓ - (-2 * (f.R : ℝ) + ((i ℓ : ℝ) + (j ℓ : ℝ) + 1) * (f.h : ℝ))|) = 0 := by
          rw [max_eq_left_iff, hxeq]
          have hh_pos : (0 : ℝ) < (f.h : ℝ) := Rat.cast_pos.mpr f.h_pos
          have hc_le : -2 * (f.R : ℝ) + ((i ℓ : ℝ) + (j ℓ : ℝ) + 1) * (f.h : ℝ) ≤ 2 * (f.R : ℝ) - (f.h : ℝ) := by nlinarith
          rw [abs_of_nonneg (by linarith)]; linarith
        rw [Finset.prod_eq_zero (Finset.mem_univ ℓ) hfac0, mul_zero]
      rw [h0, Real.zero_rpow hα_pos.ne']
  -- `Q` is the disjoint union of `gridCell R2 M m`!
  have hQ_eq : Q = ⋃ m : Fin d → Fin M, gridCell R2 M m := by
    ext x; constructor
    · intro hx
      rw [Set.mem_iUnion]
      have hμ_cast : (μ : ℝ) = 2 * (R2 : ℝ) / (M : ℝ) := by dsimp only [μ, R2]; push_cast; ring
      have hμ_pos_R : (0 : ℝ) < (μ : ℝ) := Rat.cast_pos.mpr hμ_pos
      have hm_ex : ∀ ℓ : Fin d, ∃ k : Fin M,
          x ℓ ∈ Ico (-(R2 : ℝ) + (k : ℝ) * (2 * (R2 : ℝ) / (M : ℝ)))
                    (-(R2 : ℝ) + ((k : ℝ) + 1) * (2 * (R2 : ℝ) / (M : ℝ))) := fun ℓ => by
        have hℓ := hx ℓ trivial
        set t := (x ℓ + (R2 : ℝ)) / (μ : ℝ)
        have ht0 : 0 ≤ t := div_nonneg (by linarith [hℓ.1]) hμ_pos_R.le
        have htM : t < (M : ℝ) := by
          rw [div_lt_iff₀ hμ_pos_R]
          have : (M : ℝ) * (μ : ℝ) = 2 * (R2 : ℝ) := by
            rw [hμ_cast, mul_div_cancel₀ _ (Nat.cast_pos.mpr hM1).ne']
          linarith [hℓ.2]
        set k := Nat.floor t
        have hk_lt : k < M := (Nat.floor_lt ht0).mpr htM
        refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
        · rw [← hμ_cast]
          have hfl := Nat.floor_le ht0
          have := (le_div_iff₀ hμ_pos_R).mp hfl
          linarith
        · rw [← hμ_cast]
          have hfl := Nat.lt_floor_add_one t
          have := (div_lt_iff₀ hμ_pos_R).mp hfl
          linarith
      exact ⟨fun ℓ => (hm_ex ℓ).choose, fun ℓ _ => (hm_ex ℓ).choose_spec⟩
    · intro hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨m, hm⟩ := hx
      intro ℓ _
      have hℓ := hm ℓ trivial
      have hμ_pos_R : (0 : ℝ) < 2 * (R2 : ℝ) / (M : ℝ) :=
        div_pos (mul_pos (by norm_num) (Rat.cast_pos.mpr hR2_pos)) (Nat.cast_pos.mpr hM1)
      have hm1 : (0 : ℝ) ≤ (m ℓ : ℝ) := Nat.cast_nonneg _
      have hm2 : (m ℓ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (m ℓ).isLt
      have hMμ : (M : ℝ) * (2 * (R2 : ℝ) / (M : ℝ)) = 2 * (R2 : ℝ) :=
        mul_div_cancel₀ _ (Nat.cast_pos.mpr hM1).ne'
      exact ⟨by nlinarith [hℓ.1], by nlinarith [hℓ.2]⟩
  -- `∫ (H.pdf x)^α = ∑ m, ∫_{gridCell R2 M m} (H.pdf x)^α`!
  have hH_int : Integrable (fun x => (H.pdf x) ^ α) := by
    have hmeas : Measurable (fun x => (H.pdf x) ^ α) := by
      have hH_cont : Continuous H.pdf := by
        have heq : H.pdf = fun x => ∑ i : Fin d → Fin f.N, ∑ j : Fin d → Fin g.N,
            (f.w i : ℝ) * (g.w j : ℝ) * ∏ ℓ : Fin d,
              max 0 ((f.h : ℝ) - |x ℓ - (-2 * (f.R : ℝ) + ((i ℓ : ℝ) + (j ℓ : ℝ) + 1) * (f.h : ℝ))|) :=
          funext (CubeStep.conv_pdf_eq f g hR hN)
        rw [heq]
        fun_prop
      exact hH_cont.measurable.pow_const α
    have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hQ_vol : volume Q = ENNReal.ofReal (V_H : ℝ) := by
      change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) Q = _
      unfold Q; rw [Measure.pi_pi]
      have h1 : volume (Ico (-(R2 : ℝ)) (R2 : ℝ)) = ENNReal.ofReal (4 * (f.R : ℝ)) := by
        rw [Real.volume_Ico]; congr 1; dsimp only [R2]; push_cast; ring
      have h4R_nn : (0 : ℝ) ≤ 4 * (f.R : ℝ) := mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr f.hR.le)
      simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow h4R_nn]
      congr 1; dsimp only [V_H]; push_cast; rfl
    refine Integrable.mono'
      (((integrable_indicator_iff hQ_meas).mpr
        (integrableOn_const (C := (1 : ℝ)) (by rw [hQ_vol]; exact ENNReal.ofReal_ne_top))).const_mul ((M_max : ℝ) ^ α))
      hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (H.nonneg x) α)]
    by_cases hx : x ∈ Q
    · simp only [Set.indicator_of_mem hx, mul_one]
      exact Real.rpow_le_rpow (H.nonneg x) ((f.conv_le_wMax g x).trans hMmax_ge) hα_pos.le
    · simp only [Set.indicator_of_notMem hx, mul_zero, hH_zero_out x hx, le_refl]
  have hrenyi_eq : renyiNormPow α H = ∑ m : Fin d → Fin M, ∫ x in gridCell R2 M m, (H.pdf x) ^ α := by
    unfold renyiNormPow
    have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q) (fun x hx => hH_zero_out x hx), hQ_eq]
    rw [integral_iUnion_fintype (fun m => gridCell_measurableSet R2 M m)
      (fun m1 m2 hne => gridCell_disjoint hR2_pos hM1 hne)
      (fun m => hH_int.integrableOn)]
  -- Compare each cell integral to `μ^d * (H(x_m))^α` (error `≤ μ^d * Λ_Ha * (μ / 2)`),
  -- and `(H(x_m))^α` to `ratRpowApprox (convRat f g x_m) p q η_bis` (error `≤ η_bis`)!
  let x_center : (Fin d → Fin M) → (Fin d → ℚ) := fun m ℓ => -R2 + ((m ℓ : ℚ) + 1 / 2) * μ
  have hcell_err : ∀ m : Fin d → Fin M,
      |(μ : ℝ) ^ d * ((ratRpowApprox (convRat f g (x_center m)) p q η_bis : ℚ) : ℝ) -
        ∫ x in gridCell R2 M m, (H.pdf x) ^ α| ≤
      (μ : ℝ) ^ d * ((Λ_Ha : ℝ) * ((μ : ℝ) / 2) + (η_bis : ℝ)) := fun m => by
    have hμ_cast : (μ : ℝ) = 2 * (R2 : ℝ) / (M : ℝ) := by dsimp only [μ, R2]; push_cast; ring
    have hvol_m : (volume (gridCell R2 M m)).toReal = (μ : ℝ) ^ d := by
      rw [gridCell_volume hR2_pos hM1 m, ← hμ_cast,
        ENNReal.toReal_ofReal (pow_nonneg (Rat.cast_nonneg.mpr hμ_pos.le) d)]
    have hconst_int : ∫ _x in gridCell R2 M m, (H.pdf (fun ℓ => (x_center m ℓ : ℝ))) ^ α =
        (μ : ℝ) ^ d * (H.pdf (fun ℓ => (x_center m ℓ : ℝ))) ^ α := by
      rw [setIntegral_const, Measure.real, hvol_m, smul_eq_mul]
    have h1 : |(μ : ℝ) ^ d * ((ratRpowApprox (convRat f g (x_center m)) p q η_bis : ℚ) : ℝ) -
        (μ : ℝ) ^ d * (H.pdf (fun ℓ => (x_center m ℓ : ℝ))) ^ α| ≤ (μ : ℝ) ^ d * (η_bis : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (Rat.cast_nonneg.mpr hμ_pos.le) d),
        ← convRat_eq f g hR hN (x_center m)]
      have hconv_nn : 0 ≤ convRat f g (x_center m) := by
        have : (0 : ℝ) ≤ ((convRat f g (x_center m) : ℚ) : ℝ) := by
          rw [convRat_eq f g hR hN]; exact H.nonneg _
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_left (ratRpowApprox_spec hconv_nn hp hq hη_bis_pos)
        (pow_nonneg (Rat.cast_nonneg.mpr hμ_pos.le) d)
    have h2 : |(∫ _x in gridCell R2 M m, (H.pdf (fun ℓ => (x_center m ℓ : ℝ))) ^ α) -
        (∫ x in gridCell R2 M m, (H.pdf x) ^ α)| ≤ (μ : ℝ) ^ d * ((Λ_Ha : ℝ) * ((μ : ℝ) / 2)) := by
      have hint_c : IntegrableOn (fun _x : Fin d → ℝ => (H.pdf (fun ℓ => (x_center m ℓ : ℝ))) ^ α) (gridCell R2 M m) :=
        integrableOn_const (by rw [gridCell_volume hR2_pos hM1 m]; exact ENNReal.ofReal_ne_top)
      rw [← integral_sub hint_c hH_int.integrableOn]
      calc |∫ x in gridCell R2 M m, ((H.pdf (fun ℓ => (x_center m ℓ : ℝ))) ^ α - (H.pdf x) ^ α)|
          ≤ ∫ x in gridCell R2 M m, |(H.pdf (fun ℓ => (x_center m ℓ : ℝ))) ^ α - (H.pdf x) ^ α| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _x in gridCell R2 M m, (Λ_Ha : ℝ) * ((μ : ℝ) / 2) := by
            refine setIntegral_mono_on (hint_c.sub hH_int.integrableOn).abs
              (integrableOn_const (by rw [gridCell_volume hR2_pos hM1 m]; exact ENNReal.ofReal_ne_top))
              (gridCell_measurableSet R2 M m) fun x hx => ?_
            refine hHa_lip _ x ((μ : ℝ) / 2) fun ℓ => ?_
            have hℓ := hx ℓ trivial
            rw [← hμ_cast] at hℓ
            have hxc : (x_center m ℓ : ℝ) = -(R2 : ℝ) + ((m ℓ : ℝ) + 1 / 2) * (μ : ℝ) := by
              dsimp only [x_center]; push_cast; rfl
            rw [hxc, abs_le]; constructor <;> linarith [hℓ.1, hℓ.2]
        _ = (μ : ℝ) ^ d * ((Λ_Ha : ℝ) * ((μ : ℝ) / 2)) := by
            rw [setIntegral_const, Measure.real, hvol_m, smul_eq_mul]
    rw [← hconst_int] at h1
    have htri := abs_sub_le
      ((μ : ℝ) ^ d * ((ratRpowApprox (convRat f g (x_center m)) p q η_bis : ℚ) : ℝ))
      (∫ _x in gridCell R2 M m, (H.pdf (fun ℓ => (x_center m ℓ : ℝ))) ^ α)
      (∫ x in gridCell R2 M m, (H.pdf x) ^ α)
    linarith
  -- Sum over all `M^d` cells!
  rw [hrenyi_eq]
  unfold evalNormPowConv
  dsimp only []
  have hcast_lhs : (((μ ^ d * ∑ m : Fin d → Fin M,
      ratRpowApprox (convRat f g (x_center m)) p q η_bis : ℚ) : ℝ)) =
      ∑ m : Fin d → Fin M, (μ : ℝ) ^ d * ((ratRpowApprox (convRat f g (x_center m)) p q η_bis : ℚ) : ℝ) := by
    push_cast; rw [Finset.mul_sum]
  rw [hcast_lhs, ← Finset.sum_sub_distrib]
  calc |∑ m : Fin d → Fin M, ((μ : ℝ) ^ d * ((ratRpowApprox (convRat f g (x_center m)) p q η_bis : ℚ) : ℝ) -
          ∫ x in gridCell R2 M m, (H.pdf x) ^ α)|
      ≤ ∑ m : Fin d → Fin M, |(μ : ℝ) ^ d * ((ratRpowApprox (convRat f g (x_center m)) p q η_bis : ℚ) : ℝ) -
          ∫ x in gridCell R2 M m, (H.pdf x) ^ α| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin d → Fin M, (μ : ℝ) ^ d * ((Λ_Ha : ℝ) * ((μ : ℝ) / 2) + (η_bis : ℝ)) :=
        Finset.sum_le_sum fun m _ => hcell_err m
    _ = ((M : ℝ) ^ d * (μ : ℝ) ^ d) * ((Λ_Ha : ℝ) * ((μ : ℝ) / 2) + (η_bis : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ = (V_H : ℝ) * ((Λ_Ha : ℝ) * ((μ : ℝ) / 2) + (η_bis : ℝ)) := by
        have hMμ : (M : ℝ) ^ d * (μ : ℝ) ^ d = (V_H : ℝ) := by
          rw [← mul_pow]
          have h1 : (M : ℝ) * (μ : ℝ) = 4 * (f.R : ℝ) := by
            dsimp only [μ]; push_cast
            exact mul_div_cancel₀ _ (Nat.cast_pos.mpr hM1).ne'
          rw [h1]; dsimp only [V_H]; push_cast; rfl
        rw [hMμ]
    _ = (V_H : ℝ) * (Λ_Ha : ℝ) * ((μ : ℝ) / 2) + (η : ℝ) / 2 := by
        have h1 : (V_H : ℝ) * (η_bis : ℝ) = (η : ℝ) / 2 := by
          dsimp only [η_bis]; push_cast
          have hne : (V_H : ℝ) ≠ 0 := (Rat.cast_pos.mpr hVH_pos).ne'
          field_simp [hne]
        linarith
    _ ≤ (η : ℝ) / 2 + (η : ℝ) / 2 := by
        gcongr
        have hM_ge : (4 * (f.R : ℝ) * (V_H : ℝ) * (Λ_Ha : ℝ)) / (η : ℝ) ≤ (M : ℝ) := by
          have h1 : (Nat.ceil (4 * f.R * V_H * Λ_Ha / η) : ℚ) ≤ (M : ℚ) := by
            exact_mod_cast le_max_right 1 (Nat.ceil (4 * f.R * V_H * Λ_Ha / η))
          have h2 : 4 * f.R * V_H * Λ_Ha / η ≤ (Nat.ceil (4 * f.R * V_H * Λ_Ha / η) : ℚ) := Nat.le_ceil _
          exact_mod_cast h2.trans h1
        have hM_pos_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
        have hη_pos_R : (0 : ℝ) < (η : ℝ) := Rat.cast_pos.mpr hη
        have hmul : 4 * (f.R : ℝ) * (V_H : ℝ) * (Λ_Ha : ℝ) ≤ (M : ℝ) * (η : ℝ) :=
          (div_le_iff₀ hη_pos_R).mp hM_ge
        have hμ_eq : (μ : ℝ) = 4 * (f.R : ℝ) / (M : ℝ) := by dsimp only [μ]; push_cast; rfl
        rw [hμ_eq]
        have hrew : (V_H : ℝ) * (Λ_Ha : ℝ) * (4 * (f.R : ℝ) / (M : ℝ) / 2) =
            (4 * (f.R : ℝ) * (V_H : ℝ) * (Λ_Ha : ℝ)) / (2 * (M : ℝ)) := by ring
        rw [hrew, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (M : ℝ))]
        linarith
    _ = (η : ℝ) := by ring

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
