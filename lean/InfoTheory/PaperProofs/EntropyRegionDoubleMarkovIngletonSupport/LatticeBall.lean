import InfoTheory.Core
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Appendix A, Lemma 2: Lattice-Point Counts in Euclidean Balls

Formalizes Lemma 2 of `main.tex`:
For `d ≥ 1` and `r ≥ 0`, let
- `D_d(r) = {x ∈ ℤ^d : ∑_i x_i^2 ≤ r^2}` (`latticeBall d r`),
- `n_d(r) = |D_d(r)|` (`latticeBallCard d r`),
- `b_d(r) = vol_d(closedBall 0 r) = π^(d/2) / Γ(d/2 + 1) * r^d` (`ballVol d r`).

We prove:
- (a) `ballVol d (r - √d / 2) ≤ latticeBallCard d r ≤ ballVol d (r + √d / 2)` for `r ≥ √d / 2`.
- (b) `latticeBallCard d (√d) ≤ 8 ^ d` for all `d ≥ 1`.
- (c) Asymptotics for `R = d^2`, `R_- = √(R^2 - d^3)`, `R_+ = √(R^2 + 5 d^3)`:
  1. `log2 (n_d(R)) = (3/2) * d * log2 d + O(d)`,
  2. `liminf (n_d(R) - n_d(R_-)) / n_d(R) ≥ 1 - exp(-1/2) > 1/4`,
  3. `limsup n_d(R_+) / n_d(R) ≤ exp(5/2) < 16`.
-/

open scoped BigOperators Topology
open MeasureTheory Filter

namespace InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton

open InfoTheory

/-! ### Definitions of `D_d(r)`, `n_d(r)`, `b_d(r)` -/

/-- Squared Euclidean norm of an integer lattice point `x : Fin d → ℤ`. -/
def intNormSq {d : ℕ} (x : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, ((x i : ℝ) ^ 2)

/-- The finite set of integer lattice points in the closed Euclidean ball of radius `r`:
`D_d(r) = {x ∈ ℤ^d : ‖x‖_2 ≤ r}`. -/
noncomputable def latticeBall (d : ℕ) (r : ℝ) : Finset (Fin d → ℤ) := by
  classical
  let M : ℤ := ⌈max r 0⌉
  let box : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-M) M)
  exact box.filter fun x => intNormSq x ≤ r ^ 2

lemma mem_latticeBall_iff {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : Fin d → ℤ) :
    x ∈ latticeBall d r ↔ intNormSq x ≤ r ^ 2 := by
  classical
  simp only [latticeBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro hle i
  have h1 : (x i : ℝ) ^ 2 ≤ r ^ 2 := by
    have hterm : (x i : ℝ) ^ 2 ≤ ∑ j : Fin d, (x j : ℝ) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j : ℝ)) (Finset.mem_univ i)
    exact hterm.trans hle
  have habs : |(x i : ℝ)| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr]
    exact Real.sqrt_le_sqrt h1
  have hle_M : r ≤ (⌈max r 0⌉ : ℝ) := (le_max_left r 0).trans (Int.le_ceil _)
  have hbounds := abs_le.mp (habs.trans hle_M)
  exact ⟨by exact_mod_cast hbounds.1, by exact_mod_cast hbounds.2⟩

/-- Cardinality `n_d(r) = |D_d(r)|`. -/
noncomputable def latticeBallCard (d : ℕ) (r : ℝ) : ℕ :=
  (latticeBall d r).card

/-- Volume of the closed Euclidean ball of radius `r ≥ 0` in `ℝ^d`:
`b_d(r) = (√π)^d / Γ(d/2 + 1) * r^d`. -/
noncomputable def ballVol (d : ℕ) (r : ℝ) : ℝ :=
  r ^ d * ((Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1))

lemma ballVol_eq_volume_toReal (d : ℕ) (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal = ballVol d r := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr d), ENNReal.toReal_ofReal]
  · rfl
  · refine mul_nonneg (pow_nonneg hr d) (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) d) ?_)
    exact (Real.Gamma_pos_of_pos (by positivity)).le

lemma ballVol_pos {d : ℕ} {r : ℝ} (hr : 0 < r) : 0 < ballVol d r := by
  unfold ballVol
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgam : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

lemma ballVol_scale (d : ℕ) (r c : ℝ) :
    ballVol d (c * r) = c ^ d * ballVol d r := by
  unfold ballVol; rw [mul_pow]; ring

/-! ### Part (a): Unit-cube sandwich -/

/-- Half-open unit cube `Q_x = {y ∈ ℝ^d : ∀ i, x_i - 1/2 ≤ y_i < x_i + 1/2}` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube {d : ℕ} (x : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  { y | ∀ i : Fin d, (x i : ℝ) - 1 / 2 ≤ y i ∧ y i < (x i : ℝ) + 1 / 2 }

lemma unitCube_measurable {d : ℕ} (x : Fin d → ℤ) : MeasurableSet (unitCube x) := by
  have heq : unitCube x = ⋂ i : Fin d,
      (fun y : EuclideanSpace ℝ (Fin d) => y i) ⁻¹' Set.Ico ((x i : ℝ) - 1 / 2) ((x i : ℝ) + 1 / 2) := by
    ext y; simp [unitCube, Set.mem_Ico]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

lemma unitCube_volume {d : ℕ} (x : Fin d → ℤ) : volume (unitCube x) = 1 := by
  have hpres := PiLp.volume_preserving_toLp (Fin d)
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' unitCube x =
      Set.univ.pi (fun i : Fin d => Set.Ico ((x i : ℝ) - 1 / 2) ((x i : ℝ) + 1 / 2)) := by
    ext y; simp [unitCube, Set.mem_pi, Set.mem_Ico]
  rw [← hpres.measure_preimage (unitCube_measurable x).nullMeasurableSet, hpre,
    MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ico]; norm_num

lemma unitCube_pairwiseDisjoint (d : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin d → ℤ)) (unitCube (d := d)) := by
  intro x₁ _ x₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy₁ hy₂
  apply hne
  funext i
  have h1 := hy₁ i
  have h2 := hy₂ i
  have hlt1 : (x₁ i : ℝ) < (x₂ i : ℝ) + 1 := by linarith
  have hlt2 : (x₂ i : ℝ) < (x₁ i : ℝ) + 1 := by linarith
  have hi1 : x₁ i < x₂ i + 1 := by exact_mod_cast hlt1
  have hi2 : x₂ i < x₁ i + 1 := by exact_mod_cast hlt2
  omega

/-- Every `y ∈ Q_x` has `‖y - x‖_2 ≤ √d / 2`. -/
lemma dist_to_cube_center {d : ℕ} (x : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d))
    (hy : y ∈ unitCube x) :
    ‖y - WithLp.toLp 2 (fun i => (x i : ℝ))‖ ≤ Real.sqrt d / 2 := by
  have hsq : ‖y - WithLp.toLp 2 (fun i => (x i : ℝ))‖ ^ 2 ≤ (Real.sqrt d / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin d, ‖(y - WithLp.toLp 2 (fun j => (x j : ℝ))) i‖ ^ 2 ≤
        ∑ _i : Fin d, (1 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hy i
      have habs : |y i - (x i : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsqi : (y i - (x i : ℝ)) ^ 2 ≤ 1 / 4 := by
        nlinarith [abs_nonneg (y i - (x i : ℝ)), sq_abs (y i - (x i : ℝ))]
      simpa [Real.norm_eq_abs, sq_abs] using hsqi
    calc ∑ i : Fin d, ‖(y - WithLp.toLp 2 (fun j => (x j : ℝ))) i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 / 4 : ℝ) := hsum
      _ = (d : ℝ) / 4 := by simp [div_eq_mul_inv]
      _ = (Real.sqrt d / 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; norm_num
  have h1 : 0 ≤ Real.sqrt d / 2 := by positivity
  nlinarith [norm_nonneg (y - WithLp.toLp 2 (fun i => (x i : ℝ)))]

/-- **Lemma 2(a):** Unit-cube sandwich `b_d(r - √d / 2) ≤ n_d(r) ≤ b_d(r + √d / 2)`. -/
theorem lemma_lattice_ball_sandwich (d : ℕ) (hd : 1 ≤ d) {r : ℝ} (hr : Real.sqrt d / 2 ≤ r) :
    ballVol d (r - Real.sqrt d / 2) ≤ (latticeBallCard d r : ℝ) ∧
    (latticeBallCard d r : ℝ) ≤ ballVol d (r + Real.sqrt d / 2) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have hr_sub : 0 ≤ r - Real.sqrt d / 2 := sub_nonneg.mpr hr
  have hr_add : 0 ≤ r + Real.sqrt d / 2 := by positivity
  -- Volume of ⋃_{x ∈ latticeBall d r} unitCube x equals (latticeBallCard d r : ENNReal).
  have hvol_union : volume (⋃ x ∈ latticeBall d r, unitCube x) = (latticeBallCard d r : ENNReal) := by
    rw [measure_biUnion_finset (fun x₁ _ x₂ _ hne => unitCube_pairwiseDisjoint d trivial trivial hne)
      (fun x _ => unitCube_measurable x)]
    simp [unitCube_volume, latticeBallCard]
  -- Left inclusion: closedBall 0 (r - √d/2) ⊆ ⋃_{x ∈ latticeBall d r} unitCube x
  have hleft_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r - Real.sqrt d / 2) ⊆
      ⋃ x ∈ latticeBall d r, unitCube x := by
    intro y hy
    simp only [Metric.mem_closedBall, dist_zero_right] at hy
    let x : Fin d → ℤ := fun i => ⌊y i + 1 / 2⌋
    have hyx : y ∈ unitCube x := by
      intro i
      have hfl := Int.floor_le (y i + 1 / 2)
      have hlt := Int.lt_floor_add_one (y i + 1 / 2)
      exact ⟨by linarith, by linarith⟩
    have hx_mem : x ∈ latticeBall d r := by
      rw [mem_latticeBall_iff hr0]
      have hdist := dist_to_cube_center x y hyx
      have hnorm : ‖WithLp.toLp 2 (fun i => (x i : ℝ))‖ ≤ r := by
        have htri := norm_le_insert' (WithLp.toLp 2 (fun i => (x i : ℝ))) y
        have hsym : ‖WithLp.toLp 2 (fun i => (x i : ℝ)) - y‖ =
            ‖y - WithLp.toLp 2 (fun i => (x i : ℝ))‖ := norm_sub_rev _ _
        linarith
      have hsq : ‖WithLp.toLp 2 (fun i => (x i : ℝ))‖ ^ 2 ≤ r ^ 2 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => (x i : ℝ)))]
      simpa [EuclideanSpace.norm_sq_eq, intNormSq, Real.norm_eq_abs, sq_abs] using hsq
    exact Set.mem_biUnion hx_mem hyx
  -- Right inclusion: ⋃_{x ∈ latticeBall d r} unitCube x ⊆ closedBall 0 (r + √d/2)
  have hright_sub : (⋃ x ∈ latticeBall d r, unitCube x) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r + Real.sqrt d / 2) := by
    intro y hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    rw [mem_latticeBall_iff hr0] at hx
    have hx_norm : ‖WithLp.toLp 2 (fun i => (x i : ℝ))‖ ≤ r := by
      have hsq : ‖WithLp.toLp 2 (fun i => (x i : ℝ))‖ ^ 2 ≤ r ^ 2 := by
        simpa [EuclideanSpace.norm_sq_eq, intNormSq, Real.norm_eq_abs, sq_abs] using hx
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => (x i : ℝ)))]
    have hdist := dist_to_cube_center x y hyx
    have hy_norm : ‖y‖ ≤ r + Real.sqrt d / 2 := by
      have htri := norm_add_le (y - WithLp.toLp 2 (fun i => (x i : ℝ))) (WithLp.toLp 2 (fun i => (x i : ℝ)))
      simp only [sub_add_cancel] at htri
      linarith
    simpa [Metric.mem_closedBall, dist_zero_right] using hy_norm
  have hvol_fin_add : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r + Real.sqrt d / 2)) ≠ ⊤ := by
    rw [EuclideanSpace.volume_closedBall]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  constructor
  · rw [← ballVol_eq_volume_toReal d hd hr_sub]
    have hle := measure_mono (μ := volume) hleft_sub
    rw [hvol_union] at hle
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hle
    simpa using this
  · rw [← ballVol_eq_volume_toReal d hd hr_add]
    have hle := measure_mono (μ := volume) hright_sub
    rw [hvol_union] at hle
    have := ENNReal.toReal_mono hvol_fin_add hle
    simpa using this

/-! ### Part (b): Packing bound `n_d(√d) ≤ 8^d` -/

lemma gamma_half_add_one_ge (k : ℕ) :
    (k.factorial : ℝ) * (Real.sqrt Real.pi / 2) ≤ Real.Gamma ((k : ℝ) + 3 / 2) := by
  induction k with
  | zero =>
    have h1 : Real.Gamma ((3 / 2 : ℝ)) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
      have := Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
      norm_num at this ⊢
      exact this
    simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [h1, Real.Gamma_one_half_eq]
    linarith
  | succ k ih =>
    have h1 : ((k + 1 : ℕ) : ℝ) + 3 / 2 = ((k : ℝ) + 3 / 2) + 1 := by push_cast; ring
    rw [h1, Real.Gamma_add_one (by positivity), Nat.factorial_succ, Nat.cast_mul]
    have hfac : (0 : ℝ) ≤ (k.factorial : ℝ) * (Real.sqrt Real.pi / 2) := by positivity
    have hstep : ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 3 / 2 := by push_cast; linarith
    calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) * (Real.sqrt Real.pi / 2)
        = ((k + 1 : ℕ) : ℝ) * ((k.factorial : ℝ) * (Real.sqrt Real.pi / 2)) := by ring
      _ ≤ ((k : ℝ) + 3 / 2) * ((k.factorial : ℝ) * (Real.sqrt Real.pi / 2)) :=
          mul_le_mul_of_nonneg_right hstep hfac
      _ ≤ ((k : ℝ) + 3 / 2) * Real.Gamma ((k : ℝ) + 3 / 2) :=
          mul_le_mul_of_nonneg_left ih (by positivity)

lemma nine_pi_e_div_two_lt : 9 * Real.pi * Real.exp 1 / 2 < 64 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith [Real.pi_pos, Real.exp_pos 1]

/-- **Lemma 2(b):** `n_d(√d) ≤ 8^d` for every integer `d ≥ 1`. -/
theorem lemma_lattice_ball_packing (d : ℕ) (hd : 1 ≤ d) :
    latticeBallCard d (Real.sqrt d) ≤ 8 ^ d := by
  have hcast : (latticeBallCard d (Real.sqrt d) : ℝ) ≤ (8 : ℝ) ^ d := by
    have hsand := (lemma_lattice_ball_sandwich d hd (r := Real.sqrt d) (by linarith [Real.sqrt_nonneg d])).2
    have hr : Real.sqrt d + Real.sqrt d / 2 = (3 / 2 : ℝ) * Real.sqrt d := by ring
    rw [hr] at hsand
    refine hsand.trans ?_
    rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · -- Even d = 2k, k ≥ 1
      have hk1 : 1 ≤ k := by omega
      have hd2k : d = 2 * k := by omega
      subst hd2k
      have hgam : Real.Gamma (((2 * k : ℕ) : ℝ) / 2 + 1) = (k.factorial : ℝ) := by
        have : (((2 * k : ℕ) : ℝ) / 2 + 1) = (k : ℝ) + 1 := by push_cast; ring
        rw [this, Real.Gamma_nat_eq_factorial]
      unfold ballVol
      rw [hgam]
      have hpow_num : ((3 / 2 : ℝ) * Real.sqrt ((2 * k : ℕ) : ℝ)) ^ (2 * k) *
          (Real.sqrt Real.pi) ^ (2 * k) = ((9 * Real.pi * (k : ℝ)) / 2) ^ k := by
        rw [pow_mul, pow_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt Real.pi_pos.le,
          ← mul_pow]
        congr 1; push_cast; ring
      rw [mul_div_assoc', hpow_num]
      have hstirl := Stirling.le_factorial_stirling k
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hkR : (0 : ℝ) < (k : ℝ) := by linarith
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (k : ℝ)) := by
        rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
      have hfac_lb : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
        calc ((k : ℝ) / Real.exp 1) ^ k
            = 1 * ((k : ℝ) / Real.exp 1) ^ k := (one_mul _).symm
          _ ≤ Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k :=
              mul_le_mul_of_nonneg_right hsqrt_ge1 (by positivity)
          _ ≤ (k.factorial : ℝ) := hstirl
      have hfac_pos : (0 : ℝ) < ((k : ℝ) / Real.exp 1) ^ k := by positivity
      calc ((9 * Real.pi * (k : ℝ)) / 2) ^ k / (k.factorial : ℝ)
          ≤ ((9 * Real.pi * (k : ℝ)) / 2) ^ k / ((k : ℝ) / Real.exp 1) ^ k :=
            div_le_div_of_nonneg_left (by positivity) hfac_pos hfac_lb
        _ = (9 * Real.pi * Real.exp 1 / 2) ^ k := by
            rw [← div_pow]; congr 1; field_simp [hkR.ne', (Real.exp_pos 1).ne']
        _ ≤ (64 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) nine_pi_e_div_two_lt.le k
        _ = (8 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
    · -- Odd d = 2k + 1
      subst hk
      by_cases hk0 : k = 0
      · subst hk0
        -- d = 1: ballVol 1 (3/2) = 3 ≤ 8
        unfold ballVol
        have hgam : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
          have := Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
          rw [Real.Gamma_one_half_eq] at this
          norm_num at this ⊢; linarith
        norm_num [hgam]
        have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        field_simp [hpi]; norm_num
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hgam_eq : (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = (k : ℝ) + 3 / 2 := by push_cast; ring
        unfold ballVol
        rw [hgam_eq]
        have hgam_lb := gamma_half_add_one_ge k
        have hgam_lb_pos : 0 < (k.factorial : ℝ) * (Real.sqrt Real.pi / 2) := by positivity
        have hnum_eq : ((3 / 2 : ℝ) * Real.sqrt ((2 * k + 1 : ℕ) : ℝ)) ^ (2 * k + 1) *
            (Real.sqrt Real.pi) ^ (2 * k + 1) =
            (3 / 2 : ℝ) * Real.sqrt ((2 * k + 1 : ℕ) : ℝ) * Real.sqrt Real.pi *
              ((9 * Real.pi * ((2 * k + 1 : ℕ) : ℝ)) / 4) ^ k := by
          rw [pow_succ, pow_succ, pow_mul, pow_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
            Real.sq_sqrt Real.pi_pos.le]
          have h1 : (((3 / 2 : ℝ) ^ 2 * ((2 * k + 1 : ℕ) : ℝ)) ^ k * Real.pi ^ k) =
              ((9 * Real.pi * ((2 * k + 1 : ℕ) : ℝ)) / 4) ^ k := by
            rw [← mul_pow]; congr 1; ring
          calc ((3 / 2 : ℝ) ^ 2 * ((2 * k + 1 : ℕ) : ℝ)) ^ k * ((3 / 2 : ℝ) * Real.sqrt ((2 * k + 1 : ℕ) : ℝ)) *
                (Real.pi ^ k * Real.sqrt Real.pi)
              = (3 / 2 : ℝ) * Real.sqrt ((2 * k + 1 : ℕ) : ℝ) * Real.sqrt Real.pi *
                  (((3 / 2 : ℝ) ^ 2 * ((2 * k + 1 : ℕ) : ℝ)) ^ k * Real.pi ^ k) := by ring
            _ = _ := by rw [h1]
        rw [mul_div_assoc', hnum_eq]
        have hstep1 : (3 / 2 : ℝ) * Real.sqrt ((2 * k + 1 : ℕ) : ℝ) * Real.sqrt Real.pi *
              ((9 * Real.pi * ((2 * k + 1 : ℕ) : ℝ)) / 4) ^ k / Real.Gamma ((k : ℝ) + 3 / 2) ≤
            (3 / 2 : ℝ) * Real.sqrt ((2 * k + 1 : ℕ) : ℝ) * Real.sqrt Real.pi *
              ((9 * Real.pi * ((2 * k + 1 : ℕ) : ℝ)) / 4) ^ k /
              ((k.factorial : ℝ) * (Real.sqrt Real.pi / 2)) :=
          div_le_div_of_nonneg_left (by positivity) hgam_lb_pos hgam_lb
        refine hstep1.trans ?_
        have hsqrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hcancel : (3 / 2 : ℝ) * Real.sqrt ((2 * k + 1 : ℕ) : ℝ) * Real.sqrt Real.pi *
              ((9 * Real.pi * ((2 * k + 1 : ℕ) : ℝ)) / 4) ^ k /
              ((k.factorial : ℝ) * (Real.sqrt Real.pi / 2)) =
            3 * Real.sqrt ((2 * k + 1 : ℕ) : ℝ) *
              (((9 * Real.pi * ((2 * k + 1 : ℕ) : ℝ)) / 4) ^ k / (k.factorial : ℝ)) := by
          field_simp [hsqrtpi]
        rw [hcancel]
        -- Use Stirling lower bound: k! ≥ √(2π k) * (k/e)^k
        have hstirl := Stirling.le_factorial_stirling k
        have hstirl_pos : 0 < Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by
          positivity
        have hstep2 : ((9 * Real.pi * ((2 * k + 1 : ℕ) : ℝ)) / 4) ^ k / (k.factorial : ℝ) ≤
            ((9 * Real.pi * ((2 * k + 1 : ℕ) : ℝ)) / 4) ^ k /
              (Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) :=
          div_le_div_of_nonneg_left (by positivity) hstirl_pos hstirl
        -- Bound ((2k+1)/(2k))^k = (1 + 1/(2k))^k ≤ exp(1/2)
        have hpow_e : (((2 * k + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) ^ k ≤ Real.exp (1 / 2) := by
          have h1 : (((2 * k + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) = 1 + 1 / (2 * (k : ℝ)) := by
            push_cast; field_simp [hkR.ne']
          rw [h1]
          calc (1 + 1 / (2 * (k : ℝ))) ^ k
              ≤ (Real.exp (1 / (2 * (k : ℝ)))) ^ k :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (2 * (k : ℝ)))]) k
            _ = Real.exp ((k : ℝ) * (1 / (2 * (k : ℝ)))) := (Real.exp_nat_mul _ k).symm
            _ = Real.exp (1 / 2) := by congr 1; field_simp [hkR.ne']
        have hfrac_eq : ((9 * Real.pi * ((2 * k + 1 : ℕ) : ℝ)) / 4) ^ k / ((k : ℝ) / Real.exp 1) ^ k =
            (((2 * k + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) ^ k * (9 * Real.pi * Real.exp 1 / 2) ^ k := by
          rw [← div_pow, ← mul_pow]
          congr 1; field_simp [hkR.ne', (Real.exp_pos 1).ne']; ring
        have hsqrt_ratio : Real.sqrt ((2 * k + 1 : ℕ) : ℝ) / Real.sqrt (2 * Real.pi * (k : ℝ)) ≤ 1 := by
          rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
          apply Real.sqrt_le_sqrt
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          push_cast
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith
        have h3e : 3 * Real.exp (1 / 2) ≤ 8 := by
          have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        calc 3 * Real.sqrt ((2 * k + 1 : ℕ) : ℝ) *
              (((9 * Real.pi * ((2 * k + 1 : ℕ) : ℝ)) / 4) ^ k / (k.factorial : ℝ))
            ≤ 3 * Real.sqrt ((2 * k + 1 : ℕ) : ℝ) *
              (((9 * Real.pi * ((2 * k + 1 : ℕ) : ℝ)) / 4) ^ k /
                (Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k)) :=
              mul_le_mul_of_nonneg_left hstep2 (by positivity)
          _ = 3 * (Real.sqrt ((2 * k + 1 : ℕ) : ℝ) / Real.sqrt (2 * Real.pi * (k : ℝ))) *
                ((((2 * k + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) ^ k * (9 * Real.pi * Real.exp 1 / 2) ^ k) := by
              rw [← hfrac_eq]; ring
          _ ≤ 3 * 1 * (Real.exp (1 / 2) * (64 : ℝ) ^ k) := by
              have h1 : 3 * (Real.sqrt ((2 * k + 1 : ℕ) : ℝ) / Real.sqrt (2 * Real.pi * (k : ℝ))) ≤ 3 * 1 :=
                mul_le_mul_of_nonneg_left hsqrt_ratio (by norm_num)
              have h2 : (((2 * k + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) ^ k * (9 * Real.pi * Real.exp 1 / 2) ^ k ≤
                  Real.exp (1 / 2) * (64 : ℝ) ^ k :=
                mul_le_mul hpow_e (pow_le_pow_left₀ (by positivity) nine_pi_e_div_two_lt.le k)
                  (by positivity) (Real.exp_pos _).le
              exact mul_le_mul h1 h2 (by positivity) (by norm_num)
          _ = (3 * Real.exp (1 / 2)) * (64 : ℝ) ^ k := by ring
          _ ≤ 8 * (64 : ℝ) ^ k := mul_le_mul_of_nonneg_right h3e (by positivity)
          _ = (8 : ℝ) ^ (2 * k + 1) := by rw [pow_succ', pow_mul]; norm_num
  exact_mod_cast hcast

/-! ### Part (c): Asymptotic volume ratios for `R = d^2`, `R_- = √(R^2 - d^3)`, `R_+ = √(R^2 + 5 d^3)` -/

/-- Upper bound on `log2 (b_d(r))` and lower bound on `log2 (b_d(r))`:
`log2 (b_d(r)) = d * log2 r - (1/2) * d * log2 d + O(d)`. -/
lemma log2_ballVol_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ r : ℝ, 0 < r →
      |log2 (ballVol d r) - ((d : ℝ) * log2 r - (1 / 2) * (d : ℝ) * log2 (d : ℝ))| ≤ C * (d : ℝ) := by
  -- Use explicit Stirling bounds for Gamma(d/2 + 1) in both even and odd cases.
  -- Notice: for all d ≥ 2,
  --   (d / (4 e))^(d/2) ≤ Gamma(d/2 + 1) ≤ (d)^(d/2) (very crude O(d) bounds!).
  -- Let's verify:
  -- Upper bound: Gamma(d/2 + 1) ≤ d^d (in fact ≤ (d/2 + 1)^(d/2) ≤ d^(d/2))!
  -- Lower bound: Gamma(d/2 + 1) ≥ (d / (4 e))^(d/2)!
  -- Taking log2 gives |(1/2) d log2 d - log2 (Gamma(d/2 + 1))| ≤ C₀ * d!
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgam_bounds : ∀ d : ℕ, 2 ≤ d →
      ((d : ℝ) / (4 * Real.exp 1)) ^ ((d : ℝ) / 2) ≤ Real.Gamma ((d : ℝ) / 2 + 1) ∧
      Real.Gamma ((d : ℝ) / 2 + 1) ≤ (d : ℝ) ^ ((d : ℝ) / 2) := by
    intro d hd
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk1 : 1 ≤ k := by omega
      have hd2k : d = 2 * k := by omega
      subst hd2k
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hgam : Real.Gamma (((2 * k : ℕ) : ℝ) / 2 + 1) = (k.factorial : ℝ) := by
        have : (((2 * k : ℕ) : ℝ) / 2 + 1) = (k : ℝ) + 1 := by push_cast; ring
        rw [this, Real.Gamma_nat_eq_factorial]
      rw [hgam]
      have hexp : (((2 * k : ℕ) : ℝ) / 2) = (k : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast, Real.rpow_natCast]
      constructor
      · have hstirl := Stirling.le_factorial_stirling k
        have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (k : ℝ)) := by
          rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
        calc (((2 * k : ℕ) : ℝ) / (4 * Real.exp 1)) ^ k
            ≤ ((k : ℝ) / Real.exp 1) ^ k := by
              apply pow_le_pow_left₀ (by positivity)
              have : ((2 * k : ℕ) : ℝ) / (4 * Real.exp 1) = ((k : ℝ) / Real.exp 1) / 2 := by
                push_cast; ring
              rw [this]; linarith [div_pos (show (0 : ℝ) < k by linarith) (Real.exp_pos 1)]
          _ ≤ Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k :=
              le_mul_of_one_le_left (by positivity) hsqrt1
          _ ≤ (k.factorial : ℝ) := hstirl
      · have hfac_le : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by
          exact_mod_cast Nat.factorial_le_pow k
        exact hfac_le.trans (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k)
    · have hk1 : 1 ≤ k := by omega
      subst hk
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hgam_eq : (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = (k : ℝ) + 3 / 2 := by push_cast; ring
      rw [hgam_eq]
      constructor
      · -- Lower bound: Gamma(k + 3/2) ≥ ((2k+1)/(4e))^(k + 1/2)
        have h1 := gamma_half_add_one_ge k
        have hstirl := Stirling.le_factorial_stirling k
        -- (2k+1)/(4e) ≤ k/e since 2k+1 ≤ 3k < 4k
        have hbase : ((2 * k + 1 : ℕ) : ℝ) / (4 * Real.exp 1) ≤ (k : ℝ) / Real.exp 1 := by
          rw [div_le_div_iff₀ (by positivity) (Real.exp_pos 1)]
          push_cast; nlinarith [Real.exp_pos 1]
        have hsqrt_le : (((2 * k + 1 : ℕ) : ℝ) / (4 * Real.exp 1)) ^ (1 / 2 : ℝ) ≤
            Real.sqrt (2 * Real.pi * (k : ℝ)) * (Real.sqrt Real.pi / 2) := by
          rw [← Real.sqrt_eq_rpow]
          have h1' : Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / (4 * Real.exp 1)) ≤ Real.sqrt (k : ℝ) := by
            apply Real.sqrt_le_sqrt
            rw [div_le_iff₀ (by positivity)]
            push_cast; nlinarith [Real.add_one_le_exp (1 : ℝ)]
          have h2' : Real.sqrt (k : ℝ) ≤ Real.sqrt (2 * Real.pi * (k : ℝ)) * (Real.sqrt Real.pi / 2) := by
            rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
            have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) * (Real.sqrt Real.pi / 2) := by
              have hsq : (Real.sqrt (2 * Real.pi) * (Real.sqrt Real.pi / 2)) ^ 2 = Real.pi ^ 2 / 2 := by
                rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt Real.pi_pos.le]; ring
              nlinarith [Real.pi_gt_three, mul_nonneg (Real.sqrt_nonneg (2 * Real.pi)) (by positivity : 0 ≤ Real.sqrt Real.pi / 2)]
            calc Real.sqrt (k : ℝ) = 1 * Real.sqrt (k : ℝ) := (one_mul _).symm
              _ ≤ (Real.sqrt (2 * Real.pi) * (Real.sqrt Real.pi / 2)) * Real.sqrt (k : ℝ) :=
                  mul_le_mul_of_nonneg_right hpi (Real.sqrt_nonneg _)
              _ = Real.sqrt (2 * Real.pi) * Real.sqrt (k : ℝ) * (Real.sqrt Real.pi / 2) := by ring
          exact h1'.trans h2'
        have hexp : (((2 * k + 1 : ℕ) : ℝ) / 2) = (k : ℝ) + 1 / 2 := by push_cast; ring
        rw [hexp, Real.rpow_add (by positivity), Real.rpow_natCast]
        calc (((2 * k + 1 : ℕ) : ℝ) / (4 * Real.exp 1)) ^ k *
              (((2 * k + 1 : ℕ) : ℝ) / (4 * Real.exp 1)) ^ (1 / 2 : ℝ)
            ≤ ((k : ℝ) / Real.exp 1) ^ k *
              (Real.sqrt (2 * Real.pi * (k : ℝ)) * (Real.sqrt Real.pi / 2)) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hbase k) hsqrt_le (by positivity) (by positivity)
          _ = (Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) *
              (Real.sqrt Real.pi / 2) := by ring
          _ ≤ (k.factorial : ℝ) * (Real.sqrt Real.pi / 2) :=
              mul_le_mul_of_nonneg_right hstirl (by positivity)
          _ ≤ Real.Gamma ((k : ℝ) + 3 / 2) := h1
      · -- Upper bound: Gamma(k + 3/2) ≤ (2k+1)^(k + 1/2)
        -- By induction: Gamma(k + 3/2) ≤ (k + 1)! * √π/2 ≤ (2k+1)^k * √(2k+1)
        have hgam_ub : ∀ m : ℕ, Real.Gamma ((m : ℝ) + 3 / 2) ≤ ((m + 1).factorial : ℝ) := by
          intro m
          induction m with
          | zero =>
            have h1 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
              have := Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
              rw [Real.Gamma_one_half_eq] at this; norm_num at this ⊢; linarith
            simp only [Nat.cast_zero, zero_add]
            rw [h1]; norm_num
            have : Real.sqrt Real.pi ≤ 2 := by
              rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
            linarith
          | succ m ihm =>
            have h1 : ((m + 1 : ℕ) : ℝ) + 3 / 2 = ((m : ℝ) + 3 / 2) + 1 := by push_cast; ring
            rw [h1, Real.Gamma_add_one (by positivity), Nat.factorial_succ, Nat.cast_mul]
            have hle1 : (m : ℝ) + 3 / 2 ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
            exact mul_le_mul hle1 ihm (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
        have h1 := hgam_ub k
        have hfac : ((k + 1).factorial : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
          exact_mod_cast Nat.factorial_le_pow (k + 1)
        -- (k+1)^(k+1) ≤ (2k+1)^(k + 1/2) since (k+1)^2 ≤ (2k+1) * ... wait: at k=1, 2^2 = 4 ≤ 3^(3/2) ≈ 5.196!
        have hexp : (((2 * k + 1 : ℕ) : ℝ) / 2) = (k : ℝ) + 1 / 2 := by push_cast; ring
        rw [hexp, Real.rpow_add (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
        have hbase_le : ((k + 1 : ℕ) : ℝ) ^ k ≤ ((2 * k + 1 : ℕ) : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k
        -- Wait: for k = 1, (k+1) = 2 > √3 = √(2k+1), so (k+1)^(k+1) ≤ (2k+1)^k * √(2k+1) needs (k+1)^2 ≤ (2k+1)*(...)
        -- Easier: (k+1)! = (k+1) * k! ≤ (k+1) * k^k ≤ (2k+1)^k * √(2k+1) since for k ≥ 1,
        -- (k+1) * k^k ≤ (2k+1)^k! Check: (2k+1)^k / k^k = (2 + 1/k)^k ≥ 2^k ≥ k+1 for all k ≥ 1!
        have h2k : (k + 1 : ℕ) * k ^ k ≤ (2 * k + 1) ^ k := by
          have hpow2 : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ n := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => decide
            | succ m hm ih => rw [pow_succ]; omega
          calc (k + 1) * k ^ k ≤ 2 ^ k * k ^ k := Nat.mul_le_mul_right _ (hpow2 k hk1)
            _ = (2 * k) ^ k := (Nat.mul_pow 2 k k).symm
            _ ≤ (2 * k + 1) ^ k := Nat.pow_le_pow_left (by omega) k
        have h2kR : ((k + 1).factorial : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ k := by
          have hnat : (k + 1).factorial ≤ (2 * k + 1) ^ k := by
            rw [Nat.factorial_succ]
            exact (Nat.mul_le_mul_left _ (Nat.factorial_le_pow k)).trans h2k
          exact_mod_cast hnat
        have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt ((2 * k + 1 : ℕ) : ℝ) := by
          rw [Real.one_le_sqrt]; push_cast; linarith
        exact h1.trans (h2kR.trans (le_mul_of_one_le_right (by positivity) hsqrt_ge))
  -- Now take log2 of ballVol d r = r^d * (√π)^d / Gamma(d/2 + 1)
  refine ⟨|log2 (Real.sqrt Real.pi)| + |log2 (4 * Real.exp 1)| + 1, by positivity, ?_⟩
  intro d hd r hr
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgam_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hlog_b : log2 (ballVol d r) =
      (d : ℝ) * log2 r + (d : ℝ) * log2 (Real.sqrt Real.pi) - log2 (Real.Gamma ((d : ℝ) / 2 + 1)) := by
    unfold ballVol log2
    rw [Real.log_mul (pow_pos hr d).ne' (div_pos (pow_pos hpi d) hgam_pos).ne',
      Real.log_div (pow_pos hpi d).ne' hgam_pos.ne', Real.log_pow, Real.log_pow]
    ring
  obtain ⟨hgl, hgu⟩ := hgam_bounds d hd
  have hlog_gl : ((d : ℝ) / 2) * (log2 (d : ℝ) - log2 (4 * Real.exp 1)) ≤
      log2 (Real.Gamma ((d : ℝ) / 2 + 1)) := by
    have h1 := Real.log_le_log (by positivity) hgl
    rw [Real.log_rpow (by positivity), Real.log_div hdR.ne' (by positivity)] at h1
    unfold log2
    have := div_le_div_of_nonneg_right h1 hlog2_pos.le
    linarith [show ((d : ℝ) / 2 * (Real.log (d : ℝ) - Real.log (4 * Real.exp 1))) / Real.log 2 =
      (d : ℝ) / 2 * (Real.log (d : ℝ) / Real.log 2 - Real.log (4 * Real.exp 1) / Real.log 2) by ring]
  have hlog_gu : log2 (Real.Gamma ((d : ℝ) / 2 + 1)) ≤ ((d : ℝ) / 2) * log2 (d : ℝ) := by
    have h1 := Real.log_le_log hgam_pos hgu
    rw [Real.log_rpow hdR] at h1
    unfold log2
    have := div_le_div_of_nonneg_right h1 hlog2_pos.le
    linarith [show ((d : ℝ) / 2 * Real.log (d : ℝ)) / Real.log 2 =
      (d : ℝ) / 2 * (Real.log (d : ℝ) / Real.log 2) by ring]
  rw [hlog_b]
  have hdiff : ((d : ℝ) * log2 r + (d : ℝ) * log2 (Real.sqrt Real.pi) - log2 (Real.Gamma ((d : ℝ) / 2 + 1))) -
      ((d : ℝ) * log2 r - (1 / 2) * (d : ℝ) * log2 (d : ℝ)) =
      (d : ℝ) * log2 (Real.sqrt Real.pi) + ((d : ℝ) / 2 * log2 (d : ℝ) - log2 (Real.Gamma ((d : ℝ) / 2 + 1))) := by
    ring
  rw [hdiff]
  have h1 : |(d : ℝ) * log2 (Real.sqrt Real.pi)| = (d : ℝ) * |log2 (Real.sqrt Real.pi)| := by
    rw [abs_mul, abs_of_pos hdR]
  have h2 : |(d : ℝ) / 2 * log2 (d : ℝ) - log2 (Real.Gamma ((d : ℝ) / 2 + 1))| ≤
      (d : ℝ) * |log2 (4 * Real.exp 1)| := by
    rw [abs_le]
    have habs_pos : 0 ≤ |log2 (4 * Real.exp 1)| := abs_nonneg _
    have hle_abs : log2 (4 * Real.exp 1) ≤ |log2 (4 * Real.exp 1)| := le_abs_self _
    constructor <;> nlinarith
  calc |(d : ℝ) * log2 (Real.sqrt Real.pi) +
          ((d : ℝ) / 2 * log2 (d : ℝ) - log2 (Real.Gamma ((d : ℝ) / 2 + 1)))|
      ≤ |(d : ℝ) * log2 (Real.sqrt Real.pi)| +
          |(d : ℝ) / 2 * log2 (d : ℝ) - log2 (Real.Gamma ((d : ℝ) / 2 + 1))| := abs_add_le _ _
    _ ≤ (d : ℝ) * |log2 (Real.sqrt Real.pi)| + (d : ℝ) * |log2 (4 * Real.exp 1)| := by linarith
    _ ≤ (|log2 (Real.sqrt Real.pi)| + |log2 (4 * Real.exp 1)| + 1) * (d : ℝ) := by nlinarith

/-- Helper: `(1 + c / d + a_d / d)^d → exp(c)` when `a_d → 0`. -/
lemma tendsto_one_add_div_pow_exp (c : ℝ) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => (1 + (c + a d) / (d : ℝ)) ^ d) atTop (𝓝 (Real.exp c)) := by
  have hlog : Tendsto (fun d : ℕ => (d : ℝ) * Real.log (1 + (c + a d) / (d : ℝ))) atTop (𝓝 c) := by
    have h1 : Tendsto (fun d : ℕ => (c + a d) / (d : ℝ)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun d : ℕ => c + a d) atTop (𝓝 (c + 0)) := tendsto_const_nhds.add ha
      simpa using hnum.div_atTop tendsto_natCast_atTop_atTop
    have hsmall : ∀ᶠ d : ℕ in atTop, |(c + a d) / (d : ℝ)| ≤ 1 / 2 :=
      (tendsto_zero_iff_norm_tendsto_zero.mp h1).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) |>.mono
        (fun d hd => le_of_lt (by rw [Real.norm_eq_abs] at hd; exact hd))
    -- Use `Real.log_le_sub_one_of_pos` for both `1 + x` and `(1 + x)⁻¹`:
    -- For |x| ≤ 1/2: x - x^2 / (1 + x) ≤ log(1 + x) ≤ x, hence |log(1 + x) - x| ≤ 2 * x^2.
    have hbound : ∀ᶠ d : ℕ in atTop,
        |(d : ℝ) * Real.log (1 + (c + a d) / (d : ℝ)) - (c + a d)| ≤
          2 * (c + a d) ^ 2 / (d : ℝ) := by
      filter_upwards [hsmall, eventually_ge_atTop 1] with d hdx hd1
      set x := (c + a d) / (d : ℝ)
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have h1x : 1 / 2 ≤ 1 + x := by linarith [(abs_le.mp hdx).1]
      have h1xpos : 0 < 1 + x := by linarith
      have hub : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos h1xpos]
      have hlb : x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1xpos)
        rw [Real.log_inv] at hinv
        -- -log(1+x) ≤ (1+x)⁻¹ - 1 = -x / (1+x), so log(1+x) ≥ x / (1+x) = x - x^2/(1+x) ≥ x - 2 x^2
        have h1 : x / (1 + x) ≤ Real.log (1 + x) := by
          have : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp [h1xpos.ne']; ring
          linarith
        have h2 : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
          rw [div_le_iff₀ h1xpos]; nlinarith [sq_nonneg x]
        have h3 : x / (1 + x) = x - x ^ 2 / (1 + x) := by field_simp [h1xpos.ne']; ring
        linarith
      have habs : |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := abs_le.mpr ⟨by linarith, by linarith [sq_nonneg x]⟩
      have hmul : (d : ℝ) * x = c + a d := mul_div_cancel₀ _ hdpos.ne'
      calc |(d : ℝ) * Real.log (1 + x) - (c + a d)|
          = |(d : ℝ) * (Real.log (1 + x) - x)| := by rw [← hmul]; ring_nf
        _ = (d : ℝ) * |Real.log (1 + x) - x| := by rw [abs_mul, abs_of_pos hdpos]
        _ ≤ (d : ℝ) * (2 * x ^ 2) := mul_le_mul_of_nonneg_left habs hdpos.le
        _ = 2 * (c + a d) ^ 2 / (d : ℝ) := by dsimp [x]; field_simp [hdpos.ne']
    have herr : Tendsto (fun d : ℕ => 2 * (c + a d) ^ 2 / (d : ℝ)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun d : ℕ => 2 * (c + a d) ^ 2) atTop (𝓝 (2 * (c + 0) ^ 2)) :=
        ((tendsto_const_nhds.add ha).pow 2).const_mul 2
      exact hnum.div_atTop tendsto_natCast_atTop_atTop
    have hdiff0 : Tendsto (fun d : ℕ => (d : ℝ) * Real.log (1 + (c + a d) / (d : ℝ)) - (c + a d))
        atTop (𝓝 0) :=
      squeeze_zero_norm' (hbound.mono fun d hd => by simpa [Real.norm_eq_abs] using hd) herr
    have hca : Tendsto (fun d : ℕ => c + a d) atTop (𝓝 c) := by simpa using tendsto_const_nhds.add ha
    simpa using hdiff0.add hca
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr' ?_
  have h1 : Tendsto (fun d : ℕ => (c + a d) / (d : ℝ)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun d : ℕ => c + a d) atTop (𝓝 (c + 0)) := tendsto_const_nhds.add ha
    simpa using hnum.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    (tendsto_zero_iff_norm_tendsto_zero.mp h1).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with d _ hdx
  have hpos : 0 < 1 + (c + a d) / (d : ℝ) := by
    rw [Real.norm_eq_abs] at hdx
    have := (abs_lt.mp hdx).1
    linarith
  simp only [Function.comp_apply]
  rw [Real.exp_nat_mul, Real.exp_log hpos]

private lemma hbase_minus_eq (s : ℝ) (hs : 1 ≤ s) :
    ((s ^ 2) ^ 2 - s ^ 2 / 2 + s / 2) / ((s ^ 2) ^ 2 - s / 2) =
    1 + (-(1 / 2 : ℝ) + (1 / s - 1 / (4 * s ^ 2 * s)) / (1 - 1 / (2 * s ^ 2 * s))) / s ^ 2 := by
  have hs0 : s ≠ 0 := by linarith
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hs3 : 1 ≤ s ^ 3 := by nlinarith
  have h1 : (s ^ 2) ^ 2 - s / 2 ≠ 0 := by nlinarith
  have h3 : 2 * s ^ 3 - 1 ≠ 0 := by linarith
  rw [show (1 : ℝ) - 1 / (2 * s ^ 2 * s) = (2 * s ^ 3 - 1) / (2 * s ^ 3) by field_simp [hs0]]
  rw [show (1 : ℝ) / s - 1 / (4 * s ^ 2 * s) = (4 * s ^ 2 - 1) / (4 * s ^ 3) by field_simp [hs0]]
  rw [show ((4 * s ^ 2 - 1) / (4 * s ^ 3)) / ((2 * s ^ 3 - 1) / (2 * s ^ 3)) =
      (4 * s ^ 2 - 1) / (2 * (2 * s ^ 3 - 1)) by
    rw [div_div_div_eq, div_eq_div_iff (mul_ne_zero (by positivity) h3) (mul_ne_zero (by norm_num) h3)]; ring]
  rw [show -(1 / 2 : ℝ) + (4 * s ^ 2 - 1) / (2 * (2 * s ^ 3 - 1)) =
      (2 * s ^ 2 - s ^ 3) / (2 * s ^ 3 - 1) by
    rw [eq_div_iff h3]; field_simp [h3]; ring]
  rw [div_div, eq_comm, add_div' _ _ _ (mul_ne_zero h3 (pow_ne_zero 2 hs0)),
    div_eq_div_iff (mul_ne_zero h3 (pow_ne_zero 2 hs0)) h1]
  ring

private lemma hbase_plus_eq (s : ℝ) (hs : 1 ≤ s) :
    ((s ^ 2) ^ 2 + (5 / 2 : ℝ) * s ^ 2 + s / 2) / ((s ^ 2) ^ 2 - s / 2) =
    1 + (5 / 2 + (1 / s + 5 / (4 * s ^ 2 * s)) / (1 - 1 / (2 * s ^ 2 * s))) / s ^ 2 := by
  have hs0 : s ≠ 0 := by linarith
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hs3 : 1 ≤ s ^ 3 := by nlinarith
  have h1 : (s ^ 2) ^ 2 - s / 2 ≠ 0 := by nlinarith
  have h3 : 2 * s ^ 3 - 1 ≠ 0 := by linarith
  rw [show (1 : ℝ) - 1 / (2 * s ^ 2 * s) = (2 * s ^ 3 - 1) / (2 * s ^ 3) by field_simp [hs0]]
  rw [show (1 : ℝ) / s + 5 / (4 * s ^ 2 * s) = (4 * s ^ 2 + 5) / (4 * s ^ 3) by field_simp [hs0]]
  rw [show ((4 * s ^ 2 + 5) / (4 * s ^ 3)) / ((2 * s ^ 3 - 1) / (2 * s ^ 3)) =
      (4 * s ^ 2 + 5) / (2 * (2 * s ^ 3 - 1)) by
    rw [div_div_div_eq, div_eq_div_iff (mul_ne_zero (by positivity) h3) (mul_ne_zero (by norm_num) h3)]; ring]
  rw [show (5 / 2 : ℝ) + (4 * s ^ 2 + 5) / (2 * (2 * s ^ 3 - 1)) =
      (5 * s ^ 3 + 2 * s ^ 2) / (2 * s ^ 3 - 1) by
    rw [eq_div_iff h3]; field_simp [h3]; ring]
  rw [div_div, eq_comm, add_div' _ _ _ (mul_ne_zero h3 (pow_ne_zero 2 hs0)),
    div_eq_div_iff (mul_ne_zero h3 (pow_ne_zero 2 hs0)) h1]
  ring

set_option maxHeartbeats 800000 in
/-- **Lemma 2(c):** Asymptotic lattice-point counts for `R = d^2`, `R_- = √(R^2 - d^3)`,
`R_+ = √(R^2 + 5 d^3)`. -/
theorem lemma_lattice_ball_asymptotics :
    (∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
      |log2 (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) - (3 / 2) * (d : ℝ) * log2 (d : ℝ)| ≤ C * (d : ℝ)) ∧
    (∀ ε > 0, ∀ᶠ d : ℕ in atTop,
      1 - Real.exp (-(1 / 2 : ℝ)) - ε ≤
        ((latticeBallCard d ((d : ℝ) ^ 2) : ℝ) -
          (latticeBallCard d (Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3)) : ℝ)) /
          (latticeBallCard d ((d : ℝ) ^ 2) : ℝ)) ∧
    (1 / 4 : ℝ) < 1 - Real.exp (-(1 / 2 : ℝ)) ∧
    (∀ ε > 0, ∀ᶠ d : ℕ in atTop,
      (latticeBallCard d (Real.sqrt ((d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 3)) : ℝ) /
          (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) ≤ Real.exp (5 / 2 : ℝ) + ε) ∧
    Real.exp (5 / 2 : ℝ) < 16 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Helper: R = d^2 ≥ √d / 2 for d ≥ 2
  have hR_ge : ∀ d : ℕ, 2 ≤ d → Real.sqrt d / 2 ≤ (d : ℝ) ^ 2 := by
    intro d hd
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hsq : Real.sqrt d ≤ (d : ℝ) := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    nlinarith
  -- 1. log2 n(d^2) = (3/2) d log2 d + O(d)
  have hpart1 : ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
      |log2 (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) - (3 / 2) * (d : ℝ) * log2 (d : ℝ)| ≤ C * (d : ℝ) := by
    obtain ⟨C, hC, hvol⟩ := log2_ballVol_asymp
    refine ⟨C + 2, by linarith, 4, fun d hd => ?_⟩
    have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hsand := lemma_lattice_ball_sandwich d (by omega) (r := (d : ℝ) ^ 2) (hR_ge d (by omega))
    have hsub_pos : (d : ℝ) ^ 2 / 2 ≤ (d : ℝ) ^ 2 - Real.sqrt d / 2 := by
      have hsq : Real.sqrt d ≤ (d : ℝ) := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      nlinarith
    have hadd_le : (d : ℝ) ^ 2 + Real.sqrt d / 2 ≤ 2 * (d : ℝ) ^ 2 := by
      have hsq : Real.sqrt d ≤ (d : ℝ) := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      nlinarith
    have hbv_lb : ballVol d ((d : ℝ) ^ 2 / 2) ≤ (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) := by
      refine le_trans ?_ hsand.1
      unfold ballVol
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsub_pos d) (by positivity)
    have hbv_ub : (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) ≤ ballVol d (2 * (d : ℝ) ^ 2) := by
      refine le_trans hsand.2 ?_
      unfold ballVol
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hadd_le d) (by positivity)
    have hn_pos : (0 : ℝ) < (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) :=
      lt_of_lt_of_le (ballVol_pos (by positivity)) hbv_lb
    have hlog_lb : log2 (ballVol d ((d : ℝ) ^ 2 / 2)) ≤ log2 (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log (ballVol_pos (by positivity)) hbv_lb) hlog2_pos.le
    have hlog_ub : log2 (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) ≤ log2 (ballVol d (2 * (d : ℝ) ^ 2)) :=
      div_le_div_of_nonneg_right (Real.log_le_log hn_pos hbv_ub) hlog2_pos.le
    have h1 := hvol d (by omega) ((d : ℝ) ^ 2 / 2) (by positivity)
    have h2 := hvol d (by omega) (2 * (d : ℝ) ^ 2) (by positivity)
    have hl_div : log2 ((d : ℝ) ^ 2 / 2) = 2 * log2 (d : ℝ) - 1 := by
      unfold log2
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
      field_simp [hlog2_pos.ne']; ring
    have hl_mul : log2 (2 * (d : ℝ) ^ 2) = 2 * log2 (d : ℝ) + 1 := by
      unfold log2
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      field_simp [hlog2_pos.ne']; ring
    rw [hl_div] at h1
    rw [hl_mul] at h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith
  -- 2. Ratio n(R_-)/n(R) → ≤ exp(-1/2)
  have hratio_minus : ∀ ε > 0, ∀ᶠ d : ℕ in atTop,
      (latticeBallCard d (Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3)) : ℝ) /
        (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) + ε := by
    intro ε hε
    let a : ℕ → ℝ := fun d =>
      ((1 : ℝ) / (Real.sqrt d) - 1 / (4 * (d : ℝ) * Real.sqrt d)) / (1 - 1 / (2 * (d : ℝ) * Real.sqrt d))
    have ha0 : Tendsto a atTop (𝓝 0) := by
      have hsq : Tendsto (fun d : ℕ => Real.sqrt (d : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun d : ℕ => (1 : ℝ) / Real.sqrt (d : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsq
      have h2 : Tendsto (fun d : ℕ => 1 / (4 * (d : ℝ) * Real.sqrt (d : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))).atTop_mul_atTop₀ hsq)
      have h3 : Tendsto (fun d : ℕ => 1 - 1 / (2 * (d : ℝ) * Real.sqrt (d : ℝ))) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).atTop_mul_atTop₀ hsq))
      have h4 := (h1.sub h2).div h3 (by norm_num)
      have h4' : Tendsto a atTop (𝓝 ((0 - 0) / (1 - 0))) := h4
      simpa using h4'
    have hlim := tendsto_one_add_div_pow_exp (-(1 / 2 : ℝ)) a ha0
    filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : Real.exp (-(1 / 2 : ℝ)) < Real.exp (-(1 / 2 : ℝ)) + ε)),
      eventually_ge_atTop (4 : ℕ)] with d hd_lim hd4
    have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
    have hd3 : (64 : ℝ) ≤ (d : ℝ) ^ 3 := by nlinarith [sq_nonneg (d : ℝ)]
    have hd4_sub : (d : ℝ) ≤ (d : ℝ) ^ 4 - (d : ℝ) ^ 3 := by
      have : (d : ℝ) ^ 4 = (d : ℝ) * (d : ℝ) ^ 3 := by ring
      nlinarith
    have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
    have hRminus_ge : Real.sqrt d / 2 ≤ Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3) := by
      rw [Real.le_sqrt (by positivity) (by linarith)]
      rw [div_pow, Real.sq_sqrt (by linarith)]; linarith
    have hRminus_le : Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3) ≤ (d : ℝ) ^ 2 - (d : ℝ) / 2 := by
      rw [Real.sqrt_le_left (by nlinarith)]; nlinarith
    have hsandR := lemma_lattice_ball_sandwich d (by omega) (r := (d : ℝ) ^ 2) (hR_ge d (by omega))
    have hsandM := lemma_lattice_ball_sandwich d (by omega) (r := Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3)) hRminus_ge
    have hden_pos : 0 < (d : ℝ) ^ 2 - Real.sqrt d / 2 := by
      have : Real.sqrt d ≤ (d : ℝ) := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      nlinarith
    have hbv_pos : 0 < ballVol d ((d : ℝ) ^ 2 - Real.sqrt d / 2) := ballVol_pos hden_pos
    have hratio : (latticeBallCard d (Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3)) : ℝ) /
        (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) ≤
        ((Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3) + Real.sqrt d / 2) /
          ((d : ℝ) ^ 2 - Real.sqrt d / 2)) ^ d := by
      calc (latticeBallCard d (Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3)) : ℝ) /
            (latticeBallCard d ((d : ℝ) ^ 2) : ℝ)
          ≤ ballVol d (Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3) + Real.sqrt d / 2) /
            ballVol d ((d : ℝ) ^ 2 - Real.sqrt d / 2) :=
            div_le_div₀ (ballVol_pos (by positivity)).le hsandM.2 hbv_pos hsandR.1
        _ = ((Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3) + Real.sqrt d / 2) /
            ((d : ℝ) ^ 2 - Real.sqrt d / 2)) ^ d := by
            unfold ballVol
            have hconst_ne : (Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := by
              have h1 : 0 < (Real.sqrt Real.pi) ^ d := pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d
              have h2 : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
              exact (div_pos h1 h2).ne'
            rw [mul_div_mul_right _ _ hconst_ne, div_pow]
    have hbase_le : (Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3) + Real.sqrt d / 2) /
        ((d : ℝ) ^ 2 - Real.sqrt d / 2) ≤ 1 + (-(1 / 2 : ℝ) + a d) / (d : ℝ) := by
      have hnum_le : Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3) + Real.sqrt d / 2 ≤
          (d : ℝ) ^ 2 - (d : ℝ) / 2 + Real.sqrt d / 2 := by linarith
      have h1 : (Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3) + Real.sqrt d / 2) /
          ((d : ℝ) ^ 2 - Real.sqrt d / 2) ≤
          ((d : ℝ) ^ 2 - (d : ℝ) / 2 + Real.sqrt d / 2) / ((d : ℝ) ^ 2 - Real.sqrt d / 2) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
      refine h1.trans_eq ?_
      dsimp only [a]
      set s : ℝ := Real.sqrt d
      have hs1 : (1 : ℝ) ≤ s := by rw [Real.one_le_sqrt]; linarith
      have hs2 : (d : ℝ) = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
      rw [hs2]
      exact hbase_minus_eq s hs1
    have hpow_le := pow_le_pow_left₀ (div_nonneg (by positivity) hden_pos.le) hbase_le d
    exact (hratio.trans hpow_le).trans hd_lim.le
  -- 3. Ratio n(R_+)/n(R) → ≤ exp(5/2)
  have hratio_plus : ∀ ε > 0, ∀ᶠ d : ℕ in atTop,
      (latticeBallCard d (Real.sqrt ((d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 3)) : ℝ) /
        (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) ≤ Real.exp (5 / 2 : ℝ) + ε := by
    intro ε hε
    let a : ℕ → ℝ := fun d =>
      ((1 : ℝ) / (Real.sqrt d) + 5 / (4 * (d : ℝ) * Real.sqrt d)) / (1 - 1 / (2 * (d : ℝ) * Real.sqrt d))
    have ha0 : Tendsto a atTop (𝓝 0) := by
      have hsq : Tendsto (fun d : ℕ => Real.sqrt (d : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun d : ℕ => (1 : ℝ) / Real.sqrt (d : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsq
      have h2 : Tendsto (fun d : ℕ => 5 / (4 * (d : ℝ) * Real.sqrt (d : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))).atTop_mul_atTop₀ hsq)
      have h3 : Tendsto (fun d : ℕ => 1 - 1 / (2 * (d : ℝ) * Real.sqrt (d : ℝ))) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).atTop_mul_atTop₀ hsq))
      have h4 := (h1.add h2).div h3 (by norm_num)
      have h4' : Tendsto a atTop (𝓝 ((0 + 0) / (1 - 0))) := h4
      simpa using h4'
    have hlim := tendsto_one_add_div_pow_exp (5 / 2 : ℝ) a ha0
    filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : Real.exp (5 / 2 : ℝ) < Real.exp (5 / 2 : ℝ) + ε)),
      eventually_ge_atTop (4 : ℕ)] with d hd_lim hd4
    have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
    have hd3 : (64 : ℝ) ≤ (d : ℝ) ^ 3 := by nlinarith [sq_nonneg (d : ℝ)]
    have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
    have hRplus_ge : Real.sqrt d / 2 ≤ Real.sqrt ((d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 3) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      rw [div_pow, Real.sq_sqrt (by linarith)]
      have : (d : ℝ) ^ 4 = (d : ℝ) * (d : ℝ) ^ 3 := by ring
      nlinarith
    have hRplus_le : Real.sqrt ((d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 3) ≤ (d : ℝ) ^ 2 + (5 / 2 : ℝ) * (d : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hsandR := lemma_lattice_ball_sandwich d (by omega) (r := (d : ℝ) ^ 2) (hR_ge d (by omega))
    have hsandP := lemma_lattice_ball_sandwich d (by omega) (r := Real.sqrt ((d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 3)) hRplus_ge
    have hden_pos : 0 < (d : ℝ) ^ 2 - Real.sqrt d / 2 := by
      have : Real.sqrt d ≤ (d : ℝ) := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      nlinarith
    have hbv_pos : 0 < ballVol d ((d : ℝ) ^ 2 - Real.sqrt d / 2) := ballVol_pos hden_pos
    have hratio : (latticeBallCard d (Real.sqrt ((d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 3)) : ℝ) /
        (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) ≤
        ((Real.sqrt ((d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 3) + Real.sqrt d / 2) /
          ((d : ℝ) ^ 2 - Real.sqrt d / 2)) ^ d := by
      calc (latticeBallCard d (Real.sqrt ((d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 3)) : ℝ) /
            (latticeBallCard d ((d : ℝ) ^ 2) : ℝ)
          ≤ ballVol d (Real.sqrt ((d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 3) + Real.sqrt d / 2) /
            ballVol d ((d : ℝ) ^ 2 - Real.sqrt d / 2) :=
            div_le_div₀ (ballVol_pos (by positivity)).le hsandP.2 hbv_pos hsandR.1
        _ = ((Real.sqrt ((d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 3) + Real.sqrt d / 2) /
            ((d : ℝ) ^ 2 - Real.sqrt d / 2)) ^ d := by
            unfold ballVol
            have hconst_ne : (Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := by
              have h1 : 0 < (Real.sqrt Real.pi) ^ d := pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d
              have h2 : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
              exact (div_pos h1 h2).ne'
            rw [mul_div_mul_right _ _ hconst_ne, div_pow]
    have hbase_le : (Real.sqrt ((d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 3) + Real.sqrt d / 2) /
        ((d : ℝ) ^ 2 - Real.sqrt d / 2) ≤ 1 + (5 / 2 + a d) / (d : ℝ) := by
      have hnum_le : Real.sqrt ((d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 3) + Real.sqrt d / 2 ≤
          (d : ℝ) ^ 2 + (5 / 2 : ℝ) * (d : ℝ) + Real.sqrt d / 2 := by linarith
      have h1 : (Real.sqrt ((d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 3) + Real.sqrt d / 2) /
          ((d : ℝ) ^ 2 - Real.sqrt d / 2) ≤
          ((d : ℝ) ^ 2 + (5 / 2 : ℝ) * (d : ℝ) + Real.sqrt d / 2) / ((d : ℝ) ^ 2 - Real.sqrt d / 2) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
      refine h1.trans_eq ?_
      dsimp only [a]
      set s : ℝ := Real.sqrt d
      have hs1 : (1 : ℝ) ≤ s := by rw [Real.one_le_sqrt]; linarith
      have hs2 : (d : ℝ) = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
      rw [hs2]
      exact hbase_plus_eq s hs1
    have hpow_le := pow_le_pow_left₀ (div_nonneg (by positivity) hden_pos.le) hbase_le d
    exact (hratio.trans hpow_le).trans hd_lim.le
  -- 4. Numerical inequalities: 1 - exp(-1/2) > 1/4 and exp(5/2) < 16
  have hexp_m : (1 / 4 : ℝ) < 1 - Real.exp (-(1 / 2 : ℝ)) := by
    have h1 : (16 / 9 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : (4 / 3 : ℝ) < Real.exp (1 / 2 : ℝ) := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [Real.exp_neg]
    have h3 : (Real.exp (1 / 2 : ℝ))⁻¹ < 3 / 4 := by
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith
  have hexp_p : Real.exp (5 / 2 : ℝ) < 16 := by
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h5 : Real.exp 1 ^ 5 < 256 := by
      have : Real.exp 1 ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
      linarith [show (2.72 : ℝ) ^ 5 < 256 by norm_num]
    have hsq : Real.exp (5 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (5 / 2 : ℝ)]
  refine ⟨hpart1, ?_, hexp_m, hratio_plus, hexp_p⟩
  intro ε hε
  filter_upwards [hratio_minus ε hε, eventually_ge_atTop (4 : ℕ)] with d hd hd4
  have hpos : (0 : ℝ) < (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) := by
    have hsand := (lemma_lattice_ball_sandwich d (by omega) (r := (d : ℝ) ^ 2) (hR_ge d (by omega))).1
    have hden_pos : 0 < (d : ℝ) ^ 2 - Real.sqrt d / 2 := by
      have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      have : Real.sqrt d ≤ (d : ℝ) := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      nlinarith
    exact lt_of_lt_of_le (ballVol_pos hden_pos) hsand
  rw [sub_div, div_self hpos.ne']
  linarith

end InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton
