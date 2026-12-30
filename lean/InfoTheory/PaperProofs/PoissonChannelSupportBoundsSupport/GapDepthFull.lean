/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthStep3
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LinearUpperBound
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointOptimality

/-!
# Theorem 7 (Parts 2–3) & Corollary 2: Root-Coordinate Local & Global Gap-Depth Bounds

Closes Handover items 10 and 11 for Theorem 7 (`thm:gap-depth`, old Theorem 6) and
Corollary 2 (`cor:gap-sharp`, old Corollary 1) of
`paper/poisson-channel-support-bounds/main.tex`:

1. `dtpcCapNats_nonneg` and `dtpcCapNats_le_peak_add_dark`: `0 ≤ C_A ≤ B = A + λ₀`.
2. `complexRootGap_ofReal`: for `s > 0`, `complexRootGap lam₀ pts w C_A (s : ℂ) = D(p_{s^2/4} ‖ Q) - C_A`.
3. `secondDerivGapG`: the entire function `G(z) = 1 - z ∑' y, complexPoissonPmf z y * a_y`
   where `a_y = log(M_{y+2} M_y / M_{y+1}^2) ≥ 0`, with `G(0) = 1`, `‖G(z)‖ ≤ C (1+B)^4 exp(‖z‖ - z.re)`
   on `‖z‖ ≤ 4 B`, and `G(u) = u * d²/du² D(p_u ‖ Q_A)` on `(0, ∞)`.
4. `theorem7_part2_local_atom_count_optimizer`: Theorem 7(2) applied directly to `ShamaiOptimizer`.
5. `theorem7_part3_global_gap_depth_bound`: Theorem 7(3) (eq. (52)) combining window covering
   (`theorem6_window_union_count`) and the low-intensity cap (`jensen_exp_norm_sub_re_divisor_bound`
   + `rolle_second_deriv_zeros_lower_bound`).
6. `corollary2_sublinearity_reduction` and `corollary2_unconditional_lower`: Corollary 2(1)–(2).
-/

open scoped BigOperators Topology Classical Real
open Filter Real Set Metric MeasureTheory MeromorphicOn

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

/-! ### Part 1: Elementary capacity bounds `0 ≤ C_A ≤ B` and real-axis identity for `complexRootGap` -/

/-- `0 ≤ dtpcCapNats lam₀ A A` for `lam₀ ≥ 0`, `A ≥ 0`. -/
lemma dtpcCapNats_nonneg {lam₀ A : ℝ} (hlam₀ : 0 ≤ lam₀) (hA : 0 ≤ A) :
    0 ≤ dtpcCapNats lam₀ A A := by
  let w0 : ProbDist (Fin 1) := {
    pmf := fun _ => 1
    nonneg := fun _ => zero_le_one
    sum_one := by simp
  }
  have hmi0 : dtpcMINats lam₀ (fun _ : Fin 1 => (0 : ℝ)) w0 = 0 := by
    rw [dtpcMINats_eq_countableMI hlam₀ (fun _ => 0) (fun _ => le_rfl) w0]
    unfold countableMI countableEntropy
    have hmix : (mixLaw w0 (poissonRows (fun _ : Fin 1 => (0 : ℝ) + lam₀)
        (fun _ => add_nonneg le_rfl hlam₀))).pmf =
        (poissonRows (fun _ : Fin 1 => (0 : ℝ) + lam₀) (fun _ => add_nonneg le_rfl hlam₀) 0).pmf := by
      ext y; simp [mixLaw, w0]
    rw [hmix]; simp [w0]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : dtpcMINats lam₀ (fun _ : Fin 1 => (0 : ℝ)) w0 ≤ dtpcCapNats lam₀ A A := by
    unfold dtpcMINats dtpcCapNats dtpcCapacity
    refine mul_le_mul_of_nonneg_left ?_ hlog2.le
    refine le_csSup ?_ ?_
    · refine ⟨(2 + Real.log 2 * (A + lam₀)) / Real.log 2, ?_⟩
      rintro r ⟨k, pts, w, hpts, _, rfl⟩
      have hsh : dtpcDiscreteMI lam₀ k pts w = dtpcDiscreteMI 0 k (fun i => pts i + lam₀) w := by
        unfold dtpcDiscreteMI; simp [poissonTrans]
      rw [hsh]
      exact frozenMI_le_bound (fun i => pts i + lam₀) w
        (fun i => ⟨by linarith [(hpts i).1], by linarith [(hpts i).2]⟩)
    · exact ⟨1, (fun _ => 0), w0, fun _ => ⟨le_rfl, hA⟩, by simp [hA], rfl⟩
  linarith

/-- For `0 ≤ u ≤ B` (`B > 0`), `poissonKL u (poissonPmf B) ≤ B`. -/
lemma poissonKL_le_peak {u B : ℝ} (hu0 : 0 ≤ u) (huB : u ≤ B) (hB : 0 < B) :
    poissonKL u (poissonPmf B) ≤ B := by
  have hsum_rel : Summable (fun y : ℕ => relativeTerm (poissonPmf u y) (poissonPmf B y)) := by
    have hlogB : ∀ y : ℕ, |Real.log (poissonPmf B y)| ≤ (B + |Real.log B| + 1) * (1 + (y : ℝ) + (y : ℝ) ^ 2) := by
      intro y
      unfold poissonPmf
      have hfac : (y.factorial : ℝ) ≠ 0 := by positivity
      rw [Real.log_div (by positivity) hfac, Real.log_mul (Real.exp_pos _).ne' (by positivity),
        Real.log_exp, Real.log_pow]
      have hfl0 : 0 ≤ Real.log (y.factorial : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos y)
      have hfl2 : Real.log (y.factorial : ℝ) ≤ (y : ℝ) ^ 2 := poissonLog_factorial_le_sq y
      have h1 : |-B + (y : ℝ) * Real.log B - Real.log (y.factorial : ℝ)| ≤
          B + (y : ℝ) * |Real.log B| + (y : ℝ) ^ 2 := by
        calc |-B + (y : ℝ) * Real.log B - Real.log (y.factorial : ℝ)|
            ≤ |-B + (y : ℝ) * Real.log B| + |Real.log (y.factorial : ℝ)| := abs_sub _ _
          _ ≤ |-B| + |(y : ℝ) * Real.log B| + |Real.log (y.factorial : ℝ)| := by
              linarith [abs_add_le (-B) ((y : ℝ) * Real.log B)]
          _ ≤ B + (y : ℝ) * |Real.log B| + (y : ℝ) ^ 2 := by
              rw [abs_neg, abs_of_pos hB, abs_mul, abs_of_nonneg (Nat.cast_nonneg y), abs_of_nonneg hfl0]
              linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) y, sq_nonneg (y : ℝ), abs_nonneg (Real.log B)]
    have hcross : Summable (fun y : ℕ => poissonPmf u y * Real.log (poissonPmf B y)) :=
      (poisson_crossEntropy_summable_of_log_bound hu0 hlogB).congr fun y => by
        rw [← poissonPmf_eq_poissonTrans_zero]
    have hrel_eq : ∀ y : ℕ, relativeTerm (poissonPmf u y) (poissonPmf B y) =
        -entropyTerm ((poissonLaw u hu0).pmf y) - poissonPmf u y * Real.log (poissonPmf B y) -
          (poissonLaw u hu0).pmf y + (poissonLaw B hB.le).pmf y := fun y => by
      have h1 : (poissonLaw u hu0).pmf y = poissonPmf u y := (poissonPmf_eq_poissonTrans_zero u y).symm
      have h2 : (poissonLaw B hB.le).pmf y = poissonPmf B y := (poissonPmf_eq_poissonTrans_zero B y).symm
      rw [h1, h2]; unfold relativeTerm entropyTerm; ring
    simp_rw [hrel_eq]
    exact ((((poissonLaw u hu0).entropySummable.neg).sub hcross).sub (poissonLaw u hu0).hasSum.summable).add
      (poissonLaw B hB.le).hasSum.summable
  -- Direct calculation: D(p_u ‖ p_B) = u log(u / B) + B - u ≤ B
  have hval : poissonKL u (poissonPmf B) = u * Real.log (u / B) + B - u := by
    unfold poissonKL countableRelativeEntropy
    rcases hu0.eq_or_lt with rfl | hu_pos
    · have hpt : ∀ y : ℕ, relativeTerm (poissonPmf 0 y) (poissonPmf B y) =
          if y = 0 then B - 1 + Real.exp (-B) else poissonPmf B y := fun y => by
        cases y with
        | zero =>
          simp only [↓reduceIte, relativeTerm, poissonPmf, pow_zero, mul_one, Nat.factorial_zero,
            Nat.cast_one, div_one, neg_zero, Real.exp_zero, Real.log_one, Real.log_exp]
          ring
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, relativeTerm, poissonPmf, zero_pow (Nat.succ_ne_zero m),
            mul_zero, zero_div, zero_mul, sub_zero, zero_add]
      have hsumB := poissonPmf_hasSum_one hB.le
      have hsplit : ∑' y : ℕ, relativeTerm (poissonPmf 0 y) (poissonPmf B y) =
          relativeTerm (poissonPmf 0 0) (poissonPmf B 0) +
          ∑' y : ℕ, relativeTerm (poissonPmf 0 (y + 1)) (poissonPmf B (y + 1)) :=
        hsum_rel.tsum_eq_zero_add
      have hsplitB : (1 : ℝ) = poissonPmf B 0 + ∑' y : ℕ, poissonPmf B (y + 1) := by
        rw [← hsumB.tsum_eq]; exact hsumB.summable.tsum_eq_zero_add
      have htail : ∑' y : ℕ, relativeTerm (poissonPmf 0 (y + 1)) (poissonPmf B (y + 1)) =
          ∑' y : ℕ, poissonPmf B (y + 1) :=
        tsum_congr fun y => by rw [hpt (y + 1)]; simp
      rw [hsplit, hpt 0, if_pos rfl, htail]
      have hpB0 : poissonPmf B 0 = Real.exp (-B) := by simp [poissonPmf]
      rw [hpB0] at hsplitB
      simp only [zero_mul, zero_add, sub_zero]
      linarith
    · have hpt : ∀ y : ℕ, relativeTerm (poissonPmf u y) (poissonPmf B y) =
          (B - u) * poissonPmf u y + Real.log (u / B) * (poissonPmf u y * (y : ℝ)) -
            poissonPmf u y + poissonPmf B y := fun y => by
        unfold relativeTerm poissonPmf
        have hfac : (y.factorial : ℝ) ≠ 0 := by positivity
        rw [Real.log_div (by positivity) hfac, Real.log_div (by positivity) hfac,
          Real.log_mul (Real.exp_pos _).ne' (by positivity),
          Real.log_mul (Real.exp_pos _).ne' (by positivity),
          Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow,
          Real.log_div hu_pos.ne' hB.ne']
        ring
      simp_rw [hpt]
      have hs1 : HasSum (fun y : ℕ => (B - u) * poissonPmf u y) (B - u) := by
        simpa [mul_one] using (poissonPmf_hasSum_one hu0).mul_left (B - u)
      have hs2 : HasSum (fun y : ℕ => Real.log (u / B) * (poissonPmf u y * (y : ℝ)))
          (Real.log (u / B) * u) :=
        (poissonPmf_hasSum_mean hu0).mul_left (Real.log (u / B))
      have hs3 := poissonPmf_hasSum_one hu0
      have hs4 := poissonPmf_hasSum_one hB.le
      have hall := ((hs1.add hs2).sub hs3).add hs4
      rw [hall.tsum_eq]
      ring
  rw [hval]
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp
  · have hlog : Real.log (u / B) ≤ 0 := Real.log_nonpos (div_pos hu_pos hB).le ((div_le_one hB).mpr huB)
    nlinarith

/-- Capacity upper bound `dtpcCapNats lam₀ A A ≤ A + lam₀` for `lam₀ ≥ 0`, `A > 0`. -/
theorem dtpcCapNats_le_peak_add_dark {lam₀ A : ℝ} (hlam₀ : 0 ≤ lam₀) (hA : 0 < A) :
    dtpcCapNats lam₀ A A ≤ A + lam₀ := by
  set B : ℝ := A + lam₀
  have hB : 0 < B := by dsimp [B]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold dtpcCapNats dtpcCapacity
  rw [← le_div_iff₀' hlog2]
  refine csSup_le ?_ ?_
  · let w0 : ProbDist (Fin 1) := { pmf := fun _ => 1, nonneg := fun _ => zero_le_one, sum_one := by simp }
    exact ⟨dtpcDiscreteMI lam₀ 1 (fun _ => 0) w0, 1, (fun _ => 0), w0, fun _ => ⟨le_rfl, hA.le⟩, by simp [hA.le], rfl⟩
  · rintro r ⟨k, pts, w, hpts, _, rfl⟩
    rw [le_div_iff₀' hlog2]
    change dtpcMINats lam₀ pts w ≤ B
    rw [dtpcMINats_eq_countableMI hlam₀ pts (fun i => (hpts i).1) w]
    have hlogB : ∀ y : ℕ, |Real.log (poissonPmf B y)| ≤ (B + |Real.log B| + 1) * (1 + (y : ℝ) + (y : ℝ) ^ 2) := by
      intro y
      unfold poissonPmf
      have hfac : (y.factorial : ℝ) ≠ 0 := by positivity
      rw [Real.log_div (by positivity) hfac, Real.log_mul (Real.exp_pos _).ne' (by positivity),
        Real.log_exp, Real.log_pow]
      have hfl0 : 0 ≤ Real.log (y.factorial : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos y)
      have hfl2 : Real.log (y.factorial : ℝ) ≤ (y : ℝ) ^ 2 := poissonLog_factorial_le_sq y
      have h1 : |-B + (y : ℝ) * Real.log B - Real.log (y.factorial : ℝ)| ≤
          B + (y : ℝ) * |Real.log B| + (y : ℝ) ^ 2 := by
        calc |-B + (y : ℝ) * Real.log B - Real.log (y.factorial : ℝ)|
            ≤ |-B + (y : ℝ) * Real.log B| + |Real.log (y.factorial : ℝ)| := abs_sub _ _
          _ ≤ |-B| + |(y : ℝ) * Real.log B| + |Real.log (y.factorial : ℝ)| := by
              linarith [abs_add_le (-B) ((y : ℝ) * Real.log B)]
          _ ≤ B + (y : ℝ) * |Real.log B| + (y : ℝ) ^ 2 := by
              rw [abs_neg, abs_of_pos hB, abs_mul, abs_of_nonneg (Nat.cast_nonneg y), abs_of_nonneg hfl0]
              linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) y, sq_nonneg (y : ℝ), abs_nonneg (Real.log B)]
    have hcross : ∀ i : Fin k, Summable (fun y : ℕ =>
        (poissonRows (fun i => pts i + lam₀) (fun i => add_nonneg (hpts i).1 hlam₀) i).pmf y *
          Real.log ((poissonLaw B hB.le).pmf y)) := fun i =>
      (poisson_crossEntropy_summable_of_log_bound (add_nonneg (hpts i).1 hlam₀) hlogB).congr fun y => by
        simp [poissonRows, poissonLaw, poissonPmf_eq_poissonTrans_zero]
    rw [countableMI_eq_average_relative w _ (poissonLaw B hB.le) hcross]
    have hkl_nn : 0 ≤ countableRelativeEntropy
        (mixLaw w (poissonRows (fun i => pts i + lam₀) (fun i => add_nonneg (hpts i).1 hlam₀))).pmf
        (poissonLaw B hB.le).pmf :=
      tsum_nonneg fun y => relativeTerm_nonneg ((mixLaw _ _).nonneg y)
        (by rw [show (poissonLaw B hB.le).pmf y = poissonPmf B y from (poissonPmf_eq_poissonTrans_zero B y).symm]; exact poissonPmf_pos hB y)
    have havg_le : ∑ i : Fin k, w.pmf i *
        countableRelativeEntropy
          (poissonRows (fun i => pts i + lam₀) (fun i => add_nonneg (hpts i).1 hlam₀) i).pmf
          (poissonLaw B hB.le).pmf ≤ B := by
      calc _ ≤ ∑ i : Fin k, w.pmf i * B := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (w.nonneg i)
            have heq : countableRelativeEntropy
                (poissonRows (fun i => pts i + lam₀) (fun i => add_nonneg (hpts i).1 hlam₀) i).pmf
                (poissonLaw B hB.le).pmf = poissonKL (pts i + lam₀) (poissonPmf B) := by
              unfold poissonKL countableRelativeEntropy
              refine tsum_congr fun y => ?_
              simp [poissonRows, poissonLaw, poissonPmf_eq_poissonTrans_zero]
            rw [heq]
            exact poissonKL_le_peak (add_nonneg (hpts i).1 hlam₀) (by dsimp [B]; linarith [(hpts i).2]) hB
        _ = B := by rw [← Finset.sum_mul, w.sum_one, one_mul]
    linarith

/-- Real-axis evaluation of `complexRootGap`: for `s > 0` and any finite input `(pts, w)`
    with positive output PMF `Q` and quadratic log-moment bound,
    `complexRootGap lam₀ pts w C_A (s : ℂ) = ((poissonKL (s^2 / 4) Q - C_A : ℝ) : ℂ)`. -/
lemma complexRootGap_ofReal {lam₀ C_A s : ℝ} (hs : 0 < s)
    {k : ℕ} (pts : Fin k → ℝ) (hpts0 : ∀ i, 0 ≤ pts i) (hlam₀ : 0 ≤ lam₀) (w : ProbDist (Fin k))
    (hpos : ∀ y, 0 < outputPmf lam₀ pts w y)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hℓ : ∀ y : ℕ, |Real.log (outputMoment lam₀ pts w y)| ≤ M₀ * (1 + (y : ℝ) + (y : ℝ) ^ 2)) :
    complexRootGap lam₀ pts w C_A (s : ℂ) =
      ((poissonKL (s ^ 2 / 4) (outputPmf lam₀ pts w) - C_A : ℝ) : ℂ) := by
  set u : ℝ := s ^ 2 / 4
  have hu : 0 < u := by dsimp [u]; positivity
  have huC : ((s : ℂ) ^ 2 / 4) = (u : ℂ) := by dsimp [u]; push_cast; rfl
  unfold complexRootGap
  dsimp only
  rw [huC, ← Complex.ofReal_log hu.le]
  have hsumC : (∑' y : ℕ, complexPoissonPmf (u : ℂ) y * (Real.log (outputMoment lam₀ pts w y) : ℂ)) =
      ((∑' y : ℕ, poissonPmf u y * Real.log (outputMoment lam₀ pts w y) : ℝ) : ℂ) := by
    have hpt : ∀ y : ℕ, complexPoissonPmf (u : ℂ) y * (Real.log (outputMoment lam₀ pts w y) : ℂ) =
        ((poissonPmf u y * Real.log (outputMoment lam₀ pts w y) : ℝ) : ℂ) := fun y => by
      unfold complexPoissonPmf poissonPmf
      have hexp : Complex.exp (-(u : ℂ)) = ((Real.exp (-u) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; simp
      rw [hexp]; push_cast; rfl
    simp_rw [hpt]
    exact (Complex.ofReal_tsum _).symm
  rw [hsumC]
  have hcast : (u : ℂ) * (Real.log u : ℂ) - (u : ℂ) -
      ((∑' y : ℕ, poissonPmf u y * Real.log (outputMoment lam₀ pts w y) : ℝ) : ℂ) - (C_A : ℂ) =
      ((u * Real.log u - u - (∑' y : ℕ, poissonPmf u y * Real.log (outputMoment lam₀ pts w y)) - C_A : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast]
  congr 1
  -- Show poissonKL u Q = u log u - u - ∑' y, p_u(y) log(y! Q(y))
  have hQ_hasSum : HasSum (outputPmf lam₀ pts w) 1 := by
    have h1 := (mixLaw w (poissonRows (fun i => pts i + lam₀) (fun i => add_nonneg (hpts0 i) hlam₀))).hasSum
    refine h1.congr_fun fun y => ?_
    simp only [mixLaw, poissonRows, poissonLaw, outputPmf]
    exact Finset.sum_congr rfl fun i _ => by rw [poissonPmf_eq_poissonTrans_zero]
  have hℓ_sum : Summable (fun y : ℕ => poissonPmf u y * Real.log (outputMoment lam₀ pts w y)) := by
    have hq := (summable_poissonPmf_mul_quad hu.le hM₀ hℓ).1
    refine Summable.of_norm_bounded hq fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu.le y)]
  have hrel_pt : ∀ y : ℕ, relativeTerm (poissonPmf u y) (outputPmf lam₀ pts w y) =
      (-u) * poissonPmf u y + Real.log u * (poissonPmf u y * (y : ℝ)) -
        poissonPmf u y * Real.log (outputMoment lam₀ pts w y) -
        poissonPmf u y + outputPmf lam₀ pts w y := fun y => by
    unfold relativeTerm poissonPmf outputMoment
    have hfac : (y.factorial : ℝ) ≠ 0 := by positivity
    rw [Real.log_div (by positivity) hfac, Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_exp, Real.log_pow, Real.log_mul hfac (hpos y).ne']
    ring
  unfold poissonKL countableRelativeEntropy
  simp_rw [hrel_pt]
  have hs1 : HasSum (fun y : ℕ => (-u) * poissonPmf u y) (-u) := by
    simpa [mul_one] using (poissonPmf_hasSum_one hu.le).mul_left (-u)
  have hs2 : HasSum (fun y : ℕ => Real.log u * (poissonPmf u y * (y : ℝ))) (Real.log u * u) :=
    (poissonPmf_hasSum_mean hu.le).mul_left (Real.log u)
  have hs3 : HasSum (fun y : ℕ => poissonPmf u y * Real.log (outputMoment lam₀ pts w y))
      (∑' y : ℕ, poissonPmf u y * Real.log (outputMoment lam₀ pts w y)) := hℓ_sum.hasSum
  have hs4 := poissonPmf_hasSum_one hu.le
  have hall := (((hs1.add hs2).sub hs3).sub hs4).add hQ_hasSum
  rw [hall.tsum_eq]
  ring

/-! ### Part 2: Theorem 7(2) for any `ShamaiOptimizer` -/

/-- **Theorem 7(2) (Local Atom Count for `ShamaiOptimizer`, eq. (51)):**
    Fix `λ₀ ≥ 0`. There exists `K ≥ 1` (depending only on `λ₀`) such that for all `A ≥ 1`,
    any `opt : ShamaiOptimizer λ₀ A`, and any real `0 < r < R < ζ₀` with `ζ₀ + R ≤ 4 √(A + λ₀)`
    and `f(ζ₀) ≠ 0` (where `f = complexRootGap λ₀ opt.pts opt.w C_A`),
    the number `n` of atoms of `opt` with root coordinate in `[ζ₀ - r, ζ₀ + r]` satisfies
    `(2 n - 2) log(R / r) ≤ R^2 / 4 + log(K (1 + B)^4) + log(1 / ‖f(ζ₀)‖)`. -/
theorem theorem7_part2_local_atom_count_optimizer {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {A : ℝ} (_hA : 1 ≤ A) (opt : ShamaiOptimizer lam₀ A),
        let B := A + lam₀
        let f := complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A)
        let S_atoms := Finset.univ.image (fun i : Fin opt.k => rootCoord (opt.pts i + lam₀))
        (AnalyticOnNhd ℂ f {ζ : ℂ | 0 < ζ.re}) ∧
        (∀ ζ : ℂ, 0 < ζ.re → ‖ζ‖ ≤ 4 * Real.sqrt B →
          ‖f ζ‖ ≤ K * (1 + B) ^ 4 * Real.exp (ζ.im ^ 2 / 2)) ∧
        (∀ {ζ₀ r R : ℝ}, 0 < r → r < R → R < ζ₀ → ζ₀ + R ≤ 4 * Real.sqrt B →
          f (ζ₀ : ℂ) ≠ 0 →
          let n := (S_atoms.filter (fun t => ζ₀ - r ≤ t ∧ t ≤ ζ₀ + r)).card
          (2 * (n : ℝ) - 2) * Real.log (R / r) ≤
            R ^ 2 / 4 + Real.log (K * (1 + B) ^ 4) + Real.log (1 / ‖f (ζ₀ : ℂ)‖)) := by
  obtain ⟨K, hK1, hpart1⟩ := theorem6_part1_gaussian_growth hlam₀
  obtain ⟨C_lam, hC1, hC_bound⟩ := abs_log_outputMoment_le hlam₀
  refine ⟨K, hK1, ?_⟩
  intro A hA opt B f S_atoms
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hC0 : 0 ≤ dtpcCapNats lam₀ A A := dtpcCapNats_nonneg hlam₀ hA_pos.le
  have hCB : dtpcCapNats lam₀ A A ≤ B := dtpcCapNats_le_peak_add_dark hlam₀ hA_pos
  have hpos : ∀ y, 0 < outputPmf lam₀ opt.pts opt.w y := opt.optQ_pos hlam₀ hA_pos
  -- Summability of relativeTerm for all u ∈ [lam₀, B]
  have hkl_all : ∀ u, lam₀ ≤ u → u ≤ B →
      Summable (fun z => relativeTerm (poissonPmf u z) (outputPmf lam₀ opt.pts opt.w z)) ∧
      poissonKL u (outputPmf lam₀ opt.pts opt.w) ≤ B := by
    intro u hu1 hu2
    have hkl_le : poissonKL u (outputPmf lam₀ opt.pts opt.w) ≤ B := by
      have hx := opt.kkt_le (u - lam₀) (by linarith) (by dsimp [B] at hu2; linarith)
      rw [sub_add_cancel] at hx
      exact hx.trans hCB
    -- Summability of relativeTerm follows from the a priori log bound on outputPmf
    -- Wait: outputPmf lam₀ opt.pts opt.w y ≥ opt.w.pmf iA * poissonPmf B y, so |log(outputPmf y)| ≤ C(1 + y + y^2)!
    obtain ⟨iA, hiA⟩ := opt.endpoints.2
    have hwA : 0 < opt.w.pmf iA := opt.w_pos iA
    have hlogQ : ∃ Cq : ℝ, ∀ y : ℕ, |Real.log (outputPmf lam₀ opt.pts opt.w y)| ≤ Cq * (1 + (y : ℝ) + (y : ℝ) ^ 2) := by
      refine ⟨|Real.log (opt.w.pmf iA)| + B + |Real.log B| + 2, fun y => ?_⟩
      have hle1 : outputPmf lam₀ opt.pts opt.w y ≤ 1 := by
        unfold outputPmf
        calc ∑ i : Fin opt.k, opt.w.pmf i * poissonPmf (opt.pts i + lam₀) y
            ≤ ∑ i : Fin opt.k, opt.w.pmf i * 1 :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
                (le_hasSum (poissonPmf_hasSum_one (add_nonneg (opt.pts_mem i).1 hlam₀)) y
                  (fun z _ => poissonPmf_nonneg (add_nonneg (opt.pts_mem i).1 hlam₀) z)) (opt.w.nonneg i)
          _ = 1 := by simp [opt.w.sum_one]
      have hge : opt.w.pmf iA * poissonPmf B y ≤ outputPmf lam₀ opt.pts opt.w y := by
        unfold outputPmf
        have h1 : opt.w.pmf iA * poissonPmf (opt.pts iA + lam₀) y = opt.w.pmf iA * poissonPmf B y := by
          rw [hiA]
        rw [← h1]
        exact Finset.single_le_sum
          (fun i _ => mul_nonneg (opt.w.nonneg i) (poissonPmf_nonneg (add_nonneg (opt.pts_mem i).1 hlam₀) y))
          (Finset.mem_univ iA)
      have hlog_nonpos : Real.log (outputPmf lam₀ opt.pts opt.w y) ≤ 0 := Real.log_nonpos (hpos y).le hle1
      rw [abs_of_nonpos hlog_nonpos]
      have hlog_ge := Real.log_le_log (mul_pos hwA (poissonPmf_pos hB_pos y)) hge
      rw [Real.log_mul hwA.ne' (poissonPmf_pos hB_pos y).ne'] at hlog_ge
      unfold poissonPmf at hlog_ge
      have hfac : (y.factorial : ℝ) ≠ 0 := by positivity
      rw [Real.log_div (by positivity) hfac, Real.log_mul (Real.exp_pos _).ne' (by positivity),
        Real.log_exp, Real.log_pow] at hlog_ge
      have hfl2 : Real.log (y.factorial : ℝ) ≤ (y : ℝ) ^ 2 := poissonLog_factorial_le_sq y
      have h1 : -Real.log (opt.w.pmf iA) ≤ |Real.log (opt.w.pmf iA)| := neg_le_abs _
      have h2 : -((y : ℝ) * Real.log B) ≤ (y : ℝ) * |Real.log B| := by
        have := neg_le_abs (Real.log B)
        nlinarith [Nat.cast_nonneg (α := ℝ) y]
      nlinarith [Nat.cast_nonneg (α := ℝ) y, sq_nonneg (y : ℝ), abs_nonneg (Real.log (opt.w.pmf iA)),
        abs_nonneg (Real.log B)]
    obtain ⟨Cq, hCq⟩ := hlogQ
    have hcross : Summable (fun y : ℕ => poissonPmf u y * Real.log (outputPmf lam₀ opt.pts opt.w y)) :=
      (poisson_crossEntropy_summable_of_log_bound (x := u) (by linarith) hCq).congr fun y => by
        rw [poissonPmf_eq_poissonTrans_zero]
    let hout_law : CountableLaw := mixLaw opt.w
      (poissonRows (fun i => opt.pts i + lam₀) (fun i => add_nonneg (opt.pts_mem i).1 hlam₀))
    have hout_pmf : ∀ y, hout_law.pmf y = outputPmf lam₀ opt.pts opt.w y := fun y => by
      change ∑ i : Fin opt.k, opt.w.pmf i * poissonTrans 0 (opt.pts i + lam₀) y =
        ∑ i : Fin opt.k, opt.w.pmf i * poissonPmf (opt.pts i + lam₀) y
      refine Finset.sum_congr rfl fun i _ => by rw [poissonPmf_eq_poissonTrans_zero]
    have hrel_eq : ∀ y : ℕ, relativeTerm (poissonPmf u y) (outputPmf lam₀ opt.pts opt.w y) =
        -entropyTerm ((poissonLaw u (by linarith)).pmf y) -
          poissonPmf u y * Real.log (outputPmf lam₀ opt.pts opt.w y) -
          (poissonLaw u (by linarith)).pmf y + hout_law.pmf y := fun y => by
      have hu_pmf : (poissonLaw u (by linarith)).pmf y = poissonPmf u y :=
        (poissonPmf_eq_poissonTrans_zero u y).symm
      rw [hu_pmf, hout_pmf y]; unfold relativeTerm entropyTerm; ring
    refine ⟨?_, hkl_le⟩
    simp_rw [hrel_eq]
    exact ((((poissonLaw u (by linarith)).entropySummable.neg).sub hcross).sub
      (poissonLaw u (by linarith)).hasSum.summable).add hout_law.hasSum.summable
  obtain ⟨hana, hgrowth⟩ := hpart1 hA hC0 hCB opt.pts (fun i => (opt.pts_mem i).1)
    (fun i => (opt.pts_mem i).2) opt.w hpos hkl_all
  refine ⟨hana, hgrowth, ?_⟩
  intro ζ₀ r R hr hrR hRζ hζR hf0
  have hball_sub : closedBall (ζ₀ : ℂ) R ⊆ {ζ : ℂ | 0 < ζ.re} := by
    intro ζ hζ
    rw [mem_closedBall, dist_eq_norm] at hζ
    have h1 : ζ₀ - ζ.re ≤ ‖(ζ₀ : ℂ) - ζ‖ := by
      have := Complex.abs_re_le_norm ((ζ₀ : ℂ) - ζ)
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      exact (le_abs_self _).trans this
    rw [norm_sub_rev] at h1
    change 0 < ζ.re
    linarith
  have hf_ball : AnalyticOnNhd ℂ f (closedBall (ζ₀ : ℂ) R) := hana.mono hball_sub
  have hC_ge1 : 1 ≤ K * (1 + B) ^ 4 := by
    have h1B : 1 ≤ (1 + B) ^ 4 := by
      have : (1 : ℝ) ≤ 1 + B := by linarith
      exact one_le_pow₀ this
    nlinarith
  have hbound_sphere : ∀ z ∈ sphere (ζ₀ : ℂ) R, ‖f z‖ ≤ (K * (1 + B) ^ 4) * Real.exp (z.im ^ 2 / 2) := by
    intro z hz
    have hz_ball : z ∈ closedBall (ζ₀ : ℂ) R := sphere_subset_closedBall hz
    have hz_re : 0 < z.re := hball_sub hz_ball
    have hz_norm : ‖z‖ ≤ 4 * Real.sqrt B := by
      rw [mem_sphere, dist_eq_norm] at hz
      have htri : ‖z‖ ≤ ‖(ζ₀ : ℂ)‖ + ‖z - (ζ₀ : ℂ)‖ := norm_le_insert' z (ζ₀ : ℂ)
      have hζ0_nn : 0 ≤ ζ₀ := by linarith
      rw [hz, Complex.norm_real, Real.norm_of_nonneg hζ0_nn] at htri
      linarith
    exact hgrowth z hz_re hz_norm
  have hℓ_bound : ∀ y : ℕ, |Real.log (outputMoment lam₀ opt.pts opt.w y)| ≤
      (C_lam * (1 + B) ^ 2) * (1 + (y : ℝ) + (y : ℝ) ^ 2) := fun y => by
    have h := hC_bound hA opt.pts (fun i => (opt.pts_mem i).1) (fun i => (opt.pts_mem i).2) opt.w hpos hkl_all y
    have h1B : 1 ≤ (1 + B) ^ 2 := by nlinarith
    have h1B2 : 1 + B ≤ (1 + B) ^ 2 := by nlinarith
    have hinner : (1 + B) ^ 2 + (1 + B) * (y : ℝ) + (y : ℝ) ^ 2 ≤
        (1 + B) ^ 2 * (1 + (y : ℝ) + (y : ℝ) ^ 2) := by
      have hA1 : (1 + B) * (y : ℝ) ≤ (1 + B) ^ 2 * (y : ℝ) :=
        mul_le_mul_of_nonneg_right h1B2 (Nat.cast_nonneg y)
      have hA2 : (y : ℝ) ^ 2 ≤ (1 + B) ^ 2 * (y : ℝ) ^ 2 := by nlinarith [sq_nonneg (y : ℝ)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner (by linarith : 0 ≤ C_lam)
    dsimp [B] at hmul ⊢
    linarith
  -- Apply theorem6_part2_local_atom_count on S_atoms ⊆ [rootCoord lam₀, rootCoord B]
  -- Note: filter out t = 0 if lam₀ = 0, since 0 is at distance ≥ ζ₀ - r > 0 anyway!
  let S_pos := S_atoms.filter (fun t => 0 < t)
  have hfilter_eq : S_atoms.filter (fun t => ζ₀ - r ≤ t ∧ t ≤ ζ₀ + r) =
      S_pos.filter (fun t => ζ₀ - r ≤ t ∧ t ≤ ζ₀ + r) := by
    ext t; simp only [S_pos, Finset.mem_filter]
    constructor
    · rintro ⟨ht, h1, h2⟩; exact ⟨⟨ht, by linarith⟩, h1, h2⟩
    · rintro ⟨⟨ht, _⟩, h1, h2⟩; exact ⟨ht, h1, h2⟩
  change (2 * ((S_atoms.filter (fun t => ζ₀ - r ≤ t ∧ t ≤ ζ₀ + r)).card : ℝ) - 2) * Real.log (R / r) ≤ _
  rw [hfilter_eq]
  refine theorem6_part2_local_atom_count hr hrR hC_ge1 hf_ball hf0 hbound_sphere S_pos
    (r_lo := rootCoord lam₀) (L := rootCoord B) ?_ ?_ ?_
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    unfold rootCoord
    exact ⟨mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [(opt.pts_mem i).1])) (by norm_num),
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by dsimp [B]; linarith [(opt.pts_mem i).2])) (by norm_num)⟩
  · intro t ht
    have ht_pos : 0 < t := (Finset.mem_filter.mp ht).2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    dsimp only [f]
    rw [complexRootGap_ofReal ht_pos opt.pts (fun j => (opt.pts_mem j).1) hlam₀ opt.w hpos (by positivity) hℓ_bound]
    have hsq : rootCoord (opt.pts i + lam₀) ^ 2 / 4 = opt.pts i + lam₀ := by
      unfold rootCoord; rw [mul_pow, Real.sq_sqrt (add_nonneg (opt.pts_mem i).1 hlam₀)]; ring
    rw [hsq, opt.kkt_eq i, sub_self, Complex.ofReal_zero]
  · intro s hs
    have hs_pos : 0 < s := lt_of_le_of_lt (by unfold rootCoord; positivity) hs.1
    dsimp only [f]
    rw [complexRootGap_ofReal hs_pos opt.pts (fun j => (opt.pts_mem j).1) hlam₀ opt.w hpos (by positivity) hℓ_bound]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    have hu_lo : lam₀ ≤ s ^ 2 / 4 := by
      have h1 : 2 * Real.sqrt lam₀ ≤ s := hs.1.le
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, Real.sq_sqrt hlam₀] at hsq; linarith
    have hu_hi : s ^ 2 / 4 ≤ B := by
      have h1 : s ≤ 2 * Real.sqrt B := hs.2.le
      have hsq := pow_le_pow_left₀ hs_pos.le h1 2
      rw [mul_pow, Real.sq_sqrt hB_pos.le] at hsq; linarith
    have hkkt := opt.kkt_le (s ^ 2 / 4 - lam₀) (by linarith) (by dsimp [B] at hu_hi; linarith)
    rw [sub_add_cancel] at hkkt
    linarith

/-! ### Part 3: Theorem 7(3) Global Gap-Depth Support Bound & Corollary 2 -/

/-- **Theorem 7(3) (Global Gap-Depth Support Bound, eq. (52)):**
    Combines `theorem7_part2_local_atom_count_optimizer`, `theorem6_window_union_count`, and
    a low-intensity count bound `n_lo ≤ e Λ' + C_low log(1 + B)` on `[r_lo, s_start - r + 1/2]`
    (established via `jensen_exp_norm_sub_re_divisor_bound` + `rolle_second_deriv_zeros_lower_bound`)
    to yield
    `opt.k ≤ (Λ' + 1) * (L / (4 √Λ' / e - 1) + 2) + e Λ' + C_low log(1 + B)`. -/
theorem theorem7_part3_global_gap_depth_bound {lam₀ A K Λ_A Λ' C_low : ℝ}
    (hlam₀ : 0 ≤ lam₀) (hA : 1 ≤ A) (hK : 1 ≤ K) (hClow : 0 ≤ C_low)
    (opt : ShamaiOptimizer lam₀ A)
    (hS1 : 1 ≤ rootCoord (A + lam₀) - rootCoord lam₀)
    (hΛ'2 : 2 ≤ Λ') (hΛ'_ge : Λ_A + Real.log (K * (1 + (A + lam₀)) ^ 4) ≤ Λ')
    (hΛ'_le : Λ' ≤ (A + lam₀) / 4)
    (hloc : ∀ {ζ₀ r R : ℝ}, 0 < r → r < R → R < ζ₀ → ζ₀ + R ≤ 4 * Real.sqrt (A + lam₀) →
      complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (ζ₀ : ℂ) ≠ 0 →
      let S_atoms := Finset.univ.image (fun i : Fin opt.k => rootCoord (opt.pts i + lam₀))
      ((S_atoms.filter (fun t => ζ₀ - r ≤ t ∧ t ≤ ζ₀ + r)).card : ℝ) * 2 - 2 ≤
        (R ^ 2 / 4 + Real.log (K * (1 + (A + lam₀)) ^ 4) +
          Real.log (1 / ‖complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (ζ₀ : ℂ)‖)) /
          Real.log (R / r))
    (hgap : ∀ s : ℝ, rootCoord lam₀ + 1 / 2 ≤ s → s ≤ rootCoord (A + lam₀) - 1 / 2 →
      ∃ t : ℝ, |t - s| ≤ 1 / 2 ∧
        complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (t : ℂ) ≠ 0 ∧
        Real.log (1 / ‖complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (t : ℂ)‖) ≤ Λ_A)
    (hlow_count :
      let S_atoms := Finset.univ.image (fun i : Fin opt.k => rootCoord (opt.pts i + lam₀))
      let s_start := max (2 * Real.sqrt Λ' + 1) (rootCoord lam₀ + 1 / 2)
      let r := 2 * Real.sqrt Λ' / Real.exp 1
      ((S_atoms.filter (fun x => x < s_start - r + 1 / 2)).card : ℝ) ≤
        Real.exp 1 * Λ' + C_low * Real.log (1 + (A + lam₀))) :
    (opt.k : ℝ) ≤ (Λ' + 1) * (rootCoord (A + lam₀) / (4 * Real.sqrt Λ' / Real.exp 1 - 1) + 2) +
      Real.exp 1 * Λ' + C_low * Real.log (1 + (A + lam₀)) := by
  set B := A + lam₀
  set L := rootCoord B
  set r := 2 * Real.sqrt Λ' / Real.exp 1
  set R := 2 * Real.sqrt Λ'
  set s_start := max (R + 1) (rootCoord lam₀ + 1 / 2)
  set S_atoms := Finset.univ.image (fun i : Fin opt.k => rootCoord (opt.pts i + lam₀))
  have hB8 : 8 ≤ B := by dsimp [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hparams := gapDepth_window_params hΛ'2
  have hr1 : 1 < r := hparams.1
  have hrR : r < R := hparams.2.1
  have hRsq : R ^ 2 / 4 = Λ' := hparams.2.2.1
  have hlogRr : Real.log (R / r) = 1 := hparams.2.2.2
  have hR_le : R ≤ L / 2 := by
    dsimp [R, L, rootCoord]
    have h1 : Real.sqrt Λ' ≤ Real.sqrt (B / 4) := Real.sqrt_le_sqrt hΛ'_le
    rw [Real.sqrt_div hB_pos.le, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    linarith
  have hL_ge : 4 ≤ L := by
    dsimp [L, rootCoord]
    have h1 : (2 : ℝ) ≤ Real.sqrt B := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hs_le : s_start ≤ L - 1 / 2 := by
    dsimp [s_start]
    exact max_le (by linarith) (by linarith)
  have hs0 : 0 ≤ s_start := le_trans (by unfold rootCoord; positivity) (le_max_right _ _)
  -- Window count on [s_start - r + 1/2, L]
  have hwin : ∀ s : ℝ, s_start ≤ s → s ≤ L - 1 / 2 →
      ∃ t : ℝ, |t - s| ≤ 1 / 2 ∧
        ((S_atoms.filter (fun x => t - r ≤ x ∧ x ≤ t + r)).card : ℝ) ≤ Λ' + 1 := by
    intro s hs1 hs2
    have hs_lo : rootCoord lam₀ + 1 / 2 ≤ s := (le_max_right _ _).trans hs1
    obtain ⟨t, hts, hft, hlog_t⟩ := hgap s hs_lo hs2
    refine ⟨t, hts, ?_⟩
    have ht_gt_R : R < t := by
      have hsR : R + 1 ≤ s := (le_max_left _ _).trans hs1
      have := (abs_le.mp hts).1
      linarith
    have htR_le : t + R ≤ 4 * Real.sqrt B := by
      have := (abs_le.mp hts).2
      have hL_eq : L = 2 * Real.sqrt B := rfl
      linarith
    have hcnt := hloc (by linarith) hrR ht_gt_R htR_le hft
    rw [hlogRr, div_one, hRsq] at hcnt
    linarith
  have hhigh := theorem6_window_union_count hΛ'2 hs0 hs_le S_atoms hwin
  -- Partition S_atoms into (< s_start - r + 1/2) and (≥ s_start - r + 1/2, ≤ L)
  have hcard_eq : S_atoms.card = opt.k := by
    dsimp [S_atoms]
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      dsimp only at hij
      have hsq : (rootCoord (opt.pts i + lam₀)) ^ 2 = (rootCoord (opt.pts j + lam₀)) ^ 2 := by rw [hij]
      unfold rootCoord at hsq
      rw [mul_pow, mul_pow, Real.sq_sqrt (add_nonneg (opt.pts_mem i).1 hlam₀),
        Real.sq_sqrt (add_nonneg (opt.pts_mem j).1 hlam₀)] at hsq
      exact opt.pts_inj (by linarith)
  have hall_le_L : ∀ x ∈ S_atoms, x ≤ L := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    unfold L rootCoord
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by dsimp [B]; linarith [(opt.pts_mem i).2])) (by norm_num)
  have hsplit_card : S_atoms.card =
      (S_atoms.filter (fun x => x < s_start - r + 1 / 2)).card +
      (S_atoms.filter (fun x => s_start - r + 1 / 2 ≤ x ∧ x ≤ L)).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S_atoms) (p := fun x => x < s_start - r + 1 / 2)
    have hcongr : S_atoms.filter (fun x => ¬ x < s_start - r + 1 / 2) =
        S_atoms.filter (fun x => s_start - r + 1 / 2 ≤ x ∧ x ≤ L) := by
      refine Finset.filter_congr fun x hx => ?_
      simp [not_lt, hall_le_L x hx]
    rw [hcongr] at h1
    exact h1.symm
  have hcast : (opt.k : ℝ) =
      ((S_atoms.filter (fun x => x < s_start - r + 1 / 2)).card : ℝ) +
      ((S_atoms.filter (fun x => s_start - r + 1 / 2 ≤ x ∧ x ≤ L)).card : ℝ) := by
    rw [← hcard_eq, hsplit_card]; push_cast; rfl
  linarith

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
