import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTDePoissonEnvelope
import InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeakSupport.ConditionalEntropy
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackCanonicalMeans
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackIncrementTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Quantitative comparison of the actual finite-count means with their
canonical Poisson transforms, including the normalized vanishing error. -/

noncomputable section

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak
open InfoTheory.Problems.PoissonChannelDiscreteCapacity

private theorem log_count_sum_le (m n : ℕ) :
    Real.log ((m : ℝ) + (n : ℝ) + 2) ≤
      Real.log (2 * (m : ℝ) + 2) + |(n : ℝ) - (m : ℝ)| / (2 * (m : ℝ) + 2) := by
  let b := 2 * (m : ℝ) + 2
  let d := |(n : ℝ) - (m : ℝ)|
  have hb : 0 < b := by dsimp [b]; positivity
  have hd : 0 ≤ d := abs_nonneg _
  have hArg : (m : ℝ) + (n : ℝ) + 2 ≤ b + d := by
    dsimp only [b, d]
    linarith [le_abs_self ((n : ℝ) - (m : ℝ))]
  have hId : b + d = b * (1 + d / b) := by field_simp
  change _ ≤ Real.log b + d / b
  calc
    _ ≤ Real.log (b + d) := Real.log_le_log (by positivity) hArg
    _ = Real.log b + Real.log (1 + d / b) := by
      rw [hId, Real.log_mul hb.ne' (by positivity)]
    _ ≤ _ := add_le_add le_rfl (by
      have h := Real.log_le_sub_one_of_pos (show 0 < 1 + d / b by positivity)
      linarith)

/-- The logarithmic count modulus gives a square-root times logarithm
bound on replacing a Poisson count by its integral mean. -/
theorem fixedCount_poissonMean_sub_le (D : ℕ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hStep : ∀ n, |D (n + 1) - D n| ≤ L * Real.log ((n : ℝ) + 2)) (m : ℕ) :
    |Real.exp (-(m : ℝ)) * (∑' n : ℕ, D n * (m : ℝ) ^ n / (n.factorial : ℝ)) - D m| ≤
      L * (Real.sqrt ((m : ℝ) + 1) * Real.log (2 * (m : ℝ) + 2) + 1) := by
  let b : ℝ := 2 * (m : ℝ) + 2
  let r : ℝ := Real.sqrt ((m : ℝ) + 1)
  let p := poissonTrans 0 (m : ℝ)
  let d (n : ℕ) := (n : ℝ) - (m : ℝ)
  let c : ℝ := L * Real.log b / (2 * r)
  let e : ℝ := L / b
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : 1 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg hL (Real.log_nonneg hb1)) (by positivity)
  have he : 0 ≤ e := div_nonneg hL hb.le
  have hp (n : ℕ) : 0 ≤ p n := poisson_nonneg (Nat.cast_nonneg m) n
  have hpOne : HasSum p 1 := poisson_hasSum_one (Nat.cast_nonneg m)
  have hpVar : HasSum (fun n => p n * d n ^ 2) (m : ℝ) := poisson_hasSum_variance (Nat.cast_nonneg m)
  let B (n : ℕ) := (c + e) * (p n * d n ^ 2) + (c * r ^ 2) * p n
  have hB : HasSum B ((c + e) * (m : ℝ) + c * r ^ 2) := by
    simpa only [B, mul_one] using (hpVar.mul_left (c + e)).add (hpOne.mul_left (c * r ^ 2))
  have hPoint (n : ℕ) : |p n * (D n - D m)| ≤ B n := by
    have hSq : |d n| * (2 * r) ≤ d n ^ 2 + r ^ 2 := by
      nlinarith [sq_nonneg (|d n| - r), sq_abs (d n)]
    have hDiff : |d n| ≤ (d n ^ 2 + r ^ 2) / (2 * r) :=
      (le_div_iff₀ (by positivity)).2 hSq
    have hTerm : L * Real.log b * |d n| ≤ c * (d n ^ 2 + r ^ 2) := by
      calc
        _ ≤ L * Real.log b * ((d n ^ 2 + r ^ 2) / (2 * r)) :=
          mul_le_mul_of_nonneg_left hDiff (mul_nonneg hL (Real.log_nonneg hb1))
        _ = _ := by dsimp [c]; ring
    have hMod := abs_difference_of_log_increments D hL hStep m n
    have hMod' : |D n - D m| ≤ c * (d n ^ 2 + r ^ 2) + e * d n ^ 2 := by
      calc
        _ ≤ L * |d n| * (Real.log b + |d n| / b) :=
          hMod.trans (mul_le_mul_of_nonneg_left (log_count_sum_le m n) (by positivity))
        _ = L * Real.log b * |d n| + e * d n ^ 2 := by
          dsimp only [e]
          have hEq := sq_abs (d n)
          calc
            _ = L * Real.log b * |d n| + (L / b) * |d n| ^ 2 := by ring
            _ = _ := by rw [hEq]
        _ ≤ _ := add_le_add hTerm le_rfl
    rw [abs_mul, abs_of_nonneg (hp n)]
    exact (mul_le_mul_of_nonneg_left hMod' (hp n)).trans_eq (by dsimp [B]; ring)
  have hAbs : Summable (fun n => |p n * (D n - D m)|) :=
    hB.summable.of_nonneg_of_le (fun _ => abs_nonneg _) hPoint
  have hDiff : Summable (fun n => p n * (D n - D m)) :=
    Summable.of_norm_bounded hB.summable (by simpa only [Real.norm_eq_abs] using hPoint)
  have hW : Summable (fun n => p n * D n) := by
    refine (hDiff.add (hpOne.summable.mul_right (D m))).congr fun n => ?_
    ring
  have hRew : (∑' n, p n * (D n - D m)) = (∑' n, p n * D n) - D m := by
    simp_rw [mul_sub]
    rw [hW.tsum_sub (hpOne.summable.mul_right (D m)), tsum_mul_right, hpOne.tsum_eq, one_mul]
  have hPoisson : (∑' n, p n * D n) =
      Real.exp (-(m : ℝ)) * (∑' n : ℕ, D n * (m : ℝ) ^ n / (n.factorial : ℝ)) := by
    rw [← tsum_mul_left]
    congr 1
    funext n
    dsimp only [p]
    rw [poisson_formula]
    ring
  rw [← hPoisson, ← hRew]
  calc
    _ ≤ ∑' n, |p n * (D n - D m)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (show Summable (fun n => ‖p n * (D n - D m)‖) by simpa only [Real.norm_eq_abs] using hAbs)
    _ ≤ ∑' n, B n := hAbs.tsum_le_tsum hPoint hB.summable
    _ = c * (2 * (m : ℝ) + 1) + e * (m : ℝ) := by rw [hB.tsum_eq, hr2]; ring
    _ ≤ L * Real.log b * r + L := by
      apply add_le_add
      · have hm : 2 * (m : ℝ) + 1 ≤ 2 * r ^ 2 := by rw [hr2]; linarith
        calc
          _ ≤ c * (2 * r ^ 2) := mul_le_mul_of_nonneg_left hm hc
          _ = _ := by dsimp only [c]; field_simp [hr.ne']
      · have hm : (m : ℝ) ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) m]
        calc
          _ ≤ e * b := mul_le_mul_of_nonneg_left hm he
          _ = _ := div_mul_cancel₀ L hb.ne'
    _ = _ := by dsimp only [b, r]; ring

/-- The actual fixed-stack depth is within a square-root times
logarithm bound of its canonical Poissonization. -/
theorem markovStackMeanDepth_depoisson {s : ℕ} (M : PosMarkov s) (i : Fin s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      |canonicalPoissonDepth M i (m : ℝ) - markovStackMeanDepth M i m| ≤
        C * (Real.sqrt ((m : ℝ) + 1) * Real.log (2 * (m : ℝ) + 2) + 1) := by
  obtain ⟨C, hC, hStep⟩ := stackWindowMean_depth_log_increments M i
  refine ⟨C, hC, fun m => ?_⟩
  rw [← markovStackMeanDepth_poisson]
  exact fixedCount_poissonMean_sub_le _ hC (by simpa only [stackWindowMean_depth_eq] using hStep) m

/-- The same comparison applies to the actual terminal-mark mean, whose
increments are bounded by one. -/
theorem markovStackMeanMark_depoisson {s : ℕ} (M : PosMarkov s) (i j : Fin s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      |canonicalPoissonMark M i j (m : ℝ) - markovStackMeanMark M i j m| ≤
        C * (Real.sqrt ((m : ℝ) + 1) * Real.log (2 * (m : ℝ) + 2) + 1) := by
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := 1 / Real.log 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun m => ?_⟩
  rw [← markovStackMeanMark_poisson]
  apply fixedCount_poissonMean_sub_le _ hC _ m
  intro n
  have hStep := stackWindowMean_mark_increment M i j n
  have hBase : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  calc
    _ ≤ 1 := by simpa only [stackWindowMean_mark_eq] using hStep
    _ = C * Real.log 2 := by dsimp [C]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hBase hC

private theorem dstDePoissonEnvelope_normalized :
    Tendsto (fun m : ℕ =>
      (Real.sqrt ((m : ℝ) + 1) * Real.log (2 * (m : ℝ) + 2) + 1) / (m : ℝ))
      atTop (𝓝 0) := by
  let b (m : ℕ) : ℝ := 2 * (m : ℝ) + 2
  have hCast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right _ _ (hCast.const_mul_atTop (by norm_num))
  have hLog : Tendsto (fun m : ℕ => Real.log (b m) / Real.sqrt (b m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ← Real.sqrt_eq_rpow] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp hb)
  have hInv : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hCast
  have hRatio : Tendsto (fun m : ℕ => ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hInv
    simp only [add_zero] at h
    refine h.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun m hm => ?_)
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    simp only [Pi.add_apply]
    rw [add_div, div_self hmR.ne']
  have hProd := ((tendsto_const_nhds (x := Real.sqrt 2)).mul hRatio).mul hLog
  have hTotal := hProd.add hInv
  simp only [mul_one, mul_zero, add_zero] at hTotal
  refine hTotal.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun m hm => ?_)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hB : b m = 2 * ((m : ℝ) + 1) := by dsimp [b]; ring
  have hA : 0 < (m : ℝ) + 1 := by positivity
  have hSqrt : 0 < Real.sqrt (b m) := Real.sqrt_pos.2 (by dsimp [b]; positivity)
  have hRoot : Real.sqrt ((m : ℝ) + 1) * Real.sqrt (b m) =
      Real.sqrt 2 * ((m : ℝ) + 1) := by
    rw [hB, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ = Real.sqrt 2 * (Real.sqrt ((m : ℝ) + 1)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hA.le]
  change (Real.sqrt 2 * (((m : ℝ) + 1) / (m : ℝ))) * (Real.log (b m) / Real.sqrt (b m)) +
    1 / (m : ℝ) = (Real.sqrt ((m : ℝ) + 1) * Real.log (b m) + 1) / (m : ℝ)
  rw [add_div]
  congr 1
  field_simp [hmR.ne', hSqrt.ne']
  rw [← hRoot]
  ring

/-- Any bound of the displayed square-root logarithmic size contributes
zero after normalization by the count. -/
theorem dstDePoissonError_div_tendsto_zero (E : ℕ → ℝ) (C : ℝ)
    (hBound : ∀ m, |E m| ≤
      C * (Real.sqrt ((m : ℝ) + 1) * Real.log (2 * (m : ℝ) + 2) + 1)) :
    Tendsto (fun m : ℕ => E m / (m : ℝ)) atTop (𝓝 0) := by
  have hUB (m : ℕ) : |E m / (m : ℝ)| ≤
      C * ((Real.sqrt ((m : ℝ) + 1) * Real.log (2 * (m : ℝ) + 2) + 1) / (m : ℝ)) := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hBound m) (by positivity)
  have hLim :
      Tendsto (fun m : ℕ => C * ((Real.sqrt ((m : ℝ) + 1) * Real.log (2 * (m : ℝ) + 2) + 1) /
        (m : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul dstDePoissonEnvelope_normalized
  exact squeeze_zero_norm (fun m => by simpa only [Real.norm_eq_abs] using hUB m) hLim

/-- The canonical depth transform and the exact fixed-stack depth
have the same normalized asymptotics. -/
theorem markovStackMeanDepth_depoisson_tendsto {s : ℕ} (M : PosMarkov s) (i : Fin s) :
    Tendsto (fun m : ℕ => (canonicalPoissonDepth M i (m : ℝ) - markovStackMeanDepth M i m) / (m : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := markovStackMeanDepth_depoisson M i
  exact dstDePoissonError_div_tendsto_zero _ C h

/-- The canonical mark transform and the exact fixed-stack mark
have the same normalized asymptotics. -/
theorem markovStackMeanMark_depoisson_tendsto {s : ℕ} (M : PosMarkov s) (i j : Fin s) :
    Tendsto (fun m : ℕ => (canonicalPoissonMark M i j (m : ℝ) - markovStackMeanMark M i j m) / (m : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := markovStackMeanMark_depoisson M i j
  exact dstDePoissonError_div_tendsto_zero _ C h

end InfoTheory.PaperProofs.MarkovLz78Oscillations
