import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.Filter.AtTopBot.Basic

/-! The sub-root regime `k = ⌊n^{1/2-ε}⌋`, `a = ln(n/k²)`, `b = log₂(n/k²)`. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Real Filter
open scoped Topology

/-- The planted clique size `k = ⌊n^{1/2-ε}⌋`. -/
noncomputable def kSeq (ε : ℝ) (n : ℕ) : ℕ := ⌊(n:ℝ) ^ (1/2 - ε)⌋₊

/-- `b = log₂(n/k²)`. -/
noncomputable def bSeq (ε : ℝ) (n : ℕ) : ℝ := logb 2 ((n:ℝ) / (kSeq ε n : ℝ)^2)

variable {ε : ℝ}

theorem kSeq_le (hε : 0 < ε) (hε' : ε < 1/2) (n : ℕ) : kSeq ε n ≤ n := by
  unfold kSeq
  apply Nat.floor_le_of_le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow (by linarith : (1/2 - ε) ≠ 0)]
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    calc (n:ℝ) ^ (1/2 - ε) ≤ (n:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = n := Real.rpow_one _

theorem kSeq_pos (hε' : ε < 1/2) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ kSeq ε n := by
  unfold kSeq
  rw [Nat.one_le_floor_iff]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact Real.one_le_rpow h1 (by linarith)

theorem kSeq_le_rpow (hε' : ε < 1/2) (n : ℕ) : (kSeq ε n : ℝ) ≤ (n:ℝ) ^ (1/2 - ε) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem kSeq_ge_half (hε' : ε < 1/2) {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ) ^ (1/2 - ε) / 2 ≤ (kSeq ε n : ℝ) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 ≤ (n:ℝ) ^ (1/2 - ε) := Real.one_le_rpow h1 (by linarith)
  have := Nat.lt_floor_add_one ((n:ℝ) ^ (1/2 - ε))
  have hk : (1:ℝ) ≤ kSeq ε n := by exact_mod_cast kSeq_pos hε' hn
  unfold kSeq at hk ⊢
  linarith

theorem ratio_pos (hε' : ε < 1/2) {n : ℕ} (hn : 1 ≤ n) : 0 < (n:ℝ) / (kSeq ε n : ℝ)^2 := by
  have hk : (1:ℝ) ≤ kSeq ε n := by exact_mod_cast kSeq_pos hε' hn
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  positivity

theorem two_rpow_bSeq (hε' : ε < 1/2) {n : ℕ} (hn : 1 ≤ n) :
    (2:ℝ) ^ bSeq ε n = (n:ℝ) / (kSeq ε n : ℝ)^2 :=
  Real.rpow_logb (by norm_num) (by norm_num) (ratio_pos hε' hn)

theorem ratio_ge (hε : 0 < ε) (hε' : ε < 1/2) {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ) ^ (2*ε) ≤ (n:ℝ) / (kSeq ε n : ℝ)^2 := by
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have hk : (1:ℝ) ≤ kSeq ε n := by exact_mod_cast kSeq_pos hε' hn
  have hk2 : (kSeq ε n : ℝ)^2 ≤ (n:ℝ) ^ (1 - 2*ε) := by
    calc (kSeq ε n : ℝ)^2 ≤ ((n:ℝ) ^ (1/2 - ε))^2 :=
          pow_le_pow_left₀ (by positivity) (kSeq_le_rpow hε' n) 2
      _ = (n:ℝ) ^ (1 - 2*ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le]; norm_num; ring_nf
  rw [le_div_iff₀ (by positivity)]
  calc (n:ℝ) ^ (2*ε) * (kSeq ε n : ℝ)^2 ≤ (n:ℝ) ^ (2*ε) * (n:ℝ) ^ (1 - 2*ε) :=
        mul_le_mul_of_nonneg_left hk2 (by positivity)
    _ = n := by rw [← Real.rpow_add h1]; norm_num

theorem bSeq_tendsto (hε : 0 < ε) (hε' : ε < 1/2) : Tendsto (bSeq ε) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => logb 2 ((n:ℝ) ^ (2*ε))) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ) ^ (2*ε)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    exact (Real.tendsto_logb_atTop (by norm_num)).comp h1
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (ratio_ge hε hε' hn)

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
