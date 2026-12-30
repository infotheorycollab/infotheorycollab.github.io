import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultipoleOrder
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-! Explicit leaf size and uniform gate bound for the chosen multipole order. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The chosen dyadic leaf width is between the order and twice the order. -/
theorem multipole_leaf_size_bounds {p : ℕ} (hp : 2 ≤ p) :
    let l := max 2 (Nat.clog 2 p)
    p ≤ 2 ^ l ∧ 2 ^ l ≤ 2 * p := by
  dsimp only
  refine ⟨(Nat.le_pow_clog (by decide) p).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)),?_⟩
  rcases le_total 2 (Nat.clog 2 p) with h | h
  · rw [max_eq_right h]
    have hSmall := Nat.pow_pred_clog_lt_self 2 (show 1 < p by omega)
    have he : (Nat.clog 2 p).pred + 1 = Nat.clog 2 p :=
      Nat.succ_pred_eq_of_pos (by omega)
    calc
      _ = 2 ^ (Nat.clog 2 p).pred * 2 := by rw [← pow_succ, he]
      _ ≤ 2 * p := by omega
  · rw [max_eq_left h]
    omega

/-- A uniform circuit prefactor for the two natural logarithms. -/
noncomputable def reedSolomonMultipoleGateConstant : ℝ :=
  27 * (2 / Real.log (5 / 3) + (Real.log 3 / Real.log (5 / 3) + 1) / Real.log 2)

/-- Uniform finite bound in the same two logarithms as the manuscript. -/
theorem reedSolomon_multipole_size_bound {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2 : ℝ))
    {n : ℕ} (hn : n ≤ 27 * (2 : ℕ) ^ m * multipoleOrder m ε) :
    (n : ℝ) ≤ reedSolomonMultipoleGateConstant * (2 : ℝ) ^ m *
      (Real.log (1 / ε) + Real.log (Real.log ((2 : ℝ) ^ m))) := by
  let k := (2 : ℝ) ^ m
  let u := Real.log 2
  let v := Real.log (5 / 3)
  let e := Real.log (1 / ε)
  let g := e + Real.log (Real.log k)
  let ell := e + Real.log (m : ℝ)
  have hu : 0 < u := Real.log_pos (by norm_num)
  have hv : 0 < v := Real.log_pos (by norm_num)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have huHalf : 1 / 2 ≤ u := by
    dsimp [u]
    linarith only [Real.log_two_gt_d9]
  have hLogK : Real.log k = (m : ℝ) * u := by
    exact Real.log_pow 2 m
  have hE : u ≤ e := Real.log_le_log (by norm_num) ((le_div_iff₀ hε.1).mpr (by linarith only [hε.2]))
  have hU : u ≤ g := by
    have hOne : 1 ≤ Real.log k := by
      rw [hLogK]
      calc
        1 = 2 * (1 / 2 : ℝ) := by norm_num
        _ ≤ _ := mul_le_mul hmR huHalf (by norm_num) (by positivity)
    exact hE.trans (le_add_of_nonneg_right (Real.log_nonneg hOne))
  have hOff : -Real.log u ≤ u := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) huHalf
    rw [one_div, Real.log_inv] at h
    linarith only [h, show Real.log 2 = u from rfl]
  have hEll : ell ≤ 2 * g := by
    have h := Real.log_mul (show (m : ℝ) ≠ 0 by linarith only [hmR]) hu.ne'
    unfold ell g
    rw [hLogK,h]
    unfold g at hU
    rw [hLogK,h] at hU
    linarith only [hOff,hU]
  have hp := (multipoleOrder_lt_log_sum (show 1 ≤ m by omega) hε.1 (by linarith only [hε.2])).le
  have hp' : (multipoleOrder m ε : ℝ) ≤ ell / v + (Real.log 3 / v + 1) := by
    have h : (Real.log 3 + Real.log (m : ℝ) + Real.log (1 / ε)) / Real.log (5 / 3) + 1 =
        ell / v + (Real.log 3 / v + 1) := by dsimp [ell,e,v]; ring
    exact hp.trans_eq h
  have hOffset : 0 ≤ Real.log 3 / v + 1 :=
    add_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hv.le) zero_le_one
  have hUpper : (multipoleOrder m ε : ℝ) ≤
      (2 / v + (Real.log 3 / v + 1) / u) * g := by
    calc
      _ ≤ (2 * g) / v + ((Real.log 3 / v + 1) / u) * g :=
        hp'.trans (add_le_add (div_le_div_of_nonneg_right hEll hv.le)
          (by
            calc
              _ = ((Real.log 3 / v + 1) / u) * u := by field_simp [hu.ne']
              _ ≤ _ := mul_le_mul_of_nonneg_left hU (div_nonneg hOffset hu.le)))
      _ = _ := by ring
  have hnR : (n : ℝ) ≤ 27 * k * (multipoleOrder m ε : ℝ) := by
    dsimp [k]
    exact_mod_cast hn
  refine hnR.trans ?_
  dsimp [reedSolomonMultipoleGateConstant]
  change 27 * k * (multipoleOrder m ε : ℝ) ≤
    (27 * (2 / v + (Real.log 3 / v + 1) / u)) * k * g
  rw [show 27 * (2 / v + (Real.log 3 / v + 1) / u) * k * g =
      27 * k * ((2 / v + (Real.log 3 / v + 1) / u) * g) by ring]
  exact mul_le_mul_of_nonneg_left hUpper (by dsimp [k]; positivity)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
