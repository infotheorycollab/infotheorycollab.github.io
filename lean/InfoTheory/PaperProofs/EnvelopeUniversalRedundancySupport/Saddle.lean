import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! The one-dimensional minimization for the regret of a power law. -/

open Filter Topology

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

/-- The regret potential of a power law with regret constant `A` and index `β`. -/
noncomputable def powerPotential (A β n t : ℝ) : ℝ := A * t ^ β + (t - n + n * Real.log (n / t))

/-- The saddle point minimizes the potential. -/
theorem powerPotential_saddle_le {A β n t s : ℝ} (hA : 0 ≤ A) (hn : 0 < n)
    (hs : 0 < s) (hsn : s + β * A * s ^ β = n) (ht : 0 < t) :
    powerPotential A β n s ≤ powerPotential A β n t := by
  unfold powerPotential
  set y := t / s with hy
  have hy0 : 0 < y := by positivity
  have hty : t = s * y := by rw [hy]; field_simp
  have hyb : 0 < y ^ β := by positivity
  have e1 : t ^ β = s ^ β * y ^ β := by rw [hty, Real.mul_rpow hs.le hy0.le]
  have e2 : Real.log (n / t) = Real.log (n / s) - Real.log y := by
    rw [Real.log_div hn.ne' ht.ne', Real.log_div hn.ne' hs.ne', hty, Real.log_mul hs.ne' hy0.ne']
    ring
  have l1 : β * Real.log y ≤ y ^ β - 1 := by
    rw [← Real.log_rpow hy0]; exact Real.log_le_sub_one_of_pos hyb
  have l2 := Real.log_le_sub_one_of_pos hy0
  have m1 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ A * s ^ β by positivity)
  have m2 := mul_le_mul_of_nonneg_left l2 hs.le
  have e3 : n * Real.log y = s * Real.log y + A * s ^ β * (β * Real.log y) := by
    rw [← hsn]; ring
  rw [e1, e2, mul_sub, e3, hty]
  linarith

theorem log_taylor {u : ℝ} (hu : 0 ≤ u) (hu2 : u ≤ 1 / 2) :
    |-Real.log (1 - u) - u - u ^ 2 / 2| ≤ 2 * u ^ 3 ∧ -Real.log (1 - u) ≤ u + 2 * u ^ 2 := by
  have habs : |u| = u := abs_of_nonneg hu
  have h2 := Real.abs_log_sub_add_sum_range_le (x := u) (by rw [habs]; linarith) 2
  have h1 := Real.abs_log_sub_add_sum_range_le (x := u) (by rw [habs]; linarith) 1
  rw [habs] at h1 h2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h1 h2
  norm_num at h1 h2
  have b2 : u ^ 3 / (1 - u) ≤ 2 * u ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hu 3]
  have b1 : u ^ 2 / (1 - u) ≤ 2 * u ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hu 2]
  refine ⟨?_, ?_⟩
  · rw [← abs_neg]
    refine le_trans (le_of_eq ?_) (h2.trans b2)
    congr 1
    ring
  · linarith [(abs_le.mp (h1.trans b1)).1]

/-- Second-order expansion of the minimum. -/
theorem powerPotential_expansion {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : ℝ, 0 < s → s + β * A * s ^ β = n →
      |powerPotential A β n s - (A * (n : ℝ) ^ β - (β * A) ^ 2 / 2 * (n : ℝ) ^ (2 * β - 1))| ≤
        K * (n : ℝ) ^ (3 * β - 2) := by
  have hlim : Tendsto (fun n : ℕ => β * A * (n : ℝ) ^ (β - 1)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (sub_pos.mpr hβ1)).comp
      tendsto_natCast_atTop_atTop).const_mul (β * A)
    simpa only [Function.comp_def, neg_sub, mul_zero] using this
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hlim.eventually (ge_mem_nhds
    (show (0 : ℝ) < 1 / 2 by norm_num))).and (eventually_ge_atTop 1))
  refine ⟨4 * A * β * (β * A) ^ 2 + 4 * (β * A) ^ 3, N, fun n hn s hs hsn => ?_⟩
  obtain ⟨hε2, hn1⟩ := hN n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set ε : ℝ := β * A * (n : ℝ) ^ (β - 1) with hε
  have hε0 : 0 ≤ ε := by positivity
  -- powers of `n`
  have p1 : (n : ℝ) * (n : ℝ) ^ (β - 1) = (n : ℝ) ^ β := by
    rw [Real.rpow_sub hn0, Real.rpow_one]; field_simp
  have p2 : (n : ℝ) * ((n : ℝ) ^ (β - 1)) ^ 2 = (n : ℝ) ^ (2 * β - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]; congr 1; push_cast; ring
  have p3 : (n : ℝ) * ((n : ℝ) ^ (β - 1)) ^ 3 = (n : ℝ) ^ (3 * β - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]; congr 1; push_cast; ring
  have q1 : β * A * (n : ℝ) ^ β = n * ε := by rw [← p1, hε]; ring
  have q2 : (β * A) ^ 2 * (n : ℝ) ^ (2 * β - 1) = n * ε ^ 2 := by rw [← p2, hε]; ring
  have q3 : (β * A) ^ 3 * (n : ℝ) ^ (3 * β - 2) = n * ε ^ 3 := by rw [← p3, hε]; ring
  have q4 : A * β * (β * A) ^ 2 * (n : ℝ) ^ (3 * β - 2) = n * ε ^ 3 := by rw [← q3]; ring
  have hKn : (4 * A * β * (β * A) ^ 2 + 4 * (β * A) ^ 3) * (n : ℝ) ^ (3 * β - 2) =
      8 * (n * ε ^ 3) := by
    have : (4 * A * β * (β * A) ^ 2 + 4 * (β * A) ^ 3) * (n : ℝ) ^ (3 * β - 2) =
      4 * (A * β * (β * A) ^ 2 * (n : ℝ) ^ (3 * β - 2)) +
        4 * ((β * A) ^ 3 * (n : ℝ) ^ (3 * β - 2)) := by ring
    rw [this, q3, q4]; ring
  rw [hKn]
  have hε3 : 0 ≤ n * ε ^ 3 := by positivity
  -- the potential in the variable `u = (n - t) / n`
  have hpot (u : ℝ) (hu1 : u < 1) : powerPotential A β n (n * (1 - u)) =
      A * (n : ℝ) ^ β * (1 - u) ^ β + n * (-Real.log (1 - u) - u) := by
    have h1 : 0 < 1 - u := by linarith
    unfold powerPotential
    rw [Real.mul_rpow hn0.le h1.le]
    have : (n : ℝ) / (n * (1 - u)) = (1 - u)⁻¹ := by field_simp
    rw [this, Real.log_inv]
    ring
  have hAn : 0 ≤ A * (n : ℝ) ^ β := by positivity
  -- the saddle in this variable
  have hsle : s ≤ n := by
    have : 0 ≤ β * A * s ^ β := by positivity
    linarith
  set u : ℝ := (n - s) / n with hu
  have hun : (n : ℝ) * u = β * A * s ^ β := by rw [hu]; field_simp; linarith
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hn0.le
  have huε : u ≤ ε := by
    have h1 : s ^ β ≤ (n : ℝ) ^ β := Real.rpow_le_rpow hs.le hsle hβ.le
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ β * A by positivity)
    rw [← hun, q1] at h2
    exact le_of_mul_le_mul_left h2 hn0
  have hsu : s = n * (1 - u) := by rw [hu]; field_simp; ring
  have hlow : A * (n : ℝ) ^ β - (β * A) ^ 2 / 2 * (n : ℝ) ^ (2 * β - 1) - 8 * (n * ε ^ 3) ≤
      powerPotential A β n s := by
    rw [hsu, hpot u (by linarith)]
    obtain ⟨t1, t2⟩ := log_taylor hu0 (huε.trans hε2)
    have h1u : 0 < 1 - u := by linarith
    have r1 : 1 - β * (u + 2 * u ^ 2) ≤ (1 - u) ^ β := by
      rw [Real.rpow_def_of_pos h1u]
      have := Real.add_one_le_exp (Real.log (1 - u) * β)
      nlinarith
    have r2 := mul_le_mul_of_nonneg_left r1 hAn
    have r3 := mul_le_mul_of_nonneg_left (abs_le.mp t1).1 hn0.le
    have u3 : n * u ^ 3 ≤ n * ε ^ 3 := by gcongr
    have u2 : n * ε * u ^ 2 ≤ n * ε * ε ^ 2 := by gcongr
    have sq : 0 ≤ n * (u - ε) ^ 2 := by positivity
    have e1 : A * (n : ℝ) ^ β * (1 - β * (u + 2 * u ^ 2)) =
        A * (n : ℝ) ^ β - n * ε * u - 2 * (n * ε * u ^ 2) := by
      rw [← q1]; ring
    rw [e1] at r2
    have e2 : (β * A) ^ 2 / 2 * (n : ℝ) ^ (2 * β - 1) = n * ε ^ 2 / 2 := by rw [← q2]; ring
    rw [e2]
    nlinarith
  have hupp : powerPotential A β n s ≤
      A * (n : ℝ) ^ β - (β * A) ^ 2 / 2 * (n : ℝ) ^ (2 * β - 1) + 8 * (n * ε ^ 3) := by
    have h1ε : 0 < 1 - ε := by linarith
    refine (powerPotential_saddle_le hA hn0 hs hsn (t := n * (1 - ε)) (by positivity)).trans ?_
    rw [hpot ε (by linarith)]
    obtain ⟨t1, -⟩ := log_taylor hε0 hε2
    have r1 : (1 - ε) ^ β ≤ 1 - β * ε := by
      have := rpow_one_add_le_one_add_mul_self (s := -ε) (by linarith) hβ.le hβ1.le
      calc _ = (1 + -ε) ^ β := by ring_nf
        _ ≤ _ := this
        _ = _ := by ring
    have r2 := mul_le_mul_of_nonneg_left r1 hAn
    have r3 := mul_le_mul_of_nonneg_left (abs_le.mp t1).2 hn0.le
    have e1 : A * (n : ℝ) ^ β * (1 - β * ε) = A * (n : ℝ) ^ β - n * ε ^ 2 := by
      have : A * (n : ℝ) ^ β * (1 - β * ε) = A * (n : ℝ) ^ β - β * A * (n : ℝ) ^ β * ε := by ring
      rw [this, q1]; ring
    rw [e1] at r2
    have e2 : (β * A) ^ 2 / 2 * (n : ℝ) ^ (2 * β - 1) = n * ε ^ 2 / 2 := by rw [← q2]; ring
    rw [e2]
    nlinarith
  rw [abs_le]
  constructor <;> linarith

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
