module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Hermite
public import Mathlib.Analysis.SpecialFunctions.Choose

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology Polynomial
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n k m : ℕ}

def centralMass (n : ℕ) := (n.choose (n/2):ℝ) / 2^n
def halfScale (n : ℕ) := √((n:ℝ)+1)*centralMass n
def roundHalf (n : ℕ) := (n+1)/2

theorem center_round (n : ℕ) : centralMass n = centralMass (2*roundHalf n) := by
  rcases Nat.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
  · rw [show 2*roundHalf (m+m) = m+m by unfold roundHalf; omega]
  · unfold centralMass roundHalf
    rw [show (2*m+1)/2 = m by omega,show (2*m+1+1)/2 = m+1 by omega,
      show 2*(m+1) = 2*m+1+1 by omega,show (2*m+1+1)/2 = m+1 by omega,
      Nat.choose_succ_succ',Nat.choose_symm_half,pow_succ]
    push_cast
    ring

theorem half_scale_limit : Tendsto halfScale atTop (𝓝 (√(π/2))⁻¹) := by
  have hu : Tendsto roundHalf atTop atTop := tendsto_atTop.2 fun k =>
    (eventually_ge_atTop (2*k)).mono fun n hn => by unfold roundHalf; omega
  have hr : Tendsto (fun n : ℕ => ((n:ℝ)+1)/(2*roundHalf n+1)) atTop (𝓝 1) := by
    have hl : Tendsto (fun n : ℕ => ((n:ℝ)+1)/(n+2)) atTop (𝓝 1) := by
      have h : Tendsto (fun n : ℕ => (1:ℝ)/(n+2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2) (a := (n:ℝ))) tendsto_natCast_atTop_atTop)
      have hh := h.const_sub 1
      rw [sub_zero] at hh
      exact hh.congr fun n => by field_simp; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
    · intro n
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast (show 2*roundHalf n+1 ≤ n+2 by unfold roundHalf; omega)
    · intro n
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast
        (show n+1 ≤ 2*roundHalf n+1 by unfold roundHalf; omega))
  have h := hr.sqrt.mul (central_limit.comp hu)
  rw [sqrt_one,one_mul] at h
  apply h.congr
  intro n
  dsimp only [Function.comp_apply,halfScale]
  rw [center_round n,sqrt_div (by positivity)]
  unfold scaled centralMass
  rw [show 2*roundHalf n/2 = roundHalf n by omega]
  field_simp

theorem central_vanish : Tendsto centralMass atTop (𝓝 0) := by
  have hh := half_scale_limit.div_atTop (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1) (a := (n:ℝ))) tendsto_natCast_atTop_atTop))
  exact hh.congr fun n => by simp only [halfScale,Function.comp_apply]; field_simp

theorem choose_asymptotic (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k:ℝ) / (n:ℝ)^k) atTop (𝓝 (k.factorial:ℝ)⁻¹) := by
  have ht : ∀ᶠ n : ℕ in atTop, (n:ℝ)^k / k.factorial ≠ 0 :=
    (eventually_gt_atTop 0).mono fun n hn => by positivity
  have h := (Asymptotics.isEquivalent_iff_tendsto_one ht).mp (isEquivalent_choose k)
  have hh := h.div_const (k.factorial:ℝ)
  rw [one_div] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  field_simp

def centralRatio (n h : ℕ) := ((n/2).choose h:ℝ)^2 / (n.choose (2*h):ℝ)
def limitingRatio (h : ℕ) := (((1/2:ℝ)^h)*(h.factorial:ℝ)⁻¹)^2 / ((2*h).factorial:ℝ)⁻¹

theorem ratio_limit (h : ℕ) : Tendsto (fun n => centralRatio n h) atTop (𝓝 (limitingRatio h)) := by
  have ht : Tendsto (fun n : ℕ => n/2) atTop atTop := tendsto_atTop.2 fun k =>
    (eventually_ge_atTop (2*k)).mono fun n hn => by omega
  have he : Tendsto (fun n : ℕ => ((n/2:ℕ):ℝ)/n) atTop (𝓝 (1/2)) := by
    have hl := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_sub (1/2)
    rw [sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      field_simp
      linarith [show (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      field_simp
      exact_mod_cast (show n/2*2 ≤ n by omega)
  have hh := (((he.pow h).mul ((choose_asymptotic h).comp ht)).pow 2).div
    (choose_asymptotic (2*h)) (by positivity)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h₀ : 0 < n/2 := by omega
  have h₁ : 0 < n := by omega
  simp only [Function.comp_apply,Pi.div_apply,centralRatio,mul_comm 2 h,pow_mul,div_pow]
  field_simp

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
