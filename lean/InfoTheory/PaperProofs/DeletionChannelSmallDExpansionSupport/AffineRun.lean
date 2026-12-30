import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FreshRun

/-! The affine renewal perturbation admits a single uniform geometric envelope on a disk of positive radius for any fixed centering constant. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Renewal

def fairRun : RunLaw where
  mass k := (1/2:ℝ)^(k+1)
  nonneg k := by positivity
  total := by
    have h := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)).mul_right (1/2:ℝ)
    norm_num at h
    simpa only [pow_succ] using h

def centered (a : ℝ) (k : ℕ) := (k+1:ℝ) * log (k+1:ℝ) - a*(k+1:ℝ)

def affine (a : ℝ) (t : ℂ) (k : ℕ) := (fairRun.mass k:ℂ)*(1+t*centered a k)

theorem affine_zero (a : ℝ) : Matches (affine a) 0 fairRun := by
  intro k
  simp [affine]

theorem centered_bound (a : ℝ) (k : ℕ) : |centered a k| ≤ (1+|a|)*(k+1:ℝ)^2 := by
  have hp : 1 ≤ (k:ℝ)+1 := by simp
  have hh := log_nonneg hp
  have ht := log_le_sub_one_of_pos (by positivity : (0:ℝ) < k+1)
  have hb : (k+1:ℝ) ≤ (k+1:ℝ)^2 := by nlinarith
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hh,abs_of_pos (by positivity : (0:ℝ) < k+1)]
  nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ k+1),
    mul_le_mul_of_nonneg_left hb (abs_nonneg a)]

theorem polynomial_envelope (m : ℕ) :
    1 + (1/30000:ℝ)^2 * m^2 ≤ (2*ρ)^m := by
  have hh := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/30000) m
  have he := pow_le_pow_left₀ (by positivity) hh 2
  have ht := pow_le_pow_left₀ (by positivity)
    (by norm_num [ρ] : (1+1/30000:ℝ)^2 ≤ 2*ρ) m
  rw [← pow_mul,mul_comm,pow_mul] at ht
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem affine_envelope (a : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ Envelope (affine a) τ ρ := by
  refine ⟨(1/30000:ℝ)^2/(1+|a|),by positivity,rho_pos.le,?_,?_⟩
  · intro k
    unfold affine
    fun_prop
  intro t ht k
  have hh := (lt_div_iff₀ (by positivity : (0:ℝ) < 1+|a|)).mp ht
  have hp : ‖(1:ℂ)+t*centered a k‖ ≤ (2*ρ)^(k+1) := by
    refine (norm_add_le _ _).trans (le_trans ?_ (polynomial_envelope (k+1)))
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    push_cast
    have he := mul_le_mul_of_nonneg_right hh.le (sq_nonneg (k+1:ℝ))
    linarith [mul_le_mul_of_nonneg_left (centered_bound a k) (norm_nonneg t)]
  rw [affine,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (fairRun.nonneg k)]
  refine (mul_le_mul_of_nonneg_left hp (fairRun.nonneg k)).trans_eq ?_
  change (1/2:ℝ)^(k+1)*(2*ρ)^(k+1) = _
  rw [← mul_pow,show (1/2:ℝ)*(2*ρ)=ρ by ring,pow_succ']

open Lean in
run_cmd do
  for nm in #[``affine_zero,``centered_bound,``polynomial_envelope,``affine_envelope] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
