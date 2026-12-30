import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainShape

/-! Polynomial perturbations admit a geometric envelope with any prescribed base above one half. This keeps the convergence disk common to all lengths. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Filter
open scoped Topology
variable {h : ℕ → ℝ}

def tiltScore (h : ℕ → ℝ) (z : ℂ) (n : ℕ) :=
  (fairRun.mass n:ℂ)*(1+z*((centered center n:ℂ)+z*(h n:ℂ)))

def Input (h : ℕ → ℝ) (d : ℝ) (X : StationaryLaw) :=
  ∃ p : RunLaw, ∃ μ : ℝ, Matches (tiltScore h) d p ∧ Exponential p ∧ Residual X p μ

theorem center_growth : PolynomialGrowth (centered center) :=
  ⟨2,1+|center|,by positivity,centered_bound center⟩

theorem PolynomialGrowth.geometric (hh : PolynomialGrowth h) {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |h n| ≤ C*r^n := by
  obtain ⟨k,M,hM,hb⟩ := hh
  have hp : 0 < r := by linarith
  have hu : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one k (inv_nonneg.mpr hp.le) hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (ge_mem_nhds zero_lt_one))
  let A := ∑ n ∈ range N, |h n|
  have ha : 0 ≤ A := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨1+A+M*r,by positivity,fun n => ?_⟩
  by_cases hn : n < N
  · have he : |h n| ≤ A := single_le_sum (f:=fun i => |h i|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr hn)
    exact (he.trans (by linarith [mul_nonneg hM hp.le] : A ≤ 1+A+M*r)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr.le))
  have he : ((↑(n+1:ℕ):ℝ)^k * (r⁻¹)^(n+1)) ≤ 1 := hN (n+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    one_mul,pow_succ'] at he
  refine (hb n).trans ((mul_le_mul_of_nonneg_left he hM).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem tilted_envelope (hh : PolynomialGrowth h) :
    ∃ τ : ℝ, 0 < τ ∧ Envelope (tiltScore h) τ ρ := by
  let r := 2*ρ
  have hr : 1 < r := by norm_num [r,ρ]
  have hp : 0 < r := by linarith
  obtain ⟨K,hK,hz⟩ := center_growth.geometric hr
  obtain ⟨C,hC,hv⟩ := hh.geometric hr
  refine ⟨min 1 ((r-1)/(K+C)),lt_min one_pos (by have := sub_pos.mpr hr; positivity),
    rho_pos.le,fun k z _ => ?_,?_⟩
  · unfold tiltScore
    fun_prop
  intro z hu n
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hu
  have hs : ‖(centered center n:ℂ) + z*(h n:ℂ)‖ ≤ (K+C)*r^n := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,add_mul]
    exact add_le_add (hz n) ((mul_le_of_le_one_left (abs_nonneg _) ha.le).trans (hv n))
  have ht : ‖(1:ℂ)+z*((centered center n:ℂ)+z*(h n:ℂ))‖ ≤ r^(n+1) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,pow_succ]
    have he := mul_le_mul_of_nonneg_right ((lt_div_iff₀ (by positivity)).mp hb).le
      (pow_nonneg hp.le n)
    linarith [one_le_pow₀ (n:=n) hr.le,mul_le_mul_of_nonneg_left hs (norm_nonneg z)]
  rw [tiltScore,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (fairRun.nonneg n)]
  refine (mul_le_mul_of_nonneg_left ht (fairRun.nonneg n)).trans_eq ?_
  change (1/2:ℝ)^(n+1)*r^(n+1) = _
  rw [← mul_pow,show 1/2*r = ρ by unfold r; ring,pow_succ']

open Lean in
run_cmd do
  for nm in #[``center_growth,``PolynomialGrowth.geometric,``tilted_envelope] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
