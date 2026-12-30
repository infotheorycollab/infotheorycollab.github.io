import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainRaw
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainCoefficients

/-! Separate the survival factor from the shortened run distribution before extracting low-order coefficients. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Gevrey

def shiftTerm (a : Direction) (n k j : ℕ) (z : ℂ) :=
  (2:ℂ)^(n+1) * tiltScore a.val z (j+n) * (k+j).choose k * z^j

def shifted (a : Direction) (n k : ℕ) (z : ℂ) := ∑' j, shiftTerm a n k j z

theorem shifted_series (a : Direction) (n k : ℕ) :
    AnalyticAt ℂ (shifted a n k) 0 ∧
    ∀ m, HasSum (fun j => coefficient (shiftTerm a n k j) m)
      (coefficient (shifted a n k) m) := by
  obtain ⟨τ,hτ,ht⟩ := tilted_envelope a.property
  let δ := min τ (1/2)
  have hp : 0 < δ := by unfold δ; positivity
  have hd (j : ℕ) : DifferentiableOn ℂ (shiftTerm a n k j) (region δ) := by
    unfold shiftTerm tiltScore
    fun_prop
  have hr := rho_pos
  let B := fun j => (2:ℝ)^(n+1) * (ρ*ρ^(j+n)) * 2^k
  have hb : Summable B := (((summable_nat_add_iff n).mpr
    (summable_geometric_of_lt_one hr.le rho_lt)).mul_left ρ |>.mul_left (2^(n+1):ℝ)).mul_right _
  have hu (j : ℕ) (z : ℂ) (hz : z ∈ region δ) : ‖shiftTerm a n k j z‖ ≤ B j := by
    obtain ⟨hz',hy⟩ := lt_min_iff.mp (show ‖z‖ < min τ (1/2) from hz)
    have hc : ((k+j).choose k:ℝ) ≤ 2^(k+j) := by exact_mod_cast Nat.choose_le_two_pow _ _
    have hl : ((k+j).choose k:ℝ) * ‖z‖^j ≤ 2^k := by
      refine (mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg z) hy.le j) (by positivity)
        (by positivity)).trans_eq ?_
      rw [pow_add,mul_assoc,← mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow,mul_one]
    rw [shiftTerm,norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast,
      Complex.norm_ofNat,mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ht.bound z hz' _) (by positivity))
      hl (by positivity) (by positivity)
  have hop : IsOpen (region δ) := isOpen_lt continuous_norm continuous_const
  exact ⟨(Complex.differentiableOn_tsum_of_summable_norm hb hd hop hu).analyticAt
    (hop.mem_nhds (by change ‖(0:ℂ)‖ < δ; simpa using hp)),series_coeff hp hb hd hu⟩

theorem raw_shifted (a : Direction) (z : ℂ) (n : ℕ) :
    rawC a z z (n+1) * (2:ℂ)^(n+1) = (1-z)^(n+1) * shifted a n (n+1) z := by
  unfold rawC shifted
  rw [← tsum_mul_left,← tsum_mul_right]
  have hh : ∀ j < n, rawCTerm a z z j (n+1) * 2^(n+1) = 0 := by
    intro j hj
    rw [raw_zeroC j (n+1) (by omega),zero_mul]
  have hg : Function.Injective (fun j : ℕ => j+n) := by intro i j he; exact Nat.add_right_cancel he
  rw [← hg.tsum_eq (f:=fun j => rawCTerm a z z j (n+1) * 2^(n+1))
    (by intro j hj; exact ⟨j-n,Nat.sub_add_cancel (le_of_not_gt (fun h => hj (hh j h)))⟩)]
  refine tsum_congr (fun j => ?_)
  rw [rawCTerm,shiftTerm,show j+n+1=n+1+j by omega,Nat.add_sub_cancel_left]
  ring

theorem raw_atom (a : Direction) (z : ℂ) : rawC a z z 0 = z/2 * shifted a 0 0 z := by
  rw [rawC,shifted,← tsum_mul_left]
  refine tsum_congr (fun j => ?_)
  simp only [rawCTerm,shiftTerm,Nat.sub_zero,Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,
    pow_zero,pow_succ]
  ring

open Lean in
run_cmd do
  for nm in #[``shifted_series,``raw_shifted,``raw_atom] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
