module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Truncation
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology Polynomial
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n k m : ℕ}

def truncWeight (M : ℕ) := ∑ i : Fin (M+1), targetWeight (3*i.val+1)

theorem trunc_positive (M : ℕ) : 0 < truncWeight M := by
  refine sum_pos (fun i _ => ?_) univ_nonempty
  unfold targetWeight limitingRatio
  positivity

theorem energy_limit (M : ℕ) : Tendsto (energySum M) atTop (𝓝 (truncWeight M)) := by
  exact tendsto_finsetSum _ (fun i _ => coupling_limit (3*i.val+1))

theorem midpoint_bound : IsBoundedUnder (· ≤ ·) atTop midpointMax := by
  refine ⟨1,?_⟩
  change ∀ᶠ n : ℕ in atTop, midpointMax n ≤ 1
  refine Eventually.of_forall fun n => csSup_le (score_nonempty (strictCut n)) ?_
  rintro r ⟨v,_,_,hv,rfl⟩
  exact (Q_mono (strict_props n).2 v).trans_eq hv

theorem transfer_truncation (M : ℕ) :
    1/2 + √(truncWeight M) ≤ liminf midpointMax atTop := by
  have h := ((vacuum_limit.div_const 2).add_const (1/4)).add (energy_limit M).sqrt
  rw [show (1/2:ℝ)/2+1/4 = 1/2 by norm_num] at h
  by_contra! he
  obtain ⟨r,h₁,h₂⟩ := exists_between he
  apply h₁.not_ge
  refine le_liminf_of_le midpoint_bound.isCoboundedUnder_ge ?_
  filter_upwards [h.eventually (lt_mem_nhds h₂),eventually_ge_atTop (6*M+3),
    (energy_limit M).eventually (lt_mem_nhds (trunc_positive M))] with n hn hl hp
  exact hn.le.trans (trial_lower hl hp)

theorem oscillator_bound :
    sSup (Set.range (fun M => 1/2 + √(truncWeight M))) ≤ liminf midpointMax atTop :=
  csSup_le (Set.range_nonempty _) fun _ ⟨M,he⟩ => he ▸ transfer_truncation M

theorem midpoint_excess :
    1/2 + √(227/(2304*π)) ≤ liminf midpointMax atTop ∧
    (0.677091:ℝ) ≤ 1/2 + √(227/(2304*π)) ∧ (2/3:ℝ) < 0.677091 := by
  have he : truncWeight 1 = 227/(2304*π) := by
    rw [truncWeight,Fin.sum_univ_two]
    unfold targetWeight
    rw [inv_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ π/2)]
    norm_num [limitingRatio,Nat.factorial]
    ring
  refine ⟨by simpa only [he] using transfer_truncation 1,?_,by norm_num⟩
  rw [← sub_le_iff_le_add',Real.le_sqrt (by norm_num) (by positivity),le_div_iff₀ (by positivity)]
  linarith [Real.pi_lt_d6]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
