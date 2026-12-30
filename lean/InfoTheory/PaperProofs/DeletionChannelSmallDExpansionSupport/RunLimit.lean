import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunBlock
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunEntropy

/-! The two constant conditioning words contribute vanishing entropy by monotonicity alone, even if no quantitative tail bound is supplied. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

open Filter
open scoped Topology
variable {X : StationaryLaw} {p : RunLaw} {μ : ℝ}

theorem constant_cost (X : StationaryLaw) (a : Bool) :
    Tendsto (fun n => cost X (runPrefix a n)) atTop (𝓝 0) := by
  let f := fun n => X.prob (runPrefix a n)
  have he (n) : X.prob ((!a)::runPrefix a n) = f n - f (n+1) := by
    have ht := (X.consistent.2 (runPrefix a n)).1
    unfold f
    rw [runPrefix_step]
    cases a <;> simp only [Bool.not_false,Bool.not_true] <;> linarith
  have hm : Antitone f := antitone_nat_of_succ_le (fun n => sub_nonneg.mp
    ((X.nonneg _).trans_eq (he n)))
  have hb : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact X.nonneg _
  have ht := tendsto_atTop_ciInf hm hb
  have hs := (tendsto_add_atTop_iff_nat 1).mpr ht
  have hc := (continuous_negMulLog.tendsto _).comp ht
  have hd := (continuous_negMulLog.tendsto _).comp hs
  have hz := (continuous_negMulLog.tendsto _).comp (ht.sub hs)
  have hr := (hd.add hz).sub hc
  simp only [Function.comp_def,sub_self,negMulLog_zero,add_zero] at hr
  refine hr.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [cost]
  rw [← he]
  unfold f
  rw [runPrefix_step]
  cases a <;> simp [add_comm]

theorem increment_limit (h : Residual X p μ) :
    Tendsto (fun n => X.H (n+1) - X.H n) atTop (𝓝 (p.entropy/μ)) := by
  have hh := (p.entropy_sum h.mean).tendsto_sum_nat
  have ht := (continuous_negMulLog.tendsto _).comp p.tail_limit
  have he := ((constant_cost X false).add (constant_cost X true)).add
    ((hh.add ht).div_const μ)
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [increment h,Function.comp_def,negMulLog_zero,add_zero,zero_add] using he

open Lean in
run_cmd do
  for nm in #[``constant_cost,``increment_limit] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
