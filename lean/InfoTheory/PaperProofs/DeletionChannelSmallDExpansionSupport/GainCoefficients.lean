import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AnalyticProduct
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.QuadraticLaw

/-! A summable envelope on a common disk permits coefficient extraction under the sum. The Cauchy estimate controls the tail after each truncation. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Gevrey Filter
open scoped Topology
open Singular (coeff_add)

variable {F : ℕ → ℂ → ℂ} {δ : ℝ} {B : ℕ → ℝ}

theorem finite_coeff (hf : ∀ i, AnalyticAt ℂ (F i) 0) (s : Finset ℕ) (j : ℕ) :
    coefficient (fun z => ∑ i ∈ s, F i z) j = ∑ i ∈ s, coefficient (F i) j := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (coeff_add (hf i) (show AnalyticAt ℂ (fun z => ∑ k ∈ s, F k z) 0 from
      Finset.analyticAt_fun_sum _ fun k _ => hf k) j).trans (by rw [ih])

theorem series_coeff (hδ : 0 < δ) (hb : Summable B)
    (hd : ∀ i, DifferentiableOn ℂ (F i) (region δ))
    (hu : ∀ i z, z ∈ region δ → ‖F i z‖ ≤ B i) (j : ℕ) :
    HasSum (fun i => coefficient (F i) j) (coefficient (fun z => ∑' i, F i z) j) := by
  have hop : IsOpen (region δ) := isOpen_lt continuous_norm continuous_const
  have hz : (0:ℂ) ∈ region δ := by change ‖(0:ℂ)‖ < δ; simpa using hδ
  have ha (i : ℕ) : DiskBound (F i) (δ/2) (B i) := by
    refine ⟨half_pos hδ,(norm_nonneg _).trans (hu i 0 hz),fun z h => ?_,fun z h => ?_⟩
    · exact (hd i).analyticAt (hop.mem_nhds (lt_of_le_of_lt h (half_lt_self hδ)))
    · exact hu i z (lt_of_le_of_lt h (half_lt_self hδ))
  have hp (i : ℕ) := (hd i).analyticAt (hop.mem_nhds hz)
  have hs := Complex.differentiableOn_tsum_of_summable_norm hb hd hop hu
  have hm := Summable.of_nonneg_of_le (fun i => norm_nonneg (coefficient (F i) j))
    (fun i => (ha i).cauchy j) (hb.div_const _)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hm, tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun N => ((∑' i, B i) - ∑ i ∈ range N, B i) / (δ/2)^j)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=∑' i, B i) |>.sub hb.hasSum.tendsto_sum_nat).div_const
      ((δ/2)^j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun N => norm_nonneg _) (fun N => ?_)
  have hh := (hasSum_nat_add_iff' N).mpr hb.hasSum
  have hd' := hs.sub (show DifferentiableOn ℂ (fun z => ∑ i ∈ range N, F i z) (region δ) from
    DifferentiableOn.fun_sum fun i _ => hd i)
  have ht' : DiskBound ((fun z => ∑' i, F i z) - (fun z => ∑ i ∈ range N, F i z))
      (δ/2) ((∑' i, B i) - ∑ i ∈ range N, B i) := by
    refine ⟨half_pos hδ,by rw [← hh.tsum_eq]; exact tsum_nonneg (fun i => (ha (i+N)).nonneg),
      fun z h => hd'.analyticAt (hop.mem_nhds (lt_of_le_of_lt h (half_lt_self hδ))),?_⟩
    intro z h
    have hv i := hu i z (lt_of_le_of_lt h (half_lt_self hδ))
    have he := (hasSum_nat_add_iff' N).mpr (hb.of_norm_bounded hv).hasSum
    exact he.norm_le_of_bounded hh (fun i => hv (i+N))
  rw [norm_sub_rev,← finite_coeff hp]
  have hs' := hs.analyticAt (hop.mem_nhds hz)
  have hp' : AnalyticAt ℂ (fun z => ∑ i ∈ range N, F i z) 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => hp i
  simpa only [coefficient,iteratedDeriv_sub hs'.contDiffAt hp'.contDiffAt,mul_sub]
    using ht'.cauchy j

open Lean in
run_cmd do
  for nm in #[``finite_coeff,``series_coeff] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
