import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainLaw
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainOptimizer
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.QuarticGap

/-! Comparing the optimizer's actual rate with capacity turns the gain expansion into a lower bound for the fourth-order gap coefficient. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Singular Filter
open scoped Topology

def HasGain (R : ℕ → ℝ) : Prop :=
  ∀ h, Admissible h → ∃ K r : ℝ, 0 < K ∧ 0 < r ∧
    ∀ d : ℝ, 0 < d → d ≤ r → ∀ X Y, Input h d X → Source d Y →
      ∃ I J : ℝ, Tendsto (fun n => deletionChannelMI d n (X.dist n) / n) atTop (𝓝 I) ∧
        Tendsto (fun n => deletionChannelMI d n (Y.dist n) / n) atTop (𝓝 J) ∧
        |(I-J)*log 2-benefit R h*d^4| ≤ K*d^5

theorem quartic_comparison {a b C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ d in 𝓝[>] (0:ℝ), a*d^4 ≤ b*d^4+C*d^5) : a ≤ b := by
  by_contra! hn
  have ht : 0 < (a-b)/C := div_pos (sub_pos.mpr hn) hC
  obtain ⟨d,hd,hp,hb⟩ := (h.and ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)))).exists
  have he := (lt_div_iff₀ hC).mp (show d < (a-b)/C from hb)
  linarith [mul_lt_mul_of_pos_right he (pow_pos hp 4)]

theorem Response.lower_bound {R : ℕ → ℝ} (hr : Response R) (hg : HasGain R)
    (hk : BenchmarkAgreement) {E : ℝ → ℝ} (h : IsGapExpansion E) :
    variance R ≤ gapCoeff E 4 * log 2 := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have ho := hr.admissible
  obtain ⟨K,r,hK,hr',ht⟩ := hg _ ho
  obtain ⟨D,s,hD,hs,he⟩ := h.fourth hk
  have hopt := (hr.maximum ho).2.mpr rfl
  refine quartic_comparison (C:=K+D*log 2) (by positivity) ?_
  have hx := ho.exists_input.filter_mono (nhdsWithin_mono (0:ℝ) Set.Ioi_subset_Ici_self)
  filter_upwards [hx,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (lt_min (lt_min hr' hs) one_pos))] with d hd hp hu
  change 0 < d at hp
  obtain ⟨⟨hu',hv⟩,hw⟩ := (lt_min_iff.mp (show d < min (min r s) 1 from hu)).imp_left
    lt_min_iff.mp
  obtain ⟨X,hX⟩ := hd
  obtain ⟨⟨Y,hY⟩,hy⟩ := he d hp hv.le
  obtain ⟨I,J,hI,hJ,hb⟩ := ht d hp hu'.le X Y hX hY
  obtain ⟨A,hA,hc⟩ := hy Y hY
  rw [tendsto_nhds_unique hA hJ] at hc
  rw [hopt] at hb
  have hi := X.capacity_upper hp.le hw hI
  linarith [(abs_le.mp hb).1,mul_le_mul_of_nonneg_right (abs_le.mp hc).2 hl.le,
    mul_le_mul_of_nonneg_right hi hl.le]

open Lean in
run_cmd do
  for nm in #[``quartic_comparison,``Response.lower_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
