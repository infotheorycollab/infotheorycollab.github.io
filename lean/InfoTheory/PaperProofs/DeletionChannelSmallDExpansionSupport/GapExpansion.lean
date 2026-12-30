import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapGrowth
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RenewalDivergence
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BitExpansion
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PressureModel

/-! The capacity gap for the parameter choice t(d) = d has a single all-order expansion, eventual coefficient signs and sharp root growth. The low-order coefficients are treated in `Singular.low_order` and `QuarticGap.lean`. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter Gevrey
open scoped Topology

def gapCoeff (E : ℝ → ℝ) (j : ℕ) :=
  bitCoeff Spectral.finitePressure 1000 j - rightCoeff E j

def IsGapExpansion (E : ℝ → ℝ) : Prop :=
  ∀ m : ℕ, ∃ D r : ℝ, 0 < D ∧ 0 < r ∧ ∀ d : ℝ, 0 < d → d ≤ r →
    (∃ X, Source d X) ∧ ∀ X, Source d X → ∃ I : ℝ,
      Tendsto (fun k => deletionChannelMI d k (X.dist k) / k) atTop (𝓝 I) ∧
      E d = I-(1-binaryEntropy d) ∧
      |binaryDeletionCapacity d - I - ∑ j ∈ range m, gapCoeff E (j+1)*d^(j+1)| ≤ D*d^(m+1)

theorem gap_expansion :
    ∃ E, IsGapExpansion E ∧
      (∀ᶠ m in atTop, 0 < (-1:ℝ)^m * gapCoeff E m) ∧
      Tendsto (normalizedRoot (fun m => |gapCoeff E m|)) atTop (𝓝 (1/(exp 1*log 2))) ∧
      ∀ z : ℂ, z ≠ 0 → ¬Summable (fun m : ℕ => (gapCoeff E (m+1):ℂ)*z^(m+1)) := by
  obtain ⟨E,_,he,hs,hl,_⟩ := divergence (t := id) rfl (hasDerivAt_id _) one_pos analyticAt_id
  obtain ⟨b,c,B,h⟩ := pressure_model
  obtain ⟨K,hK,hk⟩ := h.bit_bound
  have hu : 0 < 1/(exp 1*log 2) := by
    have := log_pos (by norm_num : (1:ℝ)<2)
    positivity
  obtain ⟨hp,ht⟩ := gap_growth hk hK hu hl hs
  refine ⟨E,?_,hp,ht,zero_radius (c := gapCoeff E) hu ht⟩
  intro m
  obtain ⟨C,r,hC,hr,hh⟩ := he m
  obtain ⟨D,hD,hd⟩ := h.bit_remainder m
  have hb := h.pos
  have hv : 0 < radius b 1000 := by unfold radius; positivity
  refine ⟨D+C,min r (radius b 1000),by positivity,lt_min hr hv,?_⟩
  intro d hd' hm
  have hx := hh d ⟨hd'.le,(le_min_iff.mp hm).1⟩
  refine ⟨hx.1,fun X hX => ?_⟩
  obtain ⟨I,hI,hi,hb'⟩ := hx.2 X hX
  refine ⟨I,hI,hi,?_⟩
  simp only [gapCoeff,sub_mul,sum_sub_distrib]
  rw [add_mul]
  refine le_trans ?_ (add_le_add (hd d hd' (le_min_iff.mp hm).2) hb')
  refine le_trans ?_ (abs_sub _ _)
  apply le_of_eq
  congr 1
  rw [hi]
  ring

open Lean in
run_cmd do
  for nm in #[``gap_expansion] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
