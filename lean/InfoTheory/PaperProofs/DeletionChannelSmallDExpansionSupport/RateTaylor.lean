import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RightTaylor
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ZeroExcess

/-! The affine renewal excess has one system of right Taylor coefficients and all finite-order remainder bounds in bits per input symbol. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter Set
open scoped Topology

variable {t : ℝ → ℝ} {B : ℝ}

theorem rate_taylor (ht : t 0 = 0) (hb : HasDerivAt t B 0) (hp : 0 < B)
    (h : AnalyticAt ℝ t 0) :
    ∃ T A : ℂ → ℂ, AnalyticAt ℂ T 0 ∧ AnalyticAt ℂ A 0 ∧
      (∀ᶠ x : ℝ in 𝓝 0, T x = (t x:ℂ)) ∧
      ∀ n : ℕ, ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ d ∈ Icc 0 r,
        (∃ X, Source (t d) X) ∧
        ∀ X, Source (t d) X → ∃ I : ℝ,
          Tendsto (fun k => deletionChannelMI d k (X.dist k) / k) atTop (𝓝 I) ∧
          pathExcess T A d = I-(1-binaryEntropy d) ∧
          |I-(1-binaryEntropy d) - ∑ j ∈ range n, rightCoeff (pathExcess T A) (j+1) * d^(j+1)|
            ≤ C*d^(n+1) := by
  obtain ⟨T,A,ha,he,hm,hx,hs⟩ := right_smooth ht hb hp h
  obtain ⟨u,hu,hw⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hx
  have hz : pathExcess T A 0 = 0 := by
    obtain ⟨I,hI,hi⟩ := (hw (left_mem_Icc.mpr hu.le)).2 fair (by rw [ht]; exact source_zero)
    exact hi.trans (fair_zero hI)
  refine ⟨T,A,ha,he,hm,fun n => ?_⟩
  obtain ⟨C,r,hC,hr,hf⟩ := expansion (pathExcess T A) hz (fun J => by
    obtain ⟨δ,hδ,hv,_⟩ := hs J
    exact ⟨δ,hδ,hv⟩) n
  refine ⟨C,min u r,hC,lt_min hu hr,?_⟩
  intro d hd
  have h₁ := hw (show d ∈ Icc 0 u from ⟨hd.1,hd.2.trans (min_le_left _ _)⟩)
  refine ⟨h₁.1,fun X hX => ?_⟩
  obtain ⟨I,hI,hi⟩ := h₁.2 X hX
  refine ⟨I,hI,hi,?_⟩
  rw [← hi]
  exact hf d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩

open Lean in
run_cmd do
  for nm in #[``rate_taylor] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
