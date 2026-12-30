import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.DilatedWeight
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ScaledBranch
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BranchGrowth

/-! From uniform convergence of the normalized probabilities to an affine function, obtain a logarithmic coefficient family with the correct saddle scale. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

variable {G : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {c b : ℝ}

def contributions (G : ℂ → ℂ) (F : ℕ → ℂ → ℂ) (m k : ℕ) :=
  signedCoeff (weighted G (F k) ((1/2:ℝ)^k)) m

theorem AffineLimit.family (h : AffineLimit F b) (hf : ∀ k, AnalyticAt ℂ (F k) 0)
    (hg : AnalyticAt ℂ G 0) (hh : G 0 = (c:ℂ)) (hc : 0 < c) :
    ∃ N : ℕ, ∃ w, RegularWeight w b ∧
      LogFamily (fun m => cut N (contributions G F m)) w (c/2) (capFactor c) := by
  obtain ⟨s,hs,he⟩ := h.choose_root
  have ht : Tendsto (fun k => radial b k*s k) atTop (𝓝 0) := by
    simpa using (radial_limit h.pos).mul hs
  obtain ⟨N,hn⟩ := eventually_atTop.1
    ((eventually_ge_atTop (2:ℕ)).and (he.and (scale_close hg hh hc ht)))
  refine ⟨N,_,inverse_regular h.pos hs N (hn N le_rfl).1
    (fun k hk => (hn k hk).2.1.1),fun k => ?_⟩
  by_cases hk : k < N
  · exact .inl (by simp [cut,hk])
  obtain ⟨hu,⟨hp,H,hH,hf'⟩,ha⟩ := hn k (le_of_not_gt hk)
  have hz := mul_pos (radial_pos h.pos hu) hp
  have hw : (fun z : ℂ => F k (((radial b k*s k:ℝ):ℂ)*z)) =ᶠ[𝓝 0]
      (fun z => (z+1)*H z) := by
    apply Eventually.of_forall
    intro z
    simp only [Complex.ofReal_mul,mul_assoc]
    exact hf' z
  obtain ⟨M,L,hM,hL,hm,hl⟩ := scaled_branch hH ha hz hg (hf k) hw ((1/2:ℝ)^k)
  refine .inr ⟨M,L,hM,hL,hm,fun m => ?_⟩
  simp only [cut,ite_eq_right hk,contributions,massTerm,hl]

open Lean in
run_cmd do
  for nm in #[``AffineLimit.family] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
