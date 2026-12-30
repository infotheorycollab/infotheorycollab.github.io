import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PathCriterion
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TrueRatio
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ZeroRadius
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RateTaylor

/-! Affine renewal inputs have all right Taylor orders, eventual alternating signs, sharp superfactorial root growth and zero radius of convergence. -/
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

theorem divergence (ht : t 0 = 0) (hb : HasDerivAt t B 0) (hp : 0 < B)
    (h : AnalyticAt ℝ t 0) :
    ∃ E : ℝ → ℝ,
      (∀ J : ℕ, ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ J E (Icc 0 r)) ∧
      (∀ n : ℕ, ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ d ∈ Icc 0 r,
        (∃ X, Source (t d) X) ∧
        ∀ X, Source (t d) X → ∃ I : ℝ,
          Tendsto (fun k => deletionChannelMI d k (X.dist k) / k) atTop (𝓝 I) ∧
          E d = I-(1-binaryEntropy d) ∧
          |E d - ∑ j ∈ range n, rightCoeff E (j+1) * d^(j+1)| ≤ C*d^(n+1)) ∧
      (∀ᶠ m in atTop, 0 < (-1:ℝ)^(m+1) * rightCoeff E m) ∧
      Tendsto (normalizedRoot (fun m => |rightCoeff E m|)) atTop (𝓝 (B/(exp 1*log 2))) ∧
      ∀ z : ℂ, z ≠ 0 → ¬Summable (fun m : ℕ => (rightCoeff E (m+1):ℂ)*z^(m+1)) := by
  obtain ⟨T,A,ha,he,hm,hr⟩ := rate_taylor ht hb hp h
  have hz : T 0 = 0 := by simpa [ht] using hm.self_of_nhds
  obtain ⟨hs,hu⟩ := path_growth ht hb hp ha hm he
    (true_ratio hp ha hz (path_slope hb ha hm))
  have hl : Tendsto (normalizedRoot (fun m => |rightCoeff (pathExcess T A) m|))
      atTop (𝓝 (B/(exp 1*log 2))) := by
    refine hu.congr' ?_
    filter_upwards [hs] with m hw
    have hx : signedPath T A m = |rightCoeff (pathExcess T A) m| := by
      conv => lhs; rw [← abs_of_pos hw]
      rw [signedPath,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    rw [normalizedRoot,normalizedRoot,hx]
  have hL := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨pathExcess T A,?_,?_,hs,hl,zero_radius (by positivity) hl⟩
  · intro J
    obtain ⟨r,hp',hd,_⟩ := excess_smooth ht hb hp ha hm he J
    exact ⟨r,hp',hd⟩
  intro n
  obtain ⟨C,r,hC,hp',hw⟩ := hr n
  refine ⟨C,r,hC,hp',fun d hd => ⟨(hw d hd).1,fun X hX => ?_⟩⟩
  obtain ⟨I,hi,hx,hh⟩ := (hw d hd).2 X hX
  exact ⟨I,hi,hx,by rwa [hx]⟩

open Lean in
run_cmd do
  for nm in #[``divergence] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
