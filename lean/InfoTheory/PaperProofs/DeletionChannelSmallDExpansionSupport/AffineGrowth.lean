import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ZoomFamily
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ShortBound

/-! Uniform convergence to the rescaled affine model forces the eventual sign and root growth of the full Taylor coefficient sum. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

variable {G A : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {c b : ℝ}

theorem cut_total (f : ℕ → ℝ) (N : ℕ) (h : Summable (cut N f)) :
    (∑' k, f k) = (∑ k ∈ range N, f k) + ∑' k, cut N f k := by
  let p := fun k => if k < N then f k else 0
  have hp : HasSum p (∑ k ∈ range N, f k) := by
    rw [show (∑ k ∈ range N, f k) = ∑ k ∈ range N, p k from
      sum_congr rfl (fun k hk => by simp [p,mem_range.mp hk])]
    exact hasSum_sum_of_ne_finset_zero (fun k hk => by simp [p,mt mem_range.mpr hk])
  have he : (fun k => p k + cut N f k) = f := by
    funext k
    by_cases hk : k < N <;> simp [p,cut,hk]
  have hh := (hp.add h.hasSum).tsum_eq
  rwa [he] at hh

theorem LogFamily.summable {w : ℕ → ℝ} {P : ℕ → ℕ → ℝ} {a C : ℝ}
    (h : LogFamily P w a C) (hw : RegularWeight w b) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, Summable (P m) := by
  filter_upwards [h.compare hw ha,eventually_ge_atTop (1:ℕ)] with m hm hn
  refine Summable.of_nonneg_of_le ?_ (fun k => (hm k).2)
    ((hw.exists_sum hn).mul_left ((C+a/2)/(m:ℝ)^2))
  intro k
  have := hw.nonneg k
  exact le_trans (by unfold massTerm; positivity) (hm k).1

def signedSeries (G A : ℂ → ℂ) (F : ℕ → ℂ → ℂ) (m : ℕ) :=
  (∑' k, contributions G F m k) - signedCoeff A m

theorem AffineLimit.growth (h : AffineLimit F b) (hf : ∀ k, AnalyticAt ℂ (F k) 0)
    (hz : ∀ k, F k 0 = 1) (hg : AnalyticAt ℂ G 0) (hh : G 0 = (c:ℂ)) (hc : 0 < c)
    (ha : AnalyticAt ℂ A 0) :
    (∀ᶠ m in atTop, 0 < signedSeries G A F m) ∧
      Tendsto (normalizedRoot (signedSeries G A F)) atTop (𝓝 (b/(exp 1*log 2))) := by
  obtain ⟨N,w,hw,hp⟩ := h.family hf hg hh hc
  let Q := fun k : ℕ => weighted G (F k) ((1/2:ℝ)^k)
  have hq (k) : AnalyticAt ℂ (Q k) 0 :=
    hg.mul ((analyticAt_const.mul (hf k)).mul ((hf k).clog (by simp [hz])))
  obtain ⟨K,_,hk⟩ := short_bound ha hq N
  refine hp.growth (K:=K) hw (half_pos hc) (by unfold capFactor; positivity) ?_
  filter_upwards [hp.summable hw (half_pos hc),eventually_ge_atTop (1:ℕ)] with m hm hn
  rw [signedSeries,cut_total _ _ hm,add_sub_right_comm,add_sub_cancel_right]
  exact hk m hn

open Lean in
run_cmd do
  for nm in #[``cut_total,``LogFamily.summable,``AffineLimit.growth] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
