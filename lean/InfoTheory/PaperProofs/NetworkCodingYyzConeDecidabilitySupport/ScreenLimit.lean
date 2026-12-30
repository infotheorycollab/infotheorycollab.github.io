import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Screen
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RadialNet
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset Metric
namespace System
variable {n : ℕ} (D : System n) {x y : Space n} {r δ : ℝ}

def mesh (k : ℕ) : ℝ := 1/(k+1:ℝ)

theorem screen_limit {A : Set (Space n)} (ha : IsCompact A) (hn : A.Nonempty)
    (hs : A ⊆ {x | InAlmostEntropicCone n x})
    (F : ℕ → Set (Space n)) (hf : ∀ k, (F k).Finite) (hnf : ∀ k, (F k).Nonempty)
    (he : ∀ k, hausdorffDist A (F k) < mesh k) (hr : 0 ≤ r) :
    (∃ x ∈ A, x ∈ D.admissible ∧ D.positiveRank x r) ↔
      ∀ k, ∃ y ∈ F k, D.screen r y (((D.src.card:ℝ)+2)*mesh k) := by
  have hb (k) := hausdorffEDist_ne_top_of_nonempty_of_bounded hn (hnf k)
    ha.isBounded (hf k).isBounded
  constructor
  · rintro ⟨x,hx,hd,hp⟩ k
    obtain ⟨y,hy,hdist⟩ := exists_dist_lt_of_hausdorffDist_lt hx (he k) (hb k)
    exact ⟨y,hy,D.screen_near hd hp hdist.le⟩
  intro h
  choose y hy hm using h
  choose x hx hxy using fun k => exists_dist_lt_of_hausdorffDist_lt' (hy k) (he k) (hb k)
  obtain ⟨z,hz,φ,hφ,ht⟩ := ha.tendsto_subseq hx
  have hlim : Tendsto (mesh ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hyz : Tendsto (y ∘ φ) atTop (𝓝 z) := by
    apply ht.congr_dist
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => by
      simpa only [Function.comp_apply,dist_comm] using (hxy (φ i)).le) hlim
  have hδ : Tendsto (fun i => ((D.src.card:ℝ)+2)*mesh (φ i)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using hlim.const_mul ((D.src.card:ℝ)+2)
  have h0 : D.screen r z 0 := (D.screen_closed r).mem_of_tendsto
    (hyz.prodMk_nhds hδ) (Eventually.of_forall (fun i => hm (φ i)))
  exact ⟨z,hz,D.screen_exact (Known.almostEntropic_isPolymatroid (hs hz)) hr h0⟩

end System

open Lean in
run_cmd do
  for n in #[``System.screen_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
