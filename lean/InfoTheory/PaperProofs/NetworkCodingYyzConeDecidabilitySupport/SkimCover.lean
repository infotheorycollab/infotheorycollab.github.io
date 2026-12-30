import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Skim
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset Metric
namespace System
variable {n : ℕ} (D : System n) {A : Set (Space n)} {F G : ℕ → Set (Space n)}

def fits (F G : Set (Space n)) (m : ℕ) (ε : ℝ) :=
  ∀ y ∈ F, D.skim y (((D.src.card:ℝ)+2)*mesh m) → ∃ z ∈ G, dist y z ≤ ε

theorem eventual_cover (ha : IsCompact A) (hn : A.Nonempty)
    (hs : A ⊆ {x | InAlmostEntropicCone n x})
    (hf : ∀ m, (F m).Finite) (hnf : ∀ m, (F m).Nonempty)
    (he : ∀ m, hausdorffDist A (F m) < mesh m)
    (hm : Monotone G) {ε : ℝ} (hd : ∀ x ∈ A ∩ D.admissible, ∃ m, ∃ z ∈ G m, dist x z < ε)
    (k : ℕ) : ∃ m, k ≤ m ∧ D.fits (F m) (G m) m ε := by
  by_contra! h
  have hw (i : ℕ) : ∃ y ∈ F (i+k), D.skim y (((D.src.card:ℝ)+2)*mesh (i+k)) ∧
      ∀ z ∈ G (i+k), ε < dist y z := by
    have ht := h (i+k) (by omega)
    unfold fits at ht
    push Not at ht
    exact ht
  choose y hy hδ hb using hw
  have hh (m) := hausdorffEDist_ne_top_of_nonempty_of_bounded hn (hnf m)
    ha.isBounded (hf m).isBounded
  choose x hx hxy using fun i => exists_dist_lt_of_hausdorffDist_lt' (hy i) (he _) (hh _)
  obtain ⟨z,hz,φ,hφ,ht⟩ := ha.tendsto_subseq hx
  have ht' : Tendsto (fun i => φ i + k) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) hφ.tendsto_atTop
  have hlim : Tendsto (fun i => mesh (φ i+k)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ht'
  have hyz : Tendsto (y ∘ φ) atTop (𝓝 z) := by
    apply ht.congr_dist
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => by
      simpa only [Function.comp_apply,dist_comm] using (hxy (φ i)).le) hlim
  have hl : Tendsto (fun i => ((D.src.card:ℝ)+2)*mesh (φ i+k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul ((D.src.card:ℝ)+2)
  have h0 : D.skim z 0 := D.skim_closed.mem_of_tendsto
    (hyz.prodMk_nhds hl) (Eventually.of_forall (fun i => hδ (φ i)))
  obtain ⟨m,w,hw',hlt⟩ := hd z ⟨hz,D.skim_exact (Known.almostEntropic_isPolymatroid (hs hz)) h0⟩
  obtain ⟨i,hi,hi'⟩ := ((ht'.eventually (eventually_ge_atTop m)).and
    ((hyz.dist (tendsto_const_nhds (x:=w))).eventually (gt_mem_nhds hlt))).exists
  exact (hb (φ i) w (hm hi hw')).not_ge (le_of_lt hi')

end System

open Lean in
run_cmd do
  for n in #[``System.eventual_cover] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
