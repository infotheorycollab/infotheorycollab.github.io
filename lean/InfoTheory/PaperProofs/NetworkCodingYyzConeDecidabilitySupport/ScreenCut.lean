import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenLimit
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Capping
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RadialGrid
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset Metric
namespace System
variable {n : ℕ} (D : System n) {x y : Space n} {r δ : ℝ}

def sizeBound := D.src.card * D.edges.card

def optimum (K : Set (Space n)) := sSup {t | ∃ x ∈ K, D.positiveRank x t}

theorem screen_cut {K : Set (Space n)} (hc : ClosedCone K) (hs : K ⊆ D.outer)
    (hk : Stable D K) (hd : ∃ i, D.nonlocal i)
    {A : Set (Space n)} (ha : IsCompact A)
    (hb : A ⊆ {x | InAlmostEntropicCone n x})
    (hl : ∀ x ∈ K, x univ ≤ D.sizeBound → x ∈ A)
    (hu : A ∩ D.admissible ⊆ K)
    (F : ℕ → Set (Space n)) (hf : ∀ k, (F k).Finite) (hnf : ∀ k, (F k).Nonempty)
    (he : ∀ k, hausdorffDist A (F k) < mesh k) (hr : 0 ≤ r) :
    D.optimum K < r ↔
      ∃ k, ∀ y ∈ F k, ¬ D.screen r y (((D.src.card:ℝ)+2)*mesh k) := by
  have hn : A.Nonempty := ⟨0,hl _ hc.zero (Nat.cast_nonneg _)⟩
  obtain ⟨z,hz,hm⟩ := uncapped_maximum hs hc hk hd
  rw [optimum,hm.csSup_eq,← not_le]
  have ht : r ≤ z.2 ↔ ∀ k, ∃ y ∈ F k, D.screen r y (((D.src.card:ℝ)+2)*mesh k) := by
    rw [← D.screen_limit ha hn hb F hf hnf he hr]
    constructor
    · intro h
      have ho := hs hz.1
      have hm' := (box_bound (D.outer_poly ho) ho.2.1 ho.2.2 hz.2.2 univ).2
      exact ⟨z.1,hl _ hz.1 (by simpa [sizeBound] using hm'),ho.2,hz.2.1.1,hr,
        fun i hi => h.trans (hz.2.1.2.2.1 i hi),hz.2.1.2.2.2⟩
    · rintro ⟨x,hx,ha',hp⟩
      exact hm.2 ⟨x,hu ⟨hx,ha'⟩,hp⟩
  rw [ht]
  push Not
  rfl

end System

open Lean in
run_cmd do
  for n in #[``System.screen_cut] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
