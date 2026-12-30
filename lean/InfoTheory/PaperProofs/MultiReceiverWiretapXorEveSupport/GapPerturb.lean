import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapBudget
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open InfoTheory.Bridge Filter Topology
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


open Continuity
variable {q : ℕ} [NeZero q]

theorem perturb (hq : 2 ≤ q) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (t : Weight) (hw : QuadraticSpan (columns (noisy (eve hq r hr) t))) :
    CEG (noisy (reveal Prod.fst) t) (noisy (reveal Prod.snd) t) (noisy (eve hq r hr) t) ≤
      log2 q / 4 + budget q t.t ∧
    |YAG (reveal Prod.fst) (reveal Prod.snd) (eve hq r hr) -
      YAG (noisy (reveal Prod.fst) t) (noisy (reveal Prod.snd) t) (noisy (eve hq r hr) t)| ≤
      budget q t.t := by
  have h := reveal_tv (@Prod.fst (Fin q) (Fin q)) t
  have k := reveal_tv (@Prod.snd (Fin q) (Fin q)) t
  have g : Close (eve hq r hr) (noisy (eve hq r hr) t) t.t :=
    blend_tv _ _ _ 
  constructor
  · apply collapsed_bound _ _ _ hw
    intro p hp
    have ht := fixed_auxiliary h k g p
    have hu := min_change ht.1 ht.2
    rw [Fintype.card_fin] at hu
    have hl := (abs_le.mp hu).1
    have hu' := one_upper hq r hr p hp
    unfold CEGScore at *
    unfold budget
    linarith only [hl,hu']
  · simpa only [budget,max_self,Fintype.card_fin] using YAG_continuity h k g

theorem select_weight (hq : 2 ≤ q) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 < r) {δ : ℝ} (hd : 0 < δ) :
    ∃ t : Weight, QuadraticSpan (columns (noisy (eve hq r hr) t)) ∧ budget q t.t < δ := by
  have hs := noisy_span (eve_span hq r hr hp) (1/(Fintype.card (Alphabet q):ℝ))
  have evt := ((hs.filter_mono nhdsWithin_le_nhds).and ((small_budget hq).eventually
    (gt_mem_nhds hd))).and ((gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ y in 𝓝 (0:ℝ), y < 1).filter_mono nhdsWithin_le_nhds)
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp evt
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show (0:ℝ) < b from hb)
  have ht := h (show (a:ℝ) ∈ Set.Ioo 0 b from ⟨ha,ha'⟩)
  exact ⟨⟨a,by exact_mod_cast ha,by exact_mod_cast (show (a:ℝ) < 1 from ht.2).le⟩,ht.1⟩

open Lean in
run_cmd do
  for n in #[``perturb, ``select_weight] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
end
