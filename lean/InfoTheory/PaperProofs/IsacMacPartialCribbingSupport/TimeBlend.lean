import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TimeCriteria
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Filter Topology Thinning
namespace Strategy
variable {a : ℝ}

def blend (a : ℝ) (x y : Point) : Point :=
  (a*x.1+(1-a)*y.1,a*x.2.1+(1-a)*y.2.1,
    a*x.2.2.1+(1-a)*y.2.2.1,a*x.2.2.2+(1-a)*y.2.2.2)

theorem share_cost (ha : a ∈ Set.Ioo (0:ℝ) 1) (x y : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (part a n*(x+δ/2) + rest a n*(y+δ/2))/(n:ℝ) ≤ a*x+(1-a)*y+δ := by
  exact (share_limit ha (x+δ/2) (y+δ/2)).eventually (ge_mem_nhds (by linarith))

theorem blend_broad {E : ℕ → Experiment} {B : ℝ} (hc : concatenates E B)
    {x y : Point} (hx : attainable E x) (hy : attainable E y)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, broad (E n) n (scaledRates (blend a x y) t) B δ := by
  have hp : 0 < δ/2 := by positivity
  have h₁ := part_big ha.1
  have h₂ := rest_big ha
  filter_upwards [h₁.eventually (eventually_gt_atTop 0),
    h₂.eventually (eventually_gt_atTop 0),
    h₁.eventually (hx.2.2.2.2 _ hp),h₂.eventually (hy.2.2.2.2 _ hp),
    split_count ha ht hx.1 hy.1,split_count ha ht hx.2.1 hy.2.1,
    share_cost ha x.2.2.1 y.2.2.1 hd,share_cost ha x.2.2.2 y.2.2.2 hd]
    with n hm hn hu hv hr hs hg hh
  obtain ⟨_,p,hp',hp''⟩ := hu
  obtain ⟨_,q,hq',hq''⟩ := hv
  have hz := hc _ _ hm hn _ _ _ _ _ _ _ _ _ _ hp'' hq''
  rw [part_add ha n] at hz
  obtain ⟨C,hb,he,hl,hw⟩ := hz
  exact ⟨_,_,C,hr,hs,hb,by linarith only [he,hp',hq'],hl.trans hg,hw.trans hh⟩
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.blend, ``Strategy.share_cost, ``Strategy.blend_broad] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
