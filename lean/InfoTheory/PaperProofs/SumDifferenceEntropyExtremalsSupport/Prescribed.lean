import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Tuning
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Target
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {s : Bool} {D : ℤ} {n N : ℕ} {l u v w δ a b c t : ℝ}

def labelLimit (n N : ℕ) (a b v : ℝ) := 64*N*a*b*exp (n*v)+8

theorem TypeData.prescribed (X : TypeData s D n l u v w δ a b c) (hd : 0 ≤ D)
    (H : Tuned D n N l u δ a b c t) :
    Nonempty (Target s N t (labelLimit n N a b v) (labelLimit n N a b w)) := by
  have h₀ : 0 ≤ (D:ℝ) := by exact_mod_cast hd
  have hn : 0 < (N:ℝ) := by linarith [H.hn]
  have h₁ : 1 ≤ thresholdD D := by unfold thresholdD; nlinarith
  have h₂ : thresholdD D*8*N ≤ X.T.card :=
    ((le_div_iff₀ H.ha).mpr (H.mass.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left X.entropy.le (by positivity))))).trans X.lower
  obtain ⟨q,hq,hD,hl,hu⟩ := choose_scale hn h₁ h₂
  haveI : Fact q.Prime := ⟨hq⟩
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have ht : 0 < t := by linarith [H.ht]
  have hb := H.hb
  have hq₁ : 2*D^2 < (q:ℤ) := by
    have h : 2*(D:ℝ)^2 < q := by unfold thresholdD at hD; linarith
    exact_mod_cast h
  have hq₂ : 2*D < (q:ℤ) := by
    have h : 2*(D:ℝ) < q := by unfold thresholdD at hD; nlinarith
    exact_mod_cast h
  let m := X.T.card*(1/(q:ℝ))
  have hm : 16 ≤ m := by unfold m; linarith [H.hn]
  have hp : 2*(D:ℝ) ≤ m^2*t^5 := by
    apply (H.hd.trans hl).trans
    have h : 1 ≤ t^5 := one_le_pow₀ (by linarith [H.ht])
    change m ≤ _
    nlinarith only [hm,mul_le_mul_of_nonneg_left h (sq_nonneg m),sq_nonneg (m-1)]
  let F := (X.T ×ˢ X.T).image (label (!s))
  let B := X.G.image (label (!s))
  have hf : ∀ z ∈ F, ∀ i, |z i| < (q:ℤ) := by
    intro z hz i
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp'
    exact (box_label (X.box _ hx) (X.box _ hy) (!s) i).trans_lt hq₂
  have hB : B ⊆ F := Finset.image_subset_image X.sub
  obtain ⟨p,C,hc,hp',hv,hw⟩ := construction X.nonempty hq₁ hq₂ hd X.box X.sphere s X.G
    (show 0 ≤ X.L by unfold TypeData.L; positivity) X.fiber B F (Finset.Subset.refl _)
    (fun _ hx => Finset.mem_image_of_mem _ hx) (fun z hz => hf z (hB hz)) hf hm H.ht rfl hp
    (X.error H hq' hl hu) (show 0 < N by exact_mod_cast hn) (by unfold m; linarith)
  exact target_clean ht (show 0 ≤ m by linarith) hu C hc hp'
    (hv.trans (label_budget H.ha hb hq' X.lower hu X.typical))
    (hw.trans (label_budget H.ha hb hq' X.lower hu X.full))

open Lean in
run_cmd do
  for n in #[``labelLimit, ``TypeData.prescribed] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
