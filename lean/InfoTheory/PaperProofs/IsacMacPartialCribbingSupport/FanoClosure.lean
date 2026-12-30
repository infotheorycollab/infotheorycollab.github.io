import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.BinaryFano
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
namespace Xor

theorem fano_concave : ConcaveOn ℝ (Ici 0) fano := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have u := cap_range hx
  have v := cap_range hy
  have hc := strictConcave_binEntropy.concaveOn.2
    (show cap x ∈ Icc (0:ℝ) 1 from ⟨u.1,u.2.trans (by norm_num)⟩)
    (show cap y ∈ Icc (0:ℝ) 1 from ⟨v.1,v.2.trans (by norm_num)⟩) ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  have h : a*cap x+b*cap y ≤ cap (a*x+b*y) := by
    refine le_min ?_ ?_
    · have h₁ := mul_le_mul_of_nonneg_left u.2 ha
      have h₂ := mul_le_mul_of_nonneg_left v.2 hb
      linarith only [h₁,h₂,hab]
    · have h₁ := mul_le_mul_of_nonneg_left (show cap x ≤ 2*x from min_le_right _ _) ha
      have h₂ := mul_le_mul_of_nonneg_left (show cap y ≤ 2*y from min_le_right _ _) hb
      linarith only [h₁,h₂]
  have hl := add_nonneg (mul_nonneg ha u.1) (mul_nonneg hb v.1)
  apply le_trans _ (binary_mono hl h (cap_range (by positivity)).2)
  unfold fano binary
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hc (log_nonneg (by norm_num))

theorem fano_closed {I : Set Point} (p q : Point →ₗ[ℝ] ℝ)
    (hp : Continuous p) (hq : Continuous q)
    (h : ∀ x ∈ I, 0 ≤ q x ∧ p x ≤ fano (q x)) :
    ∀ x ∈ closure (convexHull ℝ I), 0 ≤ q x ∧ p x ≤ fano (q x) := by
  let S := {x : Point | 0 ≤ q x ∧ p x ≤ fano (q x)}
  have cl : IsClosed S := by
    have hf : Continuous fano := by unfold fano binary cap; fun_prop
    exact (isClosed_le continuous_const hq).inter (isClosed_le hp (hf.comp hq))
  have cv : Convex ℝ S := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
    change 0 ≤ q _ ∧ p _ ≤ fano (q _)
    rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul]
    exact ⟨add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy),
      (add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)).trans
        (fano_concave.2 hx hy ha hb hab)⟩
  exact fun _ hx => closure_minimal (convexHull_min (fun x hx => h x hx) cv) cl hx
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.fano_concave, ``Xor.fano_closed] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
