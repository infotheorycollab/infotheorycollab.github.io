import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Model
import Mathlib.Topology.Order.LeftRight

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


theorem extZero_cont (hf : ∀ x, 0 < x → ContinuousAt f x) (h : FiniteZero f) :
    ContinuousOn (extZero f) (Ici 0) := by
  intro x hx
  rcases (show 0 ≤ x from hx).eq_or_lt with e|e
  · subst x
    rw [← continuousWithinAt_Ioi_iff_Ici]
    obtain ⟨z,hz⟩ := h
    change Tendsto _ _ (𝓝 (extZero f 0))
    have eh : extZero f 0 = z := by simp [extZero,hz.limUnder_eq]
    rw [eh]
    exact hz.congr' (eventually_mem_nhdsWithin.mono fun _ ht => (extZero_pos ht).symm)
  · exact ((hf x e).congr (eventually_gt_nhds e |>.mono fun _ ht =>
      (extZero_pos ht).symm)).continuousWithinAt

theorem bounded_ratio (W : Chan X Y) (y : Y) (x : X) (hx : 0 < p.w x) :
    W.W y x / (W.out p).w y ∈ Icc (0:ℝ) (p.w x)⁻¹ := by
  refine ⟨div_nonneg (W.nn _ _) ((W.out p).nn _),?_⟩
  rcases ((W.out p).nn y).eq_or_lt with h|h
  · rw [← h,div_zero]; positivity
  rw [div_le_iff₀ h, ← div_eq_inv_mul,le_div_iff₀ hx,mul_comm]
  exact p.term (W.nn y) x

theorem tendsto_weighted {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (W : Chan X Y) (V : ℝ → Chan X Y) (y : Y) (x : X)
    (hv : Tendsto (fun t => (V t).W y x) (𝓝[>] 0) (𝓝 (W.W y x)))
    (hq : Tendsto (fun t => ((V t).out p).w y) (𝓝[>] 0) (𝓝 ((W.out p).w y))) :
    Tendsto (fun t => p.w x * (((V t).out p).w y *
      g ((V t).W y x/((V t).out p).w y))) (𝓝[>] 0)
      (𝓝 (p.w x*((W.out p).w y*g (W.W y x/(W.out p).w y)))) := by
  rcases (p.nn x).eq_or_lt with hx|hx
  · simp [← hx]
  apply tendsto_const_nhds.mul
  rcases ((W.out p).nn y).eq_or_lt with hy|hy
  · obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := (p.w x)⁻¹)).exists_bound_of_continuousOn
      (hg.mono Icc_subset_Ici_self)
    rw [← hy,zero_mul]
    rw [← hy] at hq
    have hl := hq.mul_const (-M)
    have hu := hq.mul_const M
    rw [zero_mul] at hl hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    · exact fun t => mul_le_mul_of_nonneg_left
        (abs_le.mp (by simpa [Real.norm_eq_abs] using hM _ (bounded_ratio (V t) y x hx))).1
        (((V t).out p).nn y)
    · exact fun t => mul_le_mul_of_nonneg_left
        (abs_le.mp (by simpa [Real.norm_eq_abs] using hM _ (bounded_ratio (V t) y x hx))).2
        (((V t).out p).nn y)
  · exact hq.mul (hg.continuousWithinAt (bounded_ratio W y x hx).1 |>.tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hv.div hq hy.ne',
        (Eventually.of_forall fun t => (bounded_ratio (V t) y x hx).1)⟩))

open Lean in
run_cmd do
  for n in #[``extZero_cont, ``bounded_ratio, ``tendsto_weighted] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
