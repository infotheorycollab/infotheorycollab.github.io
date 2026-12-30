import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.StrictDeficits
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

variable [MeasurableSpace E] [BorelSpace E] {P Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
open Weak Ent


theorem fixed_slope {W : Measure E} [IsProbabilityMeasure W]
    (hp : finiteLaw P) (hq : finiteLaw Q) (hw : finiteLaw W)
    {C : E →L[ℝ] E} (hc : Moments (center W) C) (hC : C.IsPositive) (hn : C ≠ 0)
    {a b r : ℝ} (ha : ENNReal.ofReal a ≤ CR.fisher Q C) (hb : ENNReal.ofReal b ≤ CR.fisher P C)
    (hr : r < power Q * power P * ((a+b) / finrank ℝ E) - power W * power (Q ∗ P)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), r ≤ commonGap Q P W t := by
  have h := uniform_slope (W := fun _ : Unit => W) hp hq (fun _ => hw)
    (fun _ => hc) (tail_limit (center_second W hw.2)) (fun _ _ => le_rfl)
    hC hn ha hb (fun _ => le_rfl) hr
  exact h.mono fun _ ht => ht ()

theorem finite_slope_exact {W : Measure E} [IsProbabilityMeasure W]
    (hp : finiteLaw P) (hq : finiteLaw Q) (hw : finiteLaw W)
    {C : E →L[ℝ] E} (hc : Moments (center W) C) (hC : C.IsPositive) (hn : C ≠ 0)
    (hX : CR.fisher Q C ≠ ∞) (hY : CR.fisher P C ≠ ∞) {r : ℝ}
    (hr : r < power Q * power P * (((CR.fisher Q C).toReal +
      (CR.fisher P C).toReal) / finrank ℝ E) - power W * power (Q ∗ P)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), r ≤ commonGap Q P W t :=
  fixed_slope hp hq hw hc hC hn (ENNReal.ofReal_toReal hX).le (ENNReal.ofReal_toReal hY).le hr

theorem infinite_slope_exact {W : Measure E} [IsProbabilityMeasure W]
    (hp : finiteLaw P) (hq : finiteLaw Q) (hw : finiteLaw W)
    {C : E →L[ℝ] E} (hc : Moments (center W) C) (hC : C.IsPositive) (hn : C ≠ 0)
    (hT : CR.fisher Q C = ∞ ∨ CR.fisher P C = ∞) (r : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), r ≤ commonGap Q P W t := by
  let p := power Q * power P
  let d : ℝ := finrank ℝ E
  let q := power W * power (Q ∗ P)
  have hp₀ : 0 < p := mul_pos (power_pos _) (power_pos _)
  have hd : 0 < d := by unfold d; exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  let a := (r+q+1)*d/p
  have he : p*(a/d)-q = r+1 := by unfold a;field_simp <;> ring
  have hm : r < p*(a/d)-q := by rw [he];exact lt_add_of_pos_right r zero_lt_one
  rcases hT with hX | hY
  · exact fixed_slope hp hq hw hc hC hn (show ENNReal.ofReal a ≤ CR.fisher Q C by simp [hX])
      (show ENNReal.ofReal 0 ≤ CR.fisher P C by simp) (by simpa [p,d,q] using hm)
  · exact fixed_slope hp hq hw hc hC hn (show ENNReal.ofReal 0 ≤ CR.fisher Q C by simp)
      (show ENNReal.ofReal a ≤ CR.fisher P C by simp [hY]) (by simpa [p,d,q] using hm)

theorem covariance_slope_floor (h : courtade E) {W : Measure E} [IsProbabilityMeasure W]
    (hp : finiteLaw P) (hq : finiteLaw Q) (hw : finiteLaw W)
    {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (hc : Moments (center W) S.toLinearMap.toContinuousLinearMap) {r : ℝ}
    (hr : r < power (Q ∗ P) * (rootDet S.toLinearMap - power W)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), r ≤ commonGap Q P W t := by
  obtain ⟨a,b,ha,hb,hz⟩ := fisher_budgets (extend_scalar h) hq hp hs
  refine fixed_slope hp hq hw hc (S.toLinearMap.isPositive_toContinuousLinearMap_iff.mpr hs)
    (positive_equiv_ne_zero S) ha hb (hr.trans_le ?_)
  rw [mul_sub,mul_comm (power (Q ∗ P)) (rootDet S.toLinearMap),
    mul_comm (power (Q ∗ P)) (power W)]
  exact sub_le_sub_right hz _

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.fixed_slope, ``Reverse.finite_slope_exact, ``Reverse.infinite_slope_exact, ``Reverse.covariance_slope_floor] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
