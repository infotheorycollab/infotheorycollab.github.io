import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ShiftGap
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Courtade
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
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


theorem fisher_budgets (h : isotropic E) (hq : finiteLaw Q) (hp : finiteLaw P)
    {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive) :
    ∃ a b : ℝ,
      ENNReal.ofReal a ≤ CR.fisher Q S.toLinearMap.toContinuousLinearMap ∧
      ENNReal.ofReal b ≤ CR.fisher P S.toLinearMap.toContinuousLinearMap ∧
      rootDet S.toLinearMap * power (Q ∗ P) ≤
        power Q * power P * ((a+b) / finrank ℝ E) := by
  let C := S.toLinearMap.toContinuousLinearMap
  let p := power Q * power P
  let q := rootDet S.toLinearMap * power (Q ∗ P)
  let d : ℝ := finrank ℝ E
  have hd : 0 < d := by unfold d; exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  have hpos : 0 < p := mul_pos (power_pos _) (power_pos _)
  have he : p * ((q*d/p) / d) = q := by field_simp
  by_cases hqTop : CR.fisher Q C = ∞
  · refine ⟨q*d/p,0,by change _ ≤ CR.fisher Q C; simp [hqTop],
      by simp,?_⟩
    rw [add_zero]
    exact he.ge
  by_cases hpTop : CR.fisher P C = ∞
  · refine ⟨0,q*d/p,by simp,by change _ ≤ CR.fisher P C; simp [hpTop],?_⟩
    rw [zero_add]
    exact he.ge
  let a := (CR.fisher Q C).toReal
  let b := (CR.fisher P C).toReal
  have ha : ENNReal.ofReal a = CR.fisher Q C := ENNReal.ofReal_toReal hqTop
  have hb : ENNReal.ofReal b = CR.fisher P C := ENNReal.ofReal_toReal hpTop
  exact ⟨a,b,ha.le,hb.le,anisotropic h hq hp hs ENNReal.toReal_nonneg ENNReal.toReal_nonneg ha.ge hb.ge⟩

/-- An eventual simultaneous lower bound for all members of a family
whose centered tails and power have uniform bounds. -/
theorem uniform_slope {ι : Type*} {W : ι → Measure E} [∀ i, IsProbabilityMeasure (W i)]
    (hp : finiteLaw P) (hq : finiteLaw Q) (hw : ∀ i, finiteLaw (W i))
    {C : E →L[ℝ] E} (hc : ∀ i, Moments (center (W i)) C)
    {m : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 0))
    (hu : ∀ i (n : ℕ), tail (center (W i)) n ≤ m n) (hC : C.IsPositive) (hn : C ≠ 0)
    {a b U r : ℝ} (ha : ENNReal.ofReal a ≤ CR.fisher Q C)
    (hb : ENNReal.ofReal b ≤ CR.fisher P C) (hU : ∀ i, power (W i) ≤ U)
    (hr : r < power Q * power P * ((a+b) / finrank ℝ E) - U * power (Q ∗ P)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, r ≤ commonGap Q P (W i) t := by
  by_contra h
  have hf : ∃ᶠ t in 𝓝[>] (0:ℝ), ¬ ∀ i, r ≤ commonGap Q P (W i) t := not_eventually.mp h
  obtain ⟨t,ht,hs⟩ := exists_seq_forall_of_frequently hf
  have hb' (n : ℕ) : ∃ i, commonGap Q P (W i) (t n) < r := by
    simpa only [not_forall,not_le] using hs n
  choose i hi using hb'
  obtain ⟨n,hgood⟩ := (centered_slope hp hq (fun n => hw (i n)) ht (fun n => hc (i n))
    hm (fun n => hu (i n)) hC hn ha hb (fun n => hU (i n)) hr).exists
  exact (hi n).not_ge hgood

theorem uniform_strict (h : isotropic E) (hp : finiteLaw P) (hq : finiteLaw Q)
    {ι : Type*} {W : ι → Measure E} [∀ i, IsProbabilityMeasure (W i)]
    (hw : ∀ i, finiteLaw (W i)) {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (hc : ∀ i, Moments (center (W i)) S.toLinearMap.toContinuousLinearMap)
    {m : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 0))
    (hu : ∀ i (n : ℕ), tail (center (W i)) n ≤ m n)
    {γ : ℝ} (hg : 0 < γ) (hgap : ∀ i, γ ≤ rootDet S.toLinearMap - power (W i)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, 0 < commonGap Q P (W i) t := by
  let C := S.toLinearMap.toContinuousLinearMap
  have hC : C.IsPositive := S.toLinearMap.isPositive_toContinuousLinearMap_iff.mpr hs
  have hn : C ≠ 0 := by
    obtain ⟨v,hv⟩ := exists_ne (0:E)
    intro he
    apply hv
    exact S.injective (by simpa [C] using congrArg (fun A : E →L[ℝ] E => A v) he)
  obtain ⟨a,b,ha,hb,hz⟩ := fisher_budgets h hq hp hs
  let r := γ * power (Q ∗ P) / 2
  have hr : 0 < r := half_pos (mul_pos hg (power_pos _))
  have hh : r < power Q * power P * ((a+b) / finrank ℝ E) -
      (rootDet S.toLinearMap-γ)*power (Q ∗ P) := by
    dsimp [r]
    linarith [mul_pos hg (power_pos (Q ∗ P))]
  filter_upwards [uniform_slope hp hq hw hc hm hu hC hn ha hb
    (fun i => by linarith [hgap i]) hh] with t ht i
  exact hr.trans_le (ht i)

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.fisher_budgets, ``Reverse.uniform_slope, ``Reverse.uniform_strict] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
