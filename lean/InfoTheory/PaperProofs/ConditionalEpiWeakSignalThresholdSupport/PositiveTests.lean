import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Deficits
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


open scoped ContDiff

theorem select_test {C : E →L[ℝ] E} {a : ℝ} (ha : 0 ≤ a)
    (h : ENNReal.ofReal a < CR.fisher Q C) :
    ∃ φ : E → E, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ a < CR.objective Q C φ := by
  unfold CR.fisher at h
  obtain ⟨φ,hφ⟩ := lt_iSup_iff.mp h
  obtain ⟨hs,hc⟩ := lt_iSup_iff.mp hφ
  obtain ⟨hk,hobj⟩ := lt_iSup_iff.mp hc
  exact ⟨φ,hs,hk,(ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).mp hobj⟩

theorem choose_strict_tests (h : isotropic E) (hp : finiteLaw P) (hq : finiteLaw Q)
    {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive) {w : ℝ}
    (hw : w < rootDet S.toLinearMap) :
    let C := S.toLinearMap.toContinuousLinearMap
    ∃ φ ψ : E → E, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      0 < CR.objective Q C φ ∧ 0 < CR.objective P C ψ ∧
      0 < power Q * power P *
        ((CR.objective Q C φ + CR.objective P C ψ) / finrank ℝ E) - w*power (Q ∗ P) := by
  dsimp only
  let C := S.toLinearMap.toContinuousLinearMap
  have hC := C.isPositive_toLinearMap_iff.mpr hs
  have hn := positive_equiv_ne_zero S
  obtain ⟨a,b,ha,hb,hm⟩ := fisher_budgets h hq hp hs
  let f (ε : ℝ) := power Q * power P * ((a-ε+(b-ε)) / (finrank ℝ E : ℝ)) - w*power (Q ∗ P)
  have h₀ : 0 < f 0 := by
    dsimp [f]
    simp only [sub_zero]
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right hw (power_pos _)).trans_le hm)
  have hf : Continuous f := by unfold f; fun_prop
  have hv := (hf.tendsto 0).eventually (lt_mem_nhds h₀)
  obtain ⟨e,hepos,he⟩ := Filter.Eventually.exists <|
    Filter.Eventually.and (f := 𝓝[>] (0:ℝ)) self_mem_nhdsWithin
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds hv)
  change 0 < e at hepos
  have below {d : ℝ} {j : ℝ≥0∞} (hj : 0 < j) (hd : ENNReal.ofReal d ≤ j) :
      ENNReal.ofReal (max 0 (d-e)) < j := by
    by_cases hh : 0 < d-e
    · rw [max_eq_right hh.le]
      exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < d)).mpr (sub_lt_self _ hepos)).trans_le hd
    · rw [max_eq_left (le_of_not_gt hh),ENNReal.ofReal_zero]
      exact hj
  obtain ⟨φ,hφ,hcφ,hx⟩ := select_test (le_max_left 0 (a-e)) (below (fisher_pos hq.2 hC hn) ha)
  obtain ⟨ψ,hψ,hcψ,hy⟩ := select_test (le_max_left 0 (b-e)) (below (fisher_pos hp.2 hC hn) hb)
  refine ⟨φ,ψ,hφ,hcφ,hψ,hcψ,(le_max_left 0 _).trans_lt hx,(le_max_left 0 _).trans_lt hy,?_⟩
  refine he.trans_le (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right
      (add_le_add ((le_max_right 0 _).trans hx.le) ((le_max_right 0 _).trans hy.le))
      (by positivity)) (mul_nonneg (power_pos Q).le (power_pos P).le)) _)

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.select_test, ``Reverse.choose_strict_tests] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
