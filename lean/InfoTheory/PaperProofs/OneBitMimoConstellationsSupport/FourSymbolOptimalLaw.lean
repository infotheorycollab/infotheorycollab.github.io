import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolSupport
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowAtomicOptimality

/-! The common output law fixes the positive masses on the four localized maximizers. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set
open scoped BigOperators

/-- The unique masses compatible with zero sign means and output correlation `r`. -/
noncomputable def fourSymbolMass (r mPos mNeg : ℝ) (y : Bool × Bool) : ℝ :=
  if y.1 = y.2 then (r - mNeg) / (2 * (mPos - mNeg)) else (mPos - r) / (2 * (mPos - mNeg))

theorem fourSymbolMass_antipodal (r mPos mNeg : ℝ) (y : Bool × Bool) :
    fourSymbolMass r mPos mNeg (!y.1, !y.2) = fourSymbolMass r mPos mNeg y := by
  rcases y with ⟨a, b⟩
  cases a <;> cases b <;> rfl

private theorem largeOrthant_signedMeans (a₁ a₂ x : Fin 2 → ℝ) (y : Bool × Bool)
    (hy : receiveSigns a₁ a₂ x = y)
    (hM : absoluteMargins a₁ a₂ x ∈ Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ)) :
    (82/100 : ℝ) < outputSign y.1 * gaussianSignMean (rowReadout a₁ x) ∧
      (82/100 : ℝ) < outputSign y.2 * gaussianSignMean (rowReadout a₂ x) := by
  have h₁ := congrArg Prod.fst hy
  have h₂ := congrArg Prod.snd hy
  change decide (0 ≤ rowReadout a₁ x) = y.1 at h₁
  change decide (0 ≤ rowReadout a₂ x) = y.2 at h₂
  have hs (b : Bool) : outputSign b * outputSign b = 1 := by cases b <;> norm_num [outputSign]
  constructor
  · have hm := signMean_above_point_eight_two hM.1
    rw [gaussianSignMean_abs_with_sign (rowReadout a₁ x), h₁, ← mul_assoc, hs, one_mul]
    exact hm
  · have hm := signMean_above_point_eight_two hM.2
    rw [gaussianSignMean_abs_with_sign (rowReadout a₂ x), h₂, ← mul_assoc, hs, one_mul]
    exact hm

/-- Localization and strict orthant convexity determine every capacity optimizer,
including the antipodal support, positive masses and unique input law. -/
theorem fourSymbol_unique_law_of_localization {a₁ a₂ : Fin 2 → ℝ} (hd : twoRowDet a₁ a₂ ≠ 0)
    {P price : ℝ} (hP : 0 ≤ P) (hprice₀ : 0 < price)
    (hprice : GaussianPowerSupergradient ![a₁, a₂] P price)
    {μ : ProbabilityMeasure (Fin 2 → ℝ)} (hμ : μ ∈ powerFeasible 2 P)
    (hC : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P)
    (hr : |twoOutputCorrelation a₁ a₂ μ| < (11/100 : ℝ))
    (hβ : |logOdds (twoOutputCorrelation a₁ a₂ μ)| ≤ (12/100 : ℝ))
    (hM : ∀ ν : ProbabilityMeasure (Fin 2 → ℝ), ν ∈ powerFeasible 2 P →
      gaussianMimoInformation ![a₁, a₂] ν = gaussianMimoCapacity ![a₁, a₂] P →
      ∀ x ∈ ν.toMeasure.support,
        (3/2 : ℝ) < |rowReadout a₁ x| ∧ (3/2 : ℝ) < |rowReadout a₂ x|) :
    ∃ p q : Fin 2 → ℝ,
      receiveSigns a₁ a₂ p = (true, true) ∧ receiveSigns a₁ a₂ q = (true, false) ∧
      Function.Injective (fourOrthantPoints p q) ∧ μ.toMeasure.support = range (fourOrthantPoints p q) ∧
      (∀ y, receiveSigns a₁ a₂ (fourOrthantPoints p q y) = y) ∧
      (∀ y : Bool × Bool, let x := fourOrthantPoints p q y
        (μ.toMeasure {x}).toReal = fourSymbolMass (twoOutputCorrelation a₁ a₂ μ)
          (reconstructionMoments a₁ a₂ p 1) (reconstructionMoments a₁ a₂ q 1) y ∧
        (1/8 : ℝ) < (μ.toMeasure {x}).toReal) ∧
      ∀ ν : ProbabilityMeasure (Fin 2 → ℝ), ν ∈ powerFeasible 2 P →
        gaussianMimoInformation ![a₁, a₂] ν = gaussianMimoCapacity ![a₁, a₂] P → ν = μ := by
  classical
  let r := twoOutputCorrelation a₁ a₂ μ
  let β := logOdds r
  let F := twoDualPayoff a₁ a₂ β price
  let S := {x | (∀ w, F w ≤ F x) ∧ absoluteMargins a₁ a₂ x ∈ Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ)}
  have hcover (ν : ProbabilityMeasure (Fin 2 → ℝ)) (hν : ν ∈ powerFeasible 2 P)
      (hCν : gaussianMimoInformation ![a₁, a₂] ν = gaussianMimoCapacity ![a₁, a₂] P) :
      ν.toMeasure.support ⊆ S := by
    have hout := gaussianMimoOutput_unique ![a₁, a₂] hP hν hμ hCν hC
    have hrEq : twoOutputCorrelation a₁ a₂ ν = r :=
      congrArg (fun m : (Fin 2 → Bool) → ℝ =>
        m ![false, false] + m ![true, true] - m ![false, true] - m ![true, false]) hout
    obtain ⟨hbound, heq⟩ := twoDualPayoff_optimal a₁ a₂ hP hprice₀.le hprice hν hCν
    simp only [hrEq] at hbound heq
    intro x hx
    exact ⟨fun w => (hbound w).trans_eq (heq x hx).symm,
      (hM ν hν hCν x hx).1.le, (hM ν hν hCν x hx).2.le⟩
  obtain ⟨⟨p₀, hp₀, hp₀sign⟩, ⟨q₀, hq₀, hq₀sign⟩⟩ :=
    exists_support_point_both_receive_parities a₁ a₂ μ (hM μ hμ hC) hr
  obtain ⟨p, hp, q, hq, hpSign, hqSign, hS, hinj, hsign⟩ :=
    fourSymbol_large_maximizers_eq hd hβ hprice₀.le
      ⟨p₀, hcover μ hμ hC hp₀, hp₀sign⟩ ⟨q₀, hcover μ hμ hC hq₀, hq₀sign⟩
  let x := fourOrthantPoints p q
  let mPos := reconstructionMoments a₁ a₂ p 1
  let mNeg := reconstructionMoments a₁ a₂ q 1
  let w := fourSymbolMass r mPos mNeg
  have hps := largeOrthant_signedMeans a₁ a₂ p (true, true) hpSign hp.2
  have hqs := largeOrthant_signedMeans a₁ a₂ q (true, false) hqSign hq.2
  norm_num [outputSign] at hps hqs
  have ha : 0 < gaussianSignMean (rowReadout a₁ p) := by linarith only [hps.1]
  have hb : 0 < gaussianSignMean (rowReadout a₂ p) := by linarith only [hps.2]
  have hc : 0 < gaussianSignMean (rowReadout a₁ q) := by linarith only [hqs.1]
  have hd' : gaussianSignMean (rowReadout a₂ q) < 0 := by linarith only [hqs.2]
  have hmp : (6724/10000 : ℝ) < mPos := by
    rw [show mPos = _ from twoRowCorrelation_eq a₁ a₂ p]
    calc
      _ = (41/50 : ℝ) * (41/50) := by norm_num
      _ < _ := mul_lt_mul hps.1 hps.2.le (by norm_num) ha.le
  have hmq : mNeg < -(6724/10000 : ℝ) := by
    rw [show mNeg = _ from twoRowCorrelation_eq a₁ a₂ q]
    have hprod : (41/50 : ℝ) * (41/50) <
        gaussianSignMean (rowReadout a₁ q) * -gaussianSignMean (rowReadout a₂ q) :=
      mul_lt_mul hqs.1 hqs.2.le (by norm_num) hc.le
    linarith only [hprod]
  have hden : 0 < 2 * (mPos - mNeg) := by linarith only [hmp, hmq]
  have hden_le : 2 * (mPos - mNeg) ≤ 4 := by
    have h₁ : mPos ≤ 1 := (abs_le.mp (abs_twoRowCorrelation_le a₁ a₂ p)).2
    have h₂ : -1 ≤ mNeg := (abs_le.mp (abs_twoRowCorrelation_le a₁ a₂ q)).1
    linarith only [h₁, h₂]
  have hw' (y : Bool × Bool) : (1/8 : ℝ) < w y := by
    unfold w fourSymbolMass
    split
    · exact (lt_div_iff₀ hden).2 (by linarith only [(abs_lt.mp hr).1, hmq, hden_le])
    · exact (lt_div_iff₀ hden).2 (by linarith only [(abs_lt.mp hr).2, hmp, hden_le])
  have hw (y : Bool × Bool) : 0 < w y := (by norm_num : (0 : ℝ) < 1/8).trans (hw' y)
  have hlaw (ν : ProbabilityMeasure (Fin 2 → ℝ)) (hν : ν ∈ powerFeasible 2 P)
      (hCν : gaussianMimoInformation ![a₁, a₂] ν = gaussianMimoCapacity ![a₁, a₂] P) :
      (∀ y, (ν.toMeasure {x y}).toReal = w y) ∧
        ∃ hsum : ∑ y, w y = 1, atomicInput x w (fun y => (hw y).le) hsum = ν := by
    let v := fun y => (ν.toMeasure {x y}).toReal
    have hνS : ν.toMeasure.support ⊆ range x := (hcover ν hν hCν).trans (le_of_eq hS)
    obtain ⟨hv, hsum, he⟩ := atomicInput_eq_of_support_subset_range ν x hinj hνS
    have hMv := atomicInput_moments_of_optimal a₁ a₂ hP hprice₀ hprice hμ hC x v hv hsum
      (he.symm ▸ hν) (he.symm ▸ hCν)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := fourOrthantWeights_eq v ha hb hc hd' hsum hMv
    simp only [← twoRowCorrelation_eq] at h₁ h₃
    have hvw : v = w := by
      funext y
      rcases y with ⟨s,t⟩
      cases s <;> cases t
      · simpa [w, fourSymbolMass, mPos, mNeg] using h₂.trans h₁
      · simpa [w, fourSymbolMass, mPos, mNeg] using h₄.trans h₃
      · simpa [w, fourSymbolMass, mPos, mNeg] using h₃
      · simpa [w, fourSymbolMass, mPos, mNeg] using h₁
    refine ⟨fun y => congrFun hvw y, ?_⟩
    have hsum' : ∑ y, w y = 1 := hvw ▸ hsum
    have htransfer (weights : Bool × Bool → ℝ) (hwEq : weights = v)
        (h₀ : ∀ i, 0 ≤ weights i) (h₁ : ∑ i, weights i = 1) :
        atomicInput x weights h₀ h₁ = ν := by
      subst weights
      exact he
    exact ⟨hsum', htransfer w hvw.symm (fun y => (hw y).le) hsum'⟩
  obtain ⟨hmass, hsum, hμEq⟩ := hlaw μ hμ hC
  have hsupp : μ.toMeasure.support = range x := by
    apply Subset.antisymm ((hcover μ hμ hC).trans (le_of_eq hS))
    rintro _ ⟨y, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    have hy : 0 < μ.toMeasure {x y} := (ENNReal.toReal_pos_iff.mp ((hmass y).symm ▸ hw y)).1
    exact hy.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  refine ⟨p, q, hpSign, hqSign, hinj, hsupp, hsign, fun y => ⟨hmass y, (hmass y).symm ▸ hw' y⟩, ?_⟩
  intro ν hν hCν
  obtain ⟨_, hsum', hνEq⟩ := hlaw ν hν hCν
  exact hνEq.symm.trans hμEq

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``fourSymbolMass, ``fourSymbolMass_antipodal, ``fourSymbol_unique_law_of_localization] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
