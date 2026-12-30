import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowAtomicOptimality
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCorrelation

/-! Optimal constellations with the manuscript's five-point and three-orbit bounds. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set
open scoped BigOperators

variable {n : ℕ}

theorem twoDualPayoff_even (a₁ a₂ x : Fin n → ℝ) (b price : ℝ) :
    twoDualPayoff a₁ a₂ b price (-x) = twoDualPayoff a₁ a₂ b price x := by
  have h (t : ℝ) : gaussianDivergence (-t) = gaussianDivergence t := by
    simp only [gaussianDivergence, neg_neg, gaussianPlus_neg, binEntropy_one_sub]
  simp only [twoDualPayoff, twoAmplitude, twoRowCorrelation_eq, rowReadout_neg,
    gaussianSignMean_odd, neg_mul_neg, h, inputPower, Pi.neg_apply, neg_sq]

/-- The two signs of an antipodal orbit representative. -/
def antipodalPoint {κ : Type} (z : κ → Fin n → ℝ) (i : κ × Bool) : Fin n → ℝ :=
  if i.2 then z i.1 else -z i.1

private noncomputable def antipodalWeight {κ : Type} (p : κ → ℝ) (i : κ × Bool) : ℝ := p i.1 / 2

private theorem antipodalWeight_sum {κ : Type} [Fintype κ] (p : κ → ℝ) (hsum : ∑ i, p i = 1) :
    ∑ i, antipodalWeight p i = 1 := by
  rw [Fintype.sum_prod_type, ← hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [antipodalWeight]

private theorem antipodalInput_symmetric {κ : Type} [Fintype κ]
    (z : κ → Fin n → ℝ) (p : κ → ℝ) (h₀ : ∀ i, 0 ≤ antipodalWeight p i)
    (h₁ : ∑ i, antipodalWeight p i = 1) :
    let ν := atomicInput (antipodalPoint z) (antipodalWeight p) h₀ h₁
    ν.toMeasure.map Neg.neg = ν.toMeasure := by
  let f := fun x : Fin n → ℝ => -x
  have hmeas : Measurable f := continuous_neg.measurable
  change Measure.map f (∑ i, ENNReal.ofReal (antipodalWeight p i) • Measure.dirac (antipodalPoint z i)) = _
  rw [← Measure.mapₗ_apply_of_measurable hmeas, map_sum]
  change (∑ i, Measure.mapₗ f (ENNReal.ofReal (antipodalWeight p i) • Measure.dirac (antipodalPoint z i))) =
    ∑ i, ENNReal.ofReal (antipodalWeight p i) • Measure.dirac (antipodalPoint z i)
  simp_rw [Measure.mapₗ_apply_of_measurable hmeas, Measure.map_smul _ hmeas.aemeasurable,
    Measure.map_dirac, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool, antipodalWeight, antipodalPoint, if_true, Bool.false_eq_true, if_false, f, neg_neg]
  exact add_comm _ _

/-- A two-row optimum with finite support yields an equally good five-point law
and an equally good centrally symmetric law on three antipodal orbits. -/
theorem optimal_twoRow_support_compression (a₁ a₂ : Fin n → ℝ) {P price : ℝ}
    (hP : 0 ≤ P) (hp : 0 < price) (hprice : GaussianPowerSupergradient ![a₁, a₂] P price)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hC : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P)
    (hfinite : μ.toMeasure.support.Finite) :
    let F := twoDualPayoff a₁ a₂ (logOdds (twoOutputCorrelation a₁ a₂ μ)) price
    let S := {x | ∀ y, F y ≤ F x}
    let optimal := fun ν : ProbabilityMeasure (Fin n → ℝ) =>
      ν ∈ powerFeasible n P ∧ gaussianMimoInformation ![a₁, a₂] ν = gaussianMimoCapacity ![a₁, a₂] P
    (∃ ν, optimal ν ∧ ν.toMeasure.support ⊆ S ∧ ν.toMeasure.support.ncard ≤ 5) ∧
      ∃ ν, optimal ν ∧ ν.toMeasure.map Neg.neg = ν.toMeasure ∧
        ∃ (κ : Type) (_ : Fintype κ) (z : κ → Fin n → ℝ), Fintype.card κ ≤ 3 ∧
          ν.toMeasure.support ⊆ Set.range (antipodalPoint z) ∧ Set.range (antipodalPoint z) ⊆ S := by
  dsimp only
  let r := twoOutputCorrelation a₁ a₂ μ
  let b := logOdds r
  let F := twoDualPayoff a₁ a₂ b price
  let S := {x | ∀ y, F y ≤ F x}
  have hopt := twoDualPayoff_optimal a₁ a₂ hP hp.le hprice hμ hC
  have hsubset : μ.toMeasure.support ⊆ S := by
    intro x hx y
    exact (hopt.1 y).trans_eq (hopt.2 x hx).symm
  have hSneg : ∀ x ∈ S, -x ∈ S := by
    intro x hx y
    change F y ≤ F (-x)
    rw [show F (-x) = F x from twoDualPayoff_even a₁ a₂ x b price]
    exact hx y
  obtain ⟨ι, hι, x, w, hw, hsum, hx, hEq⟩ := atomicInput_eq_of_finite_support μ hfinite
  have hA := atomicInput_moments_of_optimal a₁ a₂ hP hp hprice hμ hC x w hw hsum
    (by simpa only [hEq] using hμ) (by simpa only [hEq] using hC)
  have hxs (i : ι) : x i ∈ S := hsubset (hx i)
  constructor
  · obtain ⟨κ, hκ, z, p, hcard, hz, hp', hsum', hMom⟩ :=
      reconstruct_on_five a₁ a₂ S x w hxs hw hsum hA
    let ν := atomicInput z p (fun i => (hp' i).le) hsum'
    have hn := atomicInput_support_subset_range z p (fun i => (hp' i).le) hsum'
    have hrange : Set.range z ⊆ S := by rintro _ ⟨i, rfl⟩; exact hz i
    refine ⟨ν, atomicInput_optimal_of_moments a₁ a₂ hP hp.le hprice hμ hC z p
      (fun i => (hp' i).le) hsum' hMom (fun i => hz i), hn.trans hrange, ?_⟩
    have hcardz : (Set.range z).ncard ≤ Fintype.card κ := by
      simpa only [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card] using
        (Set.ncard_image_le (f := z) (s := (Set.univ : Set κ)))
    exact (Set.ncard_le_ncard hn (Set.finite_range z)).trans (hcardz.trans hcard)
  · have hOrbit : ∑ i, w i • orbitMoments a₁ a₂ (x i) = ![P,r] := by
      funext j
      fin_cases j
      · change (∑ i, w i • orbitMoments a₁ a₂ (x i)) 0 = (![P, r] : Fin 2 → ℝ) 0
        simpa only [orbitMoments, reconstructionMoments, Finset.sum_apply, Pi.smul_apply,
          Matrix.cons_val_zero] using congrFun hA 0
      · change (∑ i, w i • orbitMoments a₁ a₂ (x i)) 1 = (![P, r] : Fin 2 → ℝ) 1
        simpa only [orbitMoments, reconstructionMoments, Finset.sum_apply, Pi.smul_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero] using congrFun hA 1
    obtain ⟨κ, hκ, z, p, hcard, hz, hp', hsum', hMom⟩ :=
      reconstruct_on_three_orbits a₁ a₂ S hSneg x w hxs hw hsum hOrbit
    let y := antipodalPoint z
    let q := antipodalWeight p
    have hq (i : κ × Bool) : 0 ≤ q i := div_nonneg (hp' i.1).le (by norm_num)
    have hs : ∑ i, q i = 1 := antipodalWeight_sum p hsum'
    let ν := atomicInput y q hq hs
    have hys (i : κ × Bool) : y i ∈ S := by
      rcases i with ⟨i, s⟩
      cases s
      · exact (hz i).2
      · exact (hz i).1
    have hMom' : ∑ i, q i • reconstructionMoments a₁ a₂ (y i) = ![P,r,0,0] := by
      rw [Fintype.sum_prod_type, ← hMom]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_bool]
      simp only [q, y, antipodalWeight, antipodalPoint, if_true, Bool.false_eq_true, if_false,
        smul_add, smul_smul]
      rw [div_eq_mul_inv, one_div]
    refine ⟨ν, atomicInput_optimal_of_moments a₁ a₂ hP hp.le hprice hμ hC y q hq hs hMom'
      (fun i => hys i), antipodalInput_symmetric z p hq hs, κ, hκ, z, hcard,
      atomicInput_support_subset_range y q hq hs, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hys i

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``twoDualPayoff_even, ``optimal_twoRow_support_compression] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
