import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkTransfer
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolThresholdLaw

/-! Proposition 2. Certified capacity and unique optimal receive margins. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Real MeasureTheory Set

/-- This pair of absolute receive vectors occurs in the positive-first
orthants of some optimal input law, at the stated benchmark power. -/
def IsOptimalMargins (z : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
    ∃ μ ∈ powerFeasible 2 16, gaussianMimoInformation matrix μ = gaussianMimoCapacity matrix 16 ∧
    ∃ p ∈ μ.toMeasure.support, ∃ q ∈ μ.toMeasure.support,
      receiveSigns ![1,0] ![2,4] p = (true,true) ∧ receiveSigns ![1,0] ![2,4] q = (true,false) ∧
      z = (absoluteMargins ![1,0] ![2,4] p, absoluteMargins ![1,0] ![2,4] q)

set_option maxHeartbeats 400000

private theorem unique_margins {μ : ProbabilityMeasure (Fin 2 → ℝ)} {p q : Fin 2 → ℝ}
    (hu : ∀ ν ∈ powerFeasible 2 16,
      gaussianMimoInformation matrix ν = gaussianMimoCapacity matrix 16 → ν = μ)
    (hsupp : μ.toMeasure.support = range (fourOrthantPoints p q))
    (hsgn : ∀ i, receiveSigns ![1,0] ![2,4] (fourOrthantPoints p q i) = i) :
    ∀ b, IsOptimalMargins b → b =
      (absoluteMargins ![1,0] ![2,4] p, absoluteMargins ![1,0] ![2,4] q) := by
  rintro b ⟨ν,hν,hCν,p',hp',q',hq',hs',hj',rfl⟩
  have hνμ := hu ν hν hCν
  subst ν
  rw [hsupp] at hp' hq'
  obtain ⟨i,rfl⟩ := hp'
  obtain ⟨j,rfl⟩ := hq'
  rw [hsgn] at hs' hj'
  rw [hs',hj']
  rfl

private theorem full_moments {μ : ProbabilityMeasure (Fin 2 → ℝ)} {p q : Fin 2 → ℝ}
    (hμ : μ ∈ powerFeasible 2 16)
    (hC : gaussianMimoInformation matrix μ = gaussianMimoCapacity matrix 16)
    (hinj : Function.Injective (fourOrthantPoints p q))
    (hsupp : μ.toMeasure.support = range (fourOrthantPoints p q)) :
    let m := fun i => (μ.toMeasure {fourOrthantPoints p q i}).toReal
    ∑ i, m i = 1 ∧ ∑ i, m i • reconstructionMoments ![1,0] ![2,4] (fourOrthantPoints p q i) =
      ![16,twoOutputCorrelation ![1,0] ![2,4] μ,0,0] := by
  have hP : (0:ℝ) < 16 := by norm_num
  have ha : (![1,0] : Fin 2 → ℝ) ≠ 0 := by
    intro he
    have h := congrFun he 0
    norm_num at h
  obtain ⟨k,hk',hk,_⟩ := twoRow_optimal_finite_price (a₂ := ![2,4]) (Or.inl ha) hP hμ hC
  let m := fun i => (μ.toMeasure {fourOrthantPoints p q i}).toReal
  obtain ⟨hm,hsum,he⟩ := atomicInput_eq_of_support_subset_range μ (fourOrthantPoints p q)
    hinj hsupp.subset
  have hM := atomicInput_moments_of_optimal ![1,0] ![2,4] hP.le hk' hk hμ hC
    (fourOrthantPoints p q) m hm hsum (he.symm ▸ hμ) (he.symm ▸ hC)
  exact ⟨hsum,hM⟩

private theorem bound_at {μ : ProbabilityMeasure (Fin 2 → ℝ)}
    (hμ : μ ∈ powerFeasible 2 16)
    (hC : gaussianMimoInformation matrix μ = gaussianMimoCapacity matrix 16)
    {x y z t : ℝ} (hp : preimage 1 x y ∈ μ.toMeasure.support)
    (hq : preimage (-1) z t ∈ μ.toMeasure.support)
    (hx : 3/2 < x) (hy : 3/2 < y) (hz : 3/2 < z) (ht : 3/2 < t)
    {m : Bool × Bool → ℝ} (hsum : ∑ i, m i = 1) (hpair : ∀ i, 1/8 < m i)
    (hM : ∑ i, m i • reconstructionMoments ![1,0] ![2,4]
      (fourOrthantPoints (preimage 1 x y) (preimage (-1) z t) i) =
      ![16,twoOutputCorrelation ![1,0] ![2,4] μ,0,0]) :
    gaussianMimoCapacity matrix 16 / log 2 < 199661178433298042077/10^20 ∧
    |x - 3551886566665/10^12| < 2/10^12 ∧ |y - 7103774262889/10^12| < 2/10^12 ∧
    |z - 3452418788284/10^12| < 2/10^12 ∧ |t - 4040733048679/10^12| < 2/10^12 := by
  obtain ⟨w,hw,hw',hpwr,hr⟩ := orbit_equations (m := m) (x := x) (y := y) (z := z) (t := t)
    (r := twoOutputCorrelation ![1,0] ![2,4] μ) hsum hpair hM
  have trial := trial_parameters.2.2.2
  have h₁ : Tangent beta 1 trialA trialB x y :=
    tangent_at (Or.inl rfl) trial.1.le trial.2.1.le hx.le hy.le
  have h₂ : Tangent beta (-1) trialC trialD z t :=
    tangent_at (Or.inr rfl) trial.2.2.1.le trial.2.2.2.le hz.le ht.le
  exact (optimal_pair_bounds hμ hC hp hq hw hw' hpwr hr h₁ h₂).2

private theorem margin_errors {μ : ProbabilityMeasure (Fin 2 → ℝ)} {p q : Fin 2 → ℝ}
    (hμ : μ ∈ powerFeasible 2 16)
    (hC : gaussianMimoInformation matrix μ = gaussianMimoCapacity matrix 16)
    (hinj : Function.Injective (fourOrthantPoints p q))
    (hsupp : μ.toMeasure.support = range (fourOrthantPoints p q))
    (hs : receiveSigns ![1,0] ![2,4] p = (true,true))
    (hj : receiveSigns ![1,0] ![2,4] q = (true,false))
    (hp : p ∈ μ.toMeasure.support) (hq : q ∈ μ.toMeasure.support)
    (hdeep : ∀ x ∈ μ.toMeasure.support, (3/2:ℝ) < |rowReadout ![1,0] x| ∧
      (3/2:ℝ) < |rowReadout ![2,4] x|)
    (hpair : ∀ i, 1/8 < (μ.toMeasure {fourOrthantPoints p q i}).toReal) :
    let a := (absoluteMargins ![1,0] ![2,4] p, absoluteMargins ![1,0] ![2,4] q)
    gaussianMimoCapacity matrix 16 / log 2 < 199661178433298042077/10^20 ∧
      |a.1.1 - 3551886566665/10^12| < 2/10^12 ∧ |a.1.2 - 7103774262889/10^12| < 2/10^12 ∧
      |a.2.1 - 3452418788284/10^12| < 2/10^12 ∧ |a.2.2 - 4040733048679/10^12| < 2/10^12 := by
  let m := fun i => (μ.toMeasure {fourOrthantPoints p q i}).toReal
  obtain ⟨hsum,hM⟩ := full_moments hμ hC hinj hsupp
  let a := (absoluteMargins ![1,0] ![2,4] p, absoluteMargins ![1,0] ![2,4] q)
  have h₁ : preimage 1 a.1.1 a.1.2 = p := by
    simpa only [outputSign, ite_true, absoluteMargins, a] using preimage_eq hs
  have h₂ : preimage (-1) a.2.1 a.2.2 = q := by
    simpa only [outputSign, Bool.false_eq_true, ite_false, absoluteMargins, a] using preimage_eq hj
  refine bound_at hμ hC (m := m) (x := a.1.1) (y := a.1.2) (z := a.2.1) (t := a.2.2)
    ?_ ?_ (hdeep p hp).1 (hdeep p hp).2 (hdeep q hq).1 (hdeep q hq).2 hsum hpair ?_
  · rw [h₁]
    exact hp
  · rw [h₂]
    exact hq
  · rw [h₁,h₂]
    exact hM

/-- The printed bit-capacity bracket and four simultaneous location bounds
hold for the unique pair of optimal receive margins. -/
theorem certified :
    inverseGramTrace ![1,0] ![2,4] = 21/16 ∧ 12 * inverseGramTrace ![1,0] ![2,4] < 16 ∧
    199661178433298042075/10^20 < gaussianMimoCapacity matrix 16 / log 2 ∧
    gaussianMimoCapacity matrix 16 / log 2 < 199661178433298042077/10^20 ∧
    ∃ a, IsOptimalMargins a ∧ (∀ b, IsOptimalMargins b → b = a) ∧
      |a.1.1 - 3551886566665/10^12| < 2/10^12 ∧ |a.1.2 - 7103774262889/10^12| < 2/10^12 ∧
      |a.2.1 - 3452418788284/10^12| < 2/10^12 ∧ |a.2.2 - 4040733048679/10^12| < 2/10^12 := by
  obtain ⟨μ,p,q,hμ,hC,_,hu,hsupp,hinj,hsgn,hdeep,hmass⟩ :=
    fourSymbol_threshold_optimal_input threshold.1 threshold.2.2.le
  have hs : receiveSigns ![1,0] ![2,4] p = (true,true) := hsgn (true,true)
  have hj : receiveSigns ![1,0] ![2,4] q = (true,false) := hsgn (true,false)
  have hp : p ∈ μ.toMeasure.support := hsupp.symm ▸
    (show p ∈ range (fourOrthantPoints p q) from ⟨(true,true),rfl⟩)
  have hq : q ∈ μ.toMeasure.support := hsupp.symm ▸
    (show q ∈ range (fourOrthantPoints p q) from ⟨(true,false),rfl⟩)
  obtain ⟨hupper,herr⟩ := margin_errors hμ hC hinj hsupp hs hj hp hq hdeep (fun i => (hmass i).1)
  exact ⟨threshold.2.1,threshold.2.2,lower_endpoint,hupper,
    (absoluteMargins ![1,0] ![2,4] p, absoluteMargins ![1,0] ![2,4] q),
    ⟨μ,hμ,hC,p,hp,q,hq,hs,hj,rfl⟩,unique_margins hu hsupp hsgn,herr⟩

end InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Lean InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark in
run_cmd do
  let axs ← collectAxioms ``certified
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
