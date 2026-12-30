import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.AlternatingWords

import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Conditional expectations give a two-step geometric progression
without division by probabilities of alternating contexts. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
noncomputable section

variable {μ : ProbabilityMeasure Paths} {m : ℕ}

def altTransition (μ : ProbabilityMeasure Paths) (m : ℕ) (b : Bool) : ℝ :=
  ((μ : Measure Paths)[nextEvent 0 (!b) | recentSigma 0 m])
    (fun z => altBit b (-z).toNat)

lemma alt_conditional (μ : ProbabilityMeasure Paths) (b : Bool) {k : ℕ} (hk : m ≤ k+1)
    {x : Paths} (hx : x ∈ altHistory b k) :
    ((μ : Measure Paths)[nextEvent 0 (!b) | recentSigma 0 m]) x = altTransition μ m b := by
  let g := (μ : Measure Paths)[nextEvent 0 (!b) | recentSigma 0 m]
  let f := fun x : Paths => fun j : Fin m => x (0-(j.val:ℤ))
  have hg : StronglyMeasurable[MeasurableSpace.comap f inferInstance] g :=
    stronglyMeasurable_condExp
  have he : Function.FactorsThrough g f := hg.factorsThrough
  apply he
  funext j
  change x (0-(j.val:ℤ)) = altBit b (-(0-(j.val:ℤ))).toNat
  simp only [zero_sub,neg_neg,Int.toNat_natCast]
  exact hx _ (by omega)

theorem alternating_transition (hs : ShiftStationary μ) (hm : MarkovOrder μ m)
    (b : Bool) (k : ℕ) (hk : m ≤ k+1) :
    (windowLaw μ (k+2)).pmf (altWord (!b) (k+1)) =
      (windowLaw μ (k+1)).pmf (altWord b k) * altTransition μ m b := by
  have hp : historySigma 0 ≤ (inferInstance : MeasurableSpace Paths) :=
    (show Measurable (fun x : Paths => fun j : ℕ => x (0-j)) from
      Measurable.of_eval (fun _ => measurable_pi_apply _)).comap_le
  let D := {x : Paths | x 1 = !b}
  have hd : MeasurableSet D := (measurable_pi_apply 1) (measurableSet_singleton _)
  have hn : nextEvent 0 (!b) = D.indicator (fun _ => (1:ℝ)) := by
    funext x
    simp [nextEvent,Set.indicator,D]
  have hi : Integrable (nextEvent 0 (!b)) (μ : Measure Paths) := by
    rw [hn]
    exact (integrable_const _).indicator hd
  have he : readWindow (0-k) (k+1) ⁻¹' {altWord b k} = altHistory b k := by
    rw [alt_cylinder]
    simp [altHistory]
  rw [alt_mass hs (!b) (k+1) (-(k:ℤ)),alt_extension,alt_mass hs b k (0-k),he]
  calc
    _ = ∫ x in altHistory b k, nextEvent 0 (!b) x ∂(μ : Measure Paths) := by
      rw [hn,setIntegral_indicator hd,setIntegral_const,smul_eq_mul,mul_one]
    _ = ∫ x in altHistory b k, ((μ : Measure Paths)[nextEvent 0 (!b) | historySigma 0]) x
        ∂(μ : Measure Paths) := (setIntegral_condExp hp hi (altHistory_meas b k)).symm
    _ = ∫ _x in altHistory b k, altTransition μ m b ∂(μ : Measure Paths) := by
      apply setIntegral_congr_ae (hp _ (altHistory_meas b k))
      filter_upwards [hm 0 (!b)] with x hx
      intro hy
      exact hx.trans (alt_conditional μ b hk hy)
    _ = _ := by rw [setIntegral_const,smul_eq_mul]

def alternatingMass (μ : ProbabilityMeasure Paths) (k : ℕ) :=
  (windowLaw μ (k+1)).pmf (altWord false k)+(windowLaw μ (k+1)).pmf (altWord true k)

lemma alternating_step (hs : ShiftStationary μ) (hm : MarkovOrder μ m)
    (k : ℕ) (hk : m ≤ k+1) :
    alternatingMass μ (k+2) =
      alternatingMass μ k * (altTransition μ m false * altTransition μ m true) := by
  have h := alternating_transition hs hm
  have h1 := h false k hk
  have h2 := h true k hk
  have h3 := h false (k+1) (by omega)
  have h4 := h true (k+1) (by omega)
  simp only [Bool.not_false,Bool.not_true] at h1 h2 h3 h4
  unfold alternatingMass
  rw [h3,h4,h1,h2]
  ring

theorem alternating_geometric (hs : ShiftStationary μ) (hm : MarkovOrder μ m)
    (k h : ℕ) (hk : m ≤ k+1) :
    alternatingMass μ (k+2*h)^2 = alternatingMass μ k * alternatingMass μ (k+4*h) := by
  let u := altTransition μ m false * altTransition μ m true
  have he (j : ℕ) : alternatingMass μ (k+2*j) = alternatingMass μ k*u^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show k+2*(j+1) = (k+2*j)+2 by omega,alternating_step hs hm _ (by omega),
        ih,pow_succ,mul_assoc]
  rw [he,show k+4*h = k+2*(h+h) by omega,he,pow_add]
  ring

end
run_cmd do
  for result in #[``alt_conditional, ``alternating_transition, ``alternating_step, ``alternating_geometric] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
