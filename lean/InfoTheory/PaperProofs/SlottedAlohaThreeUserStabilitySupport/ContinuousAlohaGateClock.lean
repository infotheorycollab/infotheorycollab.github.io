import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaFiniteGates
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaHarrisLimit
import Lean.Util.CollectAxioms

/-! A finite clock mark selects an event type uniformly, then uses a
shared uniform gate profile to realize the state-dependent event rate. -/

open MeasureTheory unitInterval
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private def ctUniformClockLaw (L : Type*) [Fintype L] [Nonempty L] : PMF L :=
  PMF.ofFintype (fun _ => ((Fintype.card L : ℝ≥0∞)⁻¹)) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top (Fintype.card L)))

/-- Choose one clock type, then sample its finite threshold gate profile. -/
def alohaCTGateClockLaw {L S : Type*} [Fintype L] [Nonempty L] [Fintype S]
    (threshold : L → S → I) : PMF (L × (S → Bool)) :=
  (ctUniformClockLaw L).bind fun l => (alohaCTGateLaw (threshold l)).map (Prod.mk l)

private theorem ct_gate_clock_apply {L S : Type*} [Fintype L] [Nonempty L] [Fintype S]
    (threshold : L → S → I) (l : L) (g : S → Bool) :
    alohaCTGateClockLaw threshold (l, g) =
      (ctUniformClockLaw L) l * (alohaCTGateLaw (threshold l)) g := by
  classical
  rw [alohaCTGateClockLaw, PMF.bind_apply, tsum_eq_single l]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single g]
    · simp
    · intro g' hg'
      simp [Prod.mk.injEq, Ne.symm hg']
  · intro l' hl'
    rw [PMF.map_apply]
    simp [Prod.mk.injEq, Ne.symm hl']

/-- A supported clock mark uses a gate profile realized by a shared
uniform threshold mark for that clock type. -/
theorem aloha_ct_gate_clock_support_realized {L S : Type*} [Fintype L] [Nonempty L] [Fintype S]
    (threshold : L → S → I) {z : L × (S → Bool)}
    (hz : z ∈ (alohaCTGateClockLaw threshold).support) :
    ∃ u, alohaCTGateProfile (threshold z.1) u = z.2 := by
  rcases z with ⟨l, g⟩
  have hn : alohaCTGateClockLaw threshold (l, g) ≠ 0 := hz
  apply aloha_ct_gate_support_realized (threshold l)
  change (alohaCTGateLaw (threshold l)) g ≠ 0
  intro h
  exact hn (by rw [ct_gate_clock_apply, h, mul_zero])

/-- The selected update is applied when its gate is open. A mark outside
the support acts as the identity. -/
def alohaCTGateClockUpdate {X L S : Type*} [Fintype L] [Nonempty L] [Fintype S]
    (threshold : L → S → I) (state : X → S) (move : L → X → X)
    (q : X) (z : L × (S → Bool)) : X := by
  classical
  exact if z ∈ (alohaCTGateClockLaw threshold).support ∧ z.2 (state q) = true then move z.1 q else q

/-- An update moves along a comparable edge whenever its selected
clock type does so. -/
theorem aloha_ct_gate_clock_comparable {X L S : Type*} [Preorder X] [Fintype L] [Nonempty L]
    [Fintype S] (threshold : L → S → I) (state : X → S) (move : L → X → X)
    (hcomp : ∀ l q, q ≤ move l q ∨ move l q ≤ q) (q : X) (z : L × (S → Bool)) :
    q ≤ alohaCTGateClockUpdate threshold state move q z ∨
      alohaCTGateClockUpdate threshold state move q z ≤ q := by
  unfold alohaCTGateClockUpdate
  split_ifs
  · exact hcomp z.1 q
  · exact Or.inl le_rfl

/-- The clock update has exactly the expected mixture of all event
types and their prescribed state-dependent acceptance probabilities. -/
theorem aloha_ct_gate_clock_expectation {X L S : Type*} [Fintype L] [Nonempty L]
    [Fintype S] [DecidableEq S] (threshold : L → S → I) (state : X → S) (move : L → X → X)
    (f : X → ℝ) (q : X) :
    harrisMarkStep (fun z => ((alohaCTGateClockLaw threshold) z).toReal)
      (alohaCTGateClockUpdate threshold state move) f q =
      ∑ l, ((Fintype.card L : ℝ)⁻¹) *
        (((threshold l (state q) : ℝ) * f (move l q)) +
          (1 - (threshold l (state q) : ℝ)) * f q) := by
  classical
  let D := alohaCTGateClockLaw threshold
  have hterm (z : L × (S → Bool)) :
      (D z).toReal * f (alohaCTGateClockUpdate threshold state move q z) =
        (D z).toReal * (if z.2 (state q) then f (move z.1 q) else f q) := by
    by_cases hz : D z = 0
    · simp [hz]
    · have hz' : z ∈ (alohaCTGateClockLaw threshold).support := hz
      by_cases hg : z.2 (state q) = true <;> simp [alohaCTGateClockUpdate, hz', hg]
  unfold harrisMarkStep
  change (∑ z, (D z).toReal * f (alohaCTGateClockUpdate threshold state move q z)) = _
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  have hprob (g : S → Bool) :
      (D (l, g)).toReal = ((Fintype.card L : ℝ)⁻¹) * ((alohaCTGateLaw (threshold l)) g).toReal := by
    change (alohaCTGateClockLaw threshold (l, g)).toReal = _
    rw [ct_gate_clock_apply, ENNReal.toReal_mul, ctUniformClockLaw, PMF.ofFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hprob, mul_assoc]
  rw [← Finset.mul_sum, aloha_ct_gate_expectation]

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_gate_clock_support_realized, ``aloha_ct_gate_clock_comparable,
      ``aloha_ct_gate_clock_expectation] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
