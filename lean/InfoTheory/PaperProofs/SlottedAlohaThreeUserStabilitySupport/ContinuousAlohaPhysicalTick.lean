import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaMarkExpectation
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaTiltBalance
import Lean.Util.CollectAxioms

/-! Exact decomposition of a physical queue tick into arrivals and contention. -/

open MeasureTheory Filter Finset unitInterval
open scoped BigOperators NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- A rate-one contention step, using the actual independent access bits. -/
def alohaCTContentionStep {m : ℕ} (p₁ : I) (p : Fin m → I) :
    (AlohaCTState m → ℝ) → AlohaCTState m → ℝ :=
  harrisMarkStep (fun b => ((generalAlohaBitLaw p₁ p).toPMF b).toReal)
    (fun q b => alohaCTUpdate q (none, b))

/-- The conditional arrival step in a positive-rate superposition.
At zero total arrival rate this step holds the state. -/
def alohaCTArrivalStep {m : ℕ} (rates : Fin m → ℝ≥0) (f : AlohaCTState m → ℝ)
    (q : AlohaCTState m) : ℝ :=
  let L := ∑ j, (rates j : ℝ)
  if L = 0 then f q else ∑ j, ((rates j : ℝ) / L) * f (alohaCTBirthPoint j q)

private theorem ct_clock_mark_mass {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I)
    (p : Fin m → I) (l : Option (Fin m)) (b : Bool × (Fin m → Bool)) :
    (alohaCTMarkLaw rates p₁ p (l, b)).toReal =
      ((alohaCTClockLaw rates) l).toReal * ((generalAlohaBitLaw p₁ p).toPMF b).toReal := by
  classical
  let B := (generalAlohaBitLaw p₁ p).toPMF
  have hmap (clock : Option (Fin m)) :
      (B.map (fun bits => (clock, bits))) (l, b) = if clock = l then B b else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    by_cases h : clock = l
    · subst clock
      simp [Prod.mk.injEq]
    · simp [Prod.mk.injEq, h, Ne.symm h]
  rw [alohaCTMarkLaw, PMF.bind_apply, tsum_fintype]
  change (∑ clock, (alohaCTClockLaw rates) clock * (B.map (fun bits => (clock, bits))) (l, b)).toReal = _
  simp_rw [hmap, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ l), ENNReal.toReal_mul]

private theorem ct_clock_probability {m : ℕ} (rates : Fin m → ℝ≥0) (l : Option (Fin m)) :
    ((alohaCTClockLaw rates) l).toReal =
      l.elim (1 : ℝ) (fun i => (rates i : ℝ)) / (alohaCTClockRate rates : ℝ) := by
  rw [alohaCTClockLaw, PMF.ofFintype_apply, ENNReal.coe_toReal, NNReal.coe_div]
  cases l <;> rfl

/-- The weights of the physical contention marks normalize to one. -/
theorem aloha_ct_contention_weights_sum {m : ℕ} (p₁ : I) (p : Fin m → I) :
    ∑ b, ((generalAlohaBitLaw p₁ p).toPMF b).toReal = 1 := by
  let B := (generalAlohaBitLaw p₁ p).toPMF
  have h := B.tsum_coe
  rw [tsum_fintype] at h
  change ∑ b, (B b).toReal = 1
  rw [← ENNReal.toReal_sum (fun b _ => B.apply_ne_top b), h, ENNReal.toReal_one]

/-- Decomposition using the physical arrival intensities, without a
conditional label law at zero arrival rate. -/
theorem aloha_ct_physical_tick_decomposition {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (f : AlohaCTState m → ℝ) (q : AlohaCTState m) :
    harrisMarkStep (fun z => (alohaCTMarkLaw rates p₁ p z).toReal) alohaCTUpdate f q =
      1 / (alohaCTClockRate rates : ℝ) * alohaCTContentionStep p₁ p f q +
        ∑ j, ((rates j : ℝ) / (alohaCTClockRate rates : ℝ)) * f (alohaCTBirthPoint j q) := by
  let w := fun b => ((generalAlohaBitLaw p₁ p).toPMF b).toReal
  let R := (alohaCTClockRate rates : ℝ)
  unfold harrisMarkStep
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  congr 1
  · unfold alohaCTContentionStep harrisMarkStep
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    change (alohaCTMarkLaw rates p₁ p (none, b)).toReal * _ = _
    rw [ct_clock_mark_mass, ct_clock_probability, mul_assoc] <;> rfl
  · apply Finset.sum_congr rfl
    intro j _
    have hq (b : Bool × (Fin m → Bool)) : alohaCTUpdate q (some j, b) = alohaCTBirthPoint j q := by
      funext i
      by_cases hi : i = j <;> simp [alohaCTUpdate, alohaCTBirthPoint, hi]
    calc
      _ = ((rates j : ℝ) / R) * ∑ b, w b * f (alohaCTBirthPoint j q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        change (alohaCTMarkLaw rates p₁ p (some j, b)).toReal * _ = _
        rw [ct_clock_mark_mass, ct_clock_probability, hq b, mul_assoc] <;> rfl
      _ = _ := by rw [← Finset.sum_mul, aloha_ct_contention_weights_sum p₁ p, one_mul]

/-- The physical tick is the arrival/contention mixture with the
geometric stopping parameter given by the total arrival intensity. -/
theorem aloha_ct_physical_tick_mixture {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (f : AlohaCTState m → ℝ) (q : AlohaCTState m) :
    let L := ∑ j, (rates j : ℝ)
    let a := L / (1 + L)
    harrisMarkStep (fun z => (alohaCTMarkLaw rates p₁ p z).toReal) alohaCTUpdate f q =
      (1 - a) * alohaCTContentionStep p₁ p f q + a * alohaCTArrivalStep rates f q := by
  intro L a
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ => (rates j).2
  have hR : (alohaCTClockRate rates : ℝ) = 1 + L := by simp [alohaCTClockRate, L]
  have hR₀ : 0 < 1 + L := by positivity
  have ha : 1 - a = 1 / (1 + L) := by dsimp only [a]; field_simp [hR₀.ne'] <;> ring
  rw [aloha_ct_physical_tick_decomposition, hR, ha]
  congr 1
  by_cases hz : L = 0
  · have hr (j : Fin m) : (rates j : ℝ) = 0 := by
      apply le_antisymm _ (rates j).2
      exact (Finset.single_le_sum (fun k _ => (rates k).2) (Finset.mem_univ j) :
        (rates j : ℝ) ≤ L).trans_eq hz
    simp [a, hz, hr]
  · change (∑ j, ((rates j : ℝ) / (1 + L)) * f (alohaCTBirthPoint j q)) =
      (L / (1 + L)) * (if L = 0 then f q else ∑ j, ((rates j : ℝ) / L) * f (alohaCTBirthPoint j q))
    rw [ite_eq_right hz, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hz, hR₀.ne'] <;> ring

open Lean Elab Command in
run_cmd do
  for n in [``alohaCTContentionStep, ``alohaCTArrivalStep, ``aloha_ct_contention_weights_sum,
      ``aloha_ct_physical_tick_decomposition, ``aloha_ct_physical_tick_mixture] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
