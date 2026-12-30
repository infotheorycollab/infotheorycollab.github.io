import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.QueueRateBalance
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PropN3Equiv
import Mathlib.Probability.Moments.Covariance
import Lean.Util.CollectAxioms

/-! Invariant laws of the access-bit queue model induce the stationary
quadrants used by the three-user covariance criterion. -/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem zero_mem_support_of_arrival_mean_lt_one (A : PMF ℕ)
    (hI : Integrable (fun n : ℕ => (n : ℝ)) A.toMeasure)
    (hmean : (∫ n : ℕ, (n : ℝ) ∂A.toMeasure) < 1) :
    0 ∈ A.support := by
  by_contra h
  have hz : A 0 = 0 := by simpa only [PMF.mem_support_iff, not_not] using h
  have hne : ∀ᵐ n ∂A.toMeasure, n ≠ 0 := by
    have hset : {n : ℕ | ¬ n ≠ 0} = {(0 : ℕ)} := by ext n; simp
    rw [ae_iff, hset, A.toMeasure_apply_singleton 0 (measurableSet_singleton 0), hz]
  have hge : ∀ᵐ n : ℕ ∂A.toMeasure, (1 : ℝ) ≤ (n : ℝ) := hne.mono fun n hn => by
    exact_mod_cast (show 1 ≤ n by omega)
  have h := integral_mono_ae (integrable_const (1 : ℝ)) hI hge
  exact hmean.not_ge (by simpa using h)

/-- Any invariant queue law gives positive mass to the empty state when
each arrival law can produce zero. A sequence of single successful
attempts and zero arrivals drains any finite queue pair. -/
theorem aloha_invariant_empty_mem_support (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (ha2 : 0 ∈ A2.support) (ha3 : 0 ∈ A3.support) :
    (0, 0) ∈ π.support := by
  have hb2 : (false, true, false) ∈ (alohaAccessBitsLaw P).support := by
    rw [PMF.mem_support_iff, alohaAccessBitsLaw, PMF.ofFintype_apply]
    change ENNReal.ofReal ((1 - P.p1) * P.p2 * (1 - P.p3)) ≠ 0
    exact (ENNReal.ofReal_pos.mpr
      (mul_pos (mul_pos (sub_pos.mpr P.hp1_lt) P.hp2_pos) (sub_pos.mpr P.hp3_lt))).ne'
  have hb3 : (false, false, true) ∈ (alohaAccessBitsLaw P).support := by
    rw [PMF.mem_support_iff, alohaAccessBitsLaw, PMF.ofFintype_apply]
    change ENNReal.ofReal ((1 - P.p1) * (1 - P.p2) * P.p3) ≠ 0
    exact (ENNReal.ofReal_pos.mpr
      (mul_pos (mul_pos (sub_pos.mpr P.hp1_lt) (sub_pos.mpr P.hp2_lt)) P.hp3_pos)).ne'
  have hstep (q : ℕ × ℕ) (hq : q ∈ π.support) (b : Bool × Bool × Bool)
      (hb : b ∈ (alohaAccessBitsLaw P).support) :
      let d := alohaDepartureFromBits q b
      (q.1 - (if d = 1 then 1 else 0), q.2 - (if d = 2 then 1 else 0)) ∈ π.support := by
    dsimp only
    rw [← hinv]
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨q, hq, ?_⟩
    unfold alohaAccessBitSlotLaw
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨b, hb, ?_⟩
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨0, ha2, ?_⟩
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨0, ha3, ?_⟩
    simp
  have hdrain (n : ℕ) : ∀ (q : ℕ × ℕ), q ∈ π.support → q.1 + q.2 = n →
      (0, 0) ∈ π.support := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro ⟨x, y⟩ hq hn
      by_cases hx : x = 0
      · subst x
        by_cases hy : y = 0
        · simpa only [hy] using hq
        · have hs : (0, y - 1) ∈ π.support := by
            simpa [alohaDepartureFromBits, hy] using hstep (0, y) hq (false, false, true) hb3
          exact ih (0 + (y - 1)) (by omega) (0, y - 1) hs rfl
      · have hs : (x - 1, y) ∈ π.support := by
          simpa [alohaDepartureFromBits, hx] using hstep (x, y) hq (false, true, false) hb2
        exact ih (x - 1 + y) (by omega) (x - 1, y) hs rfl
  obtain ⟨q, hq⟩ := π.support_nonempty
  exact hdrain (q.1 + q.2) q hq rfl

/-- The four occupancy quadrants partition the queue-pair probability space. -/
theorem aloha_quadrants_total (π : PMF (ℕ × ℕ)) :
    π.toMeasure.real {(0, 0)} + π.toMeasure.real alohaQuadrant10 +
      π.toMeasure.real alohaQuadrant01 + π.toMeasure.real alohaQuadrant11 = 1 := by
  let E : Set (ℕ × ℕ) := {(0, 0)}
  let M := π.toMeasure
  have h0 : Disjoint E alohaQuadrant10 := by
    refine disjoint_left.mpr ?_
    rintro q hq h
    have he : q = (0, 0) := Set.mem_singleton_iff.mp hq
    subst q
    simp [alohaQuadrant10] at h
  have h1 : Disjoint (E ∪ alohaQuadrant10) alohaQuadrant01 := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ (h | h) hg
    · simp [E] at h
      simp [alohaQuadrant01, h.2] at hg
    · simp [alohaQuadrant10, alohaQuadrant01] at h hg
      omega
  have h2 : Disjoint (E ∪ alohaQuadrant10 ∪ alohaQuadrant01) alohaQuadrant11 := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ ((h | h) | h) hg
    · simp [E] at h
      simp [alohaQuadrant11, h.1] at hg
    · simp [alohaQuadrant10, alohaQuadrant11] at h hg
      omega
    · simp [alohaQuadrant01, alohaQuadrant11] at h hg
      omega
  have hall : E ∪ alohaQuadrant10 ∪ alohaQuadrant01 ∪ alohaQuadrant11 = Set.univ := by
    ext ⟨x, y⟩
    simp [E, alohaQuadrant10, alohaQuadrant01, alohaQuadrant11]
    omega
  change M.real E + M.real alohaQuadrant10 + M.real alohaQuadrant01 +
    M.real alohaQuadrant11 = 1
  rw [← measureReal_union h0 .of_discrete, ← measureReal_union h1 .of_discrete,
    ← measureReal_union h2 .of_discrete, hall]
  exact probReal_univ

/-- The stationary quadrants of the actual i.i.d. dominant-system transition,
with their rate balances obtained without a finite mean queue length. -/
def alohaStationaryQuadrantsOfInvariant (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3)
    (hB : P.Branch1 ∨ P.Branch2) : StationaryQuadrants P := by
  have hsum : P.lam2 + P.lam3 < 1 := by
    rcases hB with hB1 | hB2
    · exact P.lam2_add_lam3_lt_one hB1
    · have hs := P.swap23.lam2_add_lam3_lt_one (P.branch1_swap23.mpr hB2)
      simpa only [Params3.swap23, add_comm] using hs
  have hs2 := zero_mem_support_of_arrival_mean_lt_one A2 h2
    (hm2.symm ▸ (show P.lam2 < 1 by linarith [P.hlam3_pos]))
  have hs3 := zero_mem_support_of_arrival_mean_lt_one A3 h3
    (hm3.symm ▸ (show P.lam3 < 1 by linarith [P.hlam2_pos]))
  have hpos := aloha_invariant_empty_mem_support P π A2 A3 hinv hs2 hs3
  have hbal := aloha_stationary_quadrant_rate_balance P π A2 A3 hinv h2 h3 hm2 hm3
  refine {
    pi00 := π.toMeasure.real {(0, 0)}
    pi10 := π.toMeasure.real alohaQuadrant10
    pi01 := π.toMeasure.real alohaQuadrant01
    pi11 := π.toMeasure.real alohaQuadrant11
    hpi00_pos := ?_
    hpi10_nonneg := measureReal_nonneg
    hpi01_nonneg := measureReal_nonneg
    hpi11_nonneg := measureReal_nonneg
    hsum := aloha_quadrants_total π
    hbal2 := hbal.1
    hbal3 := hbal.2 }
  rw [measureReal_def, π.toMeasure_apply_singleton (0, 0) (measurableSet_singleton _)]
  exact ENNReal.toReal_pos ((π.mem_support_iff _).mp hpos) (π.apply_ne_top _)

/-- In the invariant i.i.d. queue model, the strict and weak service
comparisons are equivalent to the corresponding occupancy covariance signs. -/
theorem aloha_invariant_covariance_iff_service (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3)
    (hB : P.Branch1 ∨ P.Branch2) (hp1 : 0 < P.p1) :
    let S := alohaStationaryQuadrantsOfInvariant P π A2 A3 hinv h2 h3 hm2 hm3 hB
    (S.mu1 < P.mu1Ind ↔ 0 < S.covI2I3) ∧ (S.mu1 ≤ P.mu1Ind ↔ 0 ≤ S.covI2I3) :=
  prop1_part3_cov_iff_mu1 hp1 hB (alohaStationaryQuadrantsOfInvariant P π A2 A3 hinv h2 h3 hm2 hm3 hB)

/-- The computed quadrant expressions equal the genuine occupancy covariance
and service expectation of the invariant queue law. -/
theorem aloha_invariant_quadrant_statistics (P : Params3) (π : PMF (ℕ × ℕ))
    (A2 A3 : PMF ℕ) (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3)
    (hB : P.Branch1 ∨ P.Branch2) :
    let S := alohaStationaryQuadrantsOfInvariant P π A2 A3 hinv h2 h3 hm2 hm3 hB
    let I2 := ({q : ℕ × ℕ | 0 < q.1} : Set (ℕ × ℕ)).indicator (fun _ => (1 : ℝ))
    let I3 := ({q : ℕ × ℕ | 0 < q.2} : Set (ℕ × ℕ)).indicator (fun _ => (1 : ℝ))
    ProbabilityTheory.covariance I2 I3 π.toMeasure = S.covI2I3 ∧
      (∫ q, P.p1 * ((1 - P.p2 * I2 q) * (1 - P.p3 * I3 q)) ∂π.toMeasure) = S.mu1 := by
  let S := alohaStationaryQuadrantsOfInvariant P π A2 A3 hinv h2 h3 hm2 hm3 hB
  let E2 : Set (ℕ × ℕ) := {q | 0 < q.1}
  let E3 : Set (ℕ × ℕ) := {q | 0 < q.2}
  let I2 := E2.indicator (fun _ => (1 : ℝ))
  let I3 := E3.indicator (fun _ => (1 : ℝ))
  let M := π.toMeasure
  have hI2 : MemLp I2 2 M := MemLp.indicator
    (MeasurableSet.of_discrete : MeasurableSet E2).nullMeasurableSet (memLp_const 1)
  have hI3 : MemLp I3 2 M := MemLp.indicator
    (MeasurableSet.of_discrete : MeasurableSet E3).nullMeasurableSet (memLp_const 1)
  have hρ2 : ∫ q, I2 q ∂M = S.rho2 := by
    have he : E2 = alohaQuadrant10 ∪ alohaQuadrant11 := by
      ext ⟨x, y⟩
      simp [E2, alohaQuadrant10, alohaQuadrant11]
      omega
    have hd : Disjoint alohaQuadrant10 alohaQuadrant11 := by
      refine Set.disjoint_left.mpr ?_
      intro q hq hg
      have hq0 : q.2 = 0 := hq.2
      exact (Nat.ne_of_gt hg.2) hq0
    change (∫ q, E2.indicator 1 q ∂M) = _
    rw [integral_indicator_one .of_discrete, he, measureReal_union hd .of_discrete]
    rfl
  have hρ3 : ∫ q, I3 q ∂M = S.rho3 := by
    have he : E3 = alohaQuadrant01 ∪ alohaQuadrant11 := by
      ext ⟨x, y⟩
      simp [E3, alohaQuadrant01, alohaQuadrant11]
      omega
    have hd : Disjoint alohaQuadrant01 alohaQuadrant11 := by
      refine Set.disjoint_left.mpr ?_
      intro q hq hg
      have hq0 : q.1 = 0 := hq.1
      exact (Nat.ne_of_gt hg.1) hq0
    change (∫ q, E3.indicator 1 q ∂M) = _
    rw [integral_indicator_one .of_discrete, he, measureReal_union hd .of_discrete]
    rfl
  have hprod : I2 * I3 = alohaQuadrant11.indicator 1 := by
    funext q
    by_cases hq : 0 < q.1 <;> by_cases hg : 0 < q.2 <;>
      simp [I2, I3, E2, E3, alohaQuadrant11, hq, hg]
  have hπ : (∫ q, I2 q * I3 q ∂M) = S.pi11 := by
    change (∫ q, (I2 * I3) q ∂M) = _
    rw [hprod, integral_indicator_one .of_discrete]
    rfl
  change ProbabilityTheory.covariance I2 I3 M = S.covI2I3 ∧
    (∫ q, P.p1 * ((1 - P.p2 * I2 q) * (1 - P.p3 * I3 q)) ∂M) = S.mu1
  constructor
  · rw [ProbabilityTheory.covariance_eq_sub hI2 hI3, hρ2, hρ3]
    change (∫ q, I2 q * I3 q ∂M) - S.rho2 * S.rho3 = _
    rw [hπ]
    rfl
  · have hleft : Integrable (fun q => 1 - P.p2 * I2 q - P.p3 * I3 q) M :=
      ((integrable_const 1).sub ((hI2.integrable (by norm_num)).const_mul _)).sub
        ((hI3.integrable (by norm_num)).const_mul _)
    have hright : Integrable (fun q => (P.p2 * P.p3) * (I2 q * I3 q)) M :=
      (hI2.integrable_mul hI3).const_mul _
    have he (q : ℕ × ℕ) :
        (1 - P.p2 * I2 q) * (1 - P.p3 * I3 q) =
          (1 - P.p2 * I2 q - P.p3 * I3 q) + (P.p2 * P.p3) * (I2 q * I3 q) := by ring
    simp_rw [he]
    rw [integral_const_mul, integral_add hleft hright, integral_const_mul, hπ,
      integral_sub, integral_sub, integral_const, integral_const_mul, integral_const_mul, hρ2, hρ3]
    · simp only [probReal_univ, one_smul]
      unfold StationaryQuadrants.mu1 StationaryQuadrants.rho2 StationaryQuadrants.rho3
      linear_combination -P.p1 * S.hsum
    · exact integrable_const _
    · exact (hI2.integrable (by norm_num)).const_mul _
    · exact (integrable_const _).sub ((hI2.integrable (by norm_num)).const_mul _)
    · exact (hI3.integrable (by norm_num)).const_mul _

open Lean Elab Command in
run_cmd do
  for n in [``aloha_invariant_empty_mem_support, ``aloha_quadrants_total, ``alohaStationaryQuadrantsOfInvariant,
      ``aloha_invariant_covariance_iff_service, ``aloha_invariant_quadrant_statistics] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
