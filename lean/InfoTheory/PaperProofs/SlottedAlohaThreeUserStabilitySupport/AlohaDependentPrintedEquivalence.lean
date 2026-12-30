import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDependentPrintedQuadrants
import Lean.Util.CollectAxioms

/-! The two strict-branch fits and covariance criteria of the printed
Proposition 1 for the actual dependent-arrival stationary quadrants. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open MeasureTheory

private theorem dependent_printed_swap_xColl {P : Params3} (S : StationaryQuadrants P) :
    S.swap23.xColl = S.xColl := by
  unfold StationaryQuadrants.swap23 StationaryQuadrants.xColl Params3.swap23
  ring

private theorem dependent_printed_swap_quadF (P : Params3) (x : ℝ) :
    P.swap23.quadF x = P.quadF x := by
  unfold Params3.quadF Params3.a2 Params3.a3 Params3.swap23 Params3.q1
  ring

/-- The quadrant covariance and service expressions are the actual
stationary statistics under the dependent law. -/
theorem aloha_dependent_printed_quadrant_statistics {P : Params3} (L : AlohaDependentPrintedLaw P) :
    let I2 := ({q : AlohaQueuePair | 0 < q.1} : Set AlohaQueuePair).indicator (fun _ => (1 : ℝ))
    let I3 := ({q : AlohaQueuePair | 0 < q.2} : Set AlohaQueuePair).indicator (fun _ => (1 : ℝ))
    ProbabilityTheory.covariance I2 I3 L.queueLaw.toMeasure = L.quadrants.covI2I3 ∧
      (∫ q, P.p1*((1-P.p2*I2 q)*(1-P.p3*I3 q)) ∂L.queueLaw.toMeasure) = L.quadrants.mu1 := by
  let S := L.quadrants
  let E2 : Set (ℕ × ℕ) := {q | 0 < q.1}
  let E3 : Set (ℕ × ℕ) := {q | 0 < q.2}
  let I2 := E2.indicator (fun _ => (1 : ℝ))
  let I3 := E3.indicator (fun _ => (1 : ℝ))
  let M := L.queueLaw.toMeasure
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

/-- Proposition 1(2). The applicable strict branch bounds the actual
collision coordinate below the larger root, and gives the independent
fit and its service formula. -/
theorem aloha_dependent_printed_part2 {P : Params3} (L : AlohaDependentPrintedLaw P) :
    let S := L.quadrants
    let xB₂ := P.a3*P.p2/(1-P.p2)
    (P.Branch1 → S.xColl ≤ P.xB ∧
      P.quadF P.xB = (P.a2*P.p3/(1-P.p3))*(P.a2/(1-P.p3)+P.a3/P.p3-1) ∧
      P.quadF P.xB < 0 ∧ 0 < P.xMinusInd ∧ P.xMinusInd < P.xB ∧ P.xB < P.xPlusInd) ∧
    (P.Branch2 → S.xColl ≤ xB₂ ∧
      P.quadF xB₂ = (P.a3*P.p2/(1-P.p2))*(P.a3/(1-P.p2)+P.a2/P.p2-1) ∧
      P.quadF xB₂ < 0 ∧ 0 < P.xMinusInd ∧ P.xMinusInd < xB₂ ∧ xB₂ < P.xPlusInd) ∧
    ((P.Branch1 ∨ P.Branch2) →
      inIntM2 P.a2 P.a3 ∧ 0 < P.discDelta ∧ S.xColl < P.xPlusInd ∧
      0 < P.q2Ind ∧ P.q2Ind < P.p2 ∧ 0 < P.q3Ind ∧ P.q3Ind < P.p3 ∧
      P.a2 = P.q2Ind*(1-P.q3Ind) ∧ P.a3 = P.q3Ind*(1-P.q2Ind) ∧
      0 < P.r2Ind ∧ P.r2Ind < 1 ∧ 0 < P.r3Ind ∧ P.r3Ind < 1 ∧
      P.mu1Ind = P.p1*(1-P.q2Ind)*(1-P.q3Ind) ∧
      P.mu1Ind = P.p1*(1-P.a2-P.a3-P.xMinusInd)) := by
  let S := L.quadrants
  let xB₂ := P.a3*P.p2/(1-P.p2)
  have hxB₂ : P.swap23.xB = xB₂ := by
    change P.p2 * P.a3 / (1-P.p2) = P.a3 * P.p2 / (1-P.p2)
    rw [mul_comm P.p2 P.a3]
  have hq₂ : P.swap23.q2Ind = P.q3Ind := by rw [Params3.q2Ind,swap23_xMinusInd]; rfl
  have hq₃ : P.swap23.q3Ind = P.q2Ind := by rw [Params3.q3Ind,swap23_xMinusInd]; rfl
  have hr₂ : P.swap23.r2Ind = P.r3Ind := by rw [Params3.r2Ind,hq₂]; rfl
  have hr₃ : P.swap23.r3Ind = P.r2Ind := by rw [Params3.r3Ind,hq₃]; rfl
  refine ⟨?_,?_,?_⟩
  · intro hB1
    obtain ⟨hx,hf,hfn,_,_,hx₀,hxl,hxr,_⟩ := prop1_part2 hB1 S
    exact ⟨hx,hf,hfn,hx₀,hxl,hxr⟩
  · intro hB2
    obtain ⟨hx,hf,hfn,_,_,hx₀,hxl,hxr,_⟩ := prop1_part2 (P.branch1_swap23.mpr hB2) S.swap23
    rw [dependent_printed_swap_xColl,hxB₂] at hx
    rw [hxB₂, dependent_printed_swap_quadF] at hf hfn
    rw [swap23_xMinusInd] at hx₀ hxl
    rw [hxB₂] at hxl hxr
    rw [swap23_xPlusInd] at hxr
    exact ⟨hx,hf,hfn,hx₀,hxl,hxr⟩
  · intro hB
    rcases hB with hB1 | hB2
    · obtain ⟨hx,_,_,hM,hΔ,_,_,hxr,hq2,hq2p,hq3,hq3p,ha2,ha3,hr2,hr2p,hr3,hr3p,hμ⟩ :=
        prop1_part2 hB1 S
      exact ⟨hM,hΔ,hx.trans_lt hxr,hq2,hq2p,hq3,hq3p,ha2,ha3,hr2,hr2p,hr3,hr3p,hμ,rfl⟩
    · obtain ⟨hx,_,_,hM,hΔ,_,_,hxr,hq3,hq3p,hq2,hq2p,ha3,ha2,hr3,hr3p,hr2,hr2p,hμ⟩ :=
        prop1_part2 (P.branch1_swap23.mpr hB2) S.swap23
      rw [dependent_printed_swap_xColl] at hx
      rw [swap23_xPlusInd] at hxr
      rw [swap23_discDelta] at hΔ
      rw [hq₂] at hq3 hq3p ha2 ha3 hμ
      rw [hq₃] at hq2 hq2p ha2 ha3 hμ
      rw [hr₂] at hr3 hr3p
      rw [hr₃] at hr2 hr2p
      rw [swap23_mu1Ind] at hμ
      have hM' : inIntM2 P.a2 P.a3 := by
        change inIntM2 P.a3 P.a2 at hM
        exact ⟨hM.2.1,hM.1,by simpa only [add_comm] using hM.2.2⟩
      refine ⟨hM',hΔ,hx.trans_lt hxr,hq2,hq2p,hq3,hq3p,ha2,ha3,hr2,hr2p,hr3,hr3p,?_,rfl⟩
      change P.mu1Ind = P.p1*(1-P.q3Ind)*(1-P.q2Ind) at hμ
      calc
        _ = P.p1*(1-P.q3Ind)*(1-P.q2Ind) := hμ
        _ = _ := by ring

/-- Proposition 1(3). Strict and weak comparisons use the actual service
and covariance. Each strict branch gives its own busy-to-empty ratio. -/
theorem aloha_dependent_printed_part3 {P : Params3} (L : AlohaDependentPrintedLaw P) :
    let S := L.quadrants
    ((P.Branch1 ∨ P.Branch2) → 0 < P.p1 →
      (S.mu1 < P.mu1Ind ↔ 0 < S.covI2I3) ∧ (S.mu1 ≤ P.mu1Ind ↔ 0 ≤ S.covI2I3)) ∧
    (P.Branch1 →
      P.r2Ind/(1-P.r2Ind) = P.q2Ind/(P.p2-P.q2Ind) ∧
      (0 < S.covI2I3 ↔ S.pi10/S.pi00 < P.q2Ind/(P.p2-P.q2Ind)) ∧
      (0 ≤ S.covI2I3 ↔ S.pi10/S.pi00 ≤ P.q2Ind/(P.p2-P.q2Ind))) ∧
    (P.Branch2 →
      P.r3Ind/(1-P.r3Ind) = P.q3Ind/(P.p3-P.q3Ind) ∧
      (0 < S.covI2I3 ↔ S.pi01/S.pi00 < P.q3Ind/(P.p3-P.q3Ind)) ∧
      (0 ≤ S.covI2I3 ↔ S.pi01/S.pi00 ≤ P.q3Ind/(P.p3-P.q3Ind))) :=
  ⟨fun hB hp => prop1_part3_cov_iff_mu1 hp hB L.quadrants,
    fun h => prop1_part3_ratio_iff h L.quadrants,
    fun h => prop1_part3_ratio_iff_branch2 h L.quadrants⟩

/-- With a silent first user its actual and independent service rates
both vanish, including under temporally dependent arrivals. -/
theorem aloha_dependent_printed_zero_first_service {P : Params3}
    (L : AlohaDependentPrintedLaw P) (hp : P.p1 = 0) :
    L.quadrants.mu1 = 0 ∧ P.mu1Ind = 0 := by
  simp [StationaryQuadrants.mu1,Params3.mu1Ind,hp]

open Lean Elab Command in
run_cmd do
  for n in [``aloha_dependent_printed_quadrant_statistics, ``aloha_dependent_printed_part2, ``aloha_dependent_printed_part3,
      ``aloha_dependent_printed_zero_first_service] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
