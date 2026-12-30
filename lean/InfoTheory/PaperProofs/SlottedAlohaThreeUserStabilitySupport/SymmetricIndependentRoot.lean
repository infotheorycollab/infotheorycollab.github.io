import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricBarrierEndpoints
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricBarrierThreshold
import Lean.Util.CollectAxioms

/-! The published symmetric independent-queue root and the strict
scalar comparison for all three arrival laws. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- At a strict symmetric stable load the smaller independent root is
positive and lies below both access and silence probabilities. -/
theorem symmetric_independent_smaller_root {q p lam : ℝ} (hq : 0 < q) (hp : 0 < p)
    (hp1 : p < 1) (hl : 0 < lam) (hls : lam < q*p*(1-p)) :
    let z := (1-Real.sqrt (1-4*lam/q))/2
    0 < z ∧ z < p ∧ z < 1-p ∧ lam = q*z*(1-z) := by
  let a := lam/q
  have ha : 0 < a := div_pos hl hq
  have haP : a < p*(1-p) := by
    apply (div_lt_iff₀ hq).2
    nlinarith only [hls]
  have ha4 : a < 1/4 := by nlinarith only [haP, sq_nonneg (p-1/2)]
  let t := Real.sqrt (1-4*a)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hrad : 0 < 1-4*a := by linarith only [ha4]
  have ht2 : t^2 = 1-4*a := Real.sq_sqrt hrad.le
  have ht1 : t < 1 := by
    by_contra! h
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h 2
    nlinarith only [hsq,ht2,ha]
  have htP : 1-2*p < t := by
    by_contra! h
    have hsq := pow_le_pow_left₀ ht0 h 2
    nlinarith only [hsq,ht2,haP]
  have htPC : 2*p-1 < t := by
    by_contra! h
    have hsq := pow_le_pow_left₀ ht0 h 2
    nlinarith only [hsq,ht2,haP]
  have hLam : lam = q*(1-t)/2*(1-(1-t)/2) := by
    have h := congrArg (q* ·) ht2
    dsimp only [a] at h
    field_simp [hq.ne'] at h
    nlinarith only [h]
  have htEq : Real.sqrt (1-4*lam/q) = t := by dsimp [t,a]; congr 1; ring
  dsimp only
  rw [htEq]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [ht1]
  · linarith only [htP]
  · linarith only [htPC]
  · convert hLam using 1 <;> ring

/-- Each actual endpoint pair yields a positive barrier root and a strict
upper bound below the independent value. -/
theorem symmetric_barrier_actual_lt_independent (law : SymmetricArrivalLaw) {q p lam : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hp : 0 < p) (hp1 : p < 1)
    (hl : 0 < lam) (hls : lam < q*p*(1-p)) :
    let K := symmetricBarrierConstants law lam (q*p*(1-p))
    let z := (1-Real.sqrt (1-4*lam/q))/2
    ∃ y : ℝ, 1 < y ∧ K.1*y^2+(2*p-1)*K.1*K.2*y-K.2=0 ∧
      (1-p)*K.1*y < z/(p-z) := by
  let s := q*p*(1-p)
  let z := (1-Real.sqrt (1-4*lam/q))/2
  let K := symmetricBarrierConstants law lam s
  obtain ⟨hz,hzp,hzc,hRateEq⟩ := symmetric_independent_smaller_root hq hp hp1 hl hls
  change 0 < z at hz
  change z < p at hzp
  change z < 1-p at hzc
  change lam = q*z*(1-z) at hRateEq
  have hz1 : z < 1 := hzp.trans hp1
  have hzC : 0 < 1-z := sub_pos.mpr hz1
  have hc : 0 < 1-p := sub_pos.mpr hp1
  have hs0 : 0 < s := mul_pos (mul_pos hq hp) hc
  have hg : 0 < s-lam := sub_pos.mpr hls
  have hlz : lam ≤ z*(1-z) := by
    calc
      lam = q*(z*(1-z)) := by rw [hRateEq]; ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hq1 (mul_nonneg hz.le hzC.le)
  have hl1 : 0 < 1-lam := by nlinarith only [hlz, hz1, sq_nonneg z]
  have h2l : 0 < 2-lam := by linarith only [hl1]
  have hLp : 0 < 2+lam := by positivity
  have hRate : lam/q = z*(1-z) := (div_eq_iff hq.ne').2 (by rw [hRateEq]; ring)
  have hgap : (1-p)*p*K.1*K.2*(s-lam)/q < z^2 := by
    cases law
    · have hEq : (1-p)*p*K.1*K.2*(s-lam)/q = (lam/q)^2/(1-lam) := by
        dsimp only [K,symmetricBarrierConstants]
        field_simp [hq.ne',hs0.ne',hl1.ne',hg.ne'] <;> dsimp only [s] <;> ring
      rw [hEq,hRate]
      apply (div_lt_iff₀ hl1).2
      have hsub : 0 < (1-lam)-(1-z)^2 := by nlinarith only [hlz,hz]
      have hmul := mul_pos (sq_pos_of_pos hz) hsub
      nlinarith only [hmul]
    · have hEq : (1-p)*p*K.1*K.2*(s-lam)/q = ((lam/q)*(2-lam)/(2*(1-lam)))^2 := by
        dsimp only [K,symmetricBarrierConstants]
        field_simp [hq.ne',hs0.ne',hl1.ne',hg.ne'] <;> dsimp only [s] <;> ring
      rw [hEq,hRate]
      have hmul := mul_le_mul_of_nonneg_right hlz (show 0 ≤ 1+z by positivity)
      have hz3 : 0 ≤ z^3 := by positivity
      have hn : (1-z)*(2-lam) < 2*(1-lam) := by nlinarith only [hmul,hz3,hz]
      have hfrac : z*(1-z)*(2-lam)/(2*(1-lam)) < z := by
        apply (div_lt_iff₀ (show 0 < 2*(1-lam) by positivity)).2
        nlinarith only [mul_lt_mul_of_pos_left hn hz]
      exact pow_lt_pow_left₀ hfrac (by positivity) (by decide)
    · have hEq : (1-p)*p*K.1*K.2*(s-lam)/q = ((lam/q)*(2+lam)/2)^2 := by
        dsimp only [K,symmetricBarrierConstants]
        field_simp [hq.ne',hs0.ne',hg.ne'] <;> dsimp only [s] <;> ring
      rw [hEq,hRate]
      have hmul := mul_le_mul_of_nonneg_right hlz hzC.le
      have hw : z*(1-z)^2 ≤ z := mul_le_of_le_one_right hz.le
        (pow_le_one₀ hzC.le (by linarith only [hz]))
      have hn : (1-z)*(2+lam) < 2 := by nlinarith only [hmul,hw,hz]
      have hfrac : z*(1-z)*(2+lam)/2 < z := by
        apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        nlinarith only [mul_lt_mul_of_pos_left hn hz]
      exact pow_lt_pow_left₀ hfrac (by positivity) (by decide)
  obtain ⟨h₀,h₁,hend⟩ := symmetric_barrier_actual_endpoints law hq hq1 hp hp1 hl hls
  obtain ⟨y,hy,he,_⟩ := symmetric_barrier_endpoint_root p K.1 K.2 h₀ h₁ hend
  exact ⟨y,hy,he,symmetric_barrier_lt_independent hq hp1 hz hzp hRateEq h₀ h₁
    ((by norm_num : (0 : ℝ) < 1).trans hy) he hgap⟩

open Lean Elab Command in
run_cmd do
  for n in [``symmetric_independent_smaller_root, ``symmetric_barrier_actual_lt_independent] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
