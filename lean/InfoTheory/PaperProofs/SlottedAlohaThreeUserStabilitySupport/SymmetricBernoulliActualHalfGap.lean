import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicActualComparison
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricHalfGap
import Lean.Util.CollectAxioms

/-! At ordinary access one half, the Bernoulli oblique bound
gives the explicit positive service gap for the actual queues. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

theorem aloha_symmetric_bernoulli_actual_half_gap (P : Params3) (hp₁ : 0 < P.p1)
    (hp₂ : P.p2 = 1/2) (hp₃ : P.p3 = 1/2) (hl : P.lam3 = P.lam2)
    (h2 : P.lam2 < P.s2) (h3 : P.lam3 < P.s3) :
    let S := alohaCanonicalStationaryQuadrants P alohaBernoulliFamily alohaBernoulliFamily h2 h3
    let ρ := 4*P.lam2/P.q1
    let t := Real.sqrt (1-ρ)
    let g := (P.p1*ρ*t/2)*((1+t)⁻¹-(2-P.lam2)/(4*(1-P.lam2)))
    0 < g ∧ g ≤ P.mu1Ind-S.mu1 := by
  let S := alohaCanonicalStationaryQuadrants P alohaBernoulliFamily alohaBernoulliFamily h2 h3
  let lam := P.lam2
  let s := P.s2
  let ρ := 4*lam/P.q1
  let t := Real.sqrt (1-ρ)
  have hs : s = P.q1/4 := by unfold s Params3.s2; rw [hp₂, hp₃]; ring
  have hs0 : 0 < s := P.s2_pos
  have hρs : ρ = lam/s := by dsimp only [ρ]; rw [hs]; ring
  have hρ1 : ρ < 1 := by rw [hρs]; exact (div_lt_one hs0).2 h2
  have ht : 0 < t := Real.sqrt_pos.mpr (sub_pos.mpr hρ1)
  have ht2 : t^2 = 1-ρ := Real.sq_sqrt (sub_nonneg.mpr hρ1.le)
  have hl1 : 0 < 1-lam := by linarith [P.s2_add_s3_lt_one, P.s3_pos]
  have hB := aloha_persistent_rectangle_branch_one P h2 h3
  have hA : P.a2 = ρ/4 := by unfold Params3.a2 ρ lam; ring
  have hA' : P.a3 = ρ/4 := by simpa only [Params3.a3, hl, Params3.a2] using hA
  have hb2 := S.hbal2
  have hb3 := S.hbal3
  rw [hp₂, hp₃, hA] at hb2
  rw [hp₂, hp₃, hA'] at hb3
  have h10 : S.pi01 = S.pi10 := by linarith only [hb2,hb3]
  have h11 : S.pi11 = ρ-2*S.pi10 := by linarith only [hb2]
  have h00 : S.pi00 = 1-ρ := by linarith only [S.hsum,h10,h11]
  obtain ⟨y, hy, hyE, _, hratio, _, _, _⟩ :=
    symmetric_algebraic_actual_comparison .bernoulli P (hp₃.trans hp₂.symm) hl h2 h3
  let K0 := lam*(2-lam)/(2*s*(1-lam)^2)
  let K1 := lam*(2-lam)/(2*(s-lam))
  have hK0 : 0 < K0 := by
    have hl2 : 0 < 2-lam := by linarith
    have hl0 : 0 < lam := P.hlam2_pos
    positivity
  change K0*y^2+(2*P.p2-1)*K0*K1*y-K1=0 at hyE
  have hyEq : K0*y^2 = K1 := by rw [hp₂] at hyE; linarith only [hyE]
  have hfac : K1*(1-ρ) = K0*(1-lam)^2 := by
    rw [hρs]
    dsimp only [K0, K1]
    have hsl : s - lam ≠ 0 := (sub_pos.mpr h2).ne'
    field_simp [hs0.ne', hl1.ne', hsl] <;> ring
  have hty : t*y = 1-lam := by
    have hh := congrArg (fun x : ℝ => x * (1-ρ)) hyEq
    rw [hfac] at hh
    have he : (t*y)^2 = (1-lam)^2 := by
      apply mul_left_cancel₀ hK0.ne'
      rw [mul_pow, ht2]
      nlinarith only [hh]
    exact (sq_eq_sq₀ (mul_pos ht (zero_lt_one.trans hy)).le hl1.le).mp he
  have hR : (1-P.p2)*K0*y = ρ*(2-lam)/(4*(1-lam)*t) := by
    rw [hp₂, show y = (1-lam)/t from (eq_div_iff ht.ne').2 (by simpa only [mul_comm] using hty),
      hρs]
    dsimp [K0]
    field_simp [hs0.ne', hl1.ne', ht.ne'] <;> ring
  change S.pi10/S.pi00 ≤ (1-P.p2)*K0*y at hratio
  have hπ0 : 0 < S.pi00 := S.hpi00_pos
  have hh := (div_le_iff₀ hπ0).mp hratio
  rw [hR,h00,← ht2] at hh
  have haxis : S.pi10 ≤ ρ*(2-lam)*t/(4*(1-lam)) := by
    refine hh.trans_eq ?_
    field_simp [hl1.ne', ht.ne'] <;> ring
  have hQ2 : P.q2Ind = (1-t)/2 := by
    exact symmetric_q2Ind_eq_smaller_root P hl
  have hQ3 : P.q3Ind = P.q2Ind := by unfold Params3.q2Ind Params3.q3Ind; rw [hA,hA']
  have hMuInd : P.mu1Ind = P.p1*(1-P.q2Ind)*(1-P.q3Ind) := by
    have h := prop1_part2 hB S
    tauto
  have hMuStat : S.mu1 = P.p1*(1-3*ρ/4+S.pi10/2) := by
    unfold StationaryQuadrants.mu1
    rw [hp₂, hp₃, h00, h11, h10]
    ring
  have hform : ρ*t/(1+t) = ρ+t-1 := by
    apply (div_eq_iff (by linarith : 1+t ≠ 0)).2
    nlinarith only [ht2]
  have hgap : P.mu1Ind-S.mu1 = P.p1/2*(ρ*t/(1+t)-S.pi10) := by
    rw [hMuInd, hMuStat, hQ3, hQ2, hform]
    nlinarith only [congrArg (P.p1 * ·) ht2]
  exact symmetric_bernoulli_half_gap P.p1 lam ρ S.pi10 S.mu1 P.mu1Ind
    hp₁ P.hp1_lt P.hlam2_pos rfl hρ1 haxis hgap

/-- The zero dominant access endpoint has zero actual and independent service. -/
theorem aloha_symmetric_bernoulli_actual_zero_service (P : Params3) (hp₁ : P.p1 = 0)
    (h2 : P.lam2 < P.s2) (h3 : P.lam3 < P.s3) :
    let S := alohaCanonicalStationaryQuadrants P alohaBernoulliFamily alohaBernoulliFamily h2 h3
    S.mu1 = 0 ∧ P.mu1Ind = 0 := by
  simp [StationaryQuadrants.mu1, Params3.mu1Ind, hp₁]

open Lean Elab Command in
run_cmd do
  for n in [``aloha_symmetric_bernoulli_actual_half_gap, ``aloha_symmetric_bernoulli_actual_zero_service] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
