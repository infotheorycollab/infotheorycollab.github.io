import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricIndependentRoot
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicBarrierRatio
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicKernel
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricBarrierResidual

/-! The parameter chosen from the actual algebraic endpoints has the
required oblique sign on the physical contour. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Set

def algebraicSymmetricLaw : ArrivalLaw → SymmetricArrivalLaw
  | .bernoulli => .bernoulli
  | .geometric => .geometric

theorem symmetric_algebraic_barrier_parameters (law : ArrivalLaw) (P : Params3)
    (hp : P.p3 = P.p2) (hs : P.lam2 < P.s2) :
    let K := symmetricBarrierConstants (algebraicSymmetricLaw law) P.lam2 P.s2
    let q := (1-Real.sqrt (1-4*P.lam2/P.q1))/2
    ∃ y : ℝ, 1 < y ∧ K.1*y^2+(2*P.p2-1)*K.1*K.2*y-K.2=0 ∧
      (∀ v : ℝ, 0 < v → K.1*v^2+(2*P.p2-1)*K.1*K.2*v-K.2=0 → v=y) ∧
      let γ := 1-1/y
      let R := (1-P.p2)*K.1*y
      0 < γ ∧ γ < 1 ∧ R < q/(P.p2-q) ∧
      ∀ u ∈ Ioo 0 (symmetricAlgebraicArcEndpoint law P.lam2 P.s2),
        let z := symmetricAlgebraicArcPoint law P.lam2 P.s2 u
        let κ := u * symmetricAlgebraicArcRadius law P.lam2 P.s2 u / z.im
        (1-P.p2)*κ ≤ (symmetricBarrierPsi R γ z).im +
          (2*P.p2-1)*κ*(symmetricBarrierPsi R γ z).re := by
  let s := P.s2
  let p := P.p2
  let r := P.q1*p
  let lam := P.lam2
  let K := symmetricBarrierConstants (algebraicSymmetricLaw law) lam s
  have hs' : s = r*(1-p) := by simp [s, r, p, Params3.s2, hp]
  have hr : 0 < r := mul_pos P.q1_pos P.hp2_pos
  have hrp : r ≤ p := by
    simpa only [r, one_mul] using mul_le_mul_of_nonneg_right P.q1_le_one P.hp2_pos.le
  have hs4 : s ≤ 1/4 := by
    rw [hs']
    have h := mul_le_mul_of_nonneg_right hrp (sub_nonneg.mpr P.hp2_lt.le)
    nlinarith only [h, sq_nonneg (p-1/2)]
  have hbase : P.q1*P.p2*(1-P.p2) = P.s2 := by simp [Params3.s2, hp]
  have hload : P.lam2 < P.q1*P.p2*(1-P.p2) := by rw [hbase]; exact hs
  have hparams := symmetric_barrier_actual_endpoints (algebraicSymmetricLaw law)
    P.q1_pos P.q1_le_one P.hp2_pos P.hp2_lt P.hlam2_pos hload
  have hstrict := symmetric_barrier_actual_lt_independent (algebraicSymmetricLaw law)
    P.q1_pos P.q1_le_one P.hp2_pos P.hp2_lt P.hlam2_pos hload
  dsimp only at hparams hstrict
  rw [hbase] at hparams hstrict
  change (0 < K.1 ∧ 0 < K.2 ∧ 2*p-1 < K.1⁻¹-K.2⁻¹) at hparams
  obtain ⟨y, hy, hyE, hyT⟩ := hstrict
  change K.1*y^2+(2*p-1)*K.1*K.2*y-K.2=0 at hyE
  obtain ⟨v, _, _, hunique⟩ :=
    symmetric_barrier_endpoint_root p K.1 K.2 hparams.1 hparams.2.1 hparams.2.2
  have hyv : y = v := hunique y (zero_lt_one.trans hy) hyE
  let γ := 1-1/y
  let R := (1-p)*K.1*y
  have hy0 := zero_lt_one.trans hy
  have hyI : 0 < 1/y := one_div_pos.mpr hy0
  have hγ0 : 0 < γ := sub_pos.mpr ((div_lt_one hy0).mpr hy)
  have hγ1 : γ < 1 := sub_lt_self _ hyI
  refine ⟨y, hy, hyE, fun w hw hwe => (hunique w hw hwe).trans hyv.symm, hγ0, hγ1, hyT, ?_⟩
  intro u hu
  let z := symmetricAlgebraicArcPoint law lam s u
  let q := symmetricAlgebraicArcRadius law lam s u
  obtain ⟨hn, hi, hq, _, _, _⟩ := symmetric_algebraic_arc_kernel law P.hlam2_pos hs hs4 hu
  change z.normSq = q at hq
  have hx : z.re = (1+u)*z.normSq := by
    rw [hq]
    rfl
  have hratio :
      0 < (1-(1+u)^2*q)+(2*p-1)*u*q*(1+u-γ) ∧
      (1-p)/(1-γ)*(u*(1-2*γ*(1+u)*q+γ^2*q)/
        ((1-(1+u)^2*q)+(2*p-1)*u*q*(1+u-γ))) ≤ R := by
    cases law
    · exact symmetric_bernoulli_barrier_ratio_le P.hp2_pos P.hp2_lt hr hrp hs' P.hlam2_pos hs hy hu hyE
    · exact symmetric_geometric_barrier_ratio_le P.hp2_pos P.hp2_lt hr hrp hs' P.hlam2_pos hs hy hu hyE
  have hC : 0 < 1-2*γ*z.re+γ^2*z.normSq := by
    have hnorm : ‖(γ : ℂ)*z‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg hγ0.le]
      exact (mul_le_of_le_one_right hγ0.le hn).trans_lt hγ1
    have hne : (1 : ℂ)-(γ : ℂ)*z ≠ 0 := fun e => by
      rw [← sub_eq_zero.mp e, norm_one] at hnorm
      exact (lt_irrefl 1) hnorm
    have he := Complex.normSq_pos.mpr hne
    rw [Complex.normSq_sub, Complex.normSq_one, map_mul, Complex.normSq_ofReal] at he
    simp only [one_mul, Complex.conj_re, Complex.mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at he
    linarith only [he]
  rw [← hq] at hratio
  have hb := symmetric_barrier_residual_of_ratio (x := z) (p := p) (u := u) (gamma := γ)
    (R := R) hi hγ1 hx hratio.1 hC
    (by simpa only [hx, mul_assoc, mul_div_assoc] using hratio.2)
  simpa only [hq] using hb

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_algebraic_barrier_parameters
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
