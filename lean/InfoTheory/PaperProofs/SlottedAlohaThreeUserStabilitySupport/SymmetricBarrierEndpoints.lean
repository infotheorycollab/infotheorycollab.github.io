import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricBarrierQuadratic
import Lean.Util.CollectAxioms

/-! The three pairs of endpoint constants for the symmetric barrier. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

inductive SymmetricArrivalLaw
  | poisson | bernoulli | geometric

noncomputable def symmetricBarrierConstants (law : SymmetricArrivalLaw) (lam s : ℝ) : ℝ × ℝ :=
  match law with
  | .poisson => (lam/(s*(1-lam)), lam/(s-lam))
  | .bernoulli => (lam*(2-lam)/(2*s*(1-lam)^2), lam*(2-lam)/(2*(s-lam)))
  | .geometric => (lam*(2+lam)/(2*s), lam*(2+lam)/(2*(s-lam)))

/-- All three published endpoint pairs satisfy the reciprocal inequality
that places the unique positive barrier root above one. -/
theorem symmetric_barrier_actual_endpoints (law : SymmetricArrivalLaw) {q p lam : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hp : 0 < p) (hp1 : p < 1)
    (hl : 0 < lam) (hls : lam < q*p*(1-p)) :
    let K := symmetricBarrierConstants law lam (q*p*(1-p))
    0 < K.1 ∧ 0 < K.2 ∧ 2*p-1 < K.1⁻¹-K.2⁻¹ := by
  let r := q*p
  let s := r*(1-p)
  have hr : 0 < r := mul_pos hq hp
  have hrp : r ≤ p := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hq1 hp.le
  have hr1 : r < 1 := hrp.trans_lt hp1
  have hpc : 0 < 1-p := sub_pos.mpr hp1
  have hs : 0 < s := mul_pos hr hpc
  have hg : 0 < s-lam := sub_pos.mpr hls
  have hlp : lam < 1-p := hls.trans
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hr1 hpc)
  have hl1 : 0 < 1-lam := by linarith only [hlp,hp]
  have hl2 : 0 < 2-lam := by linarith only [hl1]
  have hlp2 : 0 < 2+lam := by positivity
  change let K := symmetricBarrierConstants law lam s
      0 < K.1 ∧ 0 < K.2 ∧ 2*p-1 < K.1⁻¹-K.2⁻¹
  cases law
  · dsimp only [symmetricBarrierConstants]
    refine ⟨by positivity, by positivity, ?_⟩
    have hid : (lam/(s*(1-lam)))⁻¹-(lam/(s-lam))⁻¹-(2*p-1) = (1-p)*(2-r) := by
      rw [inv_div, inv_div]
      dsimp only [s]
      field_simp [hl.ne'] <;> ring
    have hpos : 0 < (1-p)*(2-r) := mul_pos hpc (by linarith only [hr1])
    linarith only [hid,hpos]
  · dsimp only [symmetricBarrierConstants]
    refine ⟨by positivity, by positivity, ?_⟩
    have hid : (lam*(2-lam)/(2*s*(1-lam)^2))⁻¹-
        (lam*(2-lam)/(2*(s-lam)))⁻¹-(2*p-1) =
        lam/(2-lam)+2*(1-p)*(1-r) := by
      rw [inv_div, inv_div]
      dsimp only [s]
      field_simp [hl.ne',hl2.ne'] <;> ring
    have hpos : 0 < lam/(2-lam)+2*(1-p)*(1-r) := by positivity
    linarith only [hid,hpos]
  · dsimp only [symmetricBarrierConstants]
    refine ⟨by positivity, by positivity, ?_⟩
    have hid : (lam*(2+lam)/(2*s))⁻¹-(lam*(2+lam)/(2*(s-lam)))⁻¹-(2*p-1) =
        (4*(1-p)+lam*(1-2*p))/(2+lam) := by
      rw [inv_div, inv_div]
      field_simp [hl.ne',hlp2.ne'] <;> ring
    have hn : 0 < 4*(1-p)+lam*(1-2*p) := by
      have h := mul_nonneg hl.le (show 0 ≤ 2*(1-p) by positivity)
      nlinarith only [h,hlp,hpc]
    have hpos := div_pos hn hlp2
    linarith only [hid,hpos]

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_barrier_actual_endpoints
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
