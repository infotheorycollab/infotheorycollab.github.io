import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricBarrierQuadratic
import Lean.Util.CollectAxioms

/-! The symmetric barrier comparison with the independent-queue
root for the same arrival rate. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- The endpoint-matched barrier value is strictly below the independent
value when the product bound on the two endpoint constants holds. -/
theorem symmetric_barrier_lt_independent {q p lam z K₀ K₁ y : ℝ}
    (hq : 0 < q) (hp : p < 1) (hz : 0 < z) (hzp : z < p)
    (hRateEq : lam = q*z*(1-z)) (h₀ : 0 < K₀) (h₁ : 0 < K₁) (hy : 0 < y)
    (hyEq : K₀*y^2+(2*p-1)*K₀*K₁*y-K₁=0)
    (hgap : (1-p)*p*K₀*K₁*(q*p*(1-p)-lam)/q < z^2) :
    (1-p)*K₀*y < z/(p-z) := by
  let α := (1-p)*(2*p-1)*K₀*K₁
  let δ := (1-p)^2*K₀*K₁
  let R := (1-p)*K₀*y
  let T := z/(p-z)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hT : 0 < T := div_pos hz (sub_pos.mpr hzp)
  have hReq : R^2+α*R-δ=0 := by
    dsimp only [R,α,δ]
    linear_combination ((1-p)^2*K₀)*hyEq
  have hfac : (p-z)*(1-p-z) = (q*p*(1-p)-lam)/q := by
    apply (eq_div_iff_mul_eq hq.ne').2
    linear_combination hRateEq
  have hpoly : (T^2+α*T-δ)*(p-z)^2 =
      z^2-p*(1-p)*K₀*K₁*((p-z)*(1-p-z)) := by
    dsimp [T,α,δ]
    field_simp [(sub_pos.mpr hzp).ne'] <;> ring
  rw [hfac] at hpoly
  have hpos : 0 < (T^2+α*T-δ)*(p-z)^2 := by
    rw [hpoly]
    apply sub_pos.mpr
    convert hgap using 1 <;> ring
  have hQ : 0 < T^2+α*T-δ := pos_of_mul_pos_left hpos (sq_nonneg _)
  have haR : 0 < R+α := by
    by_contra! hh
    have hn := mul_nonpos_of_nonneg_of_nonpos hR.le hh
    nlinarith only [hn,hReq,hδ]
  have hdif : T^2+α*T-δ = (T-R)*(T+(R+α)) := by linear_combination hReq
  rw [hdif] at hQ
  exact sub_pos.mp (pos_of_mul_pos_left hQ (add_nonneg hT.le haR.le))

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_barrier_lt_independent
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
