import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.ShapeGamma
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Exponential envelope for the one-heavy KL ratio. -/
open Real Set Filter Topology
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
noncomputable section

variable {q : ℕ} {x t : ℝ} (hq : 3 ≤ q)
include hq

theorem R_exp_le (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    R q 0 (exp (-t)) x ≤ exp (-gamma q * t) := by
  have h₂ : 2 ≤ q := by omega
  rcases hx.1.eq_or_lt with he|xp
  · rw [← he,R_zero h₂ le_rfl,sq,← exp_add,exp_le_exp]
    nlinarith [(gamma_bounds hq).2]
  have pos := F_pos_unit hq ⟨xp,hx.2⟩
  rw [R_original xp.ne']
  simp only [zero_mul,zero_div,add_zero]
  rcases ht.eq_or_lt with rfl|tp
  · simp [pos.ne']
  let f := fun u : ℝ => exp (gamma q*u) * F q (exp (-u)*x)
  have cont : Continuous f :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((F_continuous q).comp ((continuous_exp.comp continuous_id.neg).mul continuous_const))
  have ds (u : ℝ) (hu : u ∈ Ioo 0 t) :
      HasDerivAt f (exp (gamma q*u) *
        (gamma q * F q (exp (-u)*x) - exp (-u)*x * deriv (F q) (exp (-u)*x))) u := by
    have low := mul_pos (exp_pos (-u)) xp
    have high : exp (-u)*x < 1 := (mul_le_of_le_one_right (exp_pos _).le hx.2).trans_lt
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu.1))
    have A := ((hasDerivAt_id' u).const_mul (gamma q)).exp
    have B := (((hasDerivAt_id' u).neg.exp).mul_const x)
    have D := (F_slope hq ⟨low.le,high⟩).differentiableAt.hasDerivAt
    convert A.mul (D.comp u B) using 1 <;> try rfl
    simp [Function.comp_def]
    ring
  obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope f _ tp cont.continuousOn ds
  have low := mul_pos (exp_pos (-u)) xp
  have high : exp (-u)*x < 1 := (mul_le_of_le_one_right (exp_pos _).le hx.2).trans_lt
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu.1))
  have h := (le_div_iff₀ (F_pos_unit hq ⟨low,high.le⟩)).mp (gamma_le hq ⟨low,high⟩)
  have nonpos := mul_nonpos_of_nonneg_of_nonpos (exp_pos (gamma q*u)).le (sub_nonpos.mpr h)
  rw [eq,div_le_iff₀ (sub_pos.mpr tp),zero_mul,sub_nonpos] at nonpos
  simp [f] at nonpos
  rw [neg_mul,exp_neg (gamma q*t),div_le_iff₀ pos,← div_eq_inv_mul,le_div_iff₀ (exp_pos _)]
  rwa [mul_comm]

theorem R_exp_eventually_lt (hx : x ∈ Icc (0:ℝ) 1) :
    ∀ᶠ t : ℝ in atTop, R q 0 (exp (-t)) x < exp (-gamma q * t) := by
  have h₂ : 2 ≤ q := by omega
  have hn : gamma q - 2 < 0 := sub_neg.mpr (gamma_bounds hq).2
  have lim := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hn)
  have hlim := (H_continuous h₂).continuousAt.tendsto.comp
    ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G := ℝ))).mul_const x)
  have lie := (lim.mul (hlim.div_const (H q x))).eventually (gt_mem_nhds
    (show 0 * (H q (0*x)/H q x) < 1 by simp))
  filter_upwards [lie] with t ht
  rw [R]
  simp only [zero_mul,zero_div,add_zero,sq,← exp_add]
  rw [← div_lt_one (exp_pos _),div_right_comm,mul_div_right_comm,← exp_sub,
    show -t + -t - -gamma q*t = (gamma q-2)*t by ring]
  change exp ((gamma q-2)*t) * (H q (exp (-t)*x)/H q x) < 1 at ht
  rw [mul_div_assoc]
  exact ht

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

open Lean InfoTheory.PaperProofs.SbmAssortativeSubksCrossing in
run_cmd do
  for n in #[``R_exp_le,``R_exp_eventually_lt] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
