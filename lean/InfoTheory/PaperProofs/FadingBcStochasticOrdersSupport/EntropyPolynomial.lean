import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A polynomial estimator of −x log x on [0,1]. Its error vanishes
like √x at zero, so it can be integrated on the whole output plane. -/

open Finset Set

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

noncomputable def entropyPoly (N : ℕ) (x : ℝ) :=
  x * ∑ i ∈ range N, (1-x)^(i+1) / ((i:ℝ)+1)

private theorem geom_sqrt_le {N : ℕ} {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    Real.sqrt N * u * (1-u^2)^N ≤ 1 := by
  let t := 1-u^2
  have ht : 0 ≤ t := by unfold t; nlinarith
  have ht' : t < 1 := by unfold t; nlinarith
  have h : (N:ℝ)*t^N ≤ ∑ i ∈ range N, t^i := by
    calc
      _ = ∑ _i ∈ range N, t^N := by simp
      _ ≤ _ := sum_le_sum (fun i hi => pow_le_pow_of_le_one ht ht'.le (mem_range.mp hi).le)
  have hb : (N:ℝ) * t^N * u^2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right h (sq_nonneg u)).trans ?_
    rw [show u^2 = -(t-1) by unfold t;ring,mul_neg,geom_sum_mul]
    linarith [pow_nonneg ht N]
  have hpow := pow_le_one₀ (n := N) ht ht'.le
  have hsq : (Real.sqrt N*u*t^N)^2 ≤ 1 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have hh := mul_le_mul_of_nonneg_right hb (pow_nonneg ht N)
    nlinarith only [hh,hpow]
  change Real.sqrt N*u*t^N ≤ 1
  nlinarith

private noncomputable def entropyRemainder (N : ℕ) (u : ℝ) :=
  -(2 * Real.log u) - ∑ i ∈ range N, (1-u^2)^(i+1)/((i:ℝ)+1)

private theorem entropyRemainder_deriv (N : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (entropyRemainder N) (-2*(1-u^2)^N/u) u := by
  let T := fun x : ℝ => ∑ i ∈ range N, x^(i+1)/((i:ℝ)+1)
  have hT (x : ℝ) : HasDerivAt T (∑ i ∈ range N, x^i) x := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa [Nat.cast_succ,mul_div_cancel_left₀ _ (show (i:ℝ)+1 ≠ 0 by positivity)] using
      (hasDerivAt_pow (i+1) x).div_const ((i:ℝ)+1)
  have h := ((Real.hasDerivAt_log hu.ne').const_mul 2).neg.sub
    ((hT (1-u^2)).comp u ((hasDerivAt_pow 2 u).const_sub 1))
  convert h using 1
  · rfl
  rw [geom_sum_eq (show 1-u^2 ≠ 1 by nlinarith),show 1-u^2-1 = -(u^2) by ring]
  norm_num
  field_simp
  ring

private theorem entropyRemainder_bounds {N : ℕ} (hN : 0 < N)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    0 ≤ entropyRemainder N u ∧ entropyRemainder N u ≤ 2 / (Real.sqrt N * u) := by
  let D := Icc u 1
  have h₀ (x) (hx : x ∈ D) : 0 < x := hu.trans_le hx.1
  have h₁ : entropyRemainder N 1 = 0 := by simp [entropyRemainder]
  have hn : 0 < Real.sqrt N := by positivity
  have hmono : AntitoneOn (entropyRemainder N) D := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x => -2*(1-x^2)^N/x) (convex_Icc _ _)
    · exact fun x hx => (entropyRemainder_deriv N (h₀ x hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (entropyRemainder_deriv N (h₀ x (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      have h := interior_subset hx
      have hp := h₀ x h
      have ha : 0 ≤ 1-x^2 := by nlinarith [h.2]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg ha N)) hp.le
  have hhi : AntitoneOn (fun x => 2/(Real.sqrt N*x) - entropyRemainder N x) D := by
    have hd (x) (hx : x ∈ D) :
        HasDerivAt (fun y => 2/(Real.sqrt N*y) - entropyRemainder N y)
          (-(2 * Real.sqrt N)/(Real.sqrt N*x)^2 - -2*(1-x^2)^N/x) x := by
      have hp := h₀ x hx
      have hf : HasDerivAt (fun y => Real.sqrt N*y) (Real.sqrt N) x := by
        simpa using (hasDerivAt_id' x).const_mul (Real.sqrt N)
      have hq := (hasDerivAt_const x (2:ℝ)).div hf
        (show Real.sqrt N*x ≠ 0 by positivity)
      simpa only [zero_mul,zero_sub] using! hq.sub (entropyRemainder_deriv N hp)
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x => -(2 * Real.sqrt N)/(Real.sqrt N*x)^2 - -2*(1-x^2)^N/x)
      (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have h := interior_subset hx
      have hp := h₀ x h
      have hb := geom_sqrt_le (N := N) hp h.2
      field_simp
      linarith
  have hl := hmono (left_mem_Icc.mpr hu') (right_mem_Icc.mpr hu') hu'
  have hr := hhi (left_mem_Icc.mpr hu') (right_mem_Icc.mpr hu') hu'
  dsimp only at hr
  rw [h₁] at hl hr
  exact ⟨hl,by linarith [show 0 ≤ 2/(Real.sqrt N*1) by positivity]⟩

theorem entropyPoly_bounds {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    entropyPoly N x ≤ -(x * Real.log x) ∧
      -(x * Real.log x) ≤ entropyPoly N x + (2 / Real.sqrt N) * Real.sqrt x := by
  rcases hx.eq_or_lt with he|hp
  · subst x
    simp [entropyPoly]
  have hu := Real.sqrt_pos.mpr hp
  have hu' : Real.sqrt x ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using hx'⟩)
  have h := entropyRemainder_bounds hN hu hu'
  have he : x * entropyRemainder N (Real.sqrt x) = -(x * Real.log x) - entropyPoly N x := by
    unfold entropyRemainder entropyPoly
    rw [Real.log_sqrt hp.le,Real.sq_sqrt hp.le]
    ring
  have hb := mul_le_mul_of_nonneg_left h.2 hp.le
  have hl := mul_nonneg hp.le h.1
  rw [he] at hl hb
  rw [show x*(2/(Real.sqrt N*Real.sqrt x)) = 2/Real.sqrt N*Real.sqrt x by
    field_simp
    rw [Real.sq_sqrt hp.le]] at hb
  constructor <;> linarith

open Lean in
run_cmd do
  for decl in [``entropyPoly,``entropyPoly_bounds] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
