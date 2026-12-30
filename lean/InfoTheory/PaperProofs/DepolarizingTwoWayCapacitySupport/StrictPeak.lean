import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Flatten
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology

theorem tune (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ (B : ℕ) (t : ℝ), 0 < B ∧ |t| ≤ 1 ∧ (B:ℝ)^2*t^2/2 = (k:ℝ)^2*s := by
  obtain ⟨B,hB⟩ := exists_nat_gt ((k:ℝ)*√(2*s))
  have h : (0:ℝ) < B := lt_of_le_of_lt (by positivity) hB
  refine ⟨B,k*√(2*s)/B,by exact_mod_cast h,?_,?_⟩
  · rw [abs_of_nonneg (by positivity),div_le_iff₀ h,one_mul]
    exact hB.le
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  <;> ring

theorem block_exp {f : ℝ → ℝ} {q t x u v : ℝ} {a r m : ℕ}
    (hz : |x-q| ≤ 1) (hf : 0 ≤ f x) (hu : f x ≤ exp u) (ht : |t| ≤ 1)
    (hv : sym m t (x-q) ≤ exp v) :
    flatBlock f q t a r m x ≤ exp ((a:ℝ)*u-r*(x-q)^2+v) := by
  have hp : 0 ≤ 1-(x-q)^2 := by nlinarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
  have hl : 1-(x-q)^2 ≤ exp (-((x-q)^2)) := by
    linarith [Real.add_one_le_exp (-((x-q)^2))]
  rw [sub_eq_add_neg,← mul_neg,Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ hf hu a)
    (pow_le_pow_left₀ hp hl r) (by positivity) (by positivity)) hv
    (sym_bound ht hz m).1 (by positivity)

theorem strict_peak {f : ℝ → ℝ} {s q t : ℝ} {k B : ℕ}
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hf : Expansion f q 1 0 (-s))
    (hm : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ∈ Set.Icc (0:ℝ) 1)
    (ht : |t| ≤ 1) (he : (B:ℝ)^2*t^2/2 = (k:ℝ)^2*s) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.Icc (0:ℝ) 1, x ≠ q →
      flatBlock f q t ((k*n)^2) (n^2) (B*n) x < 1 := by
  obtain ⟨g,hg,hgq,hg'⟩ := hf
  have hc : ContinuousAt (fun x => (k:ℝ)^2*(g x+s)) q := by fun_prop
  obtain ⟨ρ,hρ,hnear⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (gt_mem_nhds (show (k:ℝ)^2*(g q+s) < 1 by rw [hgq];simp)))
  have hevent : ∀ᶠ n : ℕ in atTop, (B:ℝ)/ρ^2 < n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hevent,eventually_gt_atTop (0:ℕ)] with n hn hn'
  intro x hx hne
  have hz : |x-q| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hq.1,hq.2,hx.1,hx.2]
  obtain ⟨hp,hm'⟩ := hm x hx
  obtain ⟨_,h₁,h₂⟩ := sym_bound ht hz (B*n)
  by_cases h : |x-q| < ρ
  · have hgx : (k:ℝ)^2*(g x+s) < 1 := hnear (by rwa [Real.dist_eq])
    have hfx : f x ≤ exp ((x-q)^2*g x) := by
      linarith only [hg' x,Real.add_one_le_exp ((x-q)^2*g x)]
    apply lt_of_le_of_lt (block_exp hz hp hfx ht h₁)
    rw [Real.exp_lt_one_iff]
    push_cast
    have hneg := mul_neg_of_pos_of_neg
      (mul_pos (show (0:ℝ) < (n:ℝ)^2 by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
      (sub_neg.mpr hgx)
    linarith only [hneg,congrArg (fun y : ℝ => (n:ℝ)^2*(x-q)^2*y) he]
  have hs : ρ^2 ≤ (x-q)^2 := by
    rw [← sq_abs (x-q)]
    exact pow_le_pow_left₀ hρ.le (le_of_not_gt h) _
  apply lt_of_le_of_lt (block_exp hz hp (by simpa using hm' : f x ≤ exp 0) ht h₂)
  rw [Real.exp_lt_one_iff]
  push_cast
  have h' := ((div_lt_iff₀ (sq_pos_of_pos hρ)).mp hn).trans_le
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  linarith only [mul_lt_mul_of_pos_left h' (show (0:ℝ) < n by positivity)]

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.tune, ``PPT.block_exp, ``PPT.strict_peak] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
