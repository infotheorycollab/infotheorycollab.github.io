import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Capacity
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Localization
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Rounding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology Finset Boundary

variable {n j : ℕ} {p R f : ℝ}

theorem weighted_expect (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    expect n c x = ∑ i ∈ range (n+1), c i*mass n i x := by
  unfold expect mass
  exact sum_congr rfl fun _ _ => by ring

theorem detectable (h : OneShot n p f (1/target n R)) (hf : 1/2 ≤ f)
    (hp : 0 < p) (hu : p < 1) :
    ∃ j ≤ n, 1/(2*(n+1:ℝ)) ≤ mass n j p ∧
      ((2:ℝ)^R)^n * mass n j (1/2) ≤ 2*(n+1:ℝ)*mass n j p := by
  obtain ⟨c,v,hv,hc,hm,rfl⟩ := h
  have ha : ∃ j ≤ n, 1/(2*(n+1:ℝ)) ≤ c j * mass n j p := by
    by_contra! hh
    have he := sum_lt_sum_of_nonempty (show (range (n+1)).Nonempty from ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩)
      (fun j hj => hh j (mem_range_succ_iff.mp hj))
    rw [← weighted_expect,sum_const,card_range,nsmul_eq_mul] at he
    push_cast at he
    field_simp at he
    linarith
  obtain ⟨j,hj,hh⟩ := ha
  have hx : c j*mass n j (1/2) ≤ 1/target n R := by
    apply le_trans _ ((le_abs_self _).trans (shifted_bound hv hm le_rfl (by norm_num)))
    rw [weighted_expect]
    exact single_le_sum (f := fun i => c i*mass n i (1/2))
      (fun i hi => mul_nonneg (hc i (mem_range_succ_iff.mp hi)).1
        (mass_pos (mem_range_succ_iff.mp hi) (by norm_num) (by norm_num)).le)
      (mem_range_succ_iff.mpr hj)
  have ht : ((2:ℝ)^R)^n ≤ target n R := Nat.le_ceil _
  have hz := mass_pos hj hp hu
  have hb := mass_pos hj (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have ht' := lt_of_lt_of_le (by positivity) ht
  have hw := (le_div_iff₀ ht').mp hx
  have hl := (div_le_iff₀ (by positivity)).mp hh
  refine ⟨j,hj,hh.trans (mul_le_of_le_one_left hz.le (hc _ hj).2),?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right ht hb.le)
  have hvt := mul_le_mul_of_nonneg_right hl (mul_pos ht' hb).le
  have hwt := mul_le_mul_of_nonneg_right hw (show 0 ≤ 2*((n:ℝ)+1)*mass n j p by positivity)
  linarith only [hvt,hwt]


def skew (p : ℝ) := log (2*p)-log (2*(1-p))

theorem ratio_log (hj : j ≤ n) (hn : 0 < n) (hp : 0 < p) (hu : p < 1) :
    (log (mass n j p)-log (mass n j (1/2)))/n =
      rains p*log 2 + (j/n-p)*skew p := by
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hq := sub_pos.mpr hu
  have hb : 0 < (n.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hw : (0:ℝ) < n := by exact_mod_cast hn
  unfold mass rains skew
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
  simp only [Real.log_mul (by positivity : (2:ℝ) ≠ 0) hp.ne',
    Real.log_mul (by positivity : (2:ℝ) ≠ 0) hq.ne']
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow,Nat.cast_sub hj,Real.log_div one_ne_zero
    (by positivity : (2:ℝ) ≠ 0),Real.log_one]
  field_simp
  ring

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.weighted_expect, ``PPT.detectable, ``PPT.ratio_log] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
