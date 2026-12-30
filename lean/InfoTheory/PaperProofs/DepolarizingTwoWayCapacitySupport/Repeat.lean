import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Boost
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology

/-- Pad the whole tensor power once. At each multiplication the entire
padding length remains available in the coefficientwise bound. -/
theorem boost {p L : ℝ} {d h k r : ℕ} {c v : ℕ → ℝ}
    (hp : Paired d c v) (hc : ∀ i ≤ d, 0 ≤ c i) (hv : ∀ i ≤ d, |v i| ≤ L)
    (he : expect d c p = 1) (hf : Flat d c (2*r))
    (hk : 0 < k) (hr : 0 < r) (hh : h = k*r) (hL : 0 < L) :
    ∀ᶠ j : ℕ in atTop, OneShot (j*(h+d)) p (exp (-2/k)) (L^j) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf
  have hh' : 0 < h := by rw [hh];positivity
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with j hj hj'
  let u := 2/((k:ℝ)*j)
  have hu : 0 < u := by unfold u;positivity
  have hm : ∀ m ≥ j*h, ∀ i ≤ m+d, mix m d (fun _ => 1) c i ≤ exp u := by
    intro m hm i hi
    have hjm : j ≤ m := (Nat.le_mul_of_pos_right j hh').trans hm
    have hmd : (j:ℝ)*(k*r) ≤ (m:ℝ)+d := by
      rw [hh] at hm
      exact_mod_cast (show j*(k*r) ≤ m+d by omega)
    apply le_trans (hN m (hj.trans hjm) i hi)
    have hm' : (0:ℝ) < m+d := lt_of_lt_of_le (by positivity) hmd
    have he' : 2*(r:ℝ)/(m+d) ≤ u := by
      unfold u
      rw [div_le_div_iff₀ hm' (by positivity)]
      linarith
    linarith only [he',Real.add_one_le_exp u]
  rw [Nat.mul_add]
  refine padded_test hp hc hv he (exp_pos u).le hm j (exp_pos _).le ?_ ?_
  · rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
    unfold u
    exact le_of_eq (by field_simp;ring)
  apply mul_le_of_le_one_left (by positivity)
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)

theorem exponential_limit : Tendsto (fun k : ℕ => exp (-2/k)) atTop (𝓝 1) := by
  simpa using (tendsto_const_div_atTop_nhds_zero_nat (-2:ℝ)).rexp

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.boost, ``PPT.exponential_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
