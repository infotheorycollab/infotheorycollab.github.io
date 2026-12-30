import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Transfer
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology Boundary
variable {p R L f : ℝ}

/-- A diagonal sequence meets an arbitrarily increasing family of
eventual, constant-fidelity lower bounds. -/
theorem diagonal {u : ℕ → ℝ} (hr : 0 ≤ R) (hu : Tendsto u atTop (𝓝 1))
    (h : ∀ᶠ k in atTop, ∀ᶠ n in atTop, OneShot n p (u k) (1/target n R)) :
    Achievable p R := by
  classical
  let P (n k : ℕ) := OneShot n p (u k) (1/target n R)
  let j (n : ℕ) := Nat.findGreatest (P n) n
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun l => ?_
    obtain ⟨k,hk,hl⟩ := (h.and (eventually_ge_atTop l)).exists
    filter_upwards [hk,eventually_ge_atTop k] with n hn hn'
    exact hl.trans (Nat.le_findGreatest (P := P n) hn' hn)
  refine eventual_capacity hr (hu.comp hj) ?_
  obtain ⟨k,hk⟩ := h.exists
  filter_upwards [hk,eventually_ge_atTop k] with n hn hn'
  exact Nat.findGreatest_spec (P := P n) hn' hn

theorem achieved_le (hp : p ∈ Set.Icc (0:ℝ) 1) (h : Achievable p R) : R ≤ D p := by
  obtain ⟨_,u,hu,ht⟩ := h
  have hk : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_self (by positivity : (n:ℝ) ≠ 0)).symm
  have hl : Tendsto (fun n : ℕ => R*n/n) atTop (𝓝 R) := by
    simpa only [← mul_div_assoc,mul_one] using hk.const_mul R
  rw [← one_mul (D p)]
  refine transfer_capacity (k := fun n => n) (L := fun n => R*n) ?_ hu hk hl zero_lt_one hp
  intro n
  rw [Real.rpow_mul_natCast (by norm_num)]
  refine enlarge (ht n) ?_
  rw [one_div]
  exact inv_anti₀ (by positivity) (Nat.le_ceil _)

theorem eventual_rate {A : ℕ} (hr : 0 ≤ R) (hL : 0 < L)
    (hb : ((A:ℝ)+1)*R*log 2 < -log L)
    (ht : ∀ᶠ k : ℕ in atTop, OneShot (k*A) p f (L^k)) :
    ∀ᶠ n in atTop, OneShot n p f (1/target n R) := by
  let c : ℝ := 1/(A+1:ℝ)
  let b := -log L/log 2
  have hc : 0 < c := by unfold c;positivity
  have ha : (A:ℝ)*c < 1 := by
    rw [show c = 1/((A:ℝ)+1) from rfl,← mul_div_assoc,div_lt_one (by positivity)]
    linarith
  have hb' : R < b*c := by
    unfold b c
    rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity),lt_div_iff₀ (Real.log_pos (by norm_num))]
    linarith
  have h₁ := (ceil_limit hc.le).mul_const (A:ℝ)
  have h₂ := (ceil_limit hc.le).mul_const b
  have h₃ : Tendsto (fun m : ℕ => R+1/(m:ℝ)) atTop (𝓝 R) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_add R
  filter_upwards [h₁.eventually (Iio_mem_nhds (by linarith : c*A < 1)),
    h₃.eventually_lt h₂ (by linarith),eventually_gt_atTop 0,
    (sample_infty hc).eventually ht] with m hm hu hp h
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hp
  have hkm : sample c m*A ≤ m := by
    change (sample c m:ℝ)/m*A < 1 at hm
    rw [div_mul_eq_mul_div] at hm
    exact_mod_cast ((div_lt_one hm').mp hm).le
  have hR : m*R+1 ≤ sample c m*b := by
    change R+1/(m:ℝ) < (sample c m:ℝ)/m*b at hu
    rw [div_mul_eq_mul_div,lt_div_iff₀ hm',add_mul,div_mul_cancel₀ _ hm'.ne'] at hu
    linarith
  apply enlarge (unused h hkm)
  apply le_trans _ (rank_fit hr hR)
  rw [Real.rpow_def_of_pos (by norm_num),← Real.exp_neg]
  conv_lhs => rw [← Real.exp_log hL,← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  unfold b
  field_simp [Real.log_pos (by norm_num : (1:ℝ)<2)]
  <;> ring

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.diagonal, ``PPT.achieved_le, ``PPT.eventual_rate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
