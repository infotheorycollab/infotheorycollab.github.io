import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Entropy

/-! Pass a finite block increment bound to an entropy rate. -/
noncomputable section
open Filter
open scoped Topology
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

theorem rate_step {u : ℕ → ℝ} {r C : ℝ} {M n : ℕ}
    (hu : Tendsto (fun m => u m / m) atTop (𝓝 r)) (hn : 0 < n)
    (hs : ∀ m, M ≤ m → u (m+n) ≤ u m + n*C) : r ≤ C := by
  let f := fun k : ℕ => M+k*n
  have hf : Tendsto f atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    exact le_trans (Nat.le_mul_of_pos_right k hn) (Nat.le_add_left _ _)
  have hh (k : ℕ) : u (f k) ≤ (f k:ℝ)*C + (u M - M*C) := by
    induction k with
    | zero => simp [f]
    | succ k ih =>
      rw [show f (k+1) = f k + n by simp [f,add_mul,add_assoc]]
      push_cast
      linarith [hs (f k) (Nat.le_add_right _ _)]
  have ha : Tendsto (fun k => C + (u M - M*C) / (f k:ℝ)) atTop (𝓝 C) := by
    have hzero : Tendsto (fun k => (u M - M*C) / (f k:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hf)
    simpa using hzero.const_add C
  refine le_of_tendsto_of_tendsto (hu.comp hf) ha ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with k hk
  change u (f k) / (f k : ℝ) ≤ _
  have hp : (0:ℝ) < f k := by exact_mod_cast hk
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', mul_comm C]
  exact hh k

theorem rate_step_eq {u : ℕ → ℝ} {r C : ℝ} {M n : ℕ}
    (hu : Tendsto (fun m => u m / m) atTop (𝓝 r)) (hn : 0 < n)
    (hs : ∀ m, M ≤ m → u (m+n) = u m + n*C) : r = C := by
  refine le_antisymm (rate_step hu hn (M := M) (fun m h => (hs m h).le)) ?_
  have hneg : Tendsto (fun m => -u m / m) atTop (𝓝 (-r)) := by
    simpa only [neg_div] using hu.neg
  apply neg_le_neg_iff.mp
  apply rate_step hneg hn (M := M)
  intro m h
  rw [hs m h]
  linarith

open Lean in
run_cmd do
  for nm in #[``rate_step, ``rate_step_eq] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
