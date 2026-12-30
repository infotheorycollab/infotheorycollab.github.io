import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapTruncation
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Inversion

/-! Uniform comparison of the input embedding reward and the potential
evaluated at the corresponding output. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw

variable (X : StationaryLaw) {L : ℕ} {d : ℝ}

def reward (L : ℕ) (d : ℝ) := X.mean (fun x => (localReward L x d).re)

theorem reward_duality (hl : 6 ≤ L) (h₀ : 0 ≤ d) (hu : d < 1/2)
    (hd : ‖(d:ℂ)‖ ≤ (1/100 : ℝ)/L) :
    |X.reward L d - (1-d) * (X.output d h₀ hu).mean (V L d)| ≤ 72 / 2^L := by
  let Y := X.output d h₀ hu
  let F := fun x => localReward L x d
  obtain ⟨ht,hw⟩ := gap_factor hl hd
  obtain ⟨hx,hx',_,_⟩ := disk_small hl hd
  have hl' : (6:ℝ) ≤ L := by exact_mod_cast hl
  have hp : 0 ≤ log L := log_nonneg (by linarith)
  have hn : 0 < 6*L := by omega
  have hf (k) : ‖Y.selectedMean F k‖ ≤ 12 * ‖(d:ℂ)‖ * log L :=
    Y.selectedMean_bound hn (reward_disk hl hd) k
  have hb := (truncation_bound hf ht L).2
  have ht' : |(-d/(1-d))| < 1 := by
    rw [abs_div,abs_neg,abs_of_nonneg h₀,abs_of_pos (by linarith : 0 < 1-d),
      div_lt_iff₀ (by linarith)]
    linarith
  have hd' : d < 1/4 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀] at hx'
    linarith
  have he : tilt d = ((-d/(1-d):ℝ):ℂ) := by simp [tilt]
  have hi : thin Y.prob (-d/(1-d)) = X.prob := signed_inverse X.consistent X.nonneg h₀ hd'
  rw [Y.truncated_mean hl (by linarith : d < 1),he,Y.dual hn ht' F,hi] at hb
  have hh := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 12 * ‖(d:ℂ)‖ * log L)
  rw [he] at hh
  have hr : (∑ x, (X.prob (List.ofFn x) : ℂ) * F x).re = X.reward L d := by
    simp [reward,mean,F,Complex.re_sum]
  rw [← hr]
  refine (Complex.abs_re_le_norm (_ - (((1-d)*Y.mean (V L d) : ℝ) : ℂ))).trans
    (hb.trans (div_le_div_of_nonneg_right (hh.trans ?_) (by positivity)))
  have hlog := log_le_sub_one_of_pos (by positivity : (0:ℝ) < L)
  linarith [mul_le_mul_of_nonneg_left hlog (norm_nonneg (d:ℂ)), norm_nonneg (d:ℂ)]

open Lean in
run_cmd do
  for ax in ← collectAxioms ``reward_duality do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
