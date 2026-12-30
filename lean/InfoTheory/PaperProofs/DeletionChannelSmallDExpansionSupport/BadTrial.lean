import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BenchmarkMemory
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Localization

/-! Under the benchmark renewal law the bad-block probability stays exponentially small. This bounds the error of replacing the embedding rate by the finite output potential. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter Reset
open scoped Topology

theorem bad_trial :
    ∀ᶠ d in 𝓝[≥] (0:ℝ), ∀ X, Source d X → ∀ L : ℕ,
      X.badMass L ≤ 18*exp (-(L:ℝ)/4) := by
  obtain ⟨τ,ht,h⟩ := affine_envelope center
  obtain ⟨r,W,hw,he⟩ := h.select ht (affine_zero center)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hw.rad)]
    with d hd hr X hx L
  change 0 ≤ d at hd
  obtain ⟨p,μ,hp,_,hX⟩ := hx
  have hu (x : Word L) : X.probN x ≤ 18*exp ((L:ℝ)/10000)/2^L := by
    have hh := hw.bound d (by simpa [abs_of_nonneg hd] using (show d < r from hr)) (List.ofFn x)
    rwa [he d p X μ hp hX,cylinders,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (X.nonneg _),List.length_ofFn] at hh
  refine (sum_le_sum (s:=badWords L) (fun x _ => hu x)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  calc
    _ = 18*exp ((L:ℝ)/10000)*(((badWords L).card:ℝ)/2^L) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (bad_probability L) (by positivity)).trans ?_
      rw [mul_assoc,← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

theorem trial_reward {L : ℕ} (hL : 1000 ≤ L) {d : ℝ} (hd : 0 ≤ d) (hu : d < 1)
    (hs : d*L ≤ 1/100) (X : StationaryLaw)
    (hb : X.badMass L ≤ 18*exp (-(L:ℝ)/4)) :
    |X.A d - (1-d)*(X.thinned hd hu).mean (V L d)| ≤ 400*exp (-(L:ℝ)/2000) := by
  have hl : (1000:ℝ) ≤ L := by exact_mod_cast hL
  have hx : d ≤ 1/4000 := by nlinarith
  have hm : ‖(d:ℂ)‖ ≤ (1/100:ℝ)/L := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd,le_div_iff₀ (by linarith)]
    exact hs
  have ha := X.slope_error hd hx hL
  rw [← X.reward_mean] at ha
  have hr := X.reward_duality (by omega : 6 ≤ L) hd (by linarith) hm
  change |X.reward L d - (1-d)*(X.thinned hd hu).mean (V L d)| ≤ _ at hr
  have ht : 200*L*d*X.badMass L ≤ 36*exp (-(L:ℝ)/2000) := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 200*L*d)).trans ?_
    have hg := exp_le_exp.mpr (show -(L:ℝ)/4 ≤ -(L:ℝ)/2000 by linarith)
    linarith [mul_le_mul_of_nonneg_right hs (exp_pos (-(L:ℝ)/4)).le]
  have hw := (tail_exp L).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (show -(L:ℝ)/8 ≤ -(L:ℝ)/2000 by linarith)) (by norm_num))
  rw [← sub_add_sub_cancel (X.A d) (X.reward L d)]
  refine (abs_add_le _ _).trans ?_
  linarith [exp_pos (-(L:ℝ)/2000)]

open Lean in
run_cmd do
  for nm in #[``bad_trial,``trial_reward] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
