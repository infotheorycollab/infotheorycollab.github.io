import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Doob

/-! Uniform two-sided probability of a prescribed word given a context. -/
noncomputable section
open Real Matrix
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Context
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {step : ι → Bool → ι} {p : ι → Bool → ℝ} {r : ι → ℝ} {t D : ℝ} {M : ℕ}

omit [Nonempty ι] in
theorem context_ratio (h : Memory step M) (ht : 0 < t) (hr : ∀ i, 0 < r i)
    (he : transition step p *ᵥ r = t • r)
    (hb : ∀ i a, exp (-D)/2 ≤ p i a ∧ p i a ≤ exp D/2)
    (i j : ι) : r i ≤ exp (M * (2*D)) * r j := by
  refine coupled_ratio ht hr he (fun x a => lt_of_lt_of_le (by positivity) (hb x a).1)
    (fun x y a => ?_) M i j ?_
  · refine (hb x a).2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hb y a).1
      (exp_pos (2*D)).le))
    rw [← mul_div_assoc, ← exp_add, show 2*D + -D = D by ring]
  · intro w hw
    obtain ⟨c,hc⟩ := h.reset w hw
    rw [hc,hc]

theorem normalized_path (h : Memory step M) (ht : 0 < t) (hr : ∀ i, 0 < r i)
    (he : transition step p *ᵥ r = t • r)
    (hb : ∀ i a, exp (-D)/2 ≤ p i a ∧ p i a ≤ exp D/2)
    (w : List Bool) (i : ι) :
    let E := w.length * (2*D) + M * (2*D)
    (1/2 : ℝ)^w.length * exp (-E) ≤ pathWeight step (doob step p t r) w i ∧
    pathWeight step (doob step p t r) w i ≤ (1/2 : ℝ)^w.length * exp E := by
  let j := w.foldl step i
  obtain ⟨hl,hu⟩ := path_interval step (ratio_interval ht (eigen_bounds ht hr he hb) hb) w i
  have hlo : exp (-(M * (2*D))) * r i ≤ r j := by
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    exact context_ratio h ht hr he hb i j
  have hhi := context_ratio h ht hr he hb j i
  dsimp only
  constructor
  · apply le_of_mul_le_mul_right _ (hr i)
    rw [path_telescope step p t hr, neg_add, exp_add, ← mul_assoc, mul_assoc _ (exp _)]
    exact mul_le_mul hl hlo (mul_pos (exp_pos _) (hr _)).le ((by positivity :
      0 ≤ (1/2 : ℝ)^w.length * exp (-(w.length * (2*D)))).trans hl)
  · apply le_of_mul_le_mul_right _ (hr i)
    rw [path_telescope step p t hr, exp_add, ← mul_assoc, mul_assoc _ (exp _)]
    exact mul_le_mul hu hhi (hr _).le (by positivity)

theorem short_path (h : Memory step M) (ht : 0 < t) (hr : ∀ i, 0 < r i)
    (he : transition step p *ᵥ r = t • r)
    (hb : ∀ i a, exp (-D)/2 ≤ p i a ∧ p i a ≤ exp D/2)
    (hd : 0 ≤ D) (hs : exp (4 * M * D) ≤ 33/32)
    (w : List Bool) (hw : w.length ≤ M) (i : ι) :
    |pathWeight step (doob step p t r) w i - (1/2:ℝ)^w.length| ≤ (1/2:ℝ)^w.length/32 := by
  obtain ⟨hl,hu⟩ := normalized_path h ht hr he hb w i
  have ha : exp (w.length * (2*D) + M * (2*D)) ≤ 33/32 := by
    refine le_trans (exp_le_exp.mpr ?_) hs
    linarith [mul_le_mul_of_nonneg_right (show (w.length:ℝ) ≤ M by exact_mod_cast hw) hd]
  have hc : 31/32 ≤ exp (-(w.length * (2*D) + M * (2*D))) := by
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
    linarith
  have hp : 0 ≤ (1/2 : ℝ)^w.length := by positivity
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left hc hp],
    by linarith [mul_le_mul_of_nonneg_left ha hp]⟩

open Lean in
run_cmd do
  for nm in #[``context_ratio, ``normalized_path, ``short_path] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Context
end
