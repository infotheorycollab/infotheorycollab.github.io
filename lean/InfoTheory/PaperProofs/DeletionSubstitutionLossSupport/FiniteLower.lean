import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PsiGrid
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal
open scoped ProbabilityTheory
open Bridge
variable {b : ℕ} {T : ℝ} {u : Fin b → ℝ}
open ScalarIntegral
variable {m h k : ℕ} [NeZero b] {δ s : ℝ}

theorem alignment_scalar {y f t : ℝ} (hf : f ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (hy : 0 ≤ y) (he : exp (-(7/5)*y) ≤ 1-(5/12)*f+t) :
    ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧ 5/12*f ≤ z+t ∧ -log (1-z)/(7/5) ≤ y := by
  let z := max 0 (5/12*f-t)
  have hl : z < 1 := max_lt (by norm_num) (by linarith [hf.2])
  refine ⟨z,le_max_left _ _,hl,by linarith [show 5/12*f-t ≤ z from le_max_right _ _],?_⟩
  have hu : exp (-(7/5)*y) ≤ 1-z := by
    unfold z
    rcases le_total 0 (5/12*f-t) with h|h
    · rw [max_eq_right h]; linarith
    rw [max_eq_left h,sub_zero]
    exact exp_le_one_iff.mpr (by linarith)
  have hh := log_le_log (exp_pos _) hu
  rw [log_exp] at hh
  linarith

theorem nonnegative_alignment (hδ : 0 < δ) (hs : 0 < s) (P : Space b m) :
    0 ≤ alignment (bridge (b*δ) (clocks b δ)) id δ s P := by
  have h := (shifts_affinity hδ hs P).trans (affinity_decreasing hδ hs P (Nat.zero_le b))
  rw [affinity_zero,exp_le_one_iff] at h
  linarith

theorem objective_envelope (hδ : 0 < δ) (hs : 0 < s) (ν : Prior b m)
    (hh : 0 < h) (hb : h ≤ b) (hl : (h:ℝ)*δ = 7/5) (hp : 5/12 ≤ psiMean h)
    (hk : k ≤ m) (ha : (k:ℝ)*s = a₀) :
    2526575/10513552 ≤ objective (b*δ) δ s (clocks b δ) ν / (b*δ)
      + 3/2*taperError s k m + 10/7*(h/(b:ℝ)) := by
  let y := ∫ P : Space b m, alignment (bridge (b*δ) (clocks b δ)) id δ s P
      ∂(ν : Measure (Space b m))
  have hy : 0 ≤ y := integral_nonneg (nonnegative_alignment hδ hs)
  have he := average_bound hδ hs ν hh hb hl hp
  have hr : -(h/(b:ℝ))*y = -(7/5)*(y/(b*δ)) := by
    rw [← hl]
    field_simp
  change exp (-(h/(b:ℝ))*y) ≤ _ at he
  rw [hr] at he
  have hf := fraction_bound hs (NeZero.pos b) ν
  obtain ⟨z,hz,hz',hz'',hz'''⟩ := alignment_scalar hf (by positivity) (by positivity) he
  rw [objective,add_div]
  exact mixture_bound hf.1 hf.2 hz hz' (show 207/250 ≤ a₀ from le_rfl)
    (by positivity) hz'' (divergence_lower hδ hs (NeZero.pos b) hk ha ν) hz'''

run_cmd do
  for result in #[``alignment_scalar, ``nonnegative_alignment, ``objective_envelope] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
