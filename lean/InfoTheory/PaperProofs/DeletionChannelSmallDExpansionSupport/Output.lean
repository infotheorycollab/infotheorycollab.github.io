import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PathBounds
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Stationary
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Shift
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Gaps

/-! Realization of the Perron-normalized output on cylinder laws for
an arbitrary real finite-memory potential in the smallness regime. -/
noncomputable section
open Real Matrix Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Context
open Reset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {step : ι → Bool → ι} {p : ι → Bool → ℝ} {M : ℕ} {D : ℝ}

omit [Nonempty ι] in
theorem output_bounds (h : Memory step M) (hp : ∀ i a, 0 < p i a)
    (hs : ∀ i, ∑ j, transition step p i j = 1)
    (hw : ∀ w : List Bool, w.length ≤ M → ∀ i,
      |pathWeight step p w i - weight w| ≤ weight w / 32) :
    OutputBounds (letter step p) M := by
  have hh (w : List Bool) (i : ι) : 0 < pathWeight step p w i := by
    induction w generalizing i with
    | nil => simp [pathWeight]
    | cons a w ih => exact mul_pos (hp _ _) (ih _)
  refine ⟨h.pos, ?_, ?_, ?_, ?_⟩
  · intro i
    change variation (transition step p i) ≤ 1
    unfold variation
    simp_rw [abs_of_nonneg (transition_nonneg step hp i _)]
    exact (hs i).le
  · intro w _ i j
    rw [kernel, letter_product]
    split
    · exact (hh _ _).le
    · exact le_rfl
  · intro w _ hl i
    simp only [mass, kernel, letter_product, sum_ite_eq, mem_univ, ite_true]
    exact hw w hl i
  · intro w hl
    obtain ⟨y,hy⟩ := h.reset w hl
    refine ⟨y, fun i j hj => ?_⟩
    rw [kernel, letter_product, hy, ite_eq_right (Ne.symm hj)]

def base (V : Word M → ℝ) (i : Word M) (a : Bool) := exp (V (shift i a))/2

theorem perron_output {V : Word M → ℝ} (hm : 0 < M) (hd : 0 ≤ D)
    (hv : ∀ x, |V x| ≤ D) (hs : exp (4 * M * D) ≤ 33/32)
    {d t : ℝ} (h₀ : 0 ≤ d) (h₁ : d < 1/4) (ht : t = -d/(1-d))
    (ht' : 576 * M * |t| ≤ 1) :
    ∃ (lam : ℝ) (r : Word M → ℝ) (pi : Word M → ℝ),
      let p := doob shift (base V) lam r
      let F := letter shift p
      let μ := cyl pi (inverseLetters F t)
      0 < lam ∧ (∀ i, 0 < r i) ∧ transition shift (base V) *ᵥ r = lam • r ∧
      (exp (-D) ≤ lam ∧ lam ≤ exp D) ∧
      (∀ i, 0 < pi i) ∧ mass pi = 1 ∧ pi ᵥ* transition shift p = pi ∧
      (∀ i, ∑ j, transition shift p i j = 1) ∧
      Consistent μ ∧ (∀ w, 0 < μ w) ∧ thin μ d = cyl pi F ∧
      ∀ w : List Bool, w.length ≤ M → μ w ≤ 9/8 * weight w := by
  have h := shift_memory hm
  have hp (i : Word M) (a : Bool) : 0 < base V i a := by unfold base; positivity
  have hb (i : Word M) (a : Bool) : exp (-D)/2 ≤ base V i a ∧ base V i a ≤ exp D/2 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hv (shift i a))
    exact ⟨div_le_div_of_nonneg_right (exp_le_exp.mpr hl) (by norm_num),
      div_le_div_of_nonneg_right (exp_le_exp.mpr hu) (by norm_num)⟩
  obtain ⟨lam,r,hl,hr,he⟩ := perron_positive _ (transition_nonneg shift hp) M hm
    (positive_power h hp)
  let q := doob shift (base V) lam r
  have hq (i : Word M) (a : Bool) : 0 < q i a :=
    div_pos (mul_pos (div_pos (hp i a) hl) (hr _)) (hr i)
  have hrow := doob_rows hl hr he
  obtain ⟨pi,hpi,hpi₁,hpi₂⟩ := stationary_probability _ (transition_nonneg shift hq) hrow M hm
    (positive_power h hq)
  have hout := output_bounds h hq hrow (short_path h hl hr he hb hd hs)
  exact ⟨lam,r,pi,hl,hr,he,eigen_bounds hl hr he hb,hpi,hpi₁,hpi₂,hrow,
    thinning_realization hout hrow h₀ h₁ ht ht' pi (fun i => (hpi i).le) hpi₁ hpi₂⟩

open Lean in
run_cmd do
  for nm in #[``output_bounds, ``perron_output] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Context
end
