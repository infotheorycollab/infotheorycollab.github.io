import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealIteration
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PerronMatch

/-! Identify the analytic root with every positive real eigenvalue of the strictly positive normalized kernel. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Filter Matrix
variable {α : Type*} [Fintype α] [Nonempty α]
variable {K : α → α → ℂ} (h : energy K ≤ (1/32:ℝ)^2)
variable {A : α → α → ℝ} (ha : ∀ i j, 0 < A i j) (he : ∀ i j, 1 + K i j = A i j)
include h ha he

theorem limit_real :
    ∃ f : α → ℝ, (∀ i, 0 ≤ f i) ∧ (∀ i, limitVector K i = f i) ∧ ∃ i, 0 < f i := by
  let f (i : α) := (limitVector K i).re
  have hf (i) : 0 ≤ f i := by
    apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (limit_coord h i))
    filter_upwards with n
    obtain ⟨g,hg,hs⟩ := iter_positive h ha he n
    change 0 ≤ (iter K n i).re
    rw [hs,Complex.ofReal_re]
    exact (hg i).le
  have hi (i) : limitVector K i = (f i:ℂ) := by
    apply tendsto_nhds_unique (limit_coord h i)
    refine ((Complex.continuous_ofReal.comp Complex.continuous_re).continuousAt.tendsto.comp
      (limit_coord h i)).congr' ?_
    filter_upwards with n
    obtain ⟨g,hg,hs⟩ := iter_positive h ha he n
    change ((iter K n i).re:ℂ) = iter K n i
    rw [hs,Complex.ofReal_re]
  refine ⟨f,hf,hi,?_⟩
  by_contra! hz
  have hu := root_normalized h
  have hf0 : limitVector K = fun _ => 0 := by
    funext i
    rw [hi,le_antisymm (hz i) (hf i),Complex.ofReal_zero]
  simp [hf0,uniform] at hu

theorem real_root {r : α → ℝ} {t : ℝ} (hr : ∀ i, 0 < r i)
    (ht : ∀ i, (∑ j, A i j * r j) / Fintype.card α = t*r i) :
    root K = (t:ℂ) := by
  obtain ⟨f,hf,hi,j,hj⟩ := limit_real h ha he
  let g (i : α) := (∑ j, A i j * f j) / Fintype.card α
  have hg (i) : 0 < g i := div_pos
    (sum_pos' (fun l _ => mul_nonneg (ha i l).le (hf l))
      ⟨j,mem_univ _,mul_pos (ha i j) hj⟩) (by positivity)
  have hh (i) : 1 + action K (limitVector K) i = (g i:ℂ) := by
    rw [unit_action (root_normalized h)]
    simp only [he,hi,← Complex.ofReal_mul]
    exact real_average _
  let b := (∑ i, g i) / Fintype.card α
  have hb : root K = (b:ℂ) := by
    rw [root,multiplier,← uniform_plus]
    simp only [hh]
    exact real_average _
  have hv (i) : g i = b*f i := by
    have hx := root_eq h i
    rw [hh,hb,hi,← Complex.ofReal_mul] at hx
    exact (Complex.ofReal_injective hx).symm
  have hp (i) : 0 < f i := (hf i).lt_of_ne fun hz => by
    have := hg i
    rw [hv,← hz,mul_zero] at this
    exact this.false
  let M : Matrix α α ℝ := Matrix.of (fun i j => A i j / Fintype.card α)
  have hm (i j) : 0 ≤ M i j := div_nonneg (ha i j).le (Nat.cast_nonneg (Fintype.card α))
  have hx (u : α → ℝ) (a : ℝ)
      (hu : ∀ i, (∑ j, A i j * u j) / Fintype.card α = a*u i) : M *ᵥ u = a • u := by
    funext i
    simp only [M,mulVec,dotProduct,of_apply,div_mul_eq_mul_div,← sum_div,Pi.smul_apply,
      smul_eq_mul,hu]
  have hbt := le_antisymm (positive_root_le hm hp hr (hx f b hv) (hx r t ht))
    (positive_root_le hm hr hp (hx r t ht) (hx f b hv))
  rw [hb,hbt]

open Lean in
run_cmd do
  for nm in #[``limit_real,``real_root] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
