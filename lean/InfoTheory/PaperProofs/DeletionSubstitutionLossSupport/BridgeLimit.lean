import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Contrast
import Mathlib.Analysis.SpecificLimits.Basic

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Equiv Real Finset Filter Topology
variable {n : ℕ} {ι : Type} [Fintype ι]

noncomputable def fraction (s : Finset (Fin n)) := (s.card:ℝ)/n
noncomputable def timeScale (n : ℕ) (k w : ℝ) := k*(n-k)/((n:ℝ)-1)/w^2

theorem cross_fraction (s t : Finset (Fin n)) (h : s ⊆ t ∨ t ⊆ s) :
    fraction (s ∩ t) = min (fraction s) (fraction t) := by
  rcases h with h|h
  · rw [Finset.inter_eq_left.mpr h, min_eq_left]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (by positivity)
  · rw [Finset.inter_eq_right.mpr h, min_eq_right]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (by positivity)

theorem contrast_variance (hn : 1 < n) (k : ℝ) {w : ℝ} (hw : 0 < w)
    (s : ι → Finset (Fin n)) (hs : ∀ i j, s i ⊆ s j ∨ s j ⊆ s i) (t : ι → ℝ) :
    variance k (contrast s t w) = ∑ i, ∑ j,
      t i * t j * timeScale n k w *
      (min (fraction (s i)) (fraction (s j)) - fraction (s i)*fraction (s j)) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hh : 0 < (n:ℝ)-1 := by linarith
  unfold variance
  rw [contrast_energy (by omega)]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← cross_fraction _ _ (hs i j)]
  unfold fraction timeScale
  field_simp
  <;> ring

/-- Triangular arrays of nested prefix sets under a fixed survivor count.
The grid fractions converge to uᵢ/T and the variance scale tends to T. -/
structure ArrayData (ι : Type) where
  n : ℕ → ℕ
  k : ℕ → ℝ
  w : ℕ → ℝ
  x : ∀ j, Fin (n j) → ℝ
  s : ∀ j, ι → Finset (Fin (n j))
  nTop : Tendsto n atTop atTop
  wTop : Tendsto w atTop atTop
  binary : ∀ j i, x j i ^ 2 = x j i
  weight : ∀ j, ∑ i, x j i = k j
  bounds : ∀ j, 0 ≤ k j ∧ k j ≤ n j
  nested : ∀ j a b, s j a ⊆ s j b ∨ s j b ⊆ s j a

noncomputable def bridgeVar (T : ℝ) (u t : ι → ℝ) :=
  ∑ i, ∑ j, t i * t j * (min (u i) (u j) - u i*u j/T)

theorem variance_limit (A : ArrayData ι) {T : ℝ} (hT : 0 < T) {u : ι → ℝ}
    (hw : Tendsto (fun j => timeScale (A.n j) (A.k j) (A.w j)) atTop (𝓝 T))
    (hu : ∀ i, Tendsto (fun j => fraction (A.s j i)) atTop (𝓝 (u i/T))) (t : ι → ℝ) :
    Tendsto (fun j => variance (A.k j) (contrast (A.s j) t (A.w j)))
      atTop (𝓝 (bridgeVar T u t)) := by
  let f := fun m i j => t i*t j*timeScale (A.n m) (A.k m) (A.w m) *
      (min (fraction (A.s m i)) (fraction (A.s m j)) - fraction (A.s m i)*fraction (A.s m j))
  have hf : Tendsto (fun m => ∑ i, ∑ j, f m i j) atTop (𝓝 (bridgeVar T u t)) := by
    unfold bridgeVar
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    have he : t i*t j*(min (u i) (u j) - u i*u j/T) =
        t i*t j*T*(min (u i/T) (u j/T) - (u i/T)*(u j/T)) := by
      rcases le_total (u i) (u j) with h|h
      · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hT.le)]
        field_simp
        <;> ring
      · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hT.le)]
        field_simp
        <;> ring
    rw [he]
    exact (hw.const_mul _).mul (((hu i).min (hu j)).sub ((hu i).mul (hu j)))
  apply hf.congr'
  filter_upwards [A.nTop.eventually (eventually_gt_atTop 1),
    A.wTop.eventually (eventually_gt_atTop 0)] with j hn hp
  exact (contrast_variance hn _ hp _ (A.nested j) t).symm

run_cmd do
  for result in #[``cross_fraction, ``contrast_variance, ``variance_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
