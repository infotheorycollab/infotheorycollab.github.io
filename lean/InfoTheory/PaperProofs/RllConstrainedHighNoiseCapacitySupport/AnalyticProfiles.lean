import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DeficitBounds

/-! Lemma 3(b,c), for both channel profiles with their exact areas. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Set
noncomputable section

structure AnalyticProfile (F : ℝ → ℝ) (J S : ℝ) : Prop where
  even : ∀ u, F (-u) = F u
  mono : MonotoneOn F (Icc 0 1)
  bounds : ∀ u, |u| ≤ 1 → u^2/2 ≤ F u ∧ F u ≤ 1
  separate : ∀ b r, 0 ≤ b → |r| ≤ 1 → (b ≤ r ∨ b = 0) → (r-b)^2/2 ≤ F r-F b
  linear_area : (∫ u in (0:ℝ)..1, F u) = J
  exponential_area : (∫ u in (0:ℝ)..1, F u/u) = S

theorem analytical_profile {F : ℝ → ℝ} {J S : ℝ} (h : StableProfile F J)
    (hs : ShortProfile F S) : AnalyticProfile F J S := by
  refine ⟨h.even,h.mono,?_,?_,h.area,hs.area⟩
  · intro u hu
    have he := h.separation (b := 0) le_rfl hu (Or.inr rfl)
    rw [h.zero,zero_add,sub_zero] at he
    have ht := (h.mono ⟨abs_nonneg u,hu⟩ ⟨zero_le_one,le_rfl⟩ hu).trans h.one
    refine ⟨he,?_⟩
    rcases le_total 0 u with h1|h1
    · rwa [abs_of_nonneg h1] at ht
    rwa [abs_of_nonpos h1,h.even] at ht
  intro b r hb hr he
  linarith only [h.separation hb hr he]

theorem analytical_profiles :
    AnalyticProfile deficit (Real.log 2-1/2) (Real.log 2-Real.pi^2/24) ∧
    AnalyticProfile (fun u => u^2/2) (1/6) (1/4) :=
  ⟨analytical_profile stable_bec short_bec,analytical_profile stable_bsc short_bsc⟩

end
run_cmd do
  for result in #[``analytical_profile, ``analytical_profiles] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
