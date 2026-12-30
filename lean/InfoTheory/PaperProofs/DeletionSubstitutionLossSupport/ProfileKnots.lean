import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Stationary
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open Real InfoTheory
open Quadratic (sign)
variable {m b : ℕ}

noncomputable def intensity (s : ℝ) (P : Cell m) :=
  (1 - pair P 0 ⟨min 1 m, by omega⟩)/(2*s)

theorem intensity_continuous (s : ℝ) : Continuous (intensity (m := m) s) :=
  (continuous_const.sub (pair_continuous _ _)).div_const _

theorem intensity_range {s : ℝ} (hs : 0 < s) (P : Cell m) :
    intensity s P ∈ Set.Icc 0 s⁻¹ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (pair_bound P 0 ⟨min 1 m,by omega⟩)
  unfold intensity
  refine ⟨div_nonneg (by linarith) (by positivity),?_⟩
  field_simp
  linarith

noncomputable def knot (P : Cell m) (j : Fin (m+2)) :=
  (1-(j.val:ℝ)/(m+1)) * pair P 0 ⟨min j.val m,by omega⟩

theorem knot_continuous (j : Fin (m+2)) : Continuous (fun P => knot P j) :=
  continuous_const.mul (pair_continuous _ _)

theorem knot_left (P : Cell m) (j : Fin (m+1)) :
    knot P j.castSucc = (1-(j.val:ℝ)/(m+1)) * pair P 0 j := by
  have e : (⟨min j.castSucc.val m,by omega⟩ : Fin (m+1)) = j :=
    Fin.ext (min_eq_left (show j.val ≤ m by omega))
  rw [knot,e]
  rfl

theorem knot_zero (P : Cell m) : knot P 0 = 1 := by
  simpa [pair_self] using knot_left P 0

theorem knot_end (P : Cell m) : knot P (Fin.last (m+1)) = 0 := by
  simp [knot,div_self (by positivity : (m:ℝ)+1 ≠ 0)]

theorem knot_bound (P : Cell m) (j : Fin (m+2)) : |knot P j| ≤ 1 := by
  have hu : (j.val:ℝ) ≤ m+1 := by exact_mod_cast (show j.val ≤ m+1 by omega)
  have h : (j.val:ℝ)/(m+1) ≤ 1 := (div_le_one (by positivity)).mpr hu
  rw [knot,abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  exact mul_le_one₀ (sub_le_self _ (by positivity)) (abs_nonneg _) (pair_bound _ _ _)

noncomputable def interpolate (P : Cell m) (j : Fin (m+1)) (t : ℝ) :=
  (1-t)*knot P j.castSucc + t*knot P j.succ

theorem interpolate_bound (P : Cell m) (j : Fin (m+1)) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |interpolate P j t| ≤ 1 := by
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr ht.2) (knot_bound _ _))
    (mul_le_of_le_one_right ht.1 (knot_bound _ _))).trans (by linarith)

run_cmd do
  for result in #[``intensity_continuous, ``intensity_range, ``knot_continuous, ``knot_left, ``knot_zero, ``knot_end, ``knot_bound, ``interpolate_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
