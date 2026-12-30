import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Slicing
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Pick
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open MeasureTheory Real Set

variable {P w : ℝ}

theorem phase_interval (hp : 0 < P) (hw : 0 < w) (hl : w ≤ P) (h : ℝ) :
    ∃ U : Set ℝ, MeasurableSet U ∧ U ⊆ Ico 0 P ∧ volume.real U = w ∧
      ∀ x ∈ U, ∃ k : ℤ, h ≤ x + k*P ∧ x + k*P ≤ h+w := by
  let k := ⌊h/P⌋
  let r := h - k*P
  have hr : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ hp).mp (Int.floor_le _))
  have hr' : r < P := by
    have hh : h < ((k:ℝ)+1)*P := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
    unfold r; linarith
  by_cases hs : r+w ≤ P
  · refine ⟨Ico r (r+w),measurableSet_Ico,Ico_subset_Ico hr hs,?_,?_⟩
    · rw [volume_real_Ico_of_le (by linarith)]
      ring
    · rintro x ⟨hx,hy⟩
      refine ⟨k,?_⟩
      unfold r at hx hy
      constructor <;> linarith
  · have hd : Disjoint (Ico r P) (Ico 0 (r+w-P)) := by
      apply Set.disjoint_left.mpr
      rintro x ⟨hx,-⟩ ⟨-,hy⟩
      linarith
    refine ⟨Ico r P ∪ Ico 0 (r+w-P), measurableSet_Ico.union measurableSet_Ico,
      union_subset (Ico_subset_Ico hr le_rfl) (Ico_subset_Ico le_rfl (by linarith)),?_,?_⟩
    · rw [measureReal_union hd measurableSet_Ico (by rw [volume_Ico]; exact ENNReal.ofReal_ne_top) (by rw [volume_Ico]; exact ENNReal.ofReal_ne_top), volume_real_Ico_of_le hr'.le,
        volume_real_Ico_of_le (by linarith)]
      ring
    · rintro x (⟨hx,hy⟩|⟨hx,hy⟩)
      · refine ⟨k,?_⟩
        unfold r at hx hs
        constructor <;> linarith
      · refine ⟨k+1,?_⟩
        push_cast
        unfold r at hy hr'
        constructor <;> linarith

theorem periodic_selection {I : Type*} (S : Finset I) (h : I → ℝ)
    (hp : 0 < P) (hw : 0 < w) (hl : w ≤ P) :
    ∃ T : Finset I, T ⊆ S ∧ w/P*S.card ≤ (T.card:ℝ) ∧
      ∀ i ∈ T, ∀ j ∈ T, |h i-h j| ≤ w ∨ P-w ≤ |h i-h j| := by
  choose U hm hs hv ht using fun i => phase_interval hp hw hl (h i)
  have he : volume.real (Ico 0 P) = P := by rw [volume_real_Ico_of_le hp.le,sub_zero]
  obtain ⟨x,_,T,hT,hc,hall⟩ := pick_many S (show 0 < volume.real (Ico 0 P) by rw [he]; exact hp)
    (by rw [volume_Ico]; exact ENNReal.ofReal_ne_top) U (p:=w/P) (fun i _ => ⟨hm i,hs i,by rw [he,hv i,div_mul_cancel₀ _ hp.ne']⟩)
  refine ⟨T,hT,hc,?_⟩
  intro i hi j hj
  obtain ⟨k,h₁,h₂⟩ := ht i x (hall i hi)
  obtain ⟨l,h₃,h₄⟩ := ht j x (hall j hj)
  rcases lt_trichotomy k l with hk|hk|hk
  · have hh : (k:ℝ)+1 ≤ l := by exact_mod_cast (show k+1 ≤ l by omega)
    exact Or.inr (le_abs.mpr (Or.inr (by linarith [mul_le_mul_of_nonneg_right hh hp.le])))
  · subst l
    exact Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have hh : (l:ℝ)+1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
    exact Or.inr (le_abs.mpr (Or.inl (by linarith [mul_le_mul_of_nonneg_right hh hp.le])))

open Lean in
run_cmd do
  for result in [``phase_interval, ``periodic_selection] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
