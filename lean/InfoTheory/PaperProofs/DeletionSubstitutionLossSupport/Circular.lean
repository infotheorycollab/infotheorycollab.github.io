import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Fractional

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory MeasureTheory
variable {n : ℕ} {q F h t : ℝ}

noncomputable def wrap (F t : ℝ) := t - (⌊t/F⌋:ℝ)*F

theorem wrap_inside (ht : t ∈ Set.Ico 0 F) : wrap F t = t := by
  have hf := ht.1.trans_lt ht.2
  have he : ⌊t/F⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg ht.1 hf.le,(div_lt_one hf).mpr ht.2⟩
  simp [wrap,he]

noncomputable def circular (q : ℝ) (x : Word n) (h : ℝ) :=
  (Set.Ico 0 (n*q)).indicator (fun t => gap (input q x t) (input q x (wrap (n*q) (t+h))))

theorem circular_integrable (q : ℝ) (x : Word n) (h : ℝ) : Integrable (circular q x h) := by
  have hm : Measurable (fun t => wrap (n*q) (t+h)) := by unfold wrap; fun_prop
  rw [circular,integrable_indicator_iff measurableSet_Ico]
  apply (integrableOn_const (C := (1:ℝ)) measure_Ico_lt_top.ne).mono'
    (gap_meas (input_meas q x) ((input_meas q x).comp hm)).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (gap_bound _ _).1]
  exact (gap_bound _ _).2

noncomputable def border (F h : ℝ) (t : ℝ) :=
  (Set.Ico (-|h|) 0).indicator (fun _ => (1:ℝ)) t +
  (Set.Ico (F-|h|) F).indicator (fun _ => (1:ℝ)) t

theorem border_integral (F h : ℝ) :
    Integrable (border F h) ∧ (∫ t, border F h t) = 2*|h| := by
  have hi (a b : ℝ) : Integrable ((Set.Ico a b).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)
  refine ⟨(hi _ _).add (hi _ _),?_⟩
  unfold border
  rw [integral_add (hi _ _) (hi _ _),integral_indicator_const _ measurableSet_Ico,
    integral_indicator_const _ measurableSet_Ico,Real.volume_real_Ico_of_le (by simp),
    Real.volume_real_Ico_of_le (by simp),smul_eq_mul,smul_eq_mul]
  ring

theorem circ_or_edge (q : ℝ) (x : Word n) (h t : ℝ) :
    circular q x h (t + max 0 (-h)) ≤ border (n*q) h t ∨
      (t ∈ Set.Ico 0 (n*q) ∧ t+|h| ∈ Set.Ico 0 (n*q) ∧
        circular q x h (t + max 0 (-h)) = gap (input q x t) (input q x (t+|h|))) := by
  by_cases hm : t+max 0 (-h) ∈ Set.Ico 0 (n*q)
  · by_cases ht : 0 ≤ t ∧ t+|h| < n*q
    · have h1 : t ∈ Set.Ico 0 (n*q) := ⟨ht.1,by linarith [abs_nonneg h,ht.2]⟩
      have h2 : t+|h| ∈ Set.Ico 0 (n*q) := ⟨add_nonneg ht.1 (abs_nonneg _),ht.2⟩
      refine Or.inr ⟨h1,h2,?_⟩
      rw [circular,Set.indicator_of_mem hm]
      rcases le_total 0 h with hh|hh
      · rw [max_eq_left (by linarith : -h ≤ 0),add_zero,← abs_of_nonneg hh,wrap_inside h2,abs_abs]
      rw [max_eq_right (by linarith : 0 ≤ -h),show t + -h + h = t by ring,wrap_inside h1,
        abs_of_nonpos hh]
      simp [gap,eq_comm]
    left
    rw [circular,Set.indicator_of_mem hm]
    apply le_trans (gap_bound _ _).2
    simp only [Set.mem_Ico] at hm
    unfold border Set.indicator
    split_ifs <;> simp only [Set.mem_Ico] at * <;>
      rcases le_total 0 h with hh|hh <;>
      simp [abs_of_nonneg,abs_of_nonpos,hh] at * <;> grind
  left
  rw [circular,Set.indicator_of_notMem hm]
  unfold border Set.indicator
  split_ifs <;> norm_num

run_cmd do
  for result in #[``wrap_inside, ``circular_integrable, ``border_integral, ``circ_or_edge] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
