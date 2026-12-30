import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BinningAchievability

/-! Operational identification of the Gaussian dirty-paper secrecy capacity. -/

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- Operational weak-secrecy capacity in bits per use. -/
noncomputable def weakSecrecyCapacity (P Q A B : ℝ) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // WeaklySecretlyAchievable P Q A B r}, ENNReal.ofReal r.val

/-- Operational strong-secrecy capacity in bits per use. -/
noncomputable def strongSecrecyCapacity (P Q A B : ℝ) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // StronglySecretlyAchievable P Q A B r}, ENNReal.ofReal r.val

private theorem strong_capacity_le_weak (P Q A B : ℝ) :
    strongSecrecyCapacity P Q A B ≤ weakSecrecyCapacity P Q A B := by
  apply iSup_le
  rintro ⟨r,hr,c,hs,he,hw,_⟩
  exact le_iSup_of_le ⟨r,hr,c,hs,he,hw⟩ le_rfl

private theorem binning_capacity_lower {P Q A B : ℝ}
    (hP : 0 < P) (hQ : 0 ≤ Q) (hA : 0 < A) (hAB : A < B) :
    ENNReal.ofReal (finiteConverseValue P Q A B / log 2) ≤ strongSecrecyCapacity P Q A B := by
  apply le_of_not_gt
  intro h
  let C := finiteConverseValue P Q A B / log 2
  let S := strongSecrecyCapacity P Q A B
  have hfin : S ≠ ∞ := ne_top_of_lt h
  have hto := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 h
  have hC : 0 ≤ C := by
    by_contra! hh
    have hz := ENNReal.ofReal_eq_zero.mpr hh.le
    change S < ENNReal.ofReal C at h
    rw [hz] at h
    exact (not_lt_of_ge bot_le) h
  change S.toReal < (ENNReal.ofReal C).toReal at hto
  rw [ENNReal.toReal_ofReal hC] at hto
  obtain ⟨r,hrS,hrC⟩ := exists_between hto
  have hr := ENNReal.toReal_nonneg.trans hrS.le
  obtain ⟨code,hsize,herr,hw,hs,_⟩ := finite_strong_peak_achievable hP hQ hA hAB hr hrC
  have hr' : StronglySecretlyAchievable P Q A B r := ⟨hr,code,hsize,herr,hw,hs⟩
  have hle : ENNReal.ofReal r ≤ S := le_iSup_of_le ⟨r,hr'⟩ le_rfl
  exact hrS.not_ge (by simpa only [ENNReal.toReal_ofReal hr] using ENNReal.toReal_mono hfin hle)

/-- The weak and strong capacities both equal the printed formula in
every finite regime, including the two zero-capacity cases. -/
theorem finite_secrecy_capacities_eq (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    {P Q A B : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFinite : 0 < A ∨ B ≤ A ∨ P = 0) :
    weakSecrecyCapacity P Q A B = ENNReal.ofReal (finiteConverseValue P Q A B / log 2) ∧
      strongSecrecyCapacity P Q A B = ENNReal.ofReal (finiteConverseValue P Q A B / log 2) := by
  by_cases hZero : B ≤ A ∨ P = 0
  · obtain ⟨hw,hs,_⟩ := zero_secrecy_capacities hP hQ hA hB hZero
    rw [finiteConverseValue, if_pos hZero, zero_div, ENNReal.ofReal_zero]
    exact ⟨hw,hs⟩
  · obtain ⟨hw,hs⟩ := finite_secrecy_capacities_le hI hP hQ hB hFinite
    have hA' : 0 < A := hFinite.resolve_right hZero
    have hAB : A < B := lt_of_not_ge (fun hb => hZero (.inl hb))
    have hP' : 0 < P := lt_of_le_of_ne hP (fun hz => hZero (.inr hz.symm))
    have hlow := binning_capacity_lower hP' hQ hA' hAB
    exact ⟨le_antisymm hw (hlow.trans (strong_capacity_le_weak P Q A B)), le_antisymm hs hlow⟩

open Lean in
run_cmd do
  for decl in #[``weakSecrecyCapacity, ``strongSecrecyCapacity,
      ``finite_secrecy_capacities_eq] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
