import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.IdenticalRows
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Compactness of the Borel input laws under the manuscript's average-power constraint. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {n : ℕ}

private theorem inputPower_continuous : Continuous (inputPower (n := n)) := by
  unfold inputPower
  fun_prop

private theorem inputPower_nonneg (x : Fin n → ℝ) : 0 ≤ inputPower x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

/-- A finite-dimensional power sublevel is compact. -/
theorem isCompact_power_sublevel (B : ℝ) :
    IsCompact {x : Fin n → ℝ | inputPower x ≤ B} := by
  let box : Set (Fin n → ℝ) := univ.pi (fun _ => Icc (-Real.sqrt B) (Real.sqrt B))
  have hb : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  refine hb.of_isClosed_subset (isClosed_le inputPower_continuous continuous_const) ?_
  intro x hx
  change x ∈ univ.pi (fun _ => Icc (-Real.sqrt B) (Real.sqrt B))
  rw [mem_univ_pi]
  intro i
  have hi : x i ^ 2 ≤ B := (Finset.single_le_sum (f := fun j => x j ^ 2)
    (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans hx
  have ha : |x i| ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hi
  exact abs_le.mp ha

/-- Probability measures with finite second moment and average power at most `P`. -/
def powerFeasible (n : ℕ) (P : ℝ) : Set (ProbabilityMeasure (Fin n → ℝ)) :=
  {μ | (∫⁻ x, ENNReal.ofReal (inputPower x) ∂(μ : Measure (Fin n → ℝ))) ≤ ENNReal.ofReal P}

theorem isClosed_powerFeasible (n : ℕ) (P : ℝ) : IsClosed (powerFeasible n P) := by
  refine IsSeqClosed.isClosed fun μs μ hμs hμ => ?_
  have h := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    inputPower_continuous inputPower_nonneg
    (fun _ ho => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ ho)
  refine h.trans (liminf_le_of_le (by isBoundedDefault) ?_)
  intro b hb
  obtain ⟨i, hi⟩ := hb.exists
  exact hi.trans (hμs i)

private theorem isTight_powerFeasible {P : ℝ} (hP : 0 ≤ P) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (Fin n → ℝ)) : Measure (Fin n → ℝ)) |
      μ ∈ powerFeasible n P} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases htop : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun μ _ => htop ▸ le_top⟩
  let B := (P + 1) / ε.toReal
  have hB : 0 < B := div_pos (by linarith) (ENNReal.toReal_pos hε.ne' htop)
  refine ⟨{x | inputPower x ≤ B}, isCompact_power_sublevel B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  let ν : Measure (Fin n → ℝ) := μ.toMeasure
  have hmeas : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (inputPower x)) :=
    ENNReal.continuous_ofReal.measurable.comp inputPower_continuous.measurable
  have hsubset : {x : Fin n → ℝ | inputPower x ≤ B}ᶜ ⊆
      {x | ENNReal.ofReal B ≤ ENNReal.ofReal (inputPower x)} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (le_of_lt (lt_of_not_ge hx))
  have hmarkov := meas_ge_le_lintegral_div (μ := ν) hmeas.aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hB) ENNReal.ofReal_ne_top
  have hratio : ENNReal.ofReal P / ENNReal.ofReal B ≤ ε := by
    rw [← ENNReal.ofReal_div_of_pos hB, ← ENNReal.ofReal_toReal htop]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hB).mpr
    dsimp [B]
    field_simp [(ENNReal.toReal_pos hε.ne' htop).ne']
    linarith
  exact (measure_mono (μ := ν) hsubset).trans
    (hmarkov.trans ((ENNReal.div_le_div_right hμ (ENNReal.ofReal B)).trans hratio))

/-- The actual average-power set is compact for weak convergence of Borel input laws. -/
theorem isCompact_powerFeasible {P : ℝ} (hP : 0 ≤ P) : IsCompact (powerFeasible n P) := by
  rw [← (isClosed_powerFeasible n P).closure_eq]
  exact isCompact_closure_of_isTightMeasureSet (isTight_powerFeasible hP)

theorem powerFeasible_iff {P : ℝ} (hP : 0 ≤ P) (μ : ProbabilityMeasure (Fin n → ℝ)) :
    μ ∈ powerFeasible n P ↔ Integrable inputPower μ.toMeasure ∧
      (∫ x, inputPower x ∂μ.toMeasure) ≤ P := by
  have hnon : 0 ≤ᵐ[μ.toMeasure] inputPower := ae_of_all _ inputPower_nonneg
  have hmeas : AEStronglyMeasurable inputPower μ.toMeasure := inputPower_continuous.aestronglyMeasurable
  have hfinite : Integrable inputPower μ.toMeasure ↔
      (∫⁻ x, ENNReal.ofReal (inputPower x) ∂μ.toMeasure) < ⊤ := by
    rw [Integrable, hasFiniteIntegral_iff_ofReal hnon, and_iff_right hmeas]
  rw [integral_eq_lintegral_of_nonneg_ae hnon hmeas, hfinite]
  change (∫⁻ x, ENNReal.ofReal (inputPower x) ∂μ.toMeasure) ≤ ENNReal.ofReal P ↔ _
  constructor
  · intro h
    have hl := h.trans_lt ENNReal.ofReal_lt_top
    exact ⟨hl, by simpa only [ENNReal.toReal_ofReal hP] using
      (ENNReal.toReal_le_toReal hl.ne ENNReal.ofReal_ne_top).mpr h⟩
  · rintro ⟨hl, h⟩
    refine (ENNReal.toReal_le_toReal hl.ne ENNReal.ofReal_ne_top).mp ?_
    rwa [ENNReal.toReal_ofReal hP]

theorem powerFeasible_nonempty (n : ℕ) {P : ℝ} : (powerFeasible n P).Nonempty := by
  let μ : ProbabilityMeasure (Fin n → ℝ) := ⟨Measure.dirac 0, inferInstance⟩
  refine ⟨μ, ?_⟩
  change (∫⁻ x, ENNReal.ofReal (inputPower x) ∂(Measure.dirac (0 : Fin n → ℝ))) ≤ ENNReal.ofReal P
  simp [inputPower]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``isCompact_power_sublevel, ``isClosed_powerFeasible, ``isCompact_powerFeasible, ``powerFeasible_iff,
      ``powerFeasible_nonempty] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
