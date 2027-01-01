import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexGaussianReferenceProjection
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.PhaseNet
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexConverse

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped ENNReal NNReal ComplexConjugate

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- The complex likelihood is bounded on the paper's determinant and
energy event. -/
theorem complex_sensing_likelihood_domination {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0) {η : ℝ}
    (hDet : (d : ℝ) * Real.log d - d - η*d ≤ 2 * Real.log ‖A.det‖)
    (x : Fin d → ℂ) (hE : complexEnergy (A *ᵥ x) / (d : ℝ) - complexEnergy x ≤ η*d) :
    (d : ℝ)^d * (‖A.det‖^2)⁻¹ * Real.exp
      (-(complexEnergy (A⁻¹ *ᵥ (A *ᵥ x))) + complexEnergy (A *ᵥ x)/(d : ℝ)) ≤
      Real.exp ((1+2*η)*(d : ℝ)) := by
  let r := (d : ℝ)^d * (‖A.det‖^2)⁻¹
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hN : 0 < ‖A.det‖ := norm_pos_iff.mpr hA
  have hr : 0 < r := by dsimp [r]; positivity
  have hrLog : Real.log r = (d : ℝ) * Real.log d - 2 * Real.log ‖A.det‖ := by
    dsimp only [r]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv, Real.log_pow]
    simp only [Nat.cast_ofNat]
    ring
  have hx : A⁻¹ *ᵥ (A *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
  rw [hx]
  change r * Real.exp (-(complexEnergy x) + complexEnergy (A *ᵥ x)/(d : ℝ)) ≤ _
  rw [← Real.exp_log hr, ← Real.exp_add, Real.exp_le_exp, hrLog]
  linarith

set_option maxHeartbeats 900000 in
/-- Uniform finite-side-information decoding bound for each good invertible
square complex design. The good signal-energy event is kept explicit. -/
theorem complex_gaussian_square_fixed_design_decoding {d M : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0) {η c : ℝ} (hc : 0 < c)
    (hDet : (d : ℝ) * Real.log d - d - η*d ≤ 2 * Real.log ‖A.det‖)
    (hOp : ∀ v : Fin d → ℂ, complexEnergy (A *ᵥ v) ≤ 36 * (d : ℝ) * complexEnergy v)
    (encode : (Fin d → ℂ) → Fin M) (decode : (Fin d → ℝ) × Fin M → Fin d → ℂ)
    (hDecode : Measurable decode) :
    let μ := stdComplexGaussianVec d
    let estimate (x : Fin d → ℂ) := decode (complexMagnitude (A *ᵥ x), encode x)
    μ {x | complexEnergy x ≤ 4 * (d : ℝ) ∧
      complexEnergy (A *ᵥ x) / d - complexEnergy x ≤ η*d ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ complexEnergy (estimate x - z • x) ≤ c*d} ≤
      ENNReal.ofReal (Real.exp ((1+2*η)*d)) * (M : ℝ≥0∞) *
        (⌈64*Real.pi/Real.sqrt c⌉₊ : ℝ≥0∞) *
        ENNReal.ofReal ((72 * Real.exp 1 * (33/32 : ℝ)^2*c)^((d : ℝ)/2)) := by
  classical
  intro μ estimate
  obtain ⟨grid,hGrid,hUnit,hNet⟩ := exists_distortion_phase_net hc
  let I := Fin M × (↑grid : Type)
  let y (x : Fin d → ℂ) := A *ᵥ x
  let g (m : Fin M) (a : Fin d → ℝ) := A *ᵥ decode (a,m)
  let E (i : I) : Set (Fin d → ℂ) := {z | (∑ j,
    ((conj (orthDirection ((g i.1 (complexMagnitude z)) j)) * ((i.2 : ℂ) * z j)).re)^2) ≤
      36*(33/32 : ℝ)^2*c*(d : ℝ)^2}
  let T := ⋃ i, E i
  let C := ENNReal.ofReal (Real.exp ((1+2*η)*d))
  let q := ENNReal.ofReal ((72 * Real.exp 1 * (33/32 : ℝ)^2*c)^((d : ℝ)/2))
  let ν := circularGaussianVec d (d : ℝ≥0)
  let L (z : Fin d → ℂ) := ENNReal.ofReal ((d : ℝ)^d * (‖A.det‖^2)⁻¹ * Real.exp
    (-(complexEnergy (A⁻¹ *ᵥ z)) + complexEnergy z / (d : ℝ)))
  let V := T ∩ {z | L z ≤ C}
  have hd₀ : 0 < d := by omega
  have hy : Measurable y := by
    change Measurable (fun x : Fin d → ℂ => fun j => ∑ k, A j k * x k)
    fun_prop
  have hyinv : Measurable (fun x => A⁻¹ *ᵥ x) := by
    change Measurable (fun x : Fin d → ℂ => fun j => ∑ k, A⁻¹ j k * x k)
    fun_prop
  have hg (m : Fin M) : Measurable (g m) := hy.comp (hDecode.comp (measurable_id.prodMk measurable_const))
  have hL : Measurable L := by
    have hE : Measurable (@complexEnergy d) := by unfold complexEnergy; fun_prop
    exact (measurable_const.mul (Real.measurable_exp.comp
      ((hE.comp hyinv).neg.add (hE.div_const _)))).ennreal_ofReal
  have hE (i : I) : MeasurableSet (E i) :=
    measurableSet_le (measurable_complex_candidate_projection (g i.1) (hg i.1) (i.2 : ℂ)) measurable_const
  have hV : MeasurableSet V := (MeasurableSet.iUnion hE).inter (measurableSet_le hL measurable_const)
  have hsub : {x | complexEnergy x ≤ 4 * (d : ℝ) ∧
      complexEnergy (A *ᵥ x) / d - complexEnergy x ≤ η*d ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ complexEnergy (estimate x - z • x) ≤ c*d} ⊆ y ⁻¹' V := by
    rintro x ⟨hnorm, hδ, z, hz, hLoss⟩
    obtain ⟨w,hw,hClose⟩ := hNet z hz
    have hProj := complex_orth_projection_energy A x (estimate x) w z hc.le hOp hnorm hLoss hClose
    have hMem : y x ∈ E (encode x,⟨w,hw⟩) := hProj
    exact ⟨mem_iUnion.mpr ⟨_,hMem⟩, ENNReal.ofReal_le_ofReal
      (complex_sensing_likelihood_domination hd₀ A hA hDet x hδ)⟩
  have hRefOne (i : I) : ν (E i) ≤ q :=
    complex_reference_candidate_event_bound hd (g i.1) (hg i.1) (hUnit i.2 i.2.property) hc
  have hRef : ν T ≤ (M : ℝ≥0∞) * (⌈64*Real.pi/Real.sqrt c⌉₊ : ℝ≥0∞) * q := by
    have h := (measure_iUnion_le E).trans (tsum_le_tsum hRefOne)
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] at h
    have hL : (grid.card : ℝ≥0∞) ≤ (⌈64*Real.pi/Real.sqrt c⌉₊ : ℝ≥0∞) := by exact_mod_cast hGrid
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL bot_le) bot_le)
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply hy hV, complex_sensing_cartesian_likelihood hd₀ A hA]
  change (ν.withDensity L) V ≤ _
  rw [withDensity_apply _ hV]
  calc
    (∫⁻ z in V, L z ∂ν) ≤ ∫⁻ _ in V, C ∂ν :=
      setLIntegral_mono measurable_const (fun _ hz => hz.2)
    _ = C * ν V := by simp [lintegral_const]
    _ ≤ C * ν T := mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) bot_le
    _ ≤ _ := by
      rw [mul_assoc C, mul_assoc C]
      exact mul_le_mul_of_nonneg_left hRef bot_le

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
