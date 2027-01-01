import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexGaussianLikelihood
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexPhaseReference
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexConverse
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GammaBetaRatio
import Mathlib.Topology.Maps.Proper.Basic

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal ComplexConjugate

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

local instance : Fact (0 < (2 * Real.pi)) := ⟨by positivity⟩

private theorem measurable_circular_finite_synthesis (d : ℕ) :
    Measurable (fun p : (Fin d → ℝ) × (Fin d → AddCircle (2 * Real.pi)) =>
      fun j => circularGaussianUnpolar (p.1 j, p.2 j)) := by
  have hc : Continuous (fun t : AddCircle (2 * Real.pi) => (AddCircle.toCircle t : ℂ)) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  refine Measurable.of_eval fun i => ?_
  change Measurable (fun p : (Fin d → ℝ) × (Fin d → AddCircle (2 * Real.pi)) =>
    (p.1 i : ℂ) * (AddCircle.toCircle (p.2 i) : ℂ))
  exact (Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply i).comp measurable_fst)).mul
    (hc.measurable.comp ((measurable_pi_apply i).comp measurable_snd))

/-- Weighting the independent polar reference by the exact Gaussian
likelihood ratio gives the actual law of the sensing vector. -/
theorem complex_sensing_polar_likelihood {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0) :
    let ρ : Measure (Fin d → ℝ) := Measure.pi fun _ => circularGaussianRadius (d : ℝ≥0)
    let ϕ : Measure (Fin d → AddCircle (2 * Real.pi)) := Measure.pi fun _ => AddCircle.haarAddCircle
    let u (p : (Fin d → ℝ) × (Fin d → AddCircle (2 * Real.pi))) j :=
      circularGaussianUnpolar (p.1 j, p.2 j)
    let L (y : Fin d → ℂ) := ENNReal.ofReal ((d : ℝ)^d * (‖A.det‖^2)⁻¹ * Real.exp
      (-(complexEnergy (A⁻¹ *ᵥ y)) + complexEnergy y / (d : ℝ)))
    ((ρ.prod ϕ).withDensity fun p => L (u p)).map u =
      (stdComplexGaussianVec d).map (fun x => A *ᵥ x) := by
  intro ρ ϕ u L
  have hu : Measurable u := measurable_circular_finite_synthesis d
  have hm : Measurable L := by
    have hmul : Measurable (fun y => A⁻¹ *ᵥ y) := by
      change Measurable (fun y : Fin d → ℂ => fun j => ∑ i, A⁻¹ j i * y i)
      fun_prop
    have hE : Measurable (@complexEnergy d) := by unfold complexEnergy; fun_prop
    exact (measurable_const.mul (Real.measurable_exp.comp
      ((hE.comp hmul).neg.add (hE.div_const _)))).ennreal_ofReal
  have hξη : (ρ.prod ϕ).map u = circularGaussianVec d (d : ℝ≥0) :=
    circular_gaussian_polar_product_vec d (d : ℝ≥0) (by exact_mod_cast hd)
  rw [complex_sensing_cartesian_likelihood hd A hA]
  change _ = (circularGaussianVec d (d : ℝ≥0)).withDensity L
  rw [← hξη]
  ext s hs
  rw [Measure.map_apply hu hs, withDensity_apply _ (hu hs), withDensity_apply _ hs, setLIntegral_map hs hm hu]

private theorem circular_gaussian_real_part (v : ℝ≥0) :
    (circularGaussian v).map Complex.re = gaussianReal 0 (v/2) := by
  let e := Complex.measurableEquivRealProd.symm
  have hmeas : Measurable Complex.re := Complex.continuous_re.measurable
  rw [circularGaussian, Measure.map_map hmeas e.measurable]
  change (((gaussianReal 0 (v/2)).prod (gaussianReal 0 (v/2)))).map Prod.fst = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private theorem circular_gaussian_normalized_real_coordinate {d : ℕ} (hd : 0 < d) :
    let k := Real.sqrt (2 / (d : ℝ))
    (circularGaussian (d : ℝ≥0)).map (fun z => k * z.re) = gaussianReal 0 1 := by
  intro k
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [show (fun z : ℂ => k * z.re) = (fun t : ℝ => k*t) ∘ Complex.re by rfl,
    ← Measure.map_map (by fun_prop) Complex.continuous_re.measurable, circular_gaussian_real_part,
    gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat,
    NNReal.coe_one, show k^2 = 2 / (d : ℝ) from Real.sq_sqrt (by positivity)]
  field_simp

/-- Squared real projection energy under the reference measure after
any phase shifts chosen measurably from the radius vector. -/
theorem complex_reference_projected_energy_law {d : ℕ} (hd : 1 ≤ d)
    (shift : (Fin d → ℝ) → Fin d → AddCircle (2 * Real.pi)) (hshift : Measurable shift) :
    let ρ : Measure (Fin d → ℝ) := Measure.pi fun _ => circularGaussianRadius (d : ℝ≥0)
    let ϕ : Measure (Fin d → AddCircle (2 * Real.pi)) := Measure.pi fun _ => AddCircle.haarAddCircle
    let k := Real.sqrt (2 / (d : ℝ))
    (ρ.prod ϕ).map (fun p => realEnergy (fun j =>
      k * (circularGaussianUnpolar (p.1 j, shift p.1 j + p.2 j)).re)) =
      gammaMeasure ((d : ℝ) / 2) (1 / 2) := by
  intro ρ ϕ k
  have hd₀ : 0 < d := by omega
  let _ := circular_gaussian_radius_isProbabilityMeasure (d : ℝ≥0) (by exact_mod_cast hd₀)
  let t (p : (Fin d → ℝ) × (Fin d → AddCircle (2 * Real.pi))) :=
    (p.1, fun j => shift p.1 j + p.2 j)
  let U (p : (Fin d → ℝ) × (Fin d → AddCircle (2 * Real.pi))) j :=
    circularGaussianUnpolar (p.1 j, p.2 j)
  let Q (z : Fin d → ℂ) j := k * (z j).re
  have hU : Measurable U := measurable_circular_finite_synthesis d
  have hQ : Measurable Q := by unfold Q; fun_prop
  have ht : Measurable t := measurable_fst.prodMk (Measurable.of_eval fun j =>
    (((measurable_pi_apply j).comp hshift).comp measurable_fst).add
      ((measurable_pi_apply j).comp measurable_snd))
  have hE : Measurable (@realEnergy d) := by unfold realEnergy; fun_prop
  have htMP : MeasurePreserving t (ρ.prod ϕ) (ρ.prod ϕ) :=
    ⟨ht, map_prod_torus_shift ρ shift hshift⟩
  have hUlaw : (ρ.prod ϕ).map U = circularGaussianVec d (d : ℝ≥0) :=
    circular_gaussian_polar_product_vec d (d : ℝ≥0) (by exact_mod_cast hd₀)
  have hQlaw : (circularGaussianVec d (d : ℝ≥0)).map Q = stdRealGaussianVec d := by
    unfold circularGaussianVec Q stdRealGaussianVec
    rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun z : ℂ => k * z.re)).aemeasurable)]
    exact congrArg Measure.pi (funext fun _ : Fin d => circular_gaussian_normalized_real_coordinate hd₀)
  change (ρ.prod ϕ).map ((realEnergy ∘ Q ∘ U) ∘ t) = _
  rw [← Measure.map_map (hE.comp (hQ.comp hU)) ht, htMP.map_eq]
  change (ρ.prod ϕ).map ((realEnergy ∘ Q) ∘ U) = _
  rw [← Measure.map_map (hE.comp hQ) hU, hUlaw, ← Measure.map_map hE hQ, hQlaw,
    map_realEnergy_stdRealGaussianVec hd]

/-- Euclidean magnitude vector of complex sensing coordinates. -/
noncomputable def complexMagnitude {d : ℕ} (z : Fin d → ℂ) : Fin d → ℝ := fun j => ‖z j‖

private theorem measurable_orthDirection : Measurable orthDirection := by
  unfold orthDirection
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

private theorem unit_circle_from_arg {z : ℂ} (hz : ‖z‖ = 1) :
    (AddCircle.toCircle ((Complex.arg z : ℝ) : AddCircle (2 * Real.pi)) : ℂ) = z := by
  rw [AddCircle.toCircle_apply_mk, div_self (by positivity : 2 * Real.pi ≠ 0), one_mul, Circle.coe_exp]
  simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

/-- The reference projection statistic for a measurable magnitude decoder. -/
theorem measurable_complex_candidate_projection {d : ℕ}
    (g : (Fin d → ℝ) → Fin d → ℂ) (hg : Measurable g) (ω : ℂ) :
    Measurable (fun z : Fin d → ℂ =>
      ∑ j, ((conj (orthDirection (g (complexMagnitude z) j)) * (ω * z j)).re)^2) := by
  have hMagnitude : Measurable (@complexMagnitude d) := by unfold complexMagnitude; fun_prop
  refine Finset.measurable_sum _ fun j _ => ?_
  have hg' : Measurable (fun z => g (complexMagnitude z) j) :=
    (measurable_pi_apply j).comp (hg.comp hMagnitude)
  have hDir : Measurable (fun z => conj (orthDirection (g (complexMagnitude z) j))) :=
    Complex.continuous_conj.measurable.comp (measurable_orthDirection.comp hg')
  have hRot : Measurable (fun z : Fin d → ℂ => ω * z j) := by fun_prop
  exact (Complex.continuous_re.measurable.comp (hDir.mul hRot)).pow_const 2

set_option maxHeartbeats 700000 in
/-- Project onto directions perpendicular to the magnitude-dependent candidate.
The circular Gaussian reference gives the printed chi-square bound for one
candidate and one point of the global phase grid. -/
theorem complex_reference_candidate_event_bound {d : ℕ} (hd : 1 ≤ d)
    (g : (Fin d → ℝ) → Fin d → ℂ) (hg : Measurable g) {ω : ℂ} (hω : ‖ω‖ = 1)
    {c : ℝ} (hc : 0 < c) :
    let ν := circularGaussianVec d (d : ℝ≥0)
    ν {z | (∑ j, ((conj (orthDirection ((g (complexMagnitude z)) j)) * (ω*z j)).re)^2) ≤
      36 * (33 / 32 : ℝ)^2 * c * (d : ℝ)^2} ≤
      ENNReal.ofReal ((72 * Real.exp 1 * (33 / 32 : ℝ)^2 * c)^((d : ℝ)/2)) := by
  intro ν
  have hd₀ : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd₀
  let ρ : Measure (Fin d → ℝ) := Measure.pi fun _ => circularGaussianRadius (d : ℝ≥0)
  let ϕ : Measure (Fin d → AddCircle (2 * Real.pi)) := Measure.pi fun _ => AddCircle.haarAddCircle
  let _ := circular_gaussian_radius_isProbabilityMeasure (d : ℝ≥0) (by exact_mod_cast hd₀)
  let U (p : (Fin d → ℝ) × (Fin d → AddCircle (2 * Real.pi))) j :=
    circularGaussianUnpolar (p.1 j, p.2 j)
  let C (a : Fin d → ℝ) j := conj (orthDirection (g a j)) * ω
  let shift (a : Fin d → ℝ) j : AddCircle (2 * Real.pi) := Complex.arg (C a j)
  let T (a : Fin d → ℝ) (z : Fin d → ℂ) := ∑ j, ((C a j * z j).re)^2
  let k := Real.sqrt (2 / (d : ℝ))
  let E (p : (Fin d → ℝ) × (Fin d → AddCircle (2 * Real.pi))) :=
    realEnergy (fun j => k * (circularGaussianUnpolar (p.1 j,shift p.1 j+p.2 j)).re)
  let τ := 36 * (33 / 32 : ℝ)^2 * c * (d : ℝ)^2
  let u := 72 * (33 / 32 : ℝ)^2 * c
  let S := {z : Fin d → ℂ | T (complexMagnitude z) z ≤ τ}
  have hC (j : Fin d) : Measurable (fun a => C a j) :=
    (Complex.continuous_conj.measurable.comp (measurable_orthDirection.comp
      ((measurable_pi_apply j).comp hg))).mul_const ω
  have hCU (a : Fin d → ℝ) (j : Fin d) : ‖C a j‖ = 1 := by
    dsimp only [C]
    rw [norm_mul, Complex.norm_conj, norm_orthDirection, hω, one_mul]
  have hshift : Measurable shift := Measurable.of_eval fun j =>
    (AddCircle.continuous_mk' _).measurable.comp (Complex.measurable_arg.comp (hC j))
  have hU : Measurable U := measurable_circular_finite_synthesis d
  have hE : Measurable E := by
    let P (p : (Fin d → ℝ) × (Fin d → AddCircle (2 * Real.pi))) :=
      (p.1, fun j => shift p.1 j + p.2 j)
    let Q (z : Fin d → ℂ) j := k*(z j).re
    have hR : Measurable (@realEnergy d) := by unfold realEnergy; fun_prop
    have hP : Measurable P := measurable_fst.prodMk (Measurable.of_eval fun j =>
      (((measurable_pi_apply j).comp hshift).comp measurable_fst).add
        ((measurable_pi_apply j).comp measurable_snd))
    have hQ : Measurable Q := by unfold Q; fun_prop
    change Measurable (realEnergy ∘ Q ∘ U ∘ P)
    exact hR.comp (hQ.comp (hU.comp hP))
  have hMagnitude : Measurable (@complexMagnitude d) := by unfold complexMagnitude; fun_prop
  have hS : MeasurableSet S := measurableSet_le
    (Finset.measurable_sum _ fun j _ =>
      (Complex.continuous_re.measurable.comp (((hC j).comp hMagnitude).mul (measurable_pi_apply j))).pow_const 2)
    measurable_const
  have hu : 0 < u := by dsimp [u]; positivity
  have hUlaw : (ρ.prod ϕ).map U = ν :=
    circular_gaussian_polar_product_vec d (d : ℝ≥0) (by exact_mod_cast hd₀)
  have hE₀ : (ρ.prod ϕ).map E = gammaMeasure ((d : ℝ)/2) (1/2) :=
    complex_reference_projected_energy_law hd shift hshift
  have hRad₀ : ∀ᵐ r ∂circularGaussianRadius (d : ℝ≥0), 0 < r := by
    have h : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0), 0 < r :=
      ae_restrict_mem measurableSet_Ioi
    have hAC : circularGaussianRadius (d : ℝ≥0) ≪ (volume : Measure ℝ).restrict (Ioi 0) :=
      withDensity_absolutelyContinuous _ _
    exact h.filter_mono hAC.ae_le
  have hRad : ∀ᵐ a ∂ρ, ∀ j, 0 < a j := ae_all_iff.mpr fun j =>
    (measurePreserving_eval (fun _ => circularGaussianRadius (d : ℝ≥0)) j).quasiMeasurePreserving.ae hRad₀
  have hRadProd : ∀ᵐ p ∂ρ.prod ϕ, ∀ j, 0 < p.1 j :=
    (measurePreserving_fst (μ := ρ) (ν := ϕ)).quasiMeasurePreserving.ae hRad
  have hEq : U ⁻¹' S =ᵐ[ρ.prod ϕ] E ⁻¹' Iic (u * d) := by
    filter_upwards [hRadProd] with p hp
    have hMag : complexMagnitude (U p) = p.1 := by
      funext j
      change ‖(p.1 j : ℂ) * AddCircle.toCircle (p.2 j)‖ = p.1 j
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hp j).le]
    have hθ (j : Fin d) : circularGaussianUnpolar (p.1 j, shift p.1 j + p.2 j) = C p.1 j * U p j := by
      change (p.1 j : ℂ) * AddCircle.toCircle (shift p.1 j + p.2 j) = _
      rw [AddCircle.toCircle_add, Circle.coe_mul]
      dsimp only [shift]
      rw [unit_circle_from_arg (hCU p.1 j)]
      unfold U circularGaussianUnpolar
      ring
    have hke : E p = k^2 * T p.1 (U p) := by
      unfold E realEnergy T
      simp_rw [hθ, mul_pow, Finset.mul_sum]
    have hk : k^2 = 2 / (d : ℝ) := Real.sq_sqrt (by positivity)
    have hs : k^2 * τ = u * (d : ℝ) := by rw [hk]; unfold τ u; field_simp; ring
    change T (complexMagnitude (U p)) (U p) ≤ τ ↔ E p ≤ u * d
    rw [hMag, hke, ← hs, mul_le_mul_iff_of_pos_left (by rw [hk]; positivity)]
  have hSet : S = {z | (∑ j, ((conj (orthDirection ((g (complexMagnitude z)) j)) * (ω*z j)).re)^2) ≤
      36 * (33 / 32 : ℝ)^2 * c * (d : ℝ)^2} := by
    ext z; simp only [S, T, C, τ, mul_assoc, mem_ofPred_eq]
  rw [← hSet, ← hUlaw, Measure.map_apply hU hS, measure_congr hEq, ← Measure.map_apply hE measurableSet_Iic, hE₀]
  convert chiSq_lower_tail_le hd hu using 3
  unfold u
  ring

/-- The phase-invariant sublevel sets are measurable because the
phase minimization is over the compact unit circle. -/
theorem measurableSet_complex_phase_loss {d : ℕ} (t : ℝ) :
    MeasurableSet {p : (Fin d → ℂ) × (Fin d → ℂ) |
      ∃ ω : ℂ, ‖ω‖ = 1 ∧ complexEnergy (p.1 - ω • p.2) ≤ t} := by
  let F (p : ((Fin d → ℂ) × (Fin d → ℂ)) × Circle) :=
    complexEnergy (p.1.1 - (p.2 : ℂ) • p.1.2)
  have hF : Continuous F := by unfold F complexEnergy; fun_prop
  have hC := (isClosedMap_fst_of_compactSpace (X := (Fin d → ℂ) × (Fin d → ℂ)) (Y := Circle))
    (F ⁻¹' Iic t) (isClosed_Iic.preimage hF)
  have hEq : Prod.fst '' (F ⁻¹' Iic t) = {p | ∃ ω : ℂ, ‖ω‖ = 1 ∧ complexEnergy (p.1 - ω • p.2) ≤ t} := by
    ext p
    constructor
    · rintro ⟨⟨_,z⟩, hz, rfl⟩
      exact ⟨z, Circle.norm_coe z, hz⟩
    · rintro ⟨ω,hω,h⟩
      exact ⟨(p,⟨ω, by simpa [Submonoid.unitSphere, Metric.mem_sphere, dist_zero_right] using hω⟩), h, rfl⟩
  rw [← hEq]
  exact hC.measurableSet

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
