import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalBalanceArc
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ComplexFibers
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalMarkDerivativeRow
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.HalfPlaneBalanceDerivative
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The positive-axis balance map has an invertible derivative after
adjoining the total stack size. -/

noncomputable section

open Complex ContinuousLinearMap

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Add the total size in one coordinate of the complex balance
residual. Its other coordinates retain the balance equations. -/
def canonicalBalanceWithMass {s : ℕ} (M : PosMarkov s) (d : ℝ) (j₀ : Fin s)
    (z : Fin s → ℂ) (j : Fin s) : ℂ :=
  z j - ∑ i, canonicalHalfPlaneMark M d i j (z i) + if j = j₀ then ∑ i, z i else 0

private def balanceCoordinateMap {s : ℕ} (A : Fin s → Fin s → ℝ) (j₀ j : Fin s) :
    (Fin s → ℂ) →L[ℂ] ℂ :=
  proj (R := ℂ) (φ := fun _ : Fin s => ℂ) j - (∑ i : Fin s, (proj (R := ℂ) (φ := fun _ : Fin s => ℂ) i).smulRight (A i j : ℂ)) +
    if j = j₀ then ∑ i : Fin s, proj (R := ℂ) (φ := fun _ : Fin s => ℂ) i else 0

/-- Derivative of the augmented balance residual, expressed in terms
of the stochastic mark derivatives. -/
def canonicalBalanceJacobian {s : ℕ} (M : PosMarkov s) (d : ℝ) (x : Fin s → ℝ) (j₀ : Fin s) :
    (Fin s → ℂ) →L[ℂ] (Fin s → ℂ) :=
  ContinuousLinearMap.pi (balanceCoordinateMap (fun i => canonicalMarkDerivativeRow M d (x i) i) j₀)

private theorem balanceCoordinateMap_apply {s : ℕ} (A : Fin s → Fin s → ℝ)
    (j₀ j : Fin s) (v : Fin s → ℂ) : balanceCoordinateMap A j₀ j v =
      v j - ∑ i, v i * (A i j : ℂ) + if j = j₀ then ∑ i, v i else 0 := by
  simp only [balanceCoordinateMap, add_apply, sub_apply, sum_apply, proj_apply,
    smulRight_apply, smul_eq_mul]
  split_ifs <;> simp only [sum_apply, proj_apply, zero_apply]

private theorem balanceCoordinateMap_sum {s : ℕ} (A : Fin s → Fin s → ℝ) (j₀ : Fin s)
    (hRow : ∀ i, ∑ j, A i j = 1) (v : Fin s → ℂ) :
    ∑ j, balanceCoordinateMap A j₀ j v = ∑ i, v i := by
  have hSum (i : Fin s) : (∑ j, (A i j : ℂ)) = 1 := by exact_mod_cast hRow i
  simp only [balanceCoordinateMap_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun j i => v i * (A i j : ℂ))]
  simp only [← Finset.mul_sum, hSum, mul_one, sub_self, zero_add]

theorem hasFDerivAt_canonicalBalanceWithMass {s : ℕ} (M : PosMarkov s)
    (hJ : JansonScalarRenewalInput) {d : ℝ} (hd : M.IsLattice d) (x : Fin s → ℝ)
    (hx : ∀ i, 0 < x i) (j₀ : Fin s) :
    HasFDerivAt (canonicalBalanceWithMass M d j₀) (canonicalBalanceJacobian M d x j₀)
      (fun i => (x i : ℂ)) := by
  let z : Fin s → ℂ := fun i => (x i : ℂ)
  let A := fun i => canonicalMarkDerivativeRow M d (x i) i
  change HasFDerivAt (fun w j => canonicalBalanceWithMass M d j₀ w j)
    (ContinuousLinearMap.pi (balanceCoordinateMap A j₀)) z
  apply hasFDerivAt_pi.mpr
  intro j
  have hMark (i : Fin s) : HasFDerivAt (fun w => canonicalHalfPlaneMark M d i j (w i))
      ((proj (R := ℂ) (φ := fun _ : Fin s => ℂ) i).smulRight (A i j : ℂ)) z := by
    have hD : HasDerivAt (canonicalHalfPlaneMark M d i j) (A i j : ℂ) (z i) := by
      rw [← (canonicalMarkDerivativeRow_spec M hJ hd (hx i) i).1 j]
      exact (differentiableAt_canonicalHalfPlaneMark_pos M hd.1 i j (hx i)).hasDerivAt
    have h := hD.hasFDerivAt.comp z (hasFDerivAt_apply (𝕜 := ℂ) i z)
    exact h
  have hMass : HasFDerivAt (fun w : Fin s → ℂ => ∑ i, w i)
      (∑ i, proj (R := ℂ) (φ := fun _ : Fin s => ℂ) i) z := HasFDerivAt.fun_sum fun i _ => hasFDerivAt_apply (𝕜 := ℂ) i z
  unfold canonicalBalanceWithMass balanceCoordinateMap
  by_cases h : j = j₀
  · simp only [ite_eq_left h]
    exact ((hasFDerivAt_apply (𝕜 := ℂ) j z).sub (HasFDerivAt.fun_sum fun i _ => hMark i)).add hMass
  · simp only [ite_eq_right h, add_zero]
    exact (hasFDerivAt_apply (𝕜 := ℂ) j z).sub (HasFDerivAt.fun_sum fun i _ => hMark i)

/-- The derivative of the augmented residual is a complex linear
isomorphism at every strictly positive real vector. -/
theorem exists_equiv_canonicalBalanceJacobian {s : ℕ} (M : PosMarkov s)
    (hJ : JansonScalarRenewalInput) {d : ℝ} (hd : M.IsLattice d) (x : Fin s → ℝ)
    (hx : ∀ i, 0 < x i) (j₀ : Fin s) :
    ∃ e : (Fin s → ℂ) ≃L[ℂ] (Fin s → ℂ),
      (e : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) = canonicalBalanceJacobian M d x j₀ := by
  let A := fun i => canonicalMarkDerivativeRow M d (x i) i
  let L := canonicalBalanceJacobian M d x j₀
  have hRow (i : Fin s) : ∑ j, A i j = 1 := (canonicalMarkDerivativeRow_spec M hJ hd (hx i) i).2.2
  have hFloor (i j : Fin s) : M.eps ≤ A i j := (canonicalMarkDerivativeRow_spec M hJ hd (hx i) i).2.1 j
  have hMass (v : Fin s → ℂ) : ∑ j, L v j = ∑ i, v i := balanceCoordinateMap_sum A j₀ hRow v
  have hInj : Function.Injective L := by
    change Function.Injective L.toLinearMap
    rw [← LinearMap.ker_eq_bot]
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hz : L v = 0 := hv
    have hZero : ∑ i, v i = 0 := by rw [← hMass, hz]; simp
    refine complex_stochastic_fixedDirection_zero M.s_pos A M.eps_pos hFloor hRow hZero (fun j => ?_)
    have h := congrFun hz j
    change balanceCoordinateMap A j₀ j v = 0 at h
    rw [balanceCoordinateMap_apply, hZero, ite_self, add_zero] at h
    exact sub_eq_zero.mp h
  have hSurj : Function.Surjective L.toLinearMap :=
    LinearMap.injective_iff_surjective (f := L.toLinearMap) |>.mp hInj
  refine ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hInj, hSurj⟩).toContinuousLinearEquiv, ?_⟩
  ext v j
  rfl

/-! The global component through the positive balance arc.
Only the component meeting the arc must have dimension at most one.
The full complex balance locus may have higher-dimensional components. -/


open Filter Set
open scoped Topology

/-- Component decomposition and hypersurface dimension from Demailly,
Complex Analytic and Differential Geometry, II.5.3 and II.6.2.
Local finiteness in a second-countable ambient space gives countability.
The hypersurface assertion is stated in the isolated-zero case. -/
structure ComponentDimensionInput (D : DemaillyAnalyticSetInput) where
  Irreducible : ∀ {n : ℕ}, Set (Fin n → ℂ) → Set (Fin n → ℂ) → Prop
  components : ∀ {n : ℕ} {U X : Set (Fin n → ℂ)}, IsOpen U → D.IsAnalyticSet U X →
    ∃ K : Set (Set (Fin n → ℂ)), K.Countable ∧ X = ⋃₀ K ∧
      ∀ C ∈ K, Irreducible U C
  closed : ∀ {n : ℕ} {U C : Set (Fin n → ℂ)}, Irreducible U C →
    IsClosed {z : U | z.val ∈ C}
  /-- A positive-dimensional irreducible space with an isolated
  hypersurface point has dimension one. A nonconstant function is
  required since II.6.2 excludes the identically zero equation. -/
  curve_of_isolated : ∀ {n : ℕ} {U C : Set (Fin n → ℂ)} {g : (Fin n → ℂ) → ℂ}
    {x : Fin n → ℂ}, IsOpen U → Irreducible U C → ScalarHolomorphicOn g U →
    x ∈ C → (∃ y ∈ C, g y ≠ g x) →
    (∀ᶠ y in 𝓝[≠] x, y ∈ C → g y ≠ g x) → D.IsIrredCurve U C

theorem differentiableAt_mark_rhp {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (i j : Fin s) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (canonicalHalfPlaneMark M d i j) z := by
  let a := canonicalMarkAmplitude M d i j
  let A := (s : ℝ) * (Real.exp (1 / M.eps ^ 2) * (2 * Real.exp (1 / M.eps)) / M.eps)
  have hA : 0 ≤ A := by dsimp only [A]; have := M.eps_pos; positivity
  have hAmp : ∀ k, ‖a k‖ ≤ A := (canonicalDSTAmplitude_bounds M M.eps_pos le_rfl).2 d i j
  have hD := hasDerivAt_kernelDerivativeSeries (show 0 < 2 * Real.pi / d by positivity)
    a hA hAmp 0 (log_mem_fullFourierOpenStrip hz)
  rw [kernelDerivativeSeries_zero] at hD
  exact (hasDerivAt_scaledLogProfile _ (mem_slitPlane_iff.mpr (Or.inl hz)) hD).differentiableAt

theorem differentiableAt_depth_rhp {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (i : Fin s) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (canonicalHalfPlaneDepth M d i) z := by
  let a := canonicalDepthAmplitude M d i
  let A := (s : ℝ) * (Real.exp (1 / M.eps ^ 2) * Real.exp (1 / M.eps))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hAmp : ∀ k, ‖a k‖ ≤ A := (canonicalDSTAmplitude_bounds M M.eps_pos le_rfl).1 d i
  have hD := hasDerivAt_kernelDerivativeSeries (show 0 < 2 * Real.pi / d by positivity)
    a hA hAmp 0 (log_mem_fullFourierOpenStrip hz)
  rw [kernelDerivativeSeries_zero] at hD
  have hz' := mem_slitPlane_iff.mpr (Or.inl hz)
  exact (differentiableAt_id.mul (differentiableAt_id.clog hz')).add
    (hasDerivAt_scaledLogProfile _ hz' hD).differentiableAt

/-- The defect sum in coordinates. -/
def canonicalBalanceResidual {s : ℕ} (M : PosMarkov s) (d : ℝ)
    (z : Fin s → ℂ) (j : Fin s) : ℂ :=
  z j - ∑ i, canonicalHalfPlaneMark M d i j (z i)

theorem canonicalBalanceResidual_eq_sum {s : ℕ} (M : PosMarkov s) (d : ℝ)
    (z : Fin s → ℂ) (j : Fin s) :
    canonicalBalanceResidual M d z j = ∑ i, canonicalHalfPlaneDefect M d i (z i) j := by
  simp [canonicalHalfPlaneDefect, canonicalBalanceResidual, Finset.sum_sub_distrib]

theorem holomorphicOn_canonicalBalanceResidual {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) :
    HolomorphicOn (canonicalBalanceResidual M d) (RightHalfPlanePow s) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_pi.mpr
  intro j
  exact (hasFDerivAt_apply (𝕜 := ℂ) j z).differentiableAt.sub
    (DifferentiableAt.fun_sum fun i _ => (differentiableAt_mark_rhp M hd i j (hz i)).comp z
      (hasFDerivAt_apply (𝕜 := ℂ) i z).differentiableAt)

theorem canonicalBalance_isolated_mass {s : ℕ} (M : PosMarkov s)
    (hJ : JansonScalarRenewalInput) {d : ℝ} (hd : M.IsLattice d) (x : ℝ) :
    ∀ᶠ z in 𝓝[≠] canonicalBalanceArc M hJ x, canonicalBalanceResidual M d z = 0 →
      ∑ i, z i ≠ ∑ i, canonicalBalanceArc M hJ x i := by
  let j₀ : Fin s := ⟨0, M.s_pos⟩
  let v := fun i => (canonicalBalanceArc M hJ x i).re
  have hv : ∀ i, 0 < v i := canonicalBalanceArc_mem M hJ x
  obtain ⟨e, he⟩ := exists_equiv_canonicalBalanceJacobian M hJ hd v hv j₀
  have hf := hasFDerivAt_canonicalBalanceWithMass M hJ hd v hv j₀
  rw [← he] at hf
  let c := fun j => if j = j₀ then ∑ i, canonicalBalanceArc M hJ x i else (0 : ℂ)
  have hevent : ∀ᶠ z in 𝓝[≠] canonicalBalanceArc M hJ x,
      canonicalBalanceWithMass M d j₀ z ≠ c :=
    hf.eventually_ne ⟨_, e.antilipschitzWith⟩
  filter_upwards [hevent] with z hz hb hs
  apply hz
  funext j
  change canonicalBalanceResidual M d z j + (if j = j₀ then ∑ i, z i else 0) = c j
  rw [hb, Pi.zero_apply, zero_add, hs]

private theorem exists_component_arc {s : ℕ} {D : DemaillyAnalyticSetInput}
    (E : ComponentDimensionInput D) (M : PosMarkov s)
    (hJ : JansonScalarRenewalInput) {d : ℝ} (hd : M.IsLattice d) :
    ∃ C : Set (Fin s → ℂ), D.IsIrredCurve (RightHalfPlanePow s) C ∧
      IsClosed {z : RightHalfPlanePow s | z.val ∈ C} ∧
      (∀ z ∈ C, canonicalBalanceResidual M d z = 0) ∧
      ¬ (C ∩ range (canonicalBalanceArc M hJ)).Countable := by
  let U := RightHalfPlanePow s
  let X := {z ∈ U | canonicalBalanceResidual M d z = 0}
  let S := range (canonicalBalanceArc M hJ)
  have hU := isOpen_rightHalfPlanePow s
  have hX : D.IsAnalyticSet U X :=
    D.zeroSet_analytic hU (holomorphicOn_canonicalBalanceResidual M hd.1)
  have hSX : S ⊆ X := by
    rintro _ ⟨x, rfl⟩
    refine ⟨canonicalBalanceArc_mem M hJ x, funext fun j => ?_⟩
    rw [canonicalBalanceResidual_eq_sum]
    exact (canonicalBalanceArc_identities M hJ hd x).1 j
  have hS : ¬ S.Countable := by
    intro hs
    apply not_countable_univ (α := ℝ)
    exact countable_of_injective_of_countable_image (canonicalBalanceArc_injective M hJ).injOn
      (by rw [image_univ]; exact hs)
  obtain ⟨K, hK, hCover, hComp⟩ := E.components hU hX
  obtain ⟨C, hC, hunc⟩ : ∃ C ∈ K, ¬ (C ∩ S).Countable := by
    by_contra! h
    apply hS
    refine (hK.biUnion (t := fun C _ => C ∩ S) h).mono ?_
    intro z hz
    obtain ⟨C, hC, hzC⟩ := mem_sUnion.mp (hCover ▸ hSX hz : z ∈ ⋃₀ K)
    exact mem_iUnion₂.mpr ⟨C, hC, hzC, hz⟩
  have hCX : C ⊆ X := by rw [hCover]; exact subset_sUnion_of_mem hC
  obtain ⟨z, hz, x, rfl⟩ := Set.nonempty_iff_ne_empty.mpr
    (show C ∩ S ≠ ∅ from fun h => hunc (by rw [h]; exact countable_empty))
  let g := fun z : Fin s → ℂ => ∑ i, z i
  have hg : ScalarHolomorphicOn g U := by
    intro z _
    exact (DifferentiableAt.fun_sum fun i _ => (hasFDerivAt_apply (𝕜 := ℂ) i z).differentiableAt).differentiableWithinAt
  refine ⟨C, E.curve_of_isolated hU (hComp C hC) hg hz ?_ ?_,
    E.closed (hComp C hC), fun z hz => (hCX hz).2, hunc⟩
  · by_contra! h
    apply hunc
    refine (countable_singleton (canonicalBalanceArc M hJ x)).mono ?_
    rintro _ ⟨hy, y, rfl⟩
    have he := h _ hy
    simp only [g, canonicalBalanceArc_sum, Complex.ofReal_inj] at he
    rw [Real.exp_injective he]
    exact mem_singleton _
  · filter_upwards [canonicalBalance_isolated_mass M hJ hd x] with z hz' hzC
    exact hz' (hCX hzC).2

/-- The length identity on the complex balance locus. -/
def canonicalLengthError {s : ℕ} (M : PosMarkov s) (d b : ℝ) (z : Fin s → ℂ) : ℂ :=
  (∑ i, canonicalHalfPlaneDepth M d i (z i)) -
    (∑ i, z i) * (Complex.log (∑ i, z i) + (b : ℂ))

theorem holomorphicOn_canonicalLengthError {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (b : ℝ) :
    ScalarHolomorphicOn (canonicalLengthError M d b) (RightHalfPlanePow s) := by
  intro z hz
  let g := fun w : Fin s → ℂ => ∑ i, w i
  have hg : DifferentiableAt ℂ g z :=
    DifferentiableAt.fun_sum fun i _ => (hasFDerivAt_apply (𝕜 := ℂ) i z).differentiableAt
  have hslit : g z ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    rw [show g z = ∑ i, z i from rfl, Complex.re_sum]
    exact Finset.sum_pos (fun i _ => hz i) ⟨⟨0, M.s_pos⟩, Finset.mem_univ _⟩
  apply DifferentiableAt.differentiableWithinAt
  exact (DifferentiableAt.fun_sum fun i _ => (differentiableAt_depth_rhp M hd i (hz i)).comp z
      (hasFDerivAt_apply (𝕜 := ℂ) i z).differentiableAt).sub
    (hg.mul ((hg.clog hslit).add (differentiableAt_const _)))

/-- A constant lattice profile forces a single closed irreducible
balance curve carrying the length identity and meeting the finite boundary. -/
theorem exists_canonicalBalanceCurve_of_constant {s : ℕ} {D : DemaillyAnalyticSetInput}
    (E : ComponentDimensionInput D) (M : PosMarkov s)
    (hJ : JansonScalarRenewalInput) {d b : ℝ} (hd : M.IsLattice d)
    (hB : ∀ x, M.profileB (renewal_profiles_from_janson M (canonicalPoissonDSTData M)
      (markovRenewalInput_of_scalar hJ)).2.1 (renewalProfileA M (canonicalPoissonDSTData M)) x = b) :
    ∃ C : Set (Fin s → ℂ), D.IsIrredCurve (RightHalfPlanePow s) C ∧
      IsClosed {z : RightHalfPlanePow s | z.val ∈ C} ∧
      ¬ (C ∩ range (canonicalBalanceArc M hJ)).Countable ∧
      (∀ z ∈ C, (∀ j, ∑ i, canonicalHalfPlaneDefect M d i (z i) j = 0) ∧
        ∑ i, canonicalHalfPlaneDepth M d i (z i) =
          (∑ i, z i) * (Complex.log (∑ i, z i) + (b : ℂ))) ∧
      (closure C \ RightHalfPlanePow s).Nonempty := by
  obtain ⟨C, hC, hclosed, hbal, hunc⟩ := exists_component_arc E M hJ hd
  refine ⟨C, hC, hclosed, hunc, ?_,
    irredCurve_has_finite_boundary_point D M.s_pos hC hclosed⟩
  have hzero : ∀ z ∈ C, canonicalLengthError M d b z = 0 := by
    apply D.irredCurve_identity (isOpen_rightHalfPlanePow s) hC
      (holomorphicOn_canonicalLengthError M hd.1 b)
    intro hc
    apply hunc
    refine hc.mono ?_
    rintro _ ⟨hz, x, rfl⟩
    refine ⟨hz, sub_eq_zero.mpr ?_⟩
    rw [← hB x]
    exact (canonicalBalanceArc_identities M hJ hd x).2
  intro z hz
  refine ⟨fun j => ?_, sub_eq_zero.mp (hzero z hz)⟩
  rw [← canonicalBalanceResidual_eq_sum, hbal z hz, Pi.zero_apply]

/-- The imaginary coordinates of a boundary contact. -/
def imaginaryIndices {s : ℕ} (p : Fin s → ℂ) : Finset (Fin s) :=
  Finset.univ.filter fun i => (p i).re = 0

/-- At a minimal contact the set of imaginary coordinates is locally
constant on the finite boundary. This prevents loss of projected
limits away from the totally real plane in Appendix C. -/
theorem exists_stable_boundary_contact {s : ℕ} {C : Set (Fin s → ℂ)}
    (hC : C ⊆ RightHalfPlanePow s) (hb : (closure C \ RightHalfPlanePow s).Nonempty) :
    ∃ p ∈ closure C \ RightHalfPlanePow s, (imaginaryIndices p).Nonempty ∧
      (∀ i ∉ imaginaryIndices p, 0 < (p i).re) ∧
      ∀ᶠ z in 𝓝 p, z ∈ closure C \ RightHalfPlanePow s →
        imaginaryIndices z = imaginaryIndices p := by
  classical
  let B := closure C \ RightHalfPlanePow s
  have hex : ∃ n : ℕ, ∃ p ∈ B, (imaginaryIndices p).card = n :=
    ⟨_, hb.choose, hb.choose_spec, rfl⟩
  obtain ⟨p, hp, heq⟩ := Nat.find_spec hex
  have hnonneg (i : Fin s) : 0 ≤ (p i).re := by
    have hClosed : IsClosed {z : Fin s → ℂ | 0 ≤ (z i).re} :=
      isClosed_le continuous_const (Complex.continuous_re.comp (continuous_apply i))
    exact closure_minimal (fun z hz => (hC hz i).le) hClosed hp.1
  have hpos (i : Fin s) (hi : i ∉ imaginaryIndices p) : 0 < (p i).re := by
    simp only [imaginaryIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact lt_of_le_of_ne (hnonneg i) (Ne.symm hi)
  refine ⟨p, hp, ?_, hpos, ?_⟩
  · by_contra hn
    exact hp.2 (fun i => hpos i (fun hi => hn ⟨i, hi⟩))
  · have hnear : ∀ᶠ z in 𝓝 p, ∀ i ∉ imaginaryIndices p, 0 < (z i).re := by
      apply Filter.eventually_all.mpr
      intro i
      by_cases hi : i ∈ imaginaryIndices p
      · exact Eventually.of_forall (fun _ h => (h hi).elim)
      · have ho : IsOpen {z : Fin s → ℂ | 0 < (z i).re} :=
          isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply i))
        exact (ho.eventually_mem (show p ∈ _ from hpos i hi)).mono (fun _ hz _ => hz)
    filter_upwards [hnear] with z hz hzB
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      by_contra hn
      exact (hz i hn).ne' (Finset.mem_filter.mp hi).2
    · rw [heq]
      exact Nat.find_min' hex ⟨z, hzB, rfl⟩

/-- On a component meeting the positive arc, an affine relation with
real slope and imaginary intercept on uncountably many lifts has zero
intercept and continues as a homogeneous relation. -/
theorem homogeneous_of_uncountable_lifts {s : ℕ} {D : DemaillyAnalyticSetInput}
    {C : Set (Fin s → ℂ)} (hC : D.IsIrredCurve (RightHalfPlanePow s) C)
    (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    (harc : (C ∩ range (canonicalBalanceArc M hJ)).Nonempty)
    (i j : Fin s) (u b : ℝ)
    (hlifts : ¬ {z ∈ C | z i = (u : ℂ) * z j + (b : ℂ) * I}.Countable) :
    b = 0 ∧ ∀ z ∈ C, z i = (u : ℂ) * z j := by
  let g := fun z : Fin s → ℂ => z i - ((u : ℂ) * z j + (b : ℂ) * I)
  have hg : ScalarHolomorphicOn g (RightHalfPlanePow s) := by
    unfold ScalarHolomorphicOn g
    fun_prop
  have heq (z : Fin s → ℂ) (hz : z ∈ C) : z i = (u : ℂ) * z j + (b : ℂ) * I := by
    apply sub_eq_zero.mp
    refine D.irredCurve_identity (isOpen_rightHalfPlanePow s) hC hg ?_ z hz
    intro hc
    apply hlifts
    refine hc.mono ?_
    intro w hw
    exact ⟨hw.1, sub_eq_zero.mpr hw.2⟩
  obtain ⟨_, hz, x, rfl⟩ := harc
  have hb : b = 0 := by
    have h := congrArg Complex.im (heq _ hz)
    simpa [canonicalBalanceArc, Complex.mul_im, eq_comm] using h
  refine ⟨hb, fun z hz => ?_⟩
  simpa only [hb, Complex.ofReal_zero, zero_mul, add_zero] using heq z hz

/-- Local properness away from the removed plane. Use a sphere in
the full space: on the central projected fiber the projected
coordinates are fixed, so isolation of the complementary coordinates
already excludes the whole sphere. The radius may be restricted to
any prescribed neighborhood for subsequent applications to lifts. -/
theorem exists_proper_projection_off_plane {s m : ℕ} {C : Set (Fin s → ℂ)}
    (hC : C ⊆ RightHalfPlanePow s) (hclosed : IsClosed {z : RightHalfPlanePow s | z.val ∈ C})
    {p : Fin s → ℂ} (f : (Fin s → ℂ) → Fin m → ℂ) (hf : Continuous f)
    (hisol : ∀ᶠ z in 𝓝 p, z ∈ closure C → f z = f p → z = p)
    (hplane : ∀ᶠ z in 𝓝 p, z ∈ closure C \ RightHalfPlanePow s → f z ∈ ImagSubspace m)
    {W : Set (Fin s → ℂ)} (hW : W ∈ 𝓝 p) :
    ∃ (r : ℝ) (V : Set (Fin m → ℂ)), 0 < r ∧ Metric.closedBall p r ⊆ W ∧
      IsOpen V ∧ f p ∈ V ∧ ∀ K ⊆ V \ ImagSubspace m, IsCompact K →
        IsCompact ((C ∩ Metric.ball p r) ∩ f ⁻¹' K) := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hW (inter_mem hisol hplane))
  let E := Metric.sphere p r ∩ closure C
  have hE : IsCompact E := (isCompact_sphere p r).inter_right isClosed_closure
  refine ⟨r, (f '' E)ᶜ, hr, fun z hz => (hball hz).1,
    (hE.image hf).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨z, ⟨hz, hzc⟩, he⟩
    have hdist := Metric.mem_sphere.mp hz
    have heq := (hball (Metric.mem_closedBall.mpr hdist.le)).2.1 hzc he
    exact hr.ne (by simpa only [heq, dist_self] using hdist)
  · intro K hK hc
    have hrel : IsClosed ((Subtype.val : RightHalfPlanePow s → (Fin s → ℂ)) ⁻¹' C) := hclosed
    rw [isClosed_induced_iff] at hrel
    obtain ⟨F, hF, hEq⟩ := hrel
    have heq : (C ∩ Metric.ball p r) ∩ f ⁻¹' K =
        (Metric.closedBall p r ∩ closure C) ∩ f ⁻¹' K := by
      ext z
      constructor
      · rintro ⟨⟨hz, hzr⟩, hk⟩
        exact ⟨⟨Metric.ball_subset_closedBall hzr, subset_closure hz⟩, hk⟩
      · rintro ⟨⟨hzr, hzc⟩, hk⟩
        have hv := hK hk
        have hzi : z ∈ RightHalfPlanePow s := by
          by_contra hn
          exact hv.2 ((hball hzr).2.2 ⟨hzc, hn⟩)
        have hCF : C ⊆ F := by
          intro w hw
          have ha : (⟨w, hC hw⟩ : RightHalfPlanePow s) ∈ Subtype.val ⁻¹' C := hw
          rw [← hEq] at ha
          exact ha
        have ha : (⟨z, hzi⟩ : RightHalfPlanePow s) ∈ Subtype.val ⁻¹' F :=
          closure_minimal hCF hF hzc
        rw [hEq] at ha
        refine ⟨⟨ha, Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hzr) ?_)⟩, hk⟩
        intro hd
        exact hv.1 ⟨z, ⟨Metric.mem_sphere.mpr hd, hzc⟩, rfl⟩
    rw [heq]
    exact ((isCompact_closedBall p r).inter_right isClosed_closure).inter_right
      (hc.isClosed.preimage hf)

/-- Balance persists at finite boundary contacts by continuity of the
actual limiting defect rows, including at zero. -/
theorem canonicalDefect_balance_closure {s : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) {C : Set (Fin s → ℂ)} (hC : C ⊆ RightHalfPlanePow s)
    (hbal : ∀ z ∈ C, ∀ j, ∑ i, canonicalHalfPlaneDefect M d i (z i) j = 0) :
    ∀ z ∈ closure C, ∑ i, canonicalHalfPlaneDefect M d i (z i) = 0 := by
  let f := fun z : Fin s → ℂ => ∑ i, canonicalHalfPlaneDefect M d i (z i)
  have hEq : EqOn f (fun _ => 0) C := by
    intro z hz
    funext j
    simpa only [f, Finset.sum_apply, Pi.zero_apply] using hbal z hz j
  have hcont : ContinuousOn f (closure C) := by
    unfold f
    refine continuousOn_finsetSum _ fun i _ => ?_
    apply (continuousOn_canonicalHalfPlaneDefect M hd i).comp (continuous_apply i).continuousOn
    intro z hz
    exact closure_minimal (fun w hw => (hC hw i).le)
      (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_apply i))) hz
  exact fun _ hz => hEq.of_subset_closure hcont continuousOn_const subset_closure (Subset.refl _) hz

/-- For a minimal boundary contact, isolation of the complementary
defect sum suffices for properness off the imaginary plane. The map
`e` enumerates the imaginary coordinates. -/
theorem exists_proper_canonical_projection {s m : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) {C : Set (Fin s → ℂ)} (hC : C ⊆ RightHalfPlanePow s)
    (hclosed : IsClosed {z : RightHalfPlanePow s | z.val ∈ C})
    (hbal : ∀ z ∈ C, ∀ j, ∑ i, canonicalHalfPlaneDefect M d i (z i) j = 0)
    {p : Fin s → ℂ} (hp : p ∈ closure C)
    (hstable : ∀ᶠ z in 𝓝 p, z ∈ closure C \ RightHalfPlanePow s →
        imaginaryIndices z = imaginaryIndices p)
    (e : Fin m → Fin s) (he : ∀ i, i ∈ imaginaryIndices p ↔ ∃ k, e k = i)
    (hiso : ∀ᶠ z in 𝓝 p,
      (∑ i ∈ (imaginaryIndices p)ᶜ, canonicalHalfPlaneDefect M d i (z i)) =
      (∑ i ∈ (imaginaryIndices p)ᶜ, canonicalHalfPlaneDefect M d i (p i)) →
      ∀ i ∉ imaginaryIndices p, z i = p i)
    {W : Set (Fin s → ℂ)} (hW : W ∈ 𝓝 p) :
    let f := fun z : Fin s → ℂ => fun k => z (e k)
    ∃ (r : ℝ) (V : Set (Fin m → ℂ)), 0 < r ∧ Metric.closedBall p r ⊆ W ∧
      IsOpen V ∧ f p ∈ V ∧ ∀ K ⊆ V \ ImagSubspace m, IsCompact K →
        IsCompact ((C ∩ Metric.ball p r) ∩ f ⁻¹' K) := by
  intro f
  refine exists_proper_projection_off_plane hC hclosed f
    (continuous_pi fun k => continuous_apply (e k)) ?_ ?_ hW
  · filter_upwards [hiso] with z hz hzc hzproj
    have hEq (i : Fin s) (hi : i ∈ imaginaryIndices p) : z i = p i := by
      obtain ⟨k, rfl⟩ := (he i).mp hi
      exact congrFun hzproj k
    have hsum := canonicalDefect_balance_closure M hd hC hbal
    have hsame : (∑ i ∈ imaginaryIndices p, canonicalHalfPlaneDefect M d i (z i)) =
        ∑ i ∈ imaginaryIndices p, canonicalHalfPlaneDefect M d i (p i) :=
      Finset.sum_congr rfl fun i hi => by rw [hEq i hi]
    funext i
    by_cases hi : i ∈ imaginaryIndices p
    · exact hEq i hi
    · refine hz ?_ i hi
      apply add_left_cancel (a := ∑ j ∈ imaginaryIndices p, canonicalHalfPlaneDefect M d j (z j))
      rw [Finset.sum_add_sum_compl, hsame, Finset.sum_add_sum_compl, hsum z hzc, hsum p hp]
  · filter_upwards [hstable] with z hz hzb
    intro k
    have hmem : e k ∈ imaginaryIndices z := by rw [hz hzb]; exact (he _).mpr ⟨k, rfl⟩
    exact (Finset.mem_filter.mp hmem).2

end InfoTheory.PaperProofs.MarkovLz78Oscillations
