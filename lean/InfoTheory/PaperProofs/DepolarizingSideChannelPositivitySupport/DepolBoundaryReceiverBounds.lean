import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.DepolChoiShift
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.IdentityReplacementCeiling
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.UnassistedThreshold

/-! Receiver comparisons for the depolarizing channel at p = 1/4. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix BigOperators ComplexOrder

private abbrev Qubit := Fin 2
private abbrev QubitMap := Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ

/-- At the antidegradable boundary the exact receiver map is the identity
with probability two thirds and maximally mixed replacement with probability one third. -/
theorem depolLinear_quarter_replacement :
    depolLinear (1 / 4) =
      ((2 / 3 : ℝ) : ℂ) • (LinearMap.id : QubitMap) +
        ((1 / 3 : ℝ) : ℂ) • krausLinear replacementKraus := by
  apply LinearMap.ext
  intro X
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    replacementKraus_receiver]
  change depolApply (1 / 4) X = _
  have hη : depolEta (1 / 4) = 2 / 3 := by norm_num [depolEta]
  have hScale : (((1 - (2 / 3 : ℝ)) / 2 : ℝ) : ℂ) * X.trace =
      ((1 / 3 : ℝ) : ℂ) * ((Fintype.card (Fin 2) : ℂ)⁻¹ * X.trace) := by
    norm_num [Fintype.card_fin] <;> ring
  rw [depolApply_eq_eta_add_trace, hη, smul_smul, smul_smul, hScale]

/-- The quarter-noise channel dominates its replacement branch in complete positivity. -/
theorem depolLinear_quarter_cp_floor :
    HasKrausForm (depolLinear (1 / 4) - ((1 / 3 : ℝ) : ℂ) • krausLinear replacementKraus) := by
  rw [depolLinear_quarter_replacement, add_sub_cancel_right]
  let K : Qubit × Qubit → Matrix Qubit Qubit ℂ :=
    fun k => if k = (0, 0) then (Real.sqrt (2 / 3) : ℂ) • 1 else 0
  refine ⟨K, ?_⟩
  apply LinearMap.ext
  intro X
  change ((2 / 3 : ℝ) : ℂ) • X = ∑ k, K k * X * (K k)ᴴ
  rw [Finset.sum_eq_single (0, 0)]
  · simp only [K, ↓reduceIte, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : 0 ≤ (2 / 3 : ℝ))]
  · intro k _ hk
    simp [K, hk]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The all-replacement floor on n copies is 6⁻ⁿ times the identity, for every
density matrix on the full n-qubit space. -/
theorem depolTensor_quarter_state_floor {n : ℕ}
    {X : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ} (hX : IsDensityMatrix X) :
    (tensorLinear (fun _ => depolLinear (1 / 4)) X -
      (((1 / 6 : ℝ) ^ n : ℝ) : ℂ) • (1 : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ)).PosSemidef := by
  have h := tensorLinear_replacement_state_floor (fun _ => depolLinear (1 / 4))
      (by norm_num : 0 ≤ (1 / 3 : ℝ)) (fun _ => depolLinear_quarter_cp_floor) hX.1 hX.2
  norm_num [Fintype.card_fin] at h ⊢
  exact h

/-- The receiver output on n copies is bounded by (5/6)^n times the identity,
including for entangled inputs across the n uses. -/
theorem depolTensor_quarter_state_ceiling {n : ℕ}
    {X : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ} (hX : IsDensityMatrix X) :
    ((((5 / 6 : ℝ) ^ n : ℝ) : ℂ) • (1 : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ) -
      tensorLinear (fun _ => depolLinear (1 / 4)) X).PosSemidef := by
  classical
  let w : Bool → ℝ := fun b => if b then 2 / 3 else 1 / 3
  let z : Bool → ℝ := fun b => if b then 1 else 1 / 2
  let M : Bool → QubitMap := fun b => if b then LinearMap.id else krausLinear replacementKraus
  let W : (Fin n → Bool) → ℝ := fun f => ∏ i, w (f i)
  let Z : (Fin n → Bool) → ℝ := fun f => ∏ i, z (f i)
  let Φ (f : Fin n → Bool) := tensorLinear (fun i => M (f i))
  have hW (f : Fin n → Bool) : 0 ≤ W f := by
    exact Finset.prod_nonneg fun i _ => by cases f i <;> norm_num [w]
  have hZ (f : Fin n → Bool) :
      Z f = (1 / 2 : ℝ) ^ Fintype.card {i : Fin n // ¬f i = true} := by
    unfold Z
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => f i = true)]
    have hKeep (i : {i // f i = true}) : z (f i) = 1 := by simp [z, i.2]
    have hDrop (i : {i // ¬f i = true}) : z (f i) = 1 / 2 := by simp [z, i.2]
    simp [hKeep, hDrop]
  have hBound (f : Fin n → Bool) :
      ((Z f : ℂ) • (1 : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ) - Φ f X).PosSemidef := by
    rw [hZ]
    simpa [Φ, M, Fintype.card_fin, one_div] using tensorLinear_identity_replacement_ceiling f hX
  have hWeight : ∑ f, W f * Z f = (5 / 6 : ℝ) ^ n := by
    simp only [W, Z, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => w b * z b)]
    norm_num [Fintype.sum_bool, w, z] <;> rw [div_pow]
  have hSingle : depolLinear (1 / 4) = ∑ j, (w j : ℂ) • M j := by
    rw [depolLinear_quarter_replacement, Fintype.sum_bool]
    simp [w, M]
  have hMix : tensorLinear (n := n) (fun _ => depolLinear (1 / 4)) =
      ∑ f, (W f : ℂ) • Φ f := by
    rw [hSingle]
    simpa only [W, Φ, Complex.ofReal_prod] using
      tensorLinear_weighted_sum (n := n) M (fun j => (w j : ℂ))
  have hSum := Matrix.posSemidef_sum Finset.univ (fun f _ =>
    (hBound f).smul (Complex.zero_le_real.mpr (hW f)))
  simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Complex.ofReal_mul] at hSum
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hWeight] at hSum
  rw [hMix, LinearMap.sum_apply]
  simpa [LinearMap.smul_apply] using hSum

run_cmd do
  for result in #[``depolLinear_quarter_replacement, ``depolLinear_quarter_cp_floor,
      ``depolTensor_quarter_state_floor,
      ``depolTensor_quarter_state_ceiling] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
