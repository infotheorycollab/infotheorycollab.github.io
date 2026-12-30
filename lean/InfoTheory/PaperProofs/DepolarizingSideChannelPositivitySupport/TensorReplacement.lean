import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.TensorCpOrder
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ReplacementChannel
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.KrausFlag

/-! The maximally mixed replacement floor on the full tensor input space. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix BigOperators ComplexOrder

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma replacement_matrixUnit (a a' : A) (r s : B) :
    krausLinear (replacementKraus (A := A) (B := B)) (Matrix.single a a' 1) r s =
      if a = a' ∧ r = s then (Fintype.card B : ℂ)⁻¹ else 0 := by
  rw [replacementKraus_receiver]
  by_cases ha : a = a' <;> by_cases hr : r = s <;>
    simp [ha, hr, Matrix.one_apply, Matrix.trace_single_eq_of_ne, Matrix.smul_apply, smul_eq_mul]

private lemma tensor_card_inv (n : ℕ) :
    ((Fintype.card (Fin n → B) : ℂ)⁻¹) = ((Fintype.card B : ℂ)⁻¹) ^ n := by
  simp [Fintype.card_fun, inv_pow]

/-- The product of single-coordinate replacement channels is the replacement
channel on the entire word space, including on entangled inputs. -/
theorem tensorLinear_replacement_eq_replacement (n : ℕ) :
    tensorLinear (n := n) (fun _ => krausLinear (replacementKraus (A := A) (B := B))) =
      krausLinear (replacementKraus (A := Fin n → A) (B := Fin n → B)) := by
  apply LinearMap.ext
  intro X
  ext r s
  rw [tensorLinear_apply, replacementKraus_receiver, tensor_card_inv]
  have hprod (a a' : Fin n → A) :
      (∏ i, krausLinear replacementKraus (Matrix.single (a i) (a' i) 1) (r i) (s i)) =
        if a = a' ∧ r = s then ((Fintype.card B : ℂ)⁻¹) ^ n else 0 := by
    simp only [replacement_matrixUnit]
    by_cases ha : a = a'
    · by_cases hr : r = s
      · subst a'; subst s; simp
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hr
        rw [if_neg (fun h => hr h.2), Finset.prod_eq_zero (Finset.mem_univ i)]
        simp [hi]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
      rw [if_neg (fun h => ha h.1), Finset.prod_eq_zero (Finset.mem_univ i)]
      simp [hi]
  simp only [hprod, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : r = s
  · subst s
    simp only [and_true, ↓reduceIte, mul_one]
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ a, X a a * ((Fintype.card B : ℂ)⁻¹) ^ n := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hab
          simp [Ne.symm hab]
        · exact fun h => (h (Finset.mem_univ a)).elim
      _ = _ := by
        rw [← Finset.sum_mul]
        simp [Matrix.trace, Matrix.diag, mul_comm]
  · simp [h]

/-- A scaled product replacement sends every trace-one input to its exact
normalized scalar identity. -/
theorem tensorLinear_scaled_replacement_trace_one {n : ℕ} {X : Matrix (Fin n → A) (Fin n → A) ℂ}
    (hX : X.trace = 1) (c : ℝ) :
    ((((c ^ n : ℝ) : ℂ) • tensorLinear (fun _ =>
      krausLinear (replacementKraus (A := A) (B := B)))) X) =
      (((c / (Fintype.card B : ℝ)) ^ n : ℝ) : ℂ) • (1 : Matrix (Fin n → B) (Fin n → B) ℂ) := by
  rw [tensorLinear_replacement_eq_replacement, LinearMap.smul_apply, replacementKraus_receiver,
    hX, mul_one, smul_smul, tensor_card_inv]
  congr 1
  push_cast
  rw [div_eq_mul_inv, mul_pow]

/-- The completely positive comparison at every coordinate yields the
faithful receiver floor βⁿ/d_Bⁿ after the tensor channel. -/
theorem tensorLinear_replacement_state_floor [Nonempty A] {n : ℕ}
    (Φ : Fin n → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (hΦ : ∀ i, HasKrausForm (Φ i - (β : ℂ) • krausLinear replacementKraus))
    {X : Matrix (Fin n → A) (Fin n → A) ℂ} (hX : X.PosSemidef) (hXtr : X.trace = 1) :
    (tensorLinear Φ X -
      (((β / (Fintype.card B : ℝ)) ^ n : ℝ) : ℂ) • (1 : Matrix (Fin n → B) (Fin n → B) ℂ)).PosSemidef := by
  obtain ⟨K, hK⟩ := tensorLinear_cp_lower Φ (krausLinear replacementKraus)
    ⟨replacementKraus, rfl⟩ hβ hΦ
  have hPos := krausLinear_posSemidef K hX
  rw [← hK, LinearMap.sub_apply, tensorLinear_scaled_replacement_trace_one hXtr] at hPos
  exact hPos

/-- The replacement upper comparison gives the matching scalar ceiling on every state. -/
theorem tensorLinear_replacement_state_ceiling [Nonempty A] {n : ℕ}
    (Φ : Fin n → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΦ : ∀ i, HasKrausForm (Φ i)) (κ : ℝ)
    (hT : ∀ i, HasKrausForm ((κ : ℂ) • krausLinear replacementKraus - Φ i))
    {X : Matrix (Fin n → A) (Fin n → A) ℂ} (hX : X.PosSemidef) (hXtr : X.trace = 1) :
    ((((κ / (Fintype.card B : ℝ)) ^ n : ℝ) : ℂ) • (1 : Matrix (Fin n → B) (Fin n → B) ℂ) -
      tensorLinear Φ X).PosSemidef := by
  obtain ⟨K, hK⟩ := tensorLinear_cp_upper Φ hΦ (krausLinear replacementKraus) κ hT
  have hPos := krausLinear_posSemidef K hX
  rw [← hK, LinearMap.sub_apply, tensorLinear_scaled_replacement_trace_one hXtr] at hPos
  exact hPos

run_cmd do
  for result in #[``tensorLinear_replacement_eq_replacement, ``tensorLinear_scaled_replacement_trace_one,
      ``tensorLinear_replacement_state_floor, ``tensorLinear_replacement_state_ceiling] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
