import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.TensorKraus

/-! Completely positive order for the tensor branches on the full input space. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix BigOperators ComplexOrder MatrixOrder

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private lemma normalizedChoi_apply_entry (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (u v : A × B) :
    normalizedChoi Φ u v =
      (Fintype.card A : ℝ)⁻¹ • Φ (Matrix.single u.1 v.1 1) u.2 v.2 :=
  rfl

private lemma krausForm_nonneg_smul [Nonempty A] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : HasKrausForm Φ) {c : ℝ} (hc : 0 ≤ c) : HasKrausForm ((c : ℂ) • Φ) := by
  have h := ((normalizedChoi_posSemidef_iff _).2 hΦ).smul hc
  apply (normalizedChoi_posSemidef_iff _).1
  convert h using 1
  ext u v
  simp only [normalizedChoi_apply_entry, LinearMap.smul_apply, Matrix.smul_apply,
    Complex.real_smul, smul_eq_mul]
  ring

private lemma krausForm_sum [Nonempty A] {L : Type*} (terms : L → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (s : Finset L) (h : ∀ l ∈ s, HasKrausForm (terms l)) :
    HasKrausForm (∑ l ∈ s, terms l) := by
  apply (normalizedChoi_posSemidef_iff _).1
  have hsum : normalizedChoi (∑ l ∈ s, terms l) = ∑ l ∈ s, normalizedChoi (terms l) := by
    ext u v
    simp only [normalizedChoi_apply_entry, LinearMap.sum_apply, Matrix.sum_apply, Finset.smul_sum]
  rw [hsum]
  exact Matrix.posSemidef_sum s fun l hl => (normalizedChoi_posSemidef_iff _).2 (h l hl)

variable {n : ℕ}

private lemma tensorLinear_sum_each {L : Type*} [Fintype L]
    (channels : Fin n → L → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    tensorLinear (fun i => ∑ l, channels i l) =
      ∑ f : Fin n → L, tensorLinear (fun i => channels i (f i)) := by
  apply LinearMap.ext
  intro X
  ext r s
  simp only [LinearMap.sum_apply, Matrix.sum_apply, tensorLinear_apply]
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  exact Finset.sum_comm

private lemma tensorLinear_smul_const (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (c : ℂ) :
    tensorLinear (n := n) (fun _ => c • Φ) = c ^ n • tensorLinear (fun _ => Φ) := by
  apply LinearMap.ext
  intro X
  ext r s
  simp only [tensorLinear_apply, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Fin.prod_const, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- Tensor products preserve completely positive order on the full input space. -/
theorem tensorLinear_cp_mono [Nonempty A] {Φ Ψ : Fin n → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : ∀ i, HasKrausForm (Φ i)) (hΨ : ∀ i, HasKrausForm (Ψ i - Φ i)) :
    HasKrausForm (tensorLinear Ψ - tensorLinear Φ) := by
  classical
  let channels (i : Fin n) (j : Bool) :=
    if j then Φ i else Ψ i - Φ i
  have hsum (i : Fin n) : (∑ j, channels i j) = Ψ i := by
    simp [channels, Fintype.sum_bool]
  have hchannels (i : Fin n) (j : Bool) : HasKrausForm (channels i j) := by
    cases j with
    | false => simpa [channels] using hΨ i
    | true => simpa [channels] using hΦ i
  let branch (f : Fin n → Bool) := tensorLinear (fun i => channels i (f i))
  let reference : Fin n → Bool := fun _ => true
  have href : branch reference = tensorLinear Φ := by simp [branch, reference, channels]
  have hTensor : tensorLinear Ψ = ∑ f, branch f := by
    simpa only [branch, hsum] using tensorLinear_sum_each channels
  have hErase : (∑ f ∈ Finset.univ.erase reference, branch f) + branch reference = ∑ f, branch f :=
    Finset.sum_erase_add _ _ (Finset.mem_univ reference)
  rw [← href, hTensor, ← hErase, add_sub_cancel_right]
  exact krausForm_sum branch _ fun f _ => tensorLinear_hasKrausForm _ fun i => hchannels i (f i)

/-- A uniform single-coordinate floor gives the corresponding product floor. -/
theorem tensorLinear_cp_lower [Nonempty A] (Φ : Fin n → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hT : HasKrausForm T)
    {c : ℝ} (hc : 0 ≤ c) (hΦ : ∀ i, HasKrausForm (Φ i - (c : ℂ) • T)) :
    HasKrausForm (tensorLinear Φ - ((c ^ n : ℝ) : ℂ) • tensorLinear (fun _ => T)) := by
  simpa only [tensorLinear_smul_const, Complex.ofReal_pow] using
    tensorLinear_cp_mono (fun _ => krausForm_nonneg_smul hT hc) hΦ

/-- A uniform single-coordinate upper comparison gives the product upper comparison. -/
theorem tensorLinear_cp_upper [Nonempty A] (Φ : Fin n → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hΦ : ∀ i, HasKrausForm (Φ i)) (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (c : ℝ)
    (hT : ∀ i, HasKrausForm ((c : ℂ) • T - Φ i)) :
    HasKrausForm (((c ^ n : ℝ) : ℂ) • tensorLinear (fun _ => T) - tensorLinear Φ) := by
  simpa only [tensorLinear_smul_const, Complex.ofReal_pow] using tensorLinear_cp_mono hΦ hT

/-- Two scaled one-coordinate completely positive comparisons compose. -/
theorem krausForm_cp_lower_trans [Nonempty A]
    {M N T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hMN : HasKrausForm (M - (a : ℂ) • N)) (hNT : HasKrausForm (N - (b : ℂ) • T)) :
    HasKrausForm (M - ((a * b : ℝ) : ℂ) • T) := by
  let terms (i : Bool) := if i then M - (a : ℂ) • N else (a : ℂ) • (N - (b : ℂ) • T)
  have hsum := krausForm_sum terms Finset.univ (by
    intro i _
    cases i <;> simp [terms, hMN, krausForm_nonneg_smul hNT ha])
  have heq : (∑ i, terms i) = M - ((a * b : ℝ) : ℂ) • T := by
    apply LinearMap.ext
    intro X
    ext i j
    simp [terms, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul] <;> ring
  rwa [heq] at hsum

run_cmd do
  for result in #[``tensorLinear_cp_mono, ``tensorLinear_cp_lower, ``tensorLinear_cp_upper,
      ``krausForm_cp_lower_trans] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
