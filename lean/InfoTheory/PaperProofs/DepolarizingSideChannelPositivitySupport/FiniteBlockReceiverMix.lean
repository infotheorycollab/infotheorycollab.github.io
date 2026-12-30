import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.TensorReplacement
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.MixtureInformation
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ChoiZeroDistance

/-! The actual n-copy receiver Holevo estimate in Theorem 5(1b). -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A B X : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype X] {n : ℕ}

private lemma replacement_half_floor
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (hN : HasKrausForm (N - (β : ℂ) • krausLinear replacementKraus)) :
    HasKrausForm (N - ((β / 2 : ℝ) : ℂ) • krausLinear replacementKraus) := by
  let T := krausLinear (replacementKraus (A := A) (B := B))
  have hT : HasKrausForm T := ⟨replacementKraus, rfl⟩
  have h := (normalizedChoi_posSemidef_iff _).2 hN
  rw [normalizedChoi_sub_smul] at h
  apply (normalizedChoi_posSemidef_iff _).1
  rw [normalizedChoi_sub_smul]
  have hSl := ((normalizedChoi_posSemidef_iff _).2 hT).smul (show 0 ≤ β / 2 by positivity)
  have heq : normalizedChoi N - (β / 2) • normalizedChoi T =
      (normalizedChoi N - β • normalizedChoi T) + (β / 2) • normalizedChoi T := by
    have hs : β • normalizedChoi T =
        (β / 2) • normalizedChoi T + (β / 2) • normalizedChoi T := by
      rw [← add_smul]
      congr 1
      ring
    rw [hs]
    abel
  rw [heq]
  exact h.add hSl

/-- The receiver splits into trace-preserving product branches with a common
positive floor. The all-reference branch has exactly the stated probability. -/
theorem finite_block_receiver_branches
    (N M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hN : HasKrausForm N) (hM : HasKrausForm M)
    (hNtp : ∀ Y, (N Y).trace = Y.trace) (hMtp : ∀ Y, (M Y).trace = Y.trace)
    {β : ℝ} (hβ : 0 < β)
    (hFloor : HasKrausForm (N - (β : ℂ) • krausLinear replacementKraus))
    (he : relativeChoiNorm N M ≤ 1 / 2) :
    let e := relativeChoiNorm N M
    let f₀ : Fin n → Bool := fun _ => true
    let μ := (β / (2 * (Fintype.card B : ℝ))) ^ n
    ∃ (W : (Fin n → Bool) → ℝ)
      (Φ : (Fin n → Bool) → (Matrix (Fin n → A) (Fin n → A) ℂ →ₗ[ℂ]
        Matrix (Fin n → B) (Fin n → B) ℂ)),
      (∀ f, 0 ≤ W f) ∧ (∑ f, W f) = 1 ∧
      W f₀ = (1 - 2 * e) ^ n ∧ Φ f₀ = tensorLinear (fun _ => N) ∧
      tensorLinear (fun _ => M) = ∑ f, (W f : ℂ) • Φ f ∧
      (∀ f, HasKrausForm (Φ f)) ∧ (∀ f Y, (Φ f Y).trace = Y.trace) ∧
      ∀ f Y, IsDensityMatrix Y →
        (Φ f Y - (μ : ℂ) • (1 : Matrix (Fin n → B) (Fin n → B) ℂ)).PosSemidef := by
  let e := relativeChoiNorm N M
  let f₀ : Fin n → Bool := fun _ => true
  have hCN := normalizedChoi_posDef_of_replacement_floor N hβ hFloor
  have hCM := (normalizedChoi_posSemidef_iff _).2 hM
  have he0 : 0 ≤ e := by unfold e relativeChoiNorm; exact norm_nonneg _
  have hNhalf := replacement_half_floor N hβ.le hFloor
  obtain ⟨V, hMix, hV, hVtp, hVfloor⟩ :
      ∃ V : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
        M = ((1 - 2 * e : ℝ) : ℂ) • N + ((2 * e : ℝ) : ℂ) • V ∧
        HasKrausForm V ∧ (∀ Y, (V Y).trace = Y.trace) ∧
        HasKrausForm (V - ((β / 2 : ℝ) : ℂ) • krausLinear replacementKraus) := by
    rcases eq_or_lt_of_le he0 with hzero | hpos
    · have hEq := eq_of_zero_relativeChoiNorm N M hCN hCM hNtp hMtp hzero.symm
      refine ⟨N, ?_, hN, hNtp, hNhalf⟩
      simp [← hzero, hEq]
    · obtain ⟨V, hMix, hV, hVtp, hVhalf⟩ :=
        choi_perturbation_mixture N M hCN hCM hNtp hMtp hpos
      refine ⟨V, hMix, hV, hVtp, ?_⟩
      convert krausForm_cp_lower_trans (by norm_num : 0 ≤ (1 / 2 : ℝ)) hVhalf hFloor using 1
      congr 2
      ring
  let w : Bool → ℝ := fun b => if b then 1 - 2 * e else 2 * e
  let F : Bool → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := fun b => if b then N else V
  let W : (Fin n → Bool) → ℝ := fun f => ∏ i, w (f i)
  let Φ (f : Fin n → Bool) := tensorLinear (fun i => F (f i))
  have hw (b : Bool) : 0 ≤ w b := by cases b <;> simp [w] <;> linarith
  have hF (b : Bool) : HasKrausForm (F b) := by cases b <;> simp [F, hN, hV]
  have hFtp (b : Bool) (Y : Matrix A A ℂ) : (F b Y).trace = Y.trace := by
    cases b <;> simp [F, hNtp, hVtp]
  have hFloorF (b : Bool) :
      HasKrausForm (F b - ((β / 2 : ℝ) : ℂ) • krausLinear replacementKraus) := by
    cases b
    · simpa [F] using hVfloor
    · simpa [F] using hNhalf
  have hSingle : M = ∑ b, (w b : ℂ) • F b := by
    rw [Fintype.sum_bool]
    simpa [w, F, add_comm] using hMix
  have hProduct : tensorLinear (n := n) (fun _ => M) = ∑ f, (W f : ℂ) • Φ f := by
    rw [hSingle]
    simpa only [W, Φ, Complex.ofReal_prod] using
      tensorLinear_weighted_sum (n := n) F (fun b => (w b : ℂ))
  refine ⟨W, Φ, fun f => Finset.prod_nonneg fun i _ => hw (f i),
    (binaryTensorBranchMass n (2 * e)).2, (binaryTensorBranchMass n (2 * e)).1,
    by simp [Φ, f₀, F], hProduct,
    fun f => tensorLinear_hasKrausForm _ (fun i => hF (f i)),
    fun f Y => tensorLinear_trace_preserving _ (fun i => hFtp (f i)) Y, ?_⟩
  intro f Y hY
  simpa only [Φ, div_div] using
    tensorLinear_replacement_state_floor (fun i => F (f i)) (by positivity : 0 ≤ β / 2)
      (fun i => hFloorF (f i)) hY.1 hY.2

/-- The receiver's Holevo information after n copies of the perturbed channel
is bounded by the all-reference branch and the defect of the chosen
ensemble member. The estimate applies to arbitrary n-copy density inputs. -/
theorem finite_block_receiver_holevo_mix
    (N M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hN : HasKrausForm N) (hM : HasKrausForm M)
    (hNtp : ∀ Y, (N Y).trace = Y.trace) (hMtp : ∀ Y, (M Y).trace = Y.trace)
    {β : ℝ} (hβ : 0 < β)
    (hFloor : HasKrausForm (N - (β : ℂ) • krausLinear replacementKraus))
    (he : relativeChoiNorm N M ≤ 1 / 2)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (ρ : X → Matrix (Fin n → A) (Fin n → A) ℂ) (hρ : ∀ x, IsDensityMatrix (ρ x)) (m : X) :
    let e := relativeChoiNorm N M
    holevoNat p (fun x => tensorLinear (fun _ => M) (ρ x)) ≤
      (1 - 2 * e) ^ n * holevoNat p (fun x => tensorLinear (fun _ => N) (ρ x)) +
        (1 - (1 - 2 * e) ^ n) * (1 - p m) * (n : ℝ) *
          Real.log (2 * (Fintype.card B : ℝ) / β) := by
  let e := relativeChoiNorm N M
  let μ := (β / (2 * (Fintype.card B : ℝ))) ^ n
  let f₀ : Fin n → Bool := fun _ => true
  obtain ⟨W, Φ, hW, hWsum, hW₀, hRef, hProduct, hΦ, hΦtp, hFloorΦ⟩ :=
    finite_block_receiver_branches (n := n) N M hN hM hNtp hMtp hβ hFloor he
  have hρOut (f : Fin n → Bool) (x : X) : IsDensityMatrix (Φ f (ρ x)) := by
    obtain ⟨K, hK⟩ := hΦ f
    refine ⟨?_, (hΦtp f (ρ x)).trans (hρ x).2⟩
    rw [hK]
    exact krausLinear_posSemidef K (hρ x).1
  have hCard : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  have hμ : 0 < μ := by unfold μ; positivity
  have hLog : Real.log (1 / μ) = (n : ℝ) * Real.log (2 * (Fintype.card B : ℝ) / β) := by
    dsimp [μ]
    rw [one_div, ← inv_pow, inv_div, Real.log_pow]
  dsimp only
  rw [hProduct]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  have h := holevoNat_mixture_reference_bound p W (fun f x => Φ f (ρ x)) hp hp1 hW hWsum
    hρOut f₀ m hμ (fun f _ => hFloorΦ f (ρ m) (hρ m))
  rw [hW₀, hRef, hLog] at h
  simpa only [mul_assoc] using h

run_cmd do
  for result in #[``finite_block_receiver_branches, ``finite_block_receiver_holevo_mix] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
