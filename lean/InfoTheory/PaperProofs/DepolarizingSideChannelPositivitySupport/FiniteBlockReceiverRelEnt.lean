import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockReceiverMix
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockChannels
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.TraceNormTransport

/-! The relative-entropy estimate for the perturbed receiver. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix BigOperators ComplexOrder MatrixOrder

variable {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] {n : ℕ}

/-- The reference branch retains its relative entropy. On every other branch,
the receiver floor and trace-norm contraction bound its contribution. -/
theorem finite_block_receiver_relEnt_mix
    (N M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hN : HasKrausForm N) (hM : HasKrausForm M)
    (hNtp : ∀ Y, (N Y).trace = Y.trace) (hMtp : ∀ Y, (M Y).trace = Y.trace)
    {β : ℝ} (hβ : 0 < β)
    (hFloor : HasKrausForm (N - (β : ℂ) • krausLinear replacementKraus))
    (he : relativeChoiNorm N M ≤ 1 / 2)
    {ρ σ : Matrix (Fin n → A) (Fin n → A) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    let e := relativeChoiNorm N M
    let μ₀ := (β / (2 * (Fintype.card B : ℝ))) ^ n
    let a := (1 - 2 * e) ^ n
    relEntNat (tensorLinear (fun _ => M) ρ) (tensorLinear (fun _ => M) σ) ≤
      a * relEntNat (tensorLinear (fun _ => N) ρ) (tensorLinear (fun _ => N) σ) +
        ((1 - a) / (2 * μ₀)) * traceNorm (ρ - σ) ^ 2 := by
  classical
  let μ₀ := (β / (2 * (Fintype.card B : ℝ))) ^ n
  let f₀ : Fin n → Bool := fun _ => true
  obtain ⟨W, Φ, hW, hWsum, hW₀, hRef, hProduct, hΦ, hΦtp, hFloorΦ⟩ :=
    finite_block_receiver_branches (n := n) N M hN hM hNtp hMtp hβ hFloor he
  have hCard : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  have hμ₀ : 0 < μ₀ := by unfold μ₀; positivity
  have hPositive (f : Fin n → Bool) {Y : Matrix (Fin n → A) (Fin n → A) ℂ}
      (hY : Y.PosSemidef) : (Φ f Y).PosSemidef := by
    obtain ⟨K, hK⟩ := hΦ f
    rw [hK]
    exact krausLinear_posSemidef K hY
  let c := (1 / (2 * μ₀)) * traceNorm (ρ - σ) ^ 2
  let d (f : Fin n → Bool) := relEntNat (Φ f ρ) (Φ f σ)
  have hFloorρ (f : Fin n → Bool) :=
    scalar_floor_strictlyPos_and_eigenvalues hμ₀ (hFloorΦ f ρ hρ)
  have hFloorσ (f : Fin n → Bool) :=
    scalar_floor_strictlyPos_and_eigenvalues hμ₀ (hFloorΦ f σ hσ)
  have hBound (f : Fin n → Bool) : d f ≤ c := by
    obtain ⟨hρ₁, hρmin⟩ := hFloorρ f
    obtain ⟨hσ₁, hσmin⟩ := hFloorσ f
    have hNorm : traceNorm (Φ f ρ - Φ f σ) ≤ traceNorm (ρ - σ) := by
      simpa only [map_sub, one_mul] using traceNorm_positive_map_le (Φ f) 1
        (hPositive f) (fun {P} _ => by rw [hΦtp]; simp) (hρ.1.isHermitian.sub hσ.1.isHermitian)
    have hSq := pow_le_pow_left₀ (traceNorm_nonneg _) hNorm 2
    exact (relEntNat_floor_bound hμ₀ hρ₁ hσ₁ ((hΦtp f ρ).trans hρ.2)
      ((hΦtp f σ).trans hσ.2) hσmin hρmin).trans
      (mul_le_mul_of_nonneg_left hSq (by positivity))
  have hSupport (f : Fin n → Bool) : suppIncluded (Φ f ρ) (Φ f σ) :=
    suppIncluded_of_isStrictlyPos _ (hFloorσ f).choose
  have hMix := relEntNat_convex_sum W (fun f => Φ f ρ) (fun f => Φ f σ)
    hW (fun f => hPositive f hρ.1) (fun f => hPositive f hσ.1) hSupport
  have hOthers : (∑ f ∈ Finset.univ.erase f₀, W f * d f) ≤ (1 - W f₀) * c := by
    have hMass : (∑ f ∈ Finset.univ.erase f₀, W f) = 1 - W f₀ := by
      have h := Finset.sum_erase_add Finset.univ W (Finset.mem_univ f₀)
      rw [hWsum] at h
      linarith
    calc
      _ ≤ ∑ f ∈ Finset.univ.erase f₀, W f * c :=
        Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hBound f) (hW f)
      _ = _ := by rw [← Finset.sum_mul, hMass]
  have hSum : (∑ f, W f * d f) ≤ W f₀ * d f₀ + (1 - W f₀) * c := by
    rw [← Finset.sum_erase_add Finset.univ (fun f => W f * d f) (Finset.mem_univ f₀)]
    linarith only [hOthers]
  have h := hMix.trans hSum
  dsimp [d, c] at h
  rw [hW₀, hRef] at h
  dsimp only
  rw [hProduct]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  convert h using 1 <;> ring

run_cmd do
  let result := ``finite_block_receiver_relEnt_mix
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
