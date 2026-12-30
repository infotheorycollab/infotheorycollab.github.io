import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarHalfPrefixMass
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarSeparationReduction

/-! The printed conditional non-systematic lower bound. -/

open Matrix Filter MeasureTheory
open scoped BigOperators Kronecker Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Irreducible spectralQuadratic) := ⟨spectralQuadratic_irreducible⟩

/-- The cited batch assumption over F₄, stated in terms of realized circuits. -/
def PolarFieldFourBatchLower (c : ℝ) : Prop :=
  ∀ (B : Matrix Bool Bool SpectralFieldFour), IsUnit B → (∀ a b, B a b ≠ 0) →
    ∀ k t n : ℕ, 1 ≤ k → 1 ≤ t → HasFieldLinearCircuit (fun x =>
      ((1 : Matrix (Fin k) (Fin k) SpectralFieldFour) ⊗ₖ binaryWordPower B t) *ᵥ x) n →
      c * (k : ℝ) * 2 ^ t * Real.sqrt t ≤ n

private theorem fieldBatch_reindex {J : Type*} [Fintype J] [DecidableEq J]
    (B : Matrix Bool Bool SpectralFieldFour) (t n : ℕ) (e : Fin (Fintype.card J) ≃ J)
    (h : HasFieldLinearCircuit (fun x =>
      ((1 : Matrix J J SpectralFieldFour) ⊗ₖ binaryWordPower B t) *ᵥ x) n) :
    HasFieldLinearCircuit (fun x =>
      ((1 : Matrix (Fin (Fintype.card J)) (Fin (Fintype.card J)) SpectralFieldFour) ⊗ₖ binaryWordPower B t) *ᵥ x) n := by
  let e' := e.prodCongr (Equiv.refl (Word t))
  have hRelabel := h.reindex e' e'
  convert hRelabel using 1
  funext x j
  simp only [Matrix.mulVec, dotProduct]
  rw [← e'.sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  rcases j with ⟨j₁, j₂⟩
  rcases k with ⟨k₁, k₂⟩
  simp [e', Matrix.one_apply, e.injective.eq_iff]

/-- A positive mass of good prefixes at half depth converts the finite
    dense-batch bound into the printed Ω(N √log₂ N) separation. -/
theorem mixturePolar_nonSystematic_lower (μ : ProbabilityMeasure OverlapLabel)
    (hI : mixtureCapacity μ ∈ Set.Ioo (0 : ℝ) 1) (f : ℕ → ℝ) {β c : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1 / 4) (hc : 0 < c) (hBatch : PolarFieldFourBatchLower c)
    (hf : ∀ᶠ m in atTop, 1 ≤ f m ∧ f m ≤ (2 : ℝ) ^ (β * (m : ℝ)))
    (hUp : ∀ (m : ℕ) (x y : Word m), x ≤ y →
      mixtureThresholdInformation μ (f m) x → mixtureThresholdInformation μ (f m) y) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      let p : Word m → Prop := mixtureThresholdInformation μ (f m)
      letI : DecidablePred p := Classical.decPred p
      C * 2 ^ m * Real.sqrt m ≤
        (xorGateComplexity (fun x => polarGenerator p *ᵥ x) : ℝ) := by
  classical
  let I := mixtureCapacity μ
  let U : InteriorBms := ⟨μ, interiorBms_of_capacity hI⟩
  refine ⟨c * I / 8, div_pos (mul_pos hc hI.1) (by norm_num), ?_⟩
  filter_upwards [mixturePurePrefix_halfDepth_eventually U f hβ hβ₁ hf,
    eventually_ge_atTop (2 : ℕ)] with m hMass hm
  let t := m / 2
  let s := m - t
  have hSum : s + t = m := by dsimp [s, t]; omega
  have ht : 1 ≤ t := by dsimp [t]; omega
  let p : Word (s + t) → Prop := mixtureThresholdInformation μ (f m)
  let J := {w : Word s // goodPrefix (t := t) p w}
  have hPure : I / 2 ≤ purePrefixFraction (s := s) (t := t) p := hMass
  have hCard : 1 ≤ Fintype.card J := by
    by_contra! h
    have hz : Fintype.card J = 0 := by omega
    have hPos : 0 < purePrefixFraction (s := s) (t := t) p :=
      (div_pos hI.1 (by norm_num)).trans_le hPure
    simp [purePrefixFraction, Nat.card_eq_fintype_card, J, hz] at hPos
  have hUp' {m' : ℕ} (hm' : m' = m) (x y : Word m') (hxy : x ≤ y)
      (hx : mixtureThresholdInformation μ (f m) x) : mixtureThresholdInformation μ (f m) y := by
    subst m'
    exact hUp m x y hxy hx
  have hFinite := polarNonSystematic_denseBatch_lower p c (hUp' hSum) ?_
  · have hSqrt : Real.sqrt (m : ℝ) / 2 ≤ Real.sqrt (t : ℝ) := by
      have h₁ : (m : ℝ) ≤ 4 * (t : ℝ) := by
        exact_mod_cast (show m ≤ 4 * t by dsimp [t]; omega)
      have h₂ := Real.sqrt_le_sqrt h₁
      have hTwo : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hTwo] at h₂
      linarith only [h₂]
    have hLower : (c * I / 8) * 2 ^ (s + t) * Real.sqrt m ≤
        (c / 2) * purePrefixFraction (s := s) (t := t) p * 2 ^ (s + t) * Real.sqrt t := by
      have hI₀ : (0 : ℝ) ≤ I / 2 := div_nonneg hI.1.le (by norm_num)
      have hMul := mul_le_mul hPure hSqrt (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) (hI₀.trans hPure)
      have h := mul_le_mul_of_nonneg_left hMul (show 0 ≤ (c / 2) * 2 ^ (s + t) by positivity)
      convert h using 1 <;> ring
    have hResult := hLower.trans hFinite
    have hTransport {l : ℕ} (hl : l = m) :
        (c * I / 8) * 2 ^ l * Real.sqrt m ≤ (xorGateComplexity (fun x => polarGenerator
          (mixtureThresholdInformation μ (f m) : Word l → Prop) *ᵥ x) : ℝ) →
        (c * I / 8) * 2 ^ m * Real.sqrt m ≤ (xorGateComplexity (fun x => polarGenerator
          (mixtureThresholdInformation μ (f m) : Word m → Prop) *ᵥ x) : ℝ) := by
      subst l
      exact id
    exact hTransport hSum hResult
  · intro n hCircuit
    have h' := fieldBatch_reindex polarSeparationDense t n (Fintype.equivFin J).symm hCircuit
    simpa only [Nat.card_eq_fintype_card] using
      hBatch polarSeparationDense polarSeparationDense_properties.2 polarSeparationDense_properties.1
        (Fintype.card J) t n hCard ht h'

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
