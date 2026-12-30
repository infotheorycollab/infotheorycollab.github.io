import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.SchemeDistortion
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.LawEntropy
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.MaxEnt

/-!
# Rates of the scalar modulo scheme

At any offsets, with `J = U₁ - U₂` (the decoder only needs `J`):
`H(U₁, U₂) ≤ log₂ M + H(J)`, `H(U₂ | U₁) ≤ H(J)`, `H(U₁ | U₂) ≤ H(J)`, and
`H(J) ≤ ½ log₂(2πe((√V/δ + 1)² + 1/12))` whenever `E[T²] ≤ V`.
-/

open MeasureTheory Real

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

variable {M : ℕ} [NeZero M]

/-- Grid point decoded from the index difference `j`. -/
def gridPt (M : ℕ) (δ θ : ℝ) (j : ZMod M) : ℝ := wrap (M * δ) (δ * (j.val : ℝ) - θ)

lemma decode_eq_gridPt (δ θ : ℝ) (i j : ZMod M) : decode M δ θ i j = gridPt M δ θ (i - j) := rfl

/-- Distinct grid points are at least `δ` apart. -/
lemma gridPt_sep {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) {j j' : ZMod M} (hjj : j ≠ j') :
    δ ≤ |gridPt M δ θ j - gridPt M δ θ j'| := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  unfold gridPt wrap
  set n := ⌊(δ * (j.val : ℝ) - θ) / (M * δ) + 1 / 2⌋
  set n' := ⌊(δ * (j'.val : ℝ) - θ) / (M * δ) + 1 / 2⌋
  set m : ℤ := ((j.val : ℤ) - j'.val) - M * (n - n') with hm
  have hdiff : (δ * (j.val : ℝ) - θ - M * δ * n) - (δ * (j'.val : ℝ) - θ - M * δ * n') =
      δ * (m : ℝ) := by rw [hm]; push_cast; ring
  rw [hdiff, abs_mul, abs_of_pos hδ]
  have hm0 : m ≠ 0 := by
    intro h0
    apply hjj
    have hlt : j.val < M := ZMod.val_lt j
    have hlt' : j'.val < M := ZMod.val_lt j'
    have hdvd : (M : ℤ) ∣ ((j.val : ℤ) - j'.val) := ⟨n - n', by rw [hm] at h0; linarith⟩
    have : (j.val : ℤ) = j'.val := by
      rcases hdvd with ⟨k, hk⟩
      have hk1 : -(M : ℤ) < M * k := by rw [← hk]; push_cast; omega
      have hk2 : (M : ℤ) * k < M := by rw [← hk]; push_cast; omega
      have hMpos : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
      have : k = 0 := by
        rcases lt_trichotomy k 0 with h | h | h
        · nlinarith
        · exact h
        · nlinarith
      rw [this, mul_zero] at hk; linarith
    exact ZMod.val_injective M (by exact_mod_cast this)
  have : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
  nlinarith

/-- Measurability of the fibres of the quantizer index. -/
lemma measurableSet_qidx_fibre (δ : ℝ) (f : ℝ × ℝ → ℝ) (hf : Measurable f) (i : ZMod M) :
    MeasurableSet {ω | qidx M δ (f ω) = i} := by
  have : {ω | qidx M δ (f ω) = i} =
      (fun ω => ⌊f ω / δ⌋) ⁻¹' {n : ℤ | ((n : ℤ) : ZMod M) = i} := by
    ext ω; simp [qidx]
  rw [this]
  exact (Int.measurable_floor.comp (hf.div_const δ)) (MeasurableSet.of_discrete)

/-- The index pair `(U₁, U₂)` at offsets `θ`. -/
def idxPair (M : ℕ) (δ c : ℝ) (θ : ℝ × ℝ) (ω : ℝ × ℝ) : ZMod M × ZMod M :=
  (qidx M δ (ω.1 + θ.1), qidx M δ (c * ω.2 + θ.2))

lemma idxPair_fibres (δ c : ℝ) (θ : ℝ × ℝ) :
    ∀ x, MeasurableSet (idxPair M δ c θ ⁻¹' {x}) := by
  intro x
  have : idxPair M δ c θ ⁻¹' {x} = {ω | qidx M δ (ω.1 + θ.1) = x.1} ∩
      {ω | qidx M δ (c * ω.2 + θ.2) = x.2} := by
    ext ω; simp [idxPair, Prod.ext_iff]
  rw [this]
  exact (measurableSet_qidx_fibre δ _ (by fun_prop) _).inter
    (measurableSet_qidx_fibre δ _ (by fun_prop) _)

lemma shannonEntropy_lawOf_congr {Ω γ : Type*} [MeasurableSpace Ω] [Fintype γ]
    (P : Measure Ω) [IsProbabilityMeasure P] {F G : Ω → γ} (h : F = G)
    (hF : ∀ x, MeasurableSet (F ⁻¹' {x})) (hG : ∀ x, MeasurableSet (G ⁻¹' {x})) :
    shannonEntropy (lawOf P F hF) = shannonEntropy (lawOf P G hG) := by
  subst h; rfl

lemma shannonEntropy_fst_lawOf {Ω γ δ' : Type*} [MeasurableSpace Ω] [Fintype γ] [Fintype δ']
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → γ × δ')
    (hF : ∀ x, MeasurableSet (F ⁻¹' {x})) :
    shannonEntropy (lawOf P F hF).fst =
      shannonEntropy (lawOf P (Prod.fst ∘ F) (measurableSet_preimage_comp F hF Prod.fst)) := by
  classical
  apply shannonEntropy_congr; intro a
  rw [lawOf_comp_pmf P F hF]
  simp only [ProbDist.fst, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma shannonEntropy_snd_lawOf {Ω γ δ' : Type*} [MeasurableSpace Ω] [Fintype γ] [Fintype δ']
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → γ × δ')
    (hF : ∀ x, MeasurableSet (F ⁻¹' {x})) :
    shannonEntropy (lawOf P F hF).snd =
      shannonEntropy (lawOf P (Prod.snd ∘ F) (measurableSet_preimage_comp F hF Prod.snd)) := by
  classical
  apply shannonEntropy_congr; intro b
  rw [lawOf_comp_pmf P F hF]
  simp only [ProbDist.snd, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb; simp [hb]
  · simp

/-- The difference map `(i, j) ↦ i - j`. -/
def diffMap (M : ℕ) : ZMod M × ZMod M → ZMod M := fun x => x.1 - x.2

/-- `(i, j) ↦ (i, i - j)`. -/
def eqvA (M : ℕ) : ZMod M × ZMod M ≃ ZMod M × ZMod M where
  toFun x := (x.1, x.1 - x.2)
  invFun x := (x.1, x.1 - x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- `(i, j) ↦ (j, i - j)`. -/
def eqvB (M : ℕ) : ZMod M × ZMod M ≃ ZMod M × ZMod M where
  toFun x := (x.2, x.1 - x.2)
  invFun x := (x.1 + x.2, x.1)
  left_inv x := by simp
  right_inv x := by simp

/-- Entropy bookkeeping for the index pair. -/
theorem idx_entropy_bounds (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] (δ c : ℝ)
    (θ : ℝ × ℝ) :
    let F := idxPair M δ c θ
    let hF := idxPair_fibres (M := M) δ c θ
    let HJ := shannonEntropy (lawOf P (diffMap M ∘ F) (measurableSet_preimage_comp F hF _))
    shannonEntropy (lawOf P F hF) ≤ log2 M + HJ ∧
    shannonEntropy (lawOf P F hF) - shannonEntropy (lawOf P F hF).fst ≤ HJ ∧
    shannonEntropy (lawOf P F hF) - shannonEntropy (lawOf P F hF).snd ≤ HJ := by
  intro F hF HJ
  have hA := shannonEntropy_lawOf_equiv P F hF (eqvA M)
  have hB := shannonEntropy_lawOf_equiv P F hF (eqvB M)
  have sA := shannonEntropy_lawOf_pair_le P (eqvA M ∘ F)
    (measurableSet_preimage_comp F hF (eqvA M))
  have sB := shannonEntropy_lawOf_pair_le P (eqvB M ∘ F)
    (measurableSet_preimage_comp F hF (eqvB M))
  have hJA : shannonEntropy (lawOf P (Prod.snd ∘ (eqvA M ∘ F))
      (measurableSet_preimage_comp _ (measurableSet_preimage_comp F hF (eqvA M)) Prod.snd)) = HJ :=
    shannonEntropy_lawOf_congr P (by funext ω; rfl) _ _
  have hJB : shannonEntropy (lawOf P (Prod.snd ∘ (eqvB M ∘ F))
      (measurableSet_preimage_comp _ (measurableSet_preimage_comp F hF (eqvB M)) Prod.snd)) = HJ :=
    shannonEntropy_lawOf_congr P (by funext ω; rfl) _ _
  have h1A : shannonEntropy (lawOf P (Prod.fst ∘ (eqvA M ∘ F))
      (measurableSet_preimage_comp _ (measurableSet_preimage_comp F hF (eqvA M)) Prod.fst)) =
      shannonEntropy (lawOf P F hF).fst := by
    rw [shannonEntropy_fst_lawOf]; exact shannonEntropy_lawOf_congr P (by funext ω; rfl) _ _
  have h1B : shannonEntropy (lawOf P (Prod.fst ∘ (eqvB M ∘ F))
      (measurableSet_preimage_comp _ (measurableSet_preimage_comp F hF (eqvB M)) Prod.fst)) =
      shannonEntropy (lawOf P F hF).snd := by
    rw [shannonEntropy_snd_lawOf]; exact shannonEntropy_lawOf_congr P (by funext ω; rfl) _ _
  rw [hA, hJA, h1A] at sA
  rw [hB, hJB, h1B] at sB
  have hcard : shannonEntropy (lawOf P F hF).fst ≤ log2 M := by
    have := InfoTheory.Bridge.shannonEntropy_le_log2_card (lawOf P F hF).fst
    simpa [ZMod.card] using this
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Entropy of the index difference.**  If `E[T²] ≤ V` then
`H(J) ≤ ½ log₂(2πe((√V + δ)² + δ²/12)/δ²)`. -/
theorem entropy_diff_le (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] {δ c V : ℝ}
    (hδ : 0 < δ) (hV : 0 < V) (θ : ℝ × ℝ)
    (hT2 : Integrable (fun ω : ℝ × ℝ => (ω.1 - c * ω.2) ^ 2) P)
    (hVle : ∫ ω, (ω.1 - c * ω.2) ^ 2 ∂P ≤ V) :
    shannonEntropy (lawOf P (diffMap M ∘ idxPair M δ c θ)
      (measurableSet_preimage_comp _ (idxPair_fibres (M := M) δ c θ) _)) ≤
      (1 / 2) * log2 (2 * Real.pi * Real.exp 1 *
        (((Real.sqrt V + δ) ^ 2 + δ ^ 2 / 12) / δ ^ 2)) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hΔ : 0 < (M : ℝ) * δ := mul_pos hM hδ
  set F := diffMap M ∘ idxPair M δ c θ
  set hF := measurableSet_preimage_comp _ (idxPair_fibres (M := M) δ c θ) (diffMap M)
  apply shannonEntropy_le_of_separated _ (gridPt M δ (θ.1 - θ.2)) hδ
    (fun j j' h => gridPt_sep hδ _ h)
  -- second moment of the decoded point
  rw [← integral_comp_lawOf P F hF (fun j => gridPt M δ (θ.1 - θ.2) j ^ 2)]
  have hpt : ∀ ω : ℝ × ℝ, gridPt M δ (θ.1 - θ.2) (F ω) ^ 2 ≤
      (1 + δ / Real.sqrt V) * (ω.1 - c * ω.2) ^ 2 + (1 + Real.sqrt V / δ) * δ ^ 2 := by
    intro ω
    have e : gridPt M δ (θ.1 - θ.2) (F ω) = wrap (M * δ) ((ω.1 - c * ω.2) -
        (qerr δ (ω.1 + θ.1) - qerr δ (c * ω.2 + θ.2))) := by
      rw [← decode_qidx hδ]; rfl
    rw [e]
    have hb := abs_wrap_sub_le hΔ (ω.1 - c * ω.2) _ (abs_qerr_sub_lt hδ (ω.1 + θ.1) (c * ω.2 + θ.2))
    set T := ω.1 - c * ω.2
    have hs := Real.sqrt_pos.mpr hV
    have h1 : wrap (M * δ) (T - (qerr δ (ω.1 + θ.1) - qerr δ (c * ω.2 + θ.2))) ^ 2 ≤ (|T| + δ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have h2 : (|T| + δ) ^ 2 ≤ (1 + δ / Real.sqrt V) * T ^ 2 + (1 + Real.sqrt V / δ) * δ ^ 2 := by
      have key : 2 * |T| * δ ≤ δ / Real.sqrt V * T ^ 2 + Real.sqrt V / δ * δ ^ 2 := by
        have : 0 ≤ (|T| * Real.sqrt V - δ * Real.sqrt V * (Real.sqrt V / δ)) ^ 2 := sq_nonneg _
        have e1 : δ / Real.sqrt V * T ^ 2 + Real.sqrt V / δ * δ ^ 2 - 2 * |T| * δ =
            δ / Real.sqrt V * (|T| - Real.sqrt V) ^ 2 := by
          rw [← sq_abs T]; field_simp; ring
        have : 0 ≤ δ / Real.sqrt V * (|T| - Real.sqrt V) ^ 2 := by positivity
        linarith
      have : (|T| + δ) ^ 2 = T ^ 2 + 2 * |T| * δ + δ ^ 2 := by rw [add_sq, sq_abs]; try ring
      nlinarith
    linarith
  have hint_lhs : Integrable (fun ω => gridPt M δ (θ.1 - θ.2) (F ω) ^ 2) P := by
    refine Integrable.of_bound (C := (M * δ / 2) ^ 2) ?_ ?_
    · have e : (fun ω => gridPt M δ (θ.1 - θ.2) (F ω) ^ 2) = fun ω : ℝ × ℝ =>
          wrap (M * δ) ((ω.1 - c * ω.2) - (qerr δ (ω.1 + θ.1) - qerr δ (c * ω.2 + θ.2))) ^ 2 := by
        funext ω; rw [← decode_qidx hδ]; rfl
      rw [e]
      have h1 : Measurable fun ω : ℝ × ℝ => qerr δ (ω.1 + θ.1) := (measurable_qerr δ).comp (by fun_prop)
      have h2 : Measurable fun ω : ℝ × ℝ => qerr δ (c * ω.2 + θ.2) :=
        (measurable_qerr δ).comp (by fun_prop)
      exact ((measurable_wrap _).comp ((by fun_prop : Measurable fun ω : ℝ × ℝ => ω.1 - c * ω.2).sub
        (h1.sub h2))).pow_const 2 |>.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_wrap_le_half hΔ _) 2
  calc ∫ ω, gridPt M δ (θ.1 - θ.2) (F ω) ^ 2 ∂P
      ≤ ∫ ω, ((1 + δ / Real.sqrt V) * (ω.1 - c * ω.2) ^ 2 + (1 + Real.sqrt V / δ) * δ ^ 2) ∂P :=
        integral_mono hint_lhs ((hT2.const_mul _).add (integrable_const _)) hpt
    _ = (1 + δ / Real.sqrt V) * ∫ ω, (ω.1 - c * ω.2) ^ 2 ∂P + (1 + Real.sqrt V / δ) * δ ^ 2 := by
        rw [integral_add (hT2.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ (1 + δ / Real.sqrt V) * V + (1 + Real.sqrt V / δ) * δ ^ 2 := by
        have : 0 ≤ 1 + δ / Real.sqrt V := by positivity
        nlinarith
    _ = (Real.sqrt V + δ) ^ 2 := by
        have hs := Real.sqrt_pos.mpr hV
        have hss := Real.sq_sqrt hV.le
        field_simp
        nlinarith [hss]

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
