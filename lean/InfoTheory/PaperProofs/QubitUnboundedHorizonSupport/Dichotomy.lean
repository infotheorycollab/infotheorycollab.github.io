import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Padding
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Horizon

/-!
# Theorem 4: the fixed-dimension dichotomy

* `quantumCapacity_eq_zero_of_min_eq_one` — if `min(d₁, d₂) = 1` then `Q^{(n)} = 0` for every
  channel and every `n ≥ 1`, so `k = 1` is a uniform exact horizon;
* `padded_gap`, `padded_horizon_gt`, `padded_ratio` — if `min(d₁, d₂) ≥ 2`, the padded biased Pauli
  channels carry Theorem 3 to `M_{d₁} → M_{d₂}`;
* `exact_horizon_iff` — a uniform exact horizon exists iff `min(d₁, d₂) = 1`.
-/

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open QubitUniformHorizonSharp QubitRepetition
open Known.Certificates.QuantumCapacitySingleLetter (eq_one_of_trace_one coherentInfoN_constOut_nonpos
  coherentInfoRegN_bddAbove le_coherentInfoRegN coherentInfoRegN_le_quantumCapacity
  quantumCapacity_bddAbove)

/-! ### Nonnegativity and the case `min(d₁, d₂) = 1` -/

/-- A pure input has zero coherent information, so `Q^{(n)} ≥ 0`. -/
theorem coherentInfoRegN_nonneg' {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (N : QuantumChannel d₁ d₂) {n : ℕ}
    (hn : 0 < n) : 0 ≤ coherentInfoRegN N n := by
  have hdn : 0 < d₁ ^ n := by positivity
  set X := unitFactor (m := d₁ ^ n) (p := 1) hdn one_pos
  have h0 : coherentInfoN N n (factorState X (unitFactor_norm hdn one_pos)) = 0 := by
    rw [coherentInfoN_eq_famInfo N n _ X rfl, famInfo_one_col]
  have := le_coherentInfoRegN N hn (factorState X (unitFactor_norm hdn one_pos))
  rw [h0, zero_div] at this
  exact this

/-- Every input of a channel with one-dimensional input is pure. -/
theorem coherentInfoN_in_one {d₂ : ℕ} (N : QuantumChannel 1 d₂) (n : ℕ)
    (ρ : DensityMatrix (1 ^ n)) : coherentInfoN N n ρ = 0 := by
  have hs : Subsingleton (Fin (1 ^ n)) := by rw [one_pow]; infer_instance
  set X : Matrix (Fin (1 ^ n)) (Fin 1) ℂ := Matrix.of fun _ _ => 1
  have hX : ρ.mat = X * Xᴴ := by
    rw [eq_one_of_trace_one ρ.trace_one]
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst hij
    simp [X, Matrix.mul_apply]
  rw [coherentInfoN_eq_famInfo N n ρ X hX, famInfo_one_col]

/-- A channel with one-dimensional output has `I_c ≤ 0`. -/
theorem coherentInfoN_out_one_nonpos {d₁ : ℕ} (N : QuantumChannel d₁ 1) (n : ℕ)
    (ρ : DensityMatrix (d₁ ^ n)) : coherentInfoN N n ρ ≤ 0 :=
  coherentInfoN_constOut_nonpos rfl N (1 : Matrix (Fin 1) (Fin 1) ℂ) (by simp) N.kraus
    (fun a => (Matrix.one_mul _).symm) n ρ

theorem coherentInfoRegN_eq_zero_of_min_eq_one {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hmin : min d₁ d₂ = 1) (N : QuantumChannel d₁ d₂) {n : ℕ} (hn : 0 < n) :
    coherentInfoRegN N n = 0 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdn : 0 < d₁ ^ n := by positivity
  refine le_antisymm ?_ (coherentInfoRegN_nonneg' hd₁ N hn)
  unfold coherentInfoRegN
  refine csSup_le ⟨_, Bridge.maxMixedState (d₁ ^ n) hdn, rfl⟩ ?_
  rintro r ⟨ρ, rfl⟩
  apply div_nonpos_of_nonpos_of_nonneg _ hnR.le
  rcases (show d₁ = 1 ∨ d₂ = 1 by omega) with rfl | rfl
  · exact (coherentInfoN_in_one N n ρ).le
  · exact coherentInfoN_out_one_nonpos N n ρ

/-- **Theorem 4(1), first half.** If `min(d₁, d₂) = 1`, every channel has
`Q(𝒩) = Q^{(1)}(𝒩) = 0`; in particular `k = 1` is a uniform exact horizon. -/
theorem quantumCapacity_eq_zero_of_min_eq_one {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hmin : min d₁ d₂ = 1) (N : QuantumChannel d₁ d₂) :
    quantumCapacity N = 0 ∧ coherentInfoRegN N 1 = 0 := by
  refine ⟨le_antisymm ?_ (Bridge.quantumCapacity_nonneg N),
    coherentInfoRegN_eq_zero_of_min_eq_one hd₁ hd₂ hmin N one_pos⟩
  unfold quantumCapacity
  refine csSup_le ⟨_, 1, one_pos, rfl⟩ ?_
  rintro r ⟨n, hn, rfl⟩
  exact (coherentInfoRegN_eq_zero_of_min_eq_one hd₁ hd₂ hmin N hn).le

/-! ### The padded family for `min(d₁, d₂) ≥ 2` -/

/-- The padded tuned channel `V ∘ 𝒩_{δ,8} ∘ ℛ : M_{d₁} → M_{d₂}`. -/
noncomputable def padTuned {d₁ d₂ : ℕ} (hd₂ : 2 ≤ d₂) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ (2 ^ 10 : ℝ)⁻¹) :
    QuantumChannel d₁ d₂ :=
  padCh (embV d₂) (embV_conj_mul hd₂) (tunedPauli δ hδ hδ')

/-- The constant `(7/500)·2^{-35} > 4.07·10^{-13}`. -/
theorem gapConst_gt : (4.07e-13 : ℝ) < 7 / 500 * (2 ^ 35 : ℝ)⁻¹ := by norm_num

section Padded

variable {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hcite : ConditionalEntropyConcave)

include hd₁ hd₂ hcite in
/-- **Theorem 4(2), separation.** For every `k ≥ 1` there is a channel `M_{d₁} → M_{d₂}` with
`Q - Q^{(j)}/j ≥ (7/500)·2^{-35}/k` for every `1 ≤ j ≤ k`. -/
theorem padded_gap {k : ℕ} (hk : 0 < k) :
    ∃ N : QuantumChannel d₁ d₂, ∀ j : ℕ, 0 < j → j ≤ k →
      7 / 500 * (2 ^ 35 : ℝ)⁻¹ / k ≤ quantumCapacity N - coherentInfoRegN N j := by
  refine ⟨padTuned hd₂ (deltaK k) (deltaK_pos hk) (deltaK_le hk), fun j hj hjk => ?_⟩
  unfold padTuned
  rw [quantumCapacity_padCh hd₁ _ _ _ hcite, coherentInfoRegN_padCh hd₁ _ _ _ _ hcite hj,
    ← deltaK_gap_eq hk]
  exact gap_all_le (tunedShortBlockBounds_of_concavity hcite) hk hj hjk

include hd₁ hd₂ hcite in
/-- **Theorem 4(2), horizon.** A block length `k` with uniform additive error below `η` on all
channels `M_{d₁} → M_{d₂}` satisfies `k > (7/500)·2^{-35}/η > 4.07·10^{-13}/η`. -/
theorem padded_horizon_gt {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η)
    (happrox : ∀ N : QuantumChannel d₁ d₂, quantumCapacity N - coherentInfoRegN N k < η) :
    7 / 500 * (2 ^ 35 : ℝ)⁻¹ / η < k := by
  obtain ⟨N, hN⟩ := padded_gap hd₁ hd₂ hcite hk
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have h1 := (hN k hk le_rfl).trans_lt (happrox N)
  rw [div_lt_iff₀ hkR] at h1
  rw [div_lt_iff₀ hη]
  linarith

include hd₁ hd₂ hcite in
/-- **Theorem 4(2), ratio.** For every `k ≥ 1` and `M > 0` there is a channel `M_{d₁} → M_{d₂}`
with `Q > 0` and `Q ≥ M · Q^{(k)}/k`; the supremum of `Q/(Q^{(k)}/k)` is `+∞`. -/
theorem padded_ratio {k : ℕ} (hk : 0 < k) {M : ℝ} (hM : 0 < M) :
    ∃ N : QuantumChannel d₁ d₂, 0 < quantumCapacity N ∧
      M * coherentInfoRegN N k ≤ quantumCapacity N := by
  obtain ⟨δ₀, hδ₀, hδ⟩ := ratio_diverges (tunedShortBlockBounds_of_concavity hcite) hk hM
  set δ := min δ₀ (2 ^ 10 : ℝ)⁻¹
  have hδpos : 0 < δ := lt_min hδ₀ (by positivity)
  have hδle : δ ≤ (2 ^ 10 : ℝ)⁻¹ := min_le_right _ _
  refine ⟨padTuned hd₂ δ hδpos hδle, ?_⟩
  unfold padTuned
  rw [quantumCapacity_padCh hd₁ _ _ _ hcite, coherentInfoRegN_padCh hd₁ _ _ _ _ hcite hk]
  refine ⟨?_, hδ δ hδpos hδle (min_le_left _ _)⟩
  have hcap := tuned_repetition_rate hδpos hδle
  have : 0 < (7 / 250 : ℝ) * δ ^ 2 := by positivity
  exact this.trans_le (hcap.1.trans hcap.2)

end Padded

/-- **Theorem 4(1).** For `d₁, d₂ ≥ 1`, a uniform exact regularization horizon exists iff
`min(d₁, d₂) = 1` (given the cited concavity of conditional entropy). -/
theorem exact_horizon_iff (hcite : ConditionalEntropyConcave) {d₁ d₂ : ℕ} (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) :
    (∃ k : ℕ, 0 < k ∧ ∀ N : QuantumChannel d₁ d₂, quantumCapacity N = coherentInfoRegN N k) ↔
      min d₁ d₂ = 1 := by
  constructor
  · rintro ⟨k, hk, hall⟩
    by_contra hmin
    have h1 : 2 ≤ d₁ := by omega
    have h2 : 2 ≤ d₂ := by omega
    obtain ⟨N, hN⟩ := padded_gap h1 h2 hcite hk
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    have hpos : 0 < 7 / 500 * (2 ^ 35 : ℝ)⁻¹ / k := by positivity
    have := hN k hk le_rfl
    rw [hall N, sub_self] at this
    linarith
  · intro hmin
    refine ⟨1, one_pos, fun N => ?_⟩
    obtain ⟨h1, h2⟩ := quantumCapacity_eq_zero_of_min_eq_one hd₁ hd₂ hmin N
    rw [h1, h2]

end InfoTheory.PaperProofs.QubitUnboundedHorizon
