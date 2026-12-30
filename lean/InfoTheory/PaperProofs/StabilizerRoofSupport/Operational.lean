import InfoTheory.PaperProofs.StabilizerRoofSupport.StabilizerMaps

/-!
# Operational Consequences: Corollaries 1 and 2

Formalizes Section VI of the manuscript:
- **Corollary 1** (`cor:channel`): Channel magic gain
  `Γ(Φ) = sup_{r, τ} (C((Φ ⊗ id_r)(τ)) - C(τ))` satisfies
  `Γ(Φ) = C(ρ_r)` for the state-appending channel `Φ(τ) = τ ⊗ ρ_r`, and under Theorem 3,
  `Γ(Φ^{⊗ 2}) < 2 Γ(Φ)`.
- **Corollary 2** (`cor:distill`): For all `m, r` and `0 < q < 1`,
  1. `C^∞(ρ_r) ≤ C(ρ_r) ≤ -K log₂(1 - q)`,
  2. Explicit deterministic stabilizer distillation instruments achieve any asymptotic
     `T`-state rate `< q m` from `ρ_r^{⊗ j}` with trace distance vanishing as `j → ∞`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.StabilizerRoof

/-! ### Corollary 1: Nonadditivity of channel magic gain (`cor:channel`) -/

/-- A quantum channel from `n₁` qubits to `n₂` qubits, specified together with its action
`Φ ⊗ id_r` on arbitrary finite qubit reference systems `r`. -/
structure QubitChannel (n₁ n₂ : ℕ) where
  apply : ∀ r : ℕ, DensityMatrix (n₁ + r) → DensityMatrix (n₂ + r)

/-- Channel magic gain `Γ(Φ) = sup_{r, τ} (C((Φ ⊗ id_r)(τ)) - C(τ))`. -/
noncomputable def channelGain (α : ℝ) {n₁ n₂ : ℕ} (Φ : QubitChannel n₁ n₂) : ℝ :=
  sSup {x : ℝ | ∃ (r : ℕ) (τ : DensityMatrix (n₁ + r)),
    x = roofC α (Φ.apply r τ) - roofC α τ}

/-- Register permutation reassociating `((n + k) + r) ≃ ((n + r) + k)` so that the appended
`k`-qubit state sits inside the channel's output register while the `r`-qubit reference remains
on the right. -/
def appendRefEquiv (n k r : ℕ) : Fin ((n + k) + r) ≃ Fin ((n + r) + k) where
  toFun i :=
    if h1 : i.1 < n then ⟨i.1, by omega⟩
    else if h2 : i.1 < n + k then ⟨(n + r) + (i.1 - n), by omega⟩
    else ⟨n + (i.1 - (n + k)), by omega⟩
  invFun j :=
    if h1 : j.1 < n then ⟨j.1, by omega⟩
    else if h2 : j.1 < n + r then ⟨(n + k) + (j.1 - n), by omega⟩
    else ⟨n + (j.1 - (n + r)), by omega⟩
  left_inv i := by
    apply Fin.ext; dsimp only; have hi := i.2
    by_cases h1 : i.1 < n
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : i.1 < n + k
      · simp only [h1, h2, ↓reduceDIte, show ¬((n + r) + (i.1 - n) < n) by omega,
          show ¬((n + r) + (i.1 - n) < n + r) by omega]; omega
      · simp only [h1, h2, ↓reduceDIte, show ¬(n + (i.1 - (n + k)) < n) by omega,
          show n + (i.1 - (n + k)) < n + r by omega]; omega
  right_inv j := by
    apply Fin.ext; dsimp only; have hj := j.2
    by_cases h1 : j.1 < n
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : j.1 < n + r
      · simp only [h1, h2, ↓reduceDIte, show ¬((n + k) + (j.1 - n) < n) by omega,
          show ¬((n + k) + (j.1 - n) < n + k) by omega]; omega
      · simp only [h1, h2, ↓reduceDIte, show ¬(n + (j.1 - (n + r)) < n) by omega,
          show n + (j.1 - (n + r)) < n + k by omega]; omega

/-- State-appending channel `Φ(τ) = τ ⊗ σ` on `n` input qubits, with `(Φ ⊗ id_r)(τ)` placing `σ`
in the channel's output register and keeping the `r`-qubit reference untouched. -/
noncomputable def appendChannel (n : ℕ) {k : ℕ} (σ : DensityMatrix k) :
    QubitChannel n (n + k) where
  apply r τ := (dmTensor τ σ).perm (appendRefEquiv n k r)

/-- Register permutation for two parallel copies `Φ^{⊗ 2} ⊗ id_r`, placing the two appended copies
of `σ` (from `dmPow σ 2`) into the two channel output registers `((n + k) + (n + k)) + r`. -/
def appendPow2RefEquiv (n k r : ℕ) : Fin (((n + k) + (n + k)) + r) ≃ Fin (((n + n) + r) + k * 2) where
  toFun i :=
    if h1 : i.1 < n then ⟨i.1, by omega⟩
    else if h2 : i.1 < n + k then ⟨((n + n) + r) + (i.1 - n), by omega⟩
    else if h3 : i.1 < (n + k) + n then ⟨n + (i.1 - (n + k)), by omega⟩
    else if h4 : i.1 < (n + k) + (n + k) then ⟨((n + n) + r) + k + (i.1 - ((n + k) + n)), by omega⟩
    else ⟨(n + n) + (i.1 - ((n + k) + (n + k))), by omega⟩
  invFun j :=
    if h1 : j.1 < n then ⟨j.1, by omega⟩
    else if h2 : j.1 < n + n then ⟨(n + k) + (j.1 - n), by omega⟩
    else if h3 : j.1 < (n + n) + r then ⟨((n + k) + (n + k)) + (j.1 - (n + n)), by omega⟩
    else if h4 : j.1 < ((n + n) + r) + k then ⟨n + (j.1 - ((n + n) + r)), by omega⟩
    else ⟨((n + k) + n) + (j.1 - (((n + n) + r) + k)), by omega⟩
  left_inv i := by
    apply Fin.ext; dsimp only; have hi := i.2
    by_cases h1 : i.1 < n
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : i.1 < n + k
      · simp only [h1, h2, ↓reduceDIte,
          show ¬(((n + n) + r) + (i.1 - n) < n) by omega,
          show ¬(((n + n) + r) + (i.1 - n) < n + n) by omega,
          show ¬(((n + n) + r) + (i.1 - n) < (n + n) + r) by omega,
          show ((n + n) + r) + (i.1 - n) < ((n + n) + r) + k by omega]; omega
      · by_cases h3 : i.1 < (n + k) + n
        · simp only [h1, h2, h3, ↓reduceDIte,
            show ¬(n + (i.1 - (n + k)) < n) by omega,
            show n + (i.1 - (n + k)) < n + n by omega]; omega
        · by_cases h4 : i.1 < (n + k) + (n + k)
          · simp only [h1, h2, h3, h4, ↓reduceDIte,
              show ¬(((n + n) + r) + k + (i.1 - ((n + k) + n)) < n) by omega,
              show ¬(((n + n) + r) + k + (i.1 - ((n + k) + n)) < n + n) by omega,
              show ¬(((n + n) + r) + k + (i.1 - ((n + k) + n)) < (n + n) + r) by omega,
              show ¬(((n + n) + r) + k + (i.1 - ((n + k) + n)) < ((n + n) + r) + k) by omega]; omega
          · simp only [h1, h2, h3, h4, ↓reduceDIte,
              show ¬((n + n) + (i.1 - ((n + k) + (n + k))) < n) by omega,
              show ¬((n + n) + (i.1 - ((n + k) + (n + k))) < n + n) by omega,
              show (n + n) + (i.1 - ((n + k) + (n + k))) < (n + n) + r by omega]; omega
  right_inv j := by
    apply Fin.ext; dsimp only; have hj := j.2
    by_cases h1 : j.1 < n
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : j.1 < n + n
      · simp only [h1, h2, ↓reduceDIte,
          show ¬((n + k) + (j.1 - n) < n) by omega,
          show ¬((n + k) + (j.1 - n) < n + k) by omega,
          show (n + k) + (j.1 - n) < (n + k) + n by omega]; omega
      · by_cases h3 : j.1 < (n + n) + r
        · simp only [h1, h2, h3, ↓reduceDIte,
            show ¬(((n + k) + (n + k)) + (j.1 - (n + n)) < n) by omega,
            show ¬(((n + k) + (n + k)) + (j.1 - (n + n)) < n + k) by omega,
            show ¬(((n + k) + (n + k)) + (j.1 - (n + n)) < (n + k) + n) by omega,
            show ¬(((n + k) + (n + k)) + (j.1 - (n + n)) < (n + k) + (n + k)) by omega]; omega
        · by_cases h4 : j.1 < ((n + n) + r) + k
          · simp only [h1, h2, h3, h4, ↓reduceDIte,
              show ¬(n + (j.1 - ((n + n) + r)) < n) by omega,
              show n + (j.1 - ((n + n) + r)) < n + k by omega]; omega
          · simp only [h1, h2, h3, h4, ↓reduceDIte,
              show ¬(((n + k) + n) + (j.1 - (((n + n) + r) + k)) < n) by omega,
              show ¬(((n + k) + n) + (j.1 - (((n + n) + r) + k)) < n + k) by omega,
              show ¬(((n + k) + n) + (j.1 - (((n + n) + r) + k)) < (n + k) + n) by omega,
              show ((n + k) + n) + (j.1 - (((n + n) + r) + k)) < (n + k) + (n + k) by omega]; omega

/-- Two-copy tensor power `Φ^{⊗ 2}` of the state-appending channel `Φ(τ) = τ ⊗ σ`. -/
noncomputable def appendChannelPow2 (n : ℕ) {k : ℕ} (σ : DensityMatrix k) :
    QubitChannel (n + n) ((n + k) + (n + k)) where
  apply r τ := (dmTensor τ (dmPow σ 2)).perm (appendPow2RefEquiv n k r)

lemma stabEntropy_pureZero {α : ℝ} (hα : 1 < α) (n : ℕ) :
    stabEntropy α (pureZero n).vec = 0 := by
  have hnorm : pauliNorm α (pureZero n).vec = 1 := pauliNorm_pureZero α (by linarith) n
  have hps : pauliPowerSum α (pureZero n).vec = 1 := by
    have h1 := pauliNorm_rpow_p (α := α) (by linarith) (pureZero n).vec
    rw [hnorm, Real.one_rpow] at h1
    exact h1.symm
  rw [stabEntropy_eq_log_powerSum hα (pureZero n), hps, Real.logb_one, mul_zero]

lemma roofC_pureZero {α : ℝ} (hα : 1 < α) (n : ℕ) :
    roofC α (pureZero n).toDensityMatrix = 0 := by
  refine le_antisymm ?_ (roofC_nonneg hα _)
  let E : PureEnsemble (pureZero n).toDensityMatrix :=
    { card := 1, prob := fun _ => 1, state := fun _ => pureZero n,
      prob_nonneg := fun _ => by norm_num, sum_prob := by simp,
      decomp := by simp [PureState.toDensityMatrix] }
  have h := roofC_le_of_ensemble hα E
  simpa [E, stabEntropy_pureZero hα n] using h

lemma roofC_tensor_pureZero_left {α : ℝ} (hα : 1 < α) {n k : ℕ} (σ : DensityMatrix k) :
    roofC α (dmTensor (pureZero n).toDensityMatrix σ) = roofC α σ := by
  refine le_antisymm ?_ ?_
  · calc roofC α (dmTensor (pureZero n).toDensityMatrix σ)
        ≤ roofC α (pureZero n).toDensityMatrix + roofC α σ := roofC_tensor_le hα _ σ
      _ = roofC α σ := by rw [roofC_pureZero hα n, zero_add]
  · refine le_csInf (roofCSet_nonempty α _) ?_
    rintro v ⟨E, rfl⟩
    -- Every positive-weight component of E factors as |0⟩^{⊗ n} ⊗ φ_i by support
    have hzero_supp : ∀ (i : Fin E.card), 0 < E.prob i →
        ∀ (a : QubitIdx n) (y : QubitIdx k), a ≠ (fun _ => false) →
          (E.state i).vec (joinIdx a y) = 0 := by
      intro i hipos a y ha
      have hdiag := congrFun (congrFun E.decomp (joinIdx a y)) (joinIdx a y)
      have hdm : (dmTensor (pureZero n).toDensityMatrix σ).mat (joinIdx a y) (joinIdx a y) = 0 := by
        simp only [dmTensor, matTensor, PureState.toDensityMatrix, Matrix.of_apply, proj, pureZero,
          splitIdx_joinIdx]
        simp [ha]
      rw [hdm] at hdiag
      have hsum_re : ∑ j : Fin E.card, E.prob j * Complex.normSq ((E.state j).vec (joinIdx a y)) = 0 := by
        have hre := congrArg Complex.re hdiag
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, proj, Matrix.of_apply,
          Complex.zero_re, Complex.re_sum] at hre
        have hterm : ∀ j : Fin E.card,
            ((E.prob j : ℂ) * ((E.state j).vec (joinIdx a y) * star ((E.state j).vec (joinIdx a y)))).re =
            E.prob j * Complex.normSq ((E.state j).vec (joinIdx a y)) := fun j => by
          rw [complex_mul_star, ← Complex.ofReal_mul, Complex.ofReal_re]
        simpa only [hterm] using hre
      have hi0 : E.prob i * Complex.normSq ((E.state i).vec (joinIdx a y)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          mul_nonneg (E.prob_nonneg j) (Complex.normSq_nonneg _)).mp hsum_re i (Finset.mem_univ i)
      have hns0 : Complex.normSq ((E.state i).vec (joinIdx a y)) = 0 :=
        (mul_eq_zero.mp hi0).resolve_left hipos.ne'
      exact Complex.normSq_eq_zero.mp hns0
    let φ : Fin E.card → QubitVec k := fun i y =>
      (E.state i).vec (joinIdx (fun _ => false) y)
    have hfac : ∀ (i : Fin E.card), 0 < E.prob i →
        (E.state i).vec = vecTensor (pureZero n).vec (φ i) := by
      intro i hipos
      ext z
      have hz : z = joinIdx (splitIdx z).1 (splitIdx z).2 :=
        ((splitEquiv n k Bool).symm_apply_apply z).symm
      conv_lhs => rw [hz]
      simp only [vecTensor, pureZero]
      by_cases h0 : (splitIdx z).1 = (fun _ => false)
      · rw [h0]; simp [φ]
      · rw [hzero_supp i hipos _ _ h0]; simp [h0]
    have hnorm_φ : ∀ (i : Fin E.card), 0 < E.prob i → qNormSq (φ i) = 1 := by
      intro i hipos
      have h1 := (E.state i).normSq_eq_one
      rw [hfac i hipos, qNormSq_vecTensor, (pureZero n).normSq_eq_one, one_mul] at h1
      exact h1
    let st : Fin E.card → PureState k := fun i =>
      if h : 0 < E.prob i then ⟨φ i, hnorm_φ i h⟩ else pureZero k
    let E' : PureEnsemble σ :=
      { card := E.card
        prob := E.prob
        state := st
        prob_nonneg := E.prob_nonneg
        sum_prob := E.sum_prob
        decomp := by
          ext x y
          have h := congrFun (congrFun E.decomp (joinIdx (fun _ => false) x))
            (joinIdx (fun _ => false) y)
          have hdm : (dmTensor (pureZero n).toDensityMatrix σ).mat
              (joinIdx (fun _ => false) x) (joinIdx (fun _ => false) y) = σ.mat x y := by
            simp only [dmTensor, matTensor, PureState.toDensityMatrix, Matrix.of_apply, proj, pureZero,
              splitIdx_joinIdx]
            simp
          rw [hdm] at h
          rw [← h]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, proj, Matrix.of_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hipos : 0 < E.prob i
          · simp [st, hipos, φ]
          · have hi0 : E.prob i = 0 := le_antisymm (not_lt.mp hipos) (E.prob_nonneg i)
            simp [hi0] }
    have hent_eq : ∀ i : Fin E.card,
        E'.prob i * stabEntropy α (E'.state i).vec = E.prob i * stabEntropy α (E.state i).vec := by
      intro i
      by_cases hipos : 0 < E.prob i
      · dsimp [E', st]
        rw [dif_pos hipos]
        congr 1
        rw [hfac i hipos]
        have hps : pauliPowerSum α (vecTensor (pureZero n).vec (φ i)) = pauliPowerSum α (φ i) := by
          rw [pauliPowerSum_vecTensor]
          have h0 : pauliPowerSum α (pureZero n).vec = 1 := by
            have h1 := pauliNorm_rpow_p (α := α) (by linarith) (pureZero n).vec
            rw [pauliNorm_pureZero α (by linarith) n, Real.one_rpow] at h1
            exact h1.symm
          rw [h0, one_mul]
        have hse1 := stabEntropy_eq_log_powerSum hα ⟨vecTensor (pureZero n).vec (φ i), by
          rw [qNormSq_vecTensor, (pureZero n).normSq_eq_one, hnorm_φ i hipos, mul_one]⟩
        have hse2 := stabEntropy_eq_log_powerSum hα ⟨φ i, hnorm_φ i hipos⟩
        dsimp only at hse1 hse2
        rw [hse1, hse2, hps]
      · have hi0 : E.prob i = 0 := le_antisymm (not_lt.mp hipos) (E.prob_nonneg i)
        simp [E', hi0]
    calc roofC α σ
        ≤ ∑ i : Fin E'.card, E'.prob i * stabEntropy α (E'.state i).vec := roofC_le_of_ensemble hα E'
      _ = ∑ i : Fin E.card, E.prob i * stabEntropy α (E.state i).vec :=
          Finset.sum_congr rfl fun i _ => hent_eq i

lemma channelGain_appendChannel {α : ℝ} (hα : 1 < α) (n : ℕ) {k : ℕ} (σ : DensityMatrix k) :
    channelGain α (appendChannel n σ) = roofC α σ := by
  unfold channelGain
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · exact ⟨_, 0, (pureZero (n + 0)).toDensityMatrix, rfl⟩
    · rintro x ⟨r, τ, rfl⟩
      dsimp only [appendChannel]
      rw [roofC_perm]
      linarith [roofC_tensor_le hα τ σ]
  · refine le_csSup ?_ ?_
    · refine ⟨roofC α σ, ?_⟩
      rintro x ⟨r, τ, rfl⟩
      dsimp only [appendChannel]
      rw [roofC_perm]
      linarith [roofC_tensor_le hα τ σ]
    · refine ⟨0, (pureZero (n + 0)).toDensityMatrix, ?_⟩
      dsimp only [appendChannel]
      rw [roofC_perm, roofC_tensor_pureZero_left hα σ, roofC_pureZero hα (n + 0), sub_zero]

lemma channelGain_appendChannelPow2 {α : ℝ} (hα : 1 < α) (n : ℕ) {k : ℕ} (σ : DensityMatrix k) :
    channelGain α (appendChannelPow2 n σ) = roofC α (dmPow σ 2) := by
  unfold channelGain
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · exact ⟨_, 0, (pureZero ((n + n) + 0)).toDensityMatrix, rfl⟩
    · rintro x ⟨r, τ, rfl⟩
      dsimp only [appendChannelPow2]
      rw [roofC_perm]
      linarith [roofC_tensor_le hα τ (dmPow σ 2)]
  · refine le_csSup ?_ ?_
    · refine ⟨roofC α (dmPow σ 2), ?_⟩
      rintro x ⟨r, τ, rfl⟩
      dsimp only [appendChannelPow2]
      rw [roofC_perm]
      linarith [roofC_tensor_le hα τ (dmPow σ 2)]
    · refine ⟨0, (pureZero ((n + n) + 0)).toDensityMatrix, ?_⟩
      dsimp only [appendChannelPow2]
      rw [roofC_perm, roofC_tensor_pureZero_left hα (dmPow σ 2),
        roofC_pureZero hα ((n + n) + 0), sub_zero]

/-- **Corollary 1** (`cor:channel`):
For `Φ(τ) = τ ⊗ ρ_r` under Theorem 3 (`q = 1/2`, `α > 1`, sufficiently large `m`, any `r ≥ 0`),
the channel magic gain is strictly subadditive on two copies:
`Γ(Φ^{⊗ 2}) < 2 Γ(Φ)`. -/
theorem corollary1_channel_gain {α : ℝ} (hα : 1 < α) (n : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ r : ℕ,
      let ρ := rhoFlag (1 / 2) (by norm_num) (by norm_num) m r
      channelGain α (appendChannelPow2 n ρ) < 2 * channelGain α (appendChannel n ρ) := by
  obtain ⟨m₀, hm₀⟩ := theorem3_two_copy_and_increase hα
  refine ⟨m₀, fun m hm r => ?_⟩
  dsimp only
  rw [channelGain_appendChannelPow2 hα n, channelGain_appendChannel hα n]
  exact (hm₀ m hm).1 r

/-! ### Corollary 2 (Part 1): Constant roof upper bound `C^∞(ρ_r) ≤ C(ρ_r) ≤ -K log₂(1 - q)` -/

/-- **Corollary 2 (Part 1, roof upper bound)**:
For all `α > 1`, `0 < q < 1`, and `m, r : ℕ`,
`C^∞(ρ_r) ≤ C(ρ_r) ≤ -K log₂(1 - q)`. -/
theorem corollary2_roof_upper {α q : ℝ} (hα : 1 < α) (hq0 : 0 < q) (hq1 : q < 1) (m r : ℕ) :
    regC α (rhoFlag q hq0.le hq1.le m r) ≤ roofC α (rhoFlag q hq0.le hq1.le m r) ∧
    roofC α (rhoFlag q hq0.le hq1.le m r) ≤ -stabK α * Real.logb 2 (1 - q) := by
  refine ⟨regC_le_roofC hα _, ?_⟩
  set ρ := rhoFlag q hq0.le hq1.le m r
  set p : ℝ := 2 * α
  have hp2 : 2 < p := by dsimp [p]; linarith
  have hp_pos : 0 < p := by linarith
  have h1q : 0 < 1 - q := by linarith
  let c1 : ℂ := ((Real.sqrt (1 - q) : ℝ) : ℂ)
  let c2 : ℂ := ((Real.sqrt q : ℝ) : ℂ)
  let ψpm : Bool → QubitVec (blockSize m r) := fun s =>
    c1 • blockU m r + (boolSign s * c2) • blockV m r
  have hsq1 : c1 * c1 = ((1 - q : ℝ) : ℂ) := by
    dsimp [c1]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1q.le]
  have hsq2 : c2 * c2 = (q : ℂ) := by
    dsimp [c2]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq0.le]
  have hc1_star : (starRingEnd ℂ) c1 = c1 := by simp [c1]
  have hc2_star : (starRingEnd ℂ) c2 = c2 := by simp [c2]
  have hnorm : ∀ s : Bool, qNormSq (ψpm s) = 1 := by
    intro s
    have h1 := qInner_self (ψpm s)
    have hadd_l : ∀ u₁ u₂ v : QubitVec (blockSize m r),
        qInner (u₁ + u₂) v = qInner u₁ v + qInner u₂ v := fun u₁ u₂ v => by
      simp only [qInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
    have hadd_r : ∀ u v₁ v₂ : QubitVec (blockSize m r),
        qInner u (v₁ + v₂) = qInner u v₁ + qInner u v₂ := fun u v₁ v₂ => by
      simp only [qInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hvu : qInner (blockV m r) (blockU m r) = 0 := by
      rw [← qInner_conj_symm, qInner_blockU_blockV, star_zero]
    have hcomp : qInner (ψpm s) (ψpm s) = 1 := by
      dsimp [ψpm]
      rw [hadd_l, hadd_r, hadd_r, qInner_smul_left, qInner_smul_left, qInner_smul_left,
        qInner_smul_left, qInner_smul_right, qInner_smul_right, qInner_smul_right, qInner_smul_right,
        qInner_self, qInner_self, blockU_normSq, blockV_normSq, qInner_blockU_blockV, hvu]
      simp only [Complex.ofReal_one, mul_one, mul_zero, add_zero, zero_add, star_mul',
        star_boolSign, Complex.star_def, Complex.conj_ofReal]
      have hbs : boolSign s * boolSign s = 1 := boolSign_mul_self s
      have hsq1' : c1 * c1 = (1 - q : ℂ) := by simpa using hsq1
      have hsq2' : c2 * c2 = (q : ℂ) := by simpa using hsq2
      rw [hc1_star, hc2_star]
      linear_combination hsq1' + boolSign s ^ 2 * hsq2' + (q : ℂ) * hbs
    exact Complex.ofReal_injective (h1.symm.trans (by simpa using hcomp))
  let E : PureEnsemble ρ :=
    { card := 2
      prob := fun _ => 1 / 2
      state := fun i => ⟨ψpm (i = 1), hnorm _⟩
      prob_nonneg := fun _ => by norm_num
      sum_prob := by simp
      decomp := by
        rw [Fin.sum_univ_two]
        ext x y
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, proj, Matrix.of_apply,
          ψpm, c1, c2, boolSign, Fin.zero_eq_one_iff, reduceCtorEq, decide_true, ↓reduceIte,
          Pi.add_apply, Pi.smul_apply, star_add, star_mul', star_one, star_neg, Complex.star_def,
          Complex.conj_ofReal, ρ, rhoFlag]
        have hsq1' : (Real.sqrt (1 - q) : ℂ) * (Real.sqrt (1 - q) : ℂ) = (1 - q : ℂ) := by
          simpa [c1] using hsq1
        have hsq2' : (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = (q : ℂ) := by
          simpa [c2] using hsq2
        push_cast
        linear_combination
          (blockU m r x * (starRingEnd ℂ) (blockU m r y)) * hsq1' +
          (blockV m r x * (starRingEnd ℂ) (blockV m r y)) * hsq2' }
  -- Lower bound pauliPowerSum α (ψpm s) ≥ (1 - q)^p by retaining only flag I, Z
  have hps_lb : ∀ s : Bool, (1 - q) ^ p ≤ pauliPowerSum α (ψpm s) := by
    intro s
    have hsplit : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (m + r) * ∑ Q : PauliString (m + r),
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.I) Q) (ψpm s) (ψpm s)‖ ^ p +
      (2 : ℝ)⁻¹ ^ (m + r) * ∑ Q : PauliString (m + r),
        ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.Z) Q) (ψpm s) (ψpm s)‖ ^ p) ≤
      pauliPowerSum α (ψpm s) := by
      unfold pauliPowerSum
      rw [sum_split_one]
      have h4 : ∀ g : Pauli1 → ℝ, ∑ F : Pauli1, g F = (g .I + g .Z) + (g .X + g .Y) := fun g => by
        rw [show (Finset.univ : Finset Pauli1) = {.I, .Z, .X, .Y} by decide]; simp [add_assoc]
      rw [h4]
      dsimp [blockSize]
      rw [show (2 : ℝ)⁻¹ ^ (1 + (m + r)) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (m + r) by rw [pow_add, pow_one]]
      have hnn : 0 ≤ (∑ Q : PauliString (m + r),
          ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.X) Q) (ψpm s) (ψpm s)‖ ^ p) +
        ∑ Q : PauliString (m + r),
          ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.Y) Q) (ψpm s) (ψpm s)‖ ^ p :=
        add_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) p)
          (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) p)
      dsimp [p] at hnn ⊢
      rw [← mul_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hbil_diag : ∀ (F : Pauli1) (Q : PauliString (m + r)), F = .I ∨ F = .Z →
        pauliBilinear (joinIdx (fun _ : Fin 1 => F) Q) (ψpm s) (ψpm s) =
        Complex.ofReal (1 - q) * (pauliBilinear (fun _ => F) ket0 ket0 *
          pauliBilinear Q (dataTagU m r) (dataTagU m r)) +
        Complex.ofReal q * (pauliBilinear (fun _ => F) ket1 ket1 *
          pauliBilinear Q (dataTagV m r) (dataTagV m r)) := by
      intro F Q hF
      have hF01 : pauliBilinear (fun _ => F) ket0 ket1 = 0 := by
        rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket0, ket1, pauli1Mat]
      have hF10 : pauliBilinear (fun _ => F) ket1 ket0 = 0 := by
        rcases hF with rfl | rfl <;> simp [pauliBilinear_one, ket0, ket1, pauli1Mat]
      dsimp [ψpm]
      rw [pauliBilinear_add_left, pauliBilinear_add_right, pauliBilinear_add_right,
        pauliBilinear_smul_left, pauliBilinear_smul_left, pauliBilinear_smul_right,
        pauliBilinear_smul_right, pauliBilinear_smul_left, pauliBilinear_smul_left,
        pauliBilinear_smul_right, pauliBilinear_smul_right]
      simp only [blockU, blockV, pauliBilinear_vecTensor_joinIdx, hF01, hF10,
        zero_mul, mul_zero, add_zero, zero_add, star_mul', star_boolSign,
        Complex.star_def, Complex.conj_ofReal]
      have hbs : boolSign s * boolSign s = 1 := boolSign_mul_self s
      have hsq1' : c1 * c1 = (1 - q : ℂ) := by simpa using hsq1
      have hsq2' : c2 * c2 = (q : ℂ) := by simpa using hsq2
      rw [hc1_star, hc2_star]
      push_cast
      linear_combination
        (pauliBilinear (fun _ => F) ket0 ket0 * pauliBilinear Q (dataTagU m r) (dataTagU m r)) * hsq1' +
        (pauliBilinear (fun _ => F) ket1 ket1 * pauliBilinear Q (dataTagV m r) (dataTagV m r)) *
          (boolSign s ^ 2 * hsq2' + (q : ℂ) * hbs)
    have hreal : ∀ (Q : PauliString (m + r)) (w : QubitVec (m + r)),
        pauliBilinear Q w w = Complex.ofReal (pauliBilinear Q w w).re := fun Q w => by
      apply Complex.ext
      · simp
      · exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using pauliBilinear_self_real Q w)
    have habs_eq : ∀ (Q : PauliString (m + r)) (w : QubitVec (m + r)),
        |(pauliBilinear Q w w).re| = ‖pauliBilinear Q w w‖ := fun Q w => by
      have h0 : (pauliBilinear Q w w).im = 0 :=
        Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using pauliBilinear_self_real Q w)
      rw [Complex.norm_def, Complex.normSq_apply, h0]; simp [Real.sqrt_mul_self_eq_abs]
    have havg_Q : ∀ Q : PauliString (m + r),
        (1 - q) ^ p * ‖pauliBilinear Q (dataTagU m r) (dataTagU m r)‖ ^ p ≤
        (‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.I) Q) (ψpm s) (ψpm s)‖ ^ p +
         ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.Z) Q) (ψpm s) (ψpm s)‖ ^ p) / 2 := by
      intro Q
      set a := (1 - q) * (pauliBilinear Q (dataTagU m r) (dataTagU m r)).re
      set b := q * (pauliBilinear Q (dataTagV m r) (dataTagV m r)).re
      have hI : ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.I) Q) (ψpm s) (ψpm s)‖ = |a + b| := by
        rw [hbil_diag .I Q (Or.inl rfl), pauliBilinear_ket0_ket0, pauliBilinear_one]
        simp only [ket1, pauli1Mat, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte,
          zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, star_one]
        rw [hreal Q (dataTagU m r), hreal Q (dataTagV m r)]
        rw [show ((1 - q : ℝ) : ℂ) * (((pauliBilinear Q (dataTagU m r) (dataTagU m r)).re : ℝ) : ℂ) +
            ((q : ℝ) : ℂ) * (((pauliBilinear Q (dataTagV m r) (dataTagV m r)).re : ℝ) : ℂ) = ((a + b : ℝ) : ℂ) by
              dsimp [a, b]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
      have hZ : ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.Z) Q) (ψpm s) (ψpm s)‖ = |a - b| := by
        rw [hbil_diag .Z Q (Or.inr rfl), pauliBilinear_ket0_ket0, pauliBilinear_one]
        simp only [ket1, pauli1Mat, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte,
          zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_one_mul, star_one]
        rw [hreal Q (dataTagU m r), hreal Q (dataTagV m r)]
        rw [show ((1 - q : ℝ) : ℂ) * (((pauliBilinear Q (dataTagU m r) (dataTagU m r)).re : ℝ) : ℂ) +
            ((q : ℝ) : ℂ) * -(((pauliBilinear Q (dataTagV m r) (dataTagV m r)).re : ℝ) : ℂ) = ((a - b : ℝ) : ℂ) by
              dsimp [a, b]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
      rw [hI, hZ]
      have hpm := rpow_avg_pm_ge hp2.le a b
      have ha_eq : |a| ^ p = (1 - q) ^ p * ‖pauliBilinear Q (dataTagU m r) (dataTagU m r)‖ ^ p := by
        dsimp [a]
        rw [abs_mul, abs_of_nonneg h1q.le, habs_eq, Real.mul_rpow h1q.le (norm_nonneg _)]
      have hb_nn : 0 ≤ |b| ^ p := Real.rpow_nonneg (abs_nonneg b) p
      linarith
    have hU := pauliPowerSum_dataTagU hα m r
    calc (1 - q) ^ p
        = (1 - q) ^ p * pauliPowerSum α (dataTagU m r) := by rw [hU, mul_one]
      _ = (2 : ℝ)⁻¹ ^ (m + r) * ∑ Q : PauliString (m + r),
            (1 - q) ^ p * ‖pauliBilinear Q (dataTagU m r) (dataTagU m r)‖ ^ p := by
          unfold pauliPowerSum; rw [← Finset.mul_sum]; ring
      _ ≤ (2 : ℝ)⁻¹ ^ (m + r) * ∑ Q : PauliString (m + r),
            (‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.I) Q) (ψpm s) (ψpm s)‖ ^ p +
             ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.Z) Q) (ψpm s) (ψpm s)‖ ^ p) / 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Q _ => havg_Q Q) (by positivity)
      _ = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (m + r) * ∑ Q : PauliString (m + r),
            ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.I) Q) (ψpm s) (ψpm s)‖ ^ p +
          (2 : ℝ)⁻¹ ^ (m + r) * ∑ Q : PauliString (m + r),
            ‖pauliBilinear (joinIdx (fun _ : Fin 1 => Pauli1.Z) Q) (ψpm s) (ψpm s)‖ ^ p) := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]; ring
      _ ≤ pauliPowerSum α (ψpm s) := hsplit
  refine (roofC_le_of_ensemble hα E).trans ?_
  have hlog_eq : -Real.logb 2 ((1 - q) ^ p) / (α - 1) = -stabK α * Real.logb 2 (1 - q) := by
    rw [Real.logb_rpow_eq_mul_logb_of_pos h1q]
    unfold stabK; dsimp [p]; ring
  have hterm : ∀ i : Fin 2, E.prob i * stabEntropy α (E.state i).vec ≤
      (1 / 2 : ℝ) * (-stabK α * Real.logb 2 (1 - q)) := by
    intro i
    dsimp [E]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [stabEntropy_eq_log_powerSum hα (E.state i), ← hlog_eq]
    rw [show -(1 / (α - 1)) * Real.logb 2 (pauliPowerSum α (E.state i).vec) =
        -Real.logb 2 (pauliPowerSum α (E.state i).vec) / (α - 1) by ring]
    exact div_le_div_of_nonneg_right (c := α - 1)
      (neg_le_neg (Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos h1q p) (hps_lb _)))
      (by linarith)
  calc ∑ i : Fin 2, E.prob i * stabEntropy α (E.state i).vec
      ≤ ∑ _i : Fin 2, (1 / 2 : ℝ) * (-stabK α * Real.logb 2 (1 - q)) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = -stabK α * Real.logb 2 (1 - q) := by simp

/-! ### Corollary 2 (Part 2): Trace distance and asymptotic `T`-state distillation -/

/-- Trace distance `½ ‖ρ - σ‖₁ = ½ ∑_i |λ_i(ρ - σ)|` between two `n`-qubit density matrices. -/
noncomputable def traceDist {n : ℕ} (ρ σ : DensityMatrix n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : QubitIdx n,
    |(ρ.posSemidef.isHermitian.sub σ.posSemidef.isHermitian).eigenvalues i|

lemma traceDist_nonneg {n : ℕ} (ρ σ : DensityMatrix n) : 0 ≤ traceDist ρ σ :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Trace distance between a convex mixture `(1 - δ) σ + δ τ` and `σ` is at most `δ`. -/
lemma traceDist_convex_mix_le {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (μ σ τ : DensityMatrix n)
    (hμ : μ.mat = ((1 - δ : ℝ) : ℂ) • σ.mat + (δ : ℂ) • τ.mat) :
    traceDist μ σ ≤ δ := by
  set hH := μ.posSemidef.isHermitian.sub σ.posSemidef.isHermitian
  have hdiff : μ.mat - σ.mat = (δ : ℂ) • (τ.mat - σ.mat) := by
    rw [hμ]; ext x y; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  -- Express each eigenvalue as ⟨v_i | (μ - σ) | v_i⟩ = δ (⟨v_i | τ | v_i⟩ - ⟨v_i | σ | v_i⟩)
  let U : QubitMat n := (hH.eigenvectorUnitary : QubitMat n)
  have hU_unit : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have hU_unit2 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
  have hdiag : Uᴴ * (μ.mat - σ.mat) * U = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    have hspec : μ.mat - σ.mat = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
    conv_lhs => rw [hspec]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_unit, Matrix.one_mul,
      Matrix.mul_assoc, hU_unit, Matrix.mul_one]
  -- For any PSD matrix A, the diagonal entries of Uᴴ A U are real, nonnegative, and sum to tr(A)
  have hpsd_diag : ∀ (A : QubitMat n), A.PosSemidef →
      (∀ i, 0 ≤ (Uᴴ * A * U) i i) ∧ ∑ i, ((Uᴴ * A * U) i i).re = A.trace.re := by
    intro A hA
    have hUAU : (Uᴴ * A * U).PosSemidef := hA.conjTranspose_mul_mul_same U
    refine ⟨fun i => hUAU.diag_nonneg, ?_⟩
    have htr : (Uᴴ * A * U).trace = A.trace := by
      rw [Matrix.trace_mul_cycle, hU_unit2, Matrix.one_mul]
    have hre := congrArg Complex.re htr
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hre
  have hτ_diag := hpsd_diag τ.mat τ.posSemidef
  have hσ_diag := hpsd_diag σ.mat σ.posSemidef
  have hterm : ∀ i : QubitIdx n,
      |hH.eigenvalues i| ≤ δ * (((Uᴴ * τ.mat * U) i i).re + ((Uᴴ * σ.mat * U) i i).re) := by
    intro i
    have hval : ((hH.eigenvalues i : ℝ) : ℂ) =
        (δ : ℂ) * ((Uᴴ * τ.mat * U) i i - (Uᴴ * σ.mat * U) i i) := by
      have h1 := congrFun (congrFun hdiag i) i
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] at h1
      rw [← h1, hdiff, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hre : hH.eigenvalues i = δ * (((Uᴴ * τ.mat * U) i i).re - ((Uᴴ * σ.mat * U) i i).re) := by
      have := congrArg Complex.re hval
      simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using this
    have hτi : 0 ≤ ((Uᴴ * τ.mat * U) i i).re := (Complex.le_def.mp (hτ_diag.1 i)).1
    have hσi : 0 ≤ ((Uᴴ * σ.mat * U) i i).re := (Complex.le_def.mp (hσ_diag.1 i)).1
    rw [hre, abs_mul, abs_of_nonneg hδ0]
    refine mul_le_mul_of_nonneg_left ?_ hδ0
    rw [abs_le]; constructor <;> linarith
  have hsum : ∑ i : QubitIdx n, |hH.eigenvalues i| ≤ 2 * δ := by
    calc ∑ i : QubitIdx n, |hH.eigenvalues i|
        ≤ ∑ i : QubitIdx n, δ * (((Uᴴ * τ.mat * U) i i).re + ((Uᴴ * σ.mat * U) i i).re) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = δ * (∑ i : QubitIdx n, ((Uᴴ * τ.mat * U) i i).re +
               ∑ i : QubitIdx n, ((Uᴴ * σ.mat * U) i i).re) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = δ * (τ.mat.trace.re + σ.mat.trace.re) := by rw [hτ_diag.2, hσ_diag.2]
      _ = 2 * δ := by rw [τ.trace_eq_one, σ.trace_eq_one]; simp; ring
  unfold traceDist
  linarith

/-! ### Explicit `T`-state distillation stabilizer instrument -/

/-- Product state of `s` data+tag blocks corresponding to flag outcomes `b : Fin s → Bool`,
ordered from index `0` to `s - 1` (`|dataTag(b 0)⟩ ⊗ ... ⊗ |dataTag(b (s-1))⟩`). -/
noncomputable def dataTagWord (m r : ℕ) : ∀ (s : ℕ), (Fin s → Bool) → QubitVec ((m + r) * s)
  | 0, _ => fun _ => 1
  | s + 1, b =>
      fun x =>
        (if b 0 then dataTagV m r else dataTagU m r)
          (fun i => x ⟨i.1, by rw [Nat.mul_succ]; omega⟩) *
        dataTagWord m r s (fun j => b j.succ)
          (fun i => x ⟨(m + r) + i.1, by rw [Nat.mul_succ]; omega⟩)

lemma dataTagWord_normSq (m r : ℕ) :
    ∀ (s : ℕ) (b : Fin s → Bool), qNormSq (dataTagWord m r s b) = 1
  | 0, _ => by simp [qNormSq, dataTagWord]
  | s + 1, b => by
      let e : QubitIdx ((m + r) * (s + 1)) ≃ QubitIdx (m + r) × QubitIdx ((m + r) * s) :=
        (Equiv.arrowCongr (finCongr (by rw [Nat.mul_succ]; omega : (m + r) * (s + 1) = (m + r) + (m + r) * s))
          (Equiv.refl Bool)).trans (splitEquiv (m + r) ((m + r) * s) Bool)
      unfold qNormSq
      rw [Fintype.sum_equiv e _ (fun p =>
        Complex.normSq ((if b 0 then dataTagV m r else dataTagU m r) p.1) *
        Complex.normSq (dataTagWord m r s (fun j => b j.succ) p.2)) (fun x => by
          dsimp only [dataTagWord]
          rw [Complex.normSq_mul]
          congr 2 <;> funext i <;>
            simp [e, splitEquiv, finCongr])]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      change qNormSq (if b 0 then dataTagV m r else dataTagU m r) *
        qNormSq (dataTagWord m r s (fun j => b j.succ)) = 1
      rw [dataTagWord_normSq m r s]
      cases hb : b 0
      · simp [dataTagU_normSq]
      · simp [dataTagV_normSq]

/-- Extract the `t`-th index (`0 ≤ t < k`) where `b : Fin s → Bool` is `true`, given `k ≤ wordWeight b`. -/
def kthTrueIdx {s : ℕ} (b : Fin s → Bool) (k : ℕ) (hk : k ≤ wordWeight b) : Fin k → Fin s :=
  fun t =>
    let S : Finset (Fin s) := Finset.univ.filter (fun i => b i = true)
    have hcard : k ≤ S.card := by simpa [S, wordWeight] using hk
    S.orderEmbOfFin rfl ⟨t.1, lt_of_lt_of_le t.2 hcard⟩

lemma kthTrueIdx_injective {s : ℕ} (b : Fin s → Bool) (k : ℕ) (hk : k ≤ wordWeight b) :
    Function.Injective (kthTrueIdx b k hk) := by
  intro t₁ t₂ h
  dsimp [kthTrueIdx] at h
  have h1 := (Finset.orderEmbOfFin (Finset.univ.filter (fun i : Fin s => b i = true)) rfl).injective h
  exact Fin.ext (by simpa using congrArg Fin.val h1)

lemma kthTrueIdx_true {s : ℕ} (b : Fin s → Bool) (k : ℕ) (hk : k ≤ wordWeight b) (t : Fin k) :
    b (kthTrueIdx b k hk t) = true := by
  dsimp [kthTrueIdx]
  have hmem := Finset.orderEmbOfFin_mem (Finset.univ.filter (fun i : Fin s => b i = true)) rfl
    ⟨t.1, lt_of_lt_of_le t.2 (by simpa [wordWeight] using hk)⟩
  exact (Finset.mem_filter.mp hmem).2

/-- Injectively embed the `m * k` target data qubit positions into the `(m + r) * s` measured
data+tag qubits by picking the `m` data qubits of each winning block `kthTrueIdx b k hk t`. -/
def extractEmb (m r s k : ℕ) (b : Fin s → Bool) (hk : k ≤ wordWeight b) :
    Fin (m * k) ↪ Fin ((m + r) * s) where
  toFun i :=
    if hm : m = 0 then Fin.elim0 (by subst hm; simp at i; exact i)
    else
      let t : Fin k := ⟨i.1 / m, Nat.div_lt_of_lt_mul i.2⟩
      let d : Fin m := ⟨i.1 % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩
      ⟨(m + r) * (kthTrueIdx b k hk t).1 + d.1, by
        have ht := (kthTrueIdx b k hk t).2
        have hd := d.2
        have h1 : (m + r) * (kthTrueIdx b k hk t).1 + (m + r) ≤ (m + r) * s := by
          have := Nat.mul_le_mul_left (m + r) (Nat.succ_le_of_lt ht)
          simpa [Nat.mul_succ] using this
        omega⟩
  inj' := by
    intro i₁ i₂ h
    by_cases hm : m = 0
    · subst hm; exact Fin.elim0 (by simp at i₁; exact i₁)
    · simp only [dif_neg hm] at h
      have hval := congrArg Fin.val h
      dsimp only at hval
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      have hmod1 : i₁.1 % m < m + r := lt_of_lt_of_le (Nat.mod_lt _ hmpos) (Nat.le_add_right m r)
      have hmod2 : i₂.1 % m < m + r := lt_of_lt_of_le (Nat.mod_lt _ hmpos) (Nat.le_add_right m r)
      have hdiv_eq : (kthTrueIdx b k hk ⟨i₁.1 / m, Nat.div_lt_of_lt_mul i₁.2⟩).1 =
          (kthTrueIdx b k hk ⟨i₂.1 / m, Nat.div_lt_of_lt_mul i₂.2⟩).1 := by
        have h1 : ((m + r) * (kthTrueIdx b k hk ⟨i₁.1 / m, Nat.div_lt_of_lt_mul i₁.2⟩).1 + i₁.1 % m) / (m + r) =
            (kthTrueIdx b k hk ⟨i₁.1 / m, Nat.div_lt_of_lt_mul i₁.2⟩).1 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod1, add_zero]
        have h2 : ((m + r) * (kthTrueIdx b k hk ⟨i₂.1 / m, Nat.div_lt_of_lt_mul i₂.2⟩).1 + i₂.1 % m) / (m + r) =
            (kthTrueIdx b k hk ⟨i₂.1 / m, Nat.div_lt_of_lt_mul i₂.2⟩).1 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod2, add_zero]
        rw [← h1, ← h2, hval]
      have ht_eq : i₁.1 / m = i₂.1 / m := by
        have := kthTrueIdx_injective b k hk (Fin.ext hdiv_eq)
        exact congrArg Fin.val this
      have hr_eq : i₁.1 % m = i₂.1 % m := by
        rw [hdiv_eq] at hval; omega
      exact Fin.ext (by rw [← Nat.div_add_mod i₁.1 m, ← Nat.div_add_mod i₂.1 m, ht_eq, hr_eq])

/-- Extend an embedding `f : Fin a ↪ Fin b` (with `a ≤ b`) to a permutation of `Fin b`
whose action on the first `a` indices is `f`. -/
noncomputable def extendEmbToPerm {a b : ℕ} (h : a ≤ b) (f : Fin a ↪ Fin b) : Equiv.Perm (Fin b) := by
  let S : Finset (Fin b) := Finset.univ.image f
  let Sc : Finset (Fin b) := Sᶜ
  have hSc_card : Sc.card = b - a := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ f.injective,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  let g : Fin (b - a) ≃ {x : Fin b // x ∈ Sc} :=
    (Fintype.equivFinOfCardEq (by simp [hSc_card])).symm
  refine Equiv.ofBijective (fun i : Fin b =>
    if hi : i.1 < a then f ⟨i.1, hi⟩
    else (g ⟨i.1 - a, by omega⟩).1) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  intro i₁ i₂ heq
  dsimp only at heq
  split_ifs at heq with h1 h2 h2
  · exact Fin.ext (by simpa using congrArg Fin.val (f.injective heq))
  · exfalso
    have hmem : f ⟨i₁.1, h1⟩ ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ _)
    have hnot : (g ⟨i₂.1 - a, by omega⟩).1 ∈ Sc := (g _).2
    rw [← heq] at hnot
    exact (Finset.mem_compl.mp hnot) hmem
  · exfalso
    have hmem : f ⟨i₂.1, h2⟩ ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ _)
    have hnot : (g ⟨i₁.1 - a, by omega⟩).1 ∈ Sc := (g _).2
    rw [heq] at hnot
    exact (Finset.mem_compl.mp hnot) hmem
  · have hg := g.injective (Subtype.ext heq)
    have hsub := congrArg Fin.val hg
    exact Fin.ext (by dsimp at hsub; omega)

lemma extendEmbToPerm_apply_lt {a b : ℕ} (h : a ≤ b) (f : Fin a ↪ Fin b) (i : Fin a) :
    extendEmbToPerm h f ⟨i.1, lt_of_lt_of_le i.2 h⟩ = f i := by
  simp [extendEmbToPerm, i.2]

/-- Permutation on `blockSize m r * (j + 1) + (m + r) * s` such that precomposition
maps `[0 .. blockSize m r * j - 1]` to `[1 .. blockSize m r * j]`, maps `blockSize m r * j`
(the flag of block `j`) to `0`, and fixes indices `> blockSize m r * j`. -/
def hoistFlagPerm (m r j s : ℕ) :
    Equiv.Perm (Fin (blockSize m r * (j + 1) + (m + r) * s)) where
  toFun k :=
    if h1 : k.1 < blockSize m r * j then ⟨k.1 + 1, by dsimp [blockSize]; nlinarith⟩
    else if h2 : k.1 = blockSize m r * j then ⟨0, by dsimp [blockSize]; nlinarith⟩
    else k
  invFun i :=
    if h1 : i.1 = 0 then ⟨blockSize m r * j, by dsimp [blockSize]; nlinarith⟩
    else if h2 : i.1 ≤ blockSize m r * j then ⟨i.1 - 1, by
      have : blockSize m r * j < blockSize m r * (j + 1) := by
        rw [Nat.mul_succ]; dsimp [blockSize]; omega
      omega⟩
    else i
  left_inv k := by
    apply Fin.ext; dsimp only; have hk := k.2
    by_cases h1 : k.1 < blockSize m r * j
    · simp only [h1, ↓reduceDIte, show k.1 + 1 ≠ 0 by omega,
        show k.1 + 1 ≤ blockSize m r * j by omega]; omega
    · by_cases h2 : k.1 = blockSize m r * j
      · simp [h2]
      · simp only [h1, h2, ↓reduceDIte, show k.1 ≠ 0 by omega,
          show ¬(k.1 ≤ blockSize m r * j) by omega]
  right_inv i := by
    apply Fin.ext; dsimp only; have hi := i.2
    by_cases h1 : i.1 = 0
    · simp only [h1, ↓reduceDIte, show ¬(blockSize m r * j < blockSize m r * j) by omega]
    · by_cases h2 : i.1 ≤ blockSize m r * j
      · simp only [h1, h2, ↓reduceDIte, show i.1 - 1 < blockSize m r * j by omega]; omega
      · simp only [h1, h2, ↓reduceDIte, show ¬(i.1 < blockSize m r * j) by omega,
          show i.1 ≠ blockSize m r * j by omega]

lemma hoistFlagPerm_val (m r j s : ℕ) (k : Fin (blockSize m r * (j + 1) + (m + r) * s)) :
    (hoistFlagPerm m r j s k).1 =
      if k.1 < blockSize m r * j then k.1 + 1
      else if k.1 = blockSize m r * j then 0
      else k.1 := by
  simp only [hoistFlagPerm, Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- Base-case distillation instrument on `(m + r) * s` measured data+tag qubits with known flag
outcomes `b : Fin s → Bool`: if `k ≤ wordWeight b`, extracts `k` copies of `|T⟩^{⊗ m}` and discards
the rest; otherwise discards everything and prepares `|0⟩^{⊗ (m * k)}`. -/
noncomputable def distillExtract (m r s k : ℕ) (b : Fin s → Bool) :
    StabilizerInstrument ((m + r) * s) (m * k) :=
  if hk : k ≤ wordWeight b then
    have hle : m * k ≤ (m + r) * s := by
      have hws : wordWeight b ≤ s := by
        simpa [wordWeight] using Finset.card_filter_le (Finset.univ : Finset (Fin s)) _
      exact Nat.mul_le_mul (Nat.le_add_right m r) (le_trans hk hws)
    let σ := (extendEmbToPerm hle (extractEmb m r s k b hk)).symm
    .comp (.clifford (permCliffordMat σ) (permCliffordMat_isClifford σ))
      (fun _ => .comp (castInstrument (by omega : (m + r) * s = m * k + ((m + r) * s - m * k)))
        (fun _ => discardRightInstrument (m * k) ((m + r) * s - m * k)))
  else
    .comp (castInstrument (by omega : (m + r) * s = (m + r) * s + 0))
      (fun _ => .comp (discardLeftInstrument ((m + r) * s) 0)
        (fun _ => .comp (.ancilla 0 (m * k))
          (fun _ => castInstrument (zero_add (m * k)))))

/-- Recursive flag-measurement + conditional extraction stabilizer instrument. -/
noncomputable def distillAux (m r k : ℕ) :
    ∀ (j s : ℕ), (Fin s → Bool) →
      StabilizerInstrument (blockSize m r * j + (m + r) * s) (m * k)
  | 0, s, b =>
      .comp (castInstrument (by simp : blockSize m r * 0 + (m + r) * s = (m + r) * s))
        (fun _ => distillExtract m r s k b)
  | j + 1, s, b =>
      .comp (.clifford (permCliffordMat (hoistFlagPerm m r j s)) (permCliffordMat_isClifford _))
        (fun _ => .comp (castInstrument (by
            dsimp [blockSize]; ring :
            blockSize m r * (j + 1) + (m + r) * s = 1 + (blockSize m r * j + (m + r) * (s + 1))))
          (fun _ => .comp (.measFirst (blockSize m r * j + (m + r) * (s + 1)))
            (fun c => distillAux m r k j (s + 1) (Fin.cons (decide (c ≠ 0)) b))))

/-- Complete `T`-state distillation stabilizer instrument from `j` copies of `ρ_r` to `m * k` qubits. -/
noncomputable def distillInstrument (m r j k : ℕ) :
    StabilizerInstrument (blockSize m r * j) (m * k) :=
  .comp (castInstrument (by simp : blockSize m r * j = blockSize m r * j + (m + r) * 0))
    (fun _ => distillAux m r k j 0 Fin.elim0)

/-- Product vector representation of `dataTagWord m r s b` as a product over single qubits. -/
noncomputable def dataTagWordQubit (m r s : ℕ) (b : Fin s → Bool) (i : Fin ((m + r) * s)) :
    QubitVec 1 :=
  if h : m + r = 0 then ket0
  else
    let blk : Fin s := ⟨i.1 / (m + r), Nat.div_lt_of_lt_mul i.2⟩
    let pos := i.1 % (m + r)
    if b blk then (if pos < m then ketT else ketPlus)
    else ket0

lemma dataTagWord_eq_prod (m r : ℕ) :
    ∀ (s : ℕ) (b : Fin s → Bool) (x : QubitIdx ((m + r) * s)),
      dataTagWord m r s b x = ∏ i : Fin ((m + r) * s), dataTagWordQubit m r s b i (fun _ => x i)
  | 0, b, x => by simp [dataTagWord]
  | s + 1, b, x => by
      dsimp only [dataTagWord]
      rw [dataTagWord_eq_prod m r s (fun j => b j.succ)]
      have hhead : (if b 0 then dataTagV m r else dataTagU m r)
          (fun i : Fin (m + r) => x ⟨i.1, by rw [Nat.mul_succ]; omega⟩) =
          ∏ i : Fin (m + r), dataTagWordQubit m r (s + 1) b ⟨i.1, by rw [Nat.mul_succ]; omega⟩
            (fun _ => x ⟨i.1, by rw [Nat.mul_succ]; omega⟩) := by
        by_cases hmr : m + r = 0
        · have hm0 : m = 0 := by omega
          have hr0 : r = 0 := by omega
          subst hm0; subst hr0
          cases b 0 <;> simp [dataTagU, dataTagV, vecTensor, vecPow]
        · have hmr_pos : 0 < m + r := Nat.pos_of_ne_zero hmr
          cases hb : b 0
          · simp only [Bool.false_eq_true, ↓reduceIte, dataTagU, vecTensor, vecPow, splitIdx,
              splitEquiv, Equiv.coe_fn_mk]
            rw [Fin.prod_univ_add]
            congr 1
            · refine Finset.prod_congr rfl fun i _ => ?_
              have hdiv : i.1 / (m + r) = 0 := Nat.div_eq_of_lt (by omega)
              simp only [dataTagWordQubit, dif_neg hmr, Fin.coe_castAdd]
              have hblk : ∀ h, (⟨i.1 / (m + r), h⟩ : Fin (s + 1)) = 0 := fun _ => Fin.ext hdiv
              rw [hblk, hb]; simp
            · refine Finset.prod_congr rfl fun i _ => ?_
              have hdiv : (m + i.1) / (m + r) = 0 := Nat.div_eq_of_lt (by omega)
              simp only [dataTagWordQubit, dif_neg hmr, Fin.coe_natAdd]
              have hblk : ∀ h, (⟨(m + i.1) / (m + r), h⟩ : Fin (s + 1)) = 0 := fun _ => Fin.ext hdiv
              rw [hblk, hb]; simp
          · simp only [↓reduceIte, dataTagV, vecTensor, vecPow, splitIdx, splitEquiv,
              Equiv.coe_fn_mk]
            rw [Fin.prod_univ_add]
            congr 1
            · refine Finset.prod_congr rfl fun i _ => ?_
              have hdiv : i.1 / (m + r) = 0 := Nat.div_eq_of_lt (by omega)
              have hmod : i.1 % (m + r) = i.1 := Nat.mod_eq_of_lt (by omega)
              simp only [dataTagWordQubit, dif_neg hmr, Fin.coe_castAdd]
              have hblk : ∀ h, (⟨i.1 / (m + r), h⟩ : Fin (s + 1)) = 0 := fun _ => Fin.ext hdiv
              simp only [hblk, hb, hmod, i.2, ↓reduceIte]
            · refine Finset.prod_congr rfl fun i _ => ?_
              have hdiv : (m + i.1) / (m + r) = 0 := Nat.div_eq_of_lt (by omega)
              have hmod : (m + i.1) % (m + r) = m + i.1 := Nat.mod_eq_of_lt (by omega)
              simp only [dataTagWordQubit, dif_neg hmr, Fin.coe_natAdd]
              have hblk : ∀ h, (⟨(m + i.1) / (m + r), h⟩ : Fin (s + 1)) = 0 := fun _ => Fin.ext hdiv
              simp only [hblk, hb, hmod, show ¬(m + i.1 < m) by omega, ↓reduceIte]
      have htail : (∏ i : Fin ((m + r) * s), dataTagWordQubit m r s (fun j => b j.succ) i
          (fun _ => x ⟨(m + r) + i.1, by rw [Nat.mul_succ]; omega⟩)) =
          ∏ i : Fin ((m + r) * s), dataTagWordQubit m r (s + 1) b ⟨(m + r) + i.1, by rw [Nat.mul_succ]; omega⟩
            (fun _ => x ⟨(m + r) + i.1, by rw [Nat.mul_succ]; omega⟩) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hmr : m + r = 0
        · simp [dataTagWordQubit, hmr]
        · have hmr_pos : 0 < m + r := Nat.pos_of_ne_zero hmr
          have hdiv : ((m + r) + i.1) / (m + r) = i.1 / (m + r) + 1 := by
            rw [Nat.add_div_left _ hmr_pos, add_comm]
          have hmod : ((m + r) + i.1) % (m + r) = i.1 % (m + r) := Nat.add_mod_left _ _
          simp only [dataTagWordQubit, dif_neg hmr]
          have hblk : ∀ h, (⟨((m + r) + i.1) / (m + r), h⟩ : Fin (s + 1)) =
              (⟨i.1 / (m + r), Nat.div_lt_of_lt_mul i.2⟩ : Fin s).succ :=
            fun _ => Fin.ext (by simp [hdiv])
          rw [hblk, hmod]
      rw [hhead, htail]
      symm
      rw [Fintype.prod_equiv (finCongr (by rw [Nat.mul_succ]; omega : (m + r) * (s + 1) = (m + r) + (m + r) * s))
        (fun i => dataTagWordQubit m r (s + 1) b i (fun _ => x i))
        (fun i => dataTagWordQubit m r (s + 1) b ⟨i.1, by rw [Nat.mul_succ]; omega⟩ (fun _ => x ⟨i.1, by rw [Nat.mul_succ]; omega⟩))
        (fun i => by congr 1)]
      rw [Fin.prod_univ_add]; rfl

lemma dataTagWordQubit_normSq (m r s : ℕ) (b : Fin s → Bool) (i : Fin ((m + r) * s)) :
    qNormSq (dataTagWordQubit m r s b i) = 1 := by
  dsimp only [dataTagWordQubit]
  split_ifs
  · exact ket0_normSq
  · exact ketT_normSq
  · exact ketPlus_normSq
  · exact ket0_normSq

/-- Correctness of `distillExtract` on a pure measured data+tag word state `proj (dataTagWord m r s b)`. -/
lemma detStabilizerApply_distillExtract (m r s k : ℕ) (b : Fin s → Bool)
    (σ : DensityMatrix ((m + r) * s)) (hσ : σ.mat = proj (dataTagWord m r s b)) :
    (detStabilizerApply (distillExtract m r s k b) σ).mat =
      if k ≤ wordWeight b then proj (vecPow ketT (m * k))
      else (pureZero (m * k)).toDensityMatrix.mat := by
  dsimp only [distillExtract]
  split_ifs with hk
  · have hle : m * k ≤ (m + r) * s := by
      have hws : wordWeight b ≤ s := by
        simpa [wordWeight] using Finset.card_filter_le (Finset.univ : Finset (Fin s)) _
      exact Nat.mul_le_mul (Nat.le_add_right m r) (le_trans hk hws)
    set perm := extendEmbToPerm hle (extractEmb m r s k b hk)
    rw [detStabilizerApply_comp_det _ _ σ rfl, detStabilizerApply_clifford]
    rw [detStabilizerApply_comp_det _ _ _ (castInstrument_apply_card _ _)]
    ext x y
    rw [detStabilizerApply_discardRight_mat]
    simp_rw [castInstrument_detApply_mat]
    have hcliff : (cliffordDM (permCliffordMat perm.symm) (permCliffordMat_isClifford perm.symm) σ).mat =
        proj ((permCliffordMat perm.symm).mulVec (dataTagWord m r s b)) := by
      simp only [cliffordDM, hσ, clifford_proj]
    rw [hcliff]
    -- Show that (permCliffordMat perm.symm).mulVec (dataTagWord m r s b) factors as vecPow ketT (m * k) ⊗ rest
    let rest : QubitVec ((m + r) * s - m * k) := fun c =>
      ∏ j : Fin ((m + r) * s - m * k),
        dataTagWordQubit m r s b (perm ⟨m * k + j.1, by omega⟩) (fun _ => c j)
    have hrest_norm : ∑ c : QubitIdx ((m + r) * s - m * k), rest c * star (rest c) = 1 := by
      have hprod : ∀ c : QubitIdx ((m + r) * s - m * k),
          rest c * star (rest c) =
          ∏ j : Fin ((m + r) * s - m * k),
            (dataTagWordQubit m r s b (perm ⟨m * k + j.1, by omega⟩) (fun _ => c j) *
             star (dataTagWordQubit m r s b (perm ⟨m * k + j.1, by omega⟩) (fun _ => c j))) := by
        intro c; dsimp only [rest]; rw [star_prod, ← Finset.prod_mul_distrib]
      simp_rw [hprod]
      rw [← Fintype.prod_sum (fun (j : Fin ((m + r) * s - m * k)) (a : Bool) =>
        dataTagWordQubit m r s b (perm ⟨m * k + j.1, by omega⟩) (fun _ => a) *
        star (dataTagWordQubit m r s b (perm ⟨m * k + j.1, by omega⟩) (fun _ => a)))]
      refine Finset.prod_eq_one fun j _ => ?_
      have hn := dataTagWordQubit_normSq m r s b (perm ⟨m * k + j.1, by omega⟩)
      have h1 : (∑ a : Bool,
          dataTagWordQubit m r s b (perm ⟨m * k + j.1, by omega⟩) (fun _ => a) *
          star (dataTagWordQubit m r s b (perm ⟨m * k + j.1, by omega⟩) (fun _ => a))) =
          ((qNormSq (dataTagWordQubit m r s b (perm ⟨m * k + j.1, by omega⟩)) : ℝ) : ℂ) := by
        unfold qNormSq
        let e1 : QubitIdx 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
        rw [Fintype.sum_equiv e1 _ (fun a => Complex.normSq
          (dataTagWordQubit m r s b (perm ⟨m * k + j.1, by omega⟩) (fun _ => a))) (fun z => by
            have hz : (fun _ : Fin 1 => e1 z) = z := by funext l; fin_cases l; rfl
            rw [hz])]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => complex_mul_star _
      rw [h1, hn, Complex.ofReal_one]
    have hvec_fac : ∀ (hcast : (m + r) * s = m * k + ((m + r) * s - m * k))
        (u : QubitIdx (m * k)) (c : QubitIdx ((m + r) * s - m * k)),
        (permCliffordMat perm.symm).mulVec (dataTagWord m r s b)
          (fun i => joinIdx u c (Fin.cast hcast i)) =
        vecPow ketT (m * k) u * rest c := by
      intro hcast u c
      rw [permCliffordMat_mulVec]
      simp only [Function.comp_apply, dataTagWord_eq_prod]
      rw [← Fintype.prod_equiv perm
        (fun i => dataTagWordQubit m r s b (perm i)
          (fun _ => joinIdx u c (Fin.cast hcast (perm.symm (perm i)))))
        (fun j => dataTagWordQubit m r s b j
          (fun _ => joinIdx u c (Fin.cast hcast (perm.symm j))))
        (fun _ => rfl)]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.prod_equiv (finCongr hcast)
        (fun i => dataTagWordQubit m r s b (perm i) (fun _ => joinIdx u c (Fin.cast hcast i)))
        (fun i : Fin (m * k + ((m + r) * s - m * k)) =>
          dataTagWordQubit m r s b (perm ⟨i.1, by omega⟩) (fun _ => joinIdx u c i))
        (fun i => by congr 1)]
      rw [Fin.prod_univ_add]
      congr 1
      · unfold vecPow
        refine Finset.prod_congr rfl fun i _ => ?_
        have hjoin : joinIdx u c (Fin.castAdd ((m + r) * s - m * k) i) = u i :=
          joinIdx_apply_lt u c _ i.2
        rw [hjoin]
        simp only [Fin.val_castAdd]
        have hperm_i : perm ⟨i.1, by omega⟩ = extractEmb m r s k b hk i :=
          extendEmbToPerm_apply_lt hle (extractEmb m r s k b hk) i
        rw [hperm_i]
        have hm0 : m ≠ 0 := by
          intro hm; subst hm; simp at i; exact Fin.elim0 i
        have hmr0 : m + r ≠ 0 := by omega
        have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        have hmod_lt : i.1 % m < m := Nat.mod_lt _ hmpos
        have hmod_lt_mr : i.1 % m < m + r := lt_of_lt_of_le hmod_lt (Nat.le_add_right m r)
        simp only [dataTagWordQubit, dif_neg hmr0, extractEmb, Function.Embedding.coeFn_mk,
          dif_neg hm0]
        have hdiv : ((m + r) * (kthTrueIdx b k hk ⟨i.1 / m, Nat.div_lt_of_lt_mul i.2⟩).1 + i.1 % m) / (m + r) =
            (kthTrueIdx b k hk ⟨i.1 / m, Nat.div_lt_of_lt_mul i.2⟩).1 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod_lt_mr, add_zero]
        have hmod : ((m + r) * (kthTrueIdx b k hk ⟨i.1 / m, Nat.div_lt_of_lt_mul i.2⟩).1 + i.1 % m) % (m + r) =
            i.1 % m := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt_mr]
        have hblk : ∀ h, (⟨((m + r) * (kthTrueIdx b k hk ⟨i.1 / m, Nat.div_lt_of_lt_mul i.2⟩).1 + i.1 % m) / (m + r), h⟩ : Fin s) =
            kthTrueIdx b k hk ⟨i.1 / m, Nat.div_lt_of_lt_mul i.2⟩ := fun _ => Fin.ext hdiv
        simp only [hblk, kthTrueIdx_true, hmod, hmod_lt, ↓reduceIte]
      · dsimp only [rest]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hjoin : joinIdx u c (Fin.natAdd (m * k) j) = c j := by
          rw [joinIdx_apply_ge u c _ (by dsimp; omega)]
          congr 1; apply Fin.ext; dsimp; omega
        rw [hjoin]; simp only [Fin.val_natAdd]
    simp only [proj, Matrix.of_apply, hvec_fac, star_mul']
    have hpull : ∀ c : QubitIdx ((m + r) * s - m * k),
        vecPow ketT (m * k) x * rest c * (star (vecPow ketT (m * k) y) * star (rest c)) =
        (vecPow ketT (m * k) x * star (vecPow ketT (m * k) y)) * (rest c * star (rest c)) := fun c => by ring
    simp_rw [hpull, ← Finset.mul_sum, hrest_norm, mul_one]
  · -- Shortage branch: discard all and prepare |0⟩^{⊗ (m * k)}
    rw [detStabilizerApply_comp_det _ _ σ (castInstrument_apply_card _ σ)]
    rw [detStabilizerApply_comp_det _ _ _ (discardLeftInstrument_apply_card ((m + r) * s) 0 _)]
    rw [detStabilizerApply_comp_det _ _ _ rfl, detStabilizerApply_ancilla]
    ext x y
    rw [castInstrument_detApply_mat]
    set ρ0 := detStabilizerApply (discardLeftInstrument ((m + r) * s) 0)
      (detStabilizerApply (castInstrument (by omega : (m + r) * s = (m + r) * s + 0)) σ)
    have hρ0 : ρ0.mat (Fin.elim0) (Fin.elim0) = 1 := by
      have htr := ρ0.trace_eq_one
      simp only [Matrix.trace, Matrix.diag] at htr
      have huniq : (Finset.univ : Finset (QubitIdx 0)) = {Fin.elim0} := by
        ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact Fin.elim0 i
      rw [huniq, Finset.sum_singleton] at htr
      exact htr
    simp only [dmTensor, matTensor, PureState.toDensityMatrix, Matrix.of_apply, proj]
    have h1 : (splitIdx (fun i : Fin (0 + m * k) => x (Fin.cast (zero_add (m * k)) i))).1 = Fin.elim0 := by
      funext i; exact Fin.elim0 i
    have h2 : (splitIdx (fun i : Fin (0 + m * k) => y (Fin.cast (zero_add (m * k)) i))).1 = Fin.elim0 := by
      funext i; exact Fin.elim0 i
    have h3 : (splitIdx (fun i : Fin (0 + m * k) => x (Fin.cast (zero_add (m * k)) i))).2 = x := by
      funext i; simp [splitIdx, splitEquiv]
    have h4 : (splitIdx (fun i : Fin (0 + m * k) => y (Fin.cast (zero_add (m * k)) i))).2 = y := by
      funext i; simp [splitIdx, splitEquiv]
    rw [h1, h2, h3, h4, hρ0, one_mul]

/-- Shortage probability `P(wordWeight a + w < k)` for `a ~ Bin(j, q)`. -/
def shortageProbOffset (q : ℝ) (j w k : ℕ) : ℝ :=
  ∑ a : Fin j → Bool, if wordWeight a + w < k then wordProb q a else 0

lemma shortageProbOffset_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j w k : ℕ) :
    0 ≤ shortageProbOffset q j w k :=
  Finset.sum_nonneg fun a _ => by split_ifs <;> [exact wordProb_nonneg hq0 hq1 a; exact le_refl 0]

lemma shortageProbOffset_succ (q : ℝ) (j w k : ℕ) :
    shortageProbOffset q (j + 1) w k =
      (1 - q) * shortageProbOffset q j w k + q * shortageProbOffset q j (w + 1) k := by
  unfold shortageProbOffset
  let e : (Fin (j + 1) → Bool) ≃ (Fin j → Bool) × Bool :=
    { toFun := fun a => (fun i => a i.castSucc, a (Fin.last j))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun a => by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc]
        · intro i'; simp [Fin.snoc]
      right_inv := fun ⟨a, b⟩ => by
        ext i
        · simp [Fin.snoc]
        · simp [Fin.snoc] }
  rw [Fintype.sum_equiv e _ (fun p : (Fin j → Bool) × Bool =>
    if wordWeight p.1 + (if p.2 then 1 else 0) + w < k then
      wordProb q p.1 * (if p.2 then q else 1 - q)
    else 0) (fun a => by
      have hprob : wordProb q a = wordProb q (e a).1 * (if (e a).2 then q else 1 - q) := by
        unfold wordProb
        rw [Fin.prod_univ_castSucc]; rfl
      have hwt : wordWeight a = wordWeight (e a).1 + (if (e a).2 then 1 else 0) := by
        unfold wordWeight
        have h1 : ∀ {n : ℕ} (f : Fin n → Bool),
            (Finset.univ.filter (fun i : Fin n => f i = true)).card =
            ∑ i : Fin n, if f i then 1 else 0 := fun f => by
          rw [Finset.card_filter]
        rw [h1, h1, Fin.sum_univ_castSucc]; rfl
      rw [hprob, hwt])]
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  rw [add_comm]
  congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by
      have : wordWeight a + 1 + w < k ↔ wordWeight a + (w + 1) < k := by omega
      simp only [this]; split_ifs <;> ring

lemma detStabilizerApply_distillAux {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m r k : ℕ) :
    ∀ (j s : ℕ) (b : Fin s → Bool) (σ : DensityMatrix ((m + r) * s)),
      σ.mat = proj (dataTagWord m r s b) →
      (detStabilizerApply (distillAux m r k j s b)
        (dmTensor (dmPow (rhoFlag q hq0.le hq1.le m r) j) σ)).mat =
      ((1 - shortageProbOffset q j (wordWeight b) k : ℝ) : ℂ) • proj (vecPow ketT (m * k)) +
      ((shortageProbOffset q j (wordWeight b) k : ℝ) : ℂ) • (pureZero (m * k)).toDensityMatrix.mat
  | 0, s, b, σ, hσ => by
      dsimp only [distillAux]
      rw [detStabilizerApply_comp_det _ _ _ (castInstrument_apply_card _ _)]
      have hcast_eq : (detStabilizerApply (castInstrument (by simp :
          blockSize m r * 0 + (m + r) * s = (m + r) * s))
          (dmTensor (dmPow (rhoFlag q hq0.le hq1.le m r) 0) σ)).mat = proj (dataTagWord m r s b) := by
        ext x y
        rw [castInstrument_detApply_mat]
        simp only [dmTensor, matTensor, dmPow, Matrix.of_apply, hσ]
        have h1 : (splitIdx (fun i : Fin (blockSize m r * 0 + (m + r) * s) =>
            x (Fin.cast (by simp) i))).2 = x := by
          funext i; simp [splitIdx, splitEquiv]
        have h2 : (splitIdx (fun i : Fin (blockSize m r * 0 + (m + r) * s) =>
            y (Fin.cast (by simp) i))).2 = y := by
          funext i; simp [splitIdx, splitEquiv]
        rw [h1, h2]
        simp only [dmZero, Matrix.one_apply]
        rw [if_pos (by funext i; exact Fin.elim0 (Fin.cast (by simp) i)), one_mul]
      rw [detStabilizerApply_distillExtract m r s k b _ hcast_eq]
      have hsp : shortageProbOffset q 0 (wordWeight b) k = if wordWeight b < k then 1 else 0 := by
        unfold shortageProbOffset
        have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
          ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          funext i; exact Fin.elim0 i
        rw [huniq, Finset.sum_singleton]
        have hw0 : wordWeight (Fin.elim0 : Fin 0 → Bool) = 0 := by simp [wordWeight]
        have hp0 : wordProb q (Fin.elim0 : Fin 0 → Bool) = 1 := by simp [wordProb]
        rw [hw0, hp0, zero_add]
      rw [hsp]
      by_cases hk : k ≤ wordWeight b
      · rw [if_pos hk, if_neg (by omega : ¬(wordWeight b < k))]
        simp
      · rw [if_neg hk, if_pos (by omega : wordWeight b < k)]
        simp
  | j + 1, s, b, σ, hσ => by
      set ρ := rhoFlag q hq0.le hq1.le m r
      dsimp only [distillAux]
      rw [detStabilizerApply_comp_det _ _ _ rfl, detStabilizerApply_clifford]
      rw [detStabilizerApply_comp_det _ _ _ (castInstrument_apply_card _ _)]
      set τ := detStabilizerApply (castInstrument (by dsimp [blockSize]; ring :
          blockSize m r * (j + 1) + (m + r) * s = 1 + (blockSize m r * j + (m + r) * (s + 1))))
          (cliffordDM (permCliffordMat (hoistFlagPerm m r j s)) (permCliffordMat_isClifford _)
            (dmTensor (dmPow ρ (j + 1)) σ))
      rw [detStabilizerApply_comp_mat]
      dsimp only [StabilizerInstrument.apply]
      change ∑ i : Fin 2,
          ((if i = 0 then (measFirstOutcome τ false).1 else (measFirstOutcome τ true).1 : ℝ) : ℂ) •
            (detStabilizerApply (distillAux m r k j (s + 1) (Fin.cons (decide (i.1 ≠ 0)) b))
              (if i = 0 then (measFirstOutcome τ false).2 else (measFirstOutcome τ true).2)).mat = _
      rw [Fin.sum_univ_two]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Fin.val_zero, Fin.val_one,
        ne_eq, not_true_eq_false, decide_false, Nat.one_ne_zero, not_false_eq_true, decide_true]
      -- Compute the two measurement outcomes of τ on the hoisted flag qubit
      have hτ_mat : ∀ (flag : Bool) (u v : QubitIdx (blockSize m r * j + (m + r) * (s + 1))),
          τ.mat (joinIdx (fun _ => flag) u) (joinIdx (fun _ => flag) v) =
            ((if flag then q else 1 - q : ℝ) : ℂ) *
            (dmTensor (dmPow ρ j)
              { mat := proj (dataTagWord m r (s + 1) (Fin.cons flag b))
                posSemidef := proj_posSemidef _
                trace_eq_one := by rw [proj_trace, dataTagWord_normSq, Complex.ofReal_one] }).mat u v := by
        intro flag u v
        dsimp only [τ]
        rw [castInstrument_detApply_mat]
        simp only [cliffordDM, Matrix.mul_apply, Matrix.conjTranspose_apply, permCliffordMat,
          Matrix.of_apply]
        set pu : QubitIdx (blockSize m r * (j + 1) + (m + r) * s) :=
          (fun i => joinIdx (fun _ : Fin 1 => flag) u (Fin.cast (by dsimp [blockSize]; ring) i)) ∘
            hoistFlagPerm m r j s
        set pv : QubitIdx (blockSize m r * (j + 1) + (m + r) * s) :=
          (fun i => joinIdx (fun _ : Fin 1 => flag) v (Fin.cast (by dsimp [blockSize]; ring) i)) ∘
            hoistFlagPerm m r j s
        have h1 : ∀ z, (∑ w, (if w = pu then (1 : ℂ) else 0) * (dmTensor (dmPow ρ (j + 1)) σ).mat w z) =
            (dmTensor (dmPow ρ (j + 1)) σ).mat pu z := fun z => by simp
        simp_rw [h1]
        have h2 : ∀ z, (dmTensor (dmPow ρ (j + 1)) σ).mat pu z * star (if z = pv then (1 : ℂ) else 0) =
            if z = pv then (dmTensor (dmPow ρ (j + 1)) σ).mat pu pv else 0 := fun z => by
          split_ifs with h
          · subst h; simp
          · simp
        simp_rw [h2]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        -- Unpack dmTensor (dmPow ρ (j+1)) σ at (pu, pv)
        have hsplit_p : ∀ (w : QubitIdx (blockSize m r * j + (m + r) * (s + 1))),
            let pw : QubitIdx (blockSize m r * (j + 1) + (m + r) * s) :=
              (fun i => joinIdx (fun _ : Fin 1 => flag) w (Fin.cast (by dsimp [blockSize]; ring) i)) ∘
                hoistFlagPerm m r j s
            (splitIdx (splitIdx pw).1).1 = (splitIdx w).1 ∧
            (splitIdx (splitIdx (splitIdx pw).1).2).1 = (fun _ => flag) ∧
            (splitIdx (splitIdx (splitIdx pw).1).2).2 = (fun i : Fin (m + r) => (splitIdx w).2 ⟨i.1, by rw [Nat.mul_succ]; omega⟩) ∧
            (splitIdx pw).2 = (fun i : Fin ((m + r) * s) => (splitIdx w).2 ⟨(m + r) + i.1, by rw [Nat.mul_succ]; omega⟩) := by
          intro w
          refine ⟨?_, ?_, ?_, ?_⟩
          · funext i
            have hi : i.1 < blockSize m r * j := i.2
            simp only [splitIdx, Function.comp_apply]
            rw [joinIdx_apply_ge _ _ _ (by
              simp only [Fin.val_cast]; rw [hoistFlagPerm_val]
              simp only [Fin.val_castAdd, hi, ↓reduceIte]; omega)]
            congr 1; apply Fin.ext
            simp only [Fin.val_cast, Fin.val_castAdd]; rw [hoistFlagPerm_val]
            simp only [Fin.val_castAdd, hi, ↓reduceIte]; omega
          · funext i
            have hi0 : i.1 = 0 := by omega
            simp only [splitIdx, Function.comp_apply]
            have hval0 : ∀ k : Fin (blockSize m r * (j + 1) + (m + r) * s),
                k.1 = blockSize m r * j → (hoistFlagPerm m r j s k).1 = 0 := fun k hk => by
              rw [hoistFlagPerm_val, hk]; simp
            rw [joinIdx_apply_lt _ _ _ (by
              simp only [Fin.val_cast]
              rw [hval0 _ (by simp only [Fin.val_castAdd, Fin.val_natAdd, hi0, add_zero]; rfl)]
              omega)]
          · funext i
            simp only [splitIdx, Function.comp_apply]
            have hval1 : ∀ k : Fin (blockSize m r * (j + 1) + (m + r) * s),
                blockSize m r * j < k.1 → (hoistFlagPerm m r j s k).1 = k.1 := fun k hk => by
              rw [hoistFlagPerm_val]
              simp [show ¬(k.1 < blockSize m r * j) by omega, show k.1 ≠ blockSize m r * j by omega]
            have hk_eq : (Fin.castAdd ((m + r) * s)
                (Fin.natAdd ((blockSize m r).mul j) (Fin.natAdd 1 i))).1 =
                blockSize m r * j + (1 + i.1) := by
              simp only [Fin.val_castAdd, Fin.val_natAdd]; rfl
            rw [joinIdx_apply_ge _ _ _ (by
              simp only [Fin.val_cast]
              rw [hval1 _ (by rw [hk_eq]; omega), hk_eq]
              omega)]
            congr 1; apply Fin.ext
            simp only [Fin.val_cast, Fin.val_natAdd]
            rw [hval1 _ (by rw [hk_eq]; omega), hk_eq]; omega
          · funext i
            simp only [splitIdx, Function.comp_apply]
            have hstep : blockSize m r * (j + 1) = blockSize m r * j + (1 + (m + r)) := by
              rw [Nat.mul_succ]
            have hge2 : ¬(blockSize m r * (j + 1) + i.1 < blockSize m r * j) := by omega
            have hne2 : blockSize m r * (j + 1) + i.1 ≠ blockSize m r * j := by omega
            rw [joinIdx_apply_ge _ _ _ (by
              simp only [Fin.val_cast]; rw [hoistFlagPerm_val]
              simp only [Fin.val_natAdd, hge2, hne2, ↓reduceIte]; omega)]
            congr 1; apply Fin.ext
            simp only [Fin.val_cast, Fin.val_natAdd]; rw [hoistFlagPerm_val]
            simp only [Fin.val_natAdd, hge2, hne2, ↓reduceIte]; omega
        rcases hsplit_p u with ⟨hpu1, hpu2, hpu3, hpu4⟩
        rcases hsplit_p v with ⟨hpv1, hpv2, hpv3, hpv4⟩
        simp only [dmTensor, matTensor, dmPow, Matrix.of_apply, hσ, proj, dataTagWord]
        rw [hpu1, hpv1, hpu4, hpv4]
        -- Evaluate ρ.mat at ((splitIdx pu).1.2, (splitIdx pv).1.2)
        have hρ_eval : ρ.mat (splitIdx (splitIdx pu).1).2 (splitIdx (splitIdx pv).1).2 =
            ((if flag then q else 1 - q : ℝ) : ℂ) *
              ((if flag then dataTagV m r else dataTagU m r)
                (fun i : Fin (m + r) => (splitIdx u).2 ⟨i.1, by rw [Nat.mul_succ]; omega⟩) *
               star ((if flag then dataTagV m r else dataTagU m r)
                (fun i : Fin (m + r) => (splitIdx v).2 ⟨i.1, by rw [Nat.mul_succ]; omega⟩))) := by
          dsimp only [pu, pv]
          simp only [ρ, rhoFlag, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, proj,
            Matrix.of_apply, blockU, blockV, vecTensor, hpu2, hpv2, hpu3, hpv3, star_mul']
          cases flag
          · have h0 : ket0 (fun _ : Fin 1 => false) = 1 := by simp [ket0]
            have h1 : ket1 (fun _ : Fin 1 => false) = 0 := by simp [ket1]
            simp [h0, h1]
          · have h0 : ket0 (fun _ : Fin 1 => true) = 0 := by simp [ket0]
            have h1 : ket1 (fun _ : Fin 1 => true) = 1 := by simp [ket1]
            simp [h0, h1]
        rw [hρ_eval]
        simp only [Fin.cons_zero, Fin.cons_succ, star_mul']
        ring
      -- Now apply measFirstOutcome and the IH on both outcomes
      have hmeas : ∀ flag : Bool,
          (measFirstOutcome τ flag).1 = (if flag then q else 1 - q) ∧
          ((measFirstOutcome τ flag).2).mat =
            (dmTensor (dmPow ρ j)
              { mat := proj (dataTagWord m r (s + 1) (Fin.cons flag b))
                posSemidef := proj_posSemidef _
                trace_eq_one := by rw [proj_trace, dataTagWord_normSq, Complex.ofReal_one] }).mat := by
        intro flag
        set target : DensityMatrix (blockSize m r * j + (m + r) * (s + 1)) :=
          dmTensor (dmPow ρ j)
            { mat := proj (dataTagWord m r (s + 1) (Fin.cons flag b))
              posSemidef := proj_posSemidef _
              trace_eq_one := by rw [proj_trace, dataTagWord_normSq, Complex.ofReal_one] }
        have hblock : (Matrix.of fun u v => τ.mat (joinIdx (fun _ => flag) u) (joinIdx (fun _ => flag) v)) =
            ((if flag then q else 1 - q : ℝ) : ℂ) • target.mat := by
          ext u v; simpa [target] using hτ_mat flag u v
        have htr : (Matrix.of fun u v => τ.mat (joinIdx (fun _ => flag) u) (joinIdx (fun _ => flag) v)).trace.re =
            (if flag then q else 1 - q) := by
          rw [hblock, Matrix.trace_smul, target.trace_eq_one, smul_eq_mul, mul_one, Complex.ofReal_re]
        have hpos : 0 < (if flag then q else 1 - q : ℝ) := by cases flag <;> simp <;> linarith
        unfold measFirstOutcome; dsimp only
        rw [dif_pos (by rw [htr]; exact hpos)]
        refine ⟨htr, ?_⟩
        dsimp only
        rw [htr, hblock, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
          Complex.ofReal_one, one_smul]
      obtain ⟨hp0, hs0⟩ := hmeas false
      obtain ⟨hp1, hs1⟩ := hmeas true
      simp only [Bool.false_eq_true, ↓reduceIte] at hp0 hs0 hp1 hs1
      rw [hp0, hp1]
      have hst0 : (measFirstOutcome τ false).2 =
          dmTensor (dmPow ρ j)
            { mat := proj (dataTagWord m r (s + 1) (Fin.cons false b))
              posSemidef := proj_posSemidef _
              trace_eq_one := by rw [proj_trace, dataTagWord_normSq, Complex.ofReal_one] } :=
        DensityMatrix.ext hs0
      have hst1 : (measFirstOutcome τ true).2 =
          dmTensor (dmPow ρ j)
            { mat := proj (dataTagWord m r (s + 1) (Fin.cons true b))
              posSemidef := proj_posSemidef _
              trace_eq_one := by rw [proj_trace, dataTagWord_normSq, Complex.ofReal_one] } :=
        DensityMatrix.ext hs1
      rw [hst0, hst1]
      rw [detStabilizerApply_distillAux hq0 hq1 m r k j (s + 1) (Fin.cons false b) _ rfl,
        detStabilizerApply_distillAux hq0 hq1 m r k j (s + 1) (Fin.cons true b) _ rfl]
      have hw0 : wordWeight (Fin.cons false b) = wordWeight b := by
        unfold wordWeight
        have h1 : ∀ {n : ℕ} (f : Fin n → Bool),
            (Finset.univ.filter (fun i : Fin n => f i = true)).card =
            ∑ i : Fin n, if f i then 1 else 0 := fun f => by
          rw [Finset.card_filter]
        rw [h1, h1, Fin.sum_univ_succ]; simp
      have hw1 : wordWeight (Fin.cons true b) = wordWeight b + 1 := by
        unfold wordWeight
        have h1 : ∀ {n : ℕ} (f : Fin n → Bool),
            (Finset.univ.filter (fun i : Fin n => f i = true)).card =
            ∑ i : Fin n, if f i then 1 else 0 := fun f => by
          rw [Finset.card_filter]
        rw [h1, h1, Fin.sum_univ_succ]; simp [add_comm]
      rw [hw0, hw1, shortageProbOffset_succ]
      ext x y
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring

lemma detStabilizerApply_distillInstrument {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m r j k : ℕ) :
    (detStabilizerApply (distillInstrument m r j k)
      (dmPow (rhoFlag q hq0.le hq1.le m r) j)).mat =
      ((1 - shortageProbOffset q j 0 k : ℝ) : ℂ) • proj (vecPow ketT (m * k)) +
      ((shortageProbOffset q j 0 k : ℝ) : ℂ) • (pureZero (m * k)).toDensityMatrix.mat := by
  dsimp only [distillInstrument]
  rw [detStabilizerApply_comp_det _ _ _ (castInstrument_apply_card _ _)]
  let σ0 : DensityMatrix ((m + r) * 0) :=
    { mat := proj (dataTagWord m r 0 Fin.elim0)
      posSemidef := proj_posSemidef _
      trace_eq_one := by rw [proj_trace, dataTagWord_normSq, Complex.ofReal_one] }
  have hcast_eq : detStabilizerApply (castInstrument (by simp :
      blockSize m r * j = blockSize m r * j + (m + r) * 0)) (dmPow (rhoFlag q hq0.le hq1.le m r) j) =
      dmTensor (dmPow (rhoFlag q hq0.le hq1.le m r) j) σ0 := by
    apply DensityMatrix.ext
    ext x y
    rw [castInstrument_detApply_mat]
    simp only [dmTensor, matTensor, σ0, Matrix.of_apply, proj, dataTagWord, star_one, mul_one]
    congr 1 <;> (funext i; simp [splitIdx, splitEquiv])
  rw [hcast_eq]
  have hw0 : wordWeight (Fin.elim0 : Fin 0 → Bool) = 0 := by simp [wordWeight]
  simpa [hw0] using detStabilizerApply_distillAux hq0 hq1 m r k j 0 Fin.elim0 σ0 rfl

/-! ### Chebyshev tail bound for `Bin(j, q)` and asymptotic distillation rate `≥ q m` -/

lemma wordProb_coord_expect (q : ℝ) {j : ℕ} (i : Fin j) (f : Bool → ℝ) :
    ∑ a : Fin j → Bool, wordProb q a * f (a i) = (1 - q) * f false + q * f true := by
  let e : (Fin j → Bool) ≃ Bool × ({k : Fin j // k ≠ i} → Bool) :=
    { toFun := fun a => (a i, fun k => a k.1)
      invFun := fun p k => if h : k = i then p.1 else p.2 ⟨k, h⟩
      left_inv := fun a => by funext k; by_cases h : k = i <;> simp [h]
      right_inv := fun ⟨b, g⟩ => by
        ext
        · simp
        · rename_i k; simp [k.2] }
  rw [Fintype.sum_equiv e _ (fun p =>
    ((if p.1 then q else 1 - q) * ∏ k : {k : Fin j // k ≠ i}, if p.2 k then q else 1 - q) *
    f p.1) (fun a => by
      congr 1
      unfold wordProb
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      congr 1
      let e' : {k : Fin j // k ≠ i} ≃ {k : Fin j // k ∈ Finset.univ.erase i} :=
        Equiv.subtypeEquivRight (fun k => by simp)
      rw [← Finset.prod_attach (Finset.univ.erase i)]
      exact (Fintype.prod_equiv e' _ _ (fun _ => rfl)).symm)]
  rw [Fintype.sum_prod_type]
  have htail : ∑ g : ({k : Fin j // k ≠ i} → Bool),
      ∏ k : {k : Fin j // k ≠ i}, (if g k then q else 1 - q) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {k : Fin j // k ≠ i}) (b : Bool) => if b then q else 1 - q)]
    simp [Fintype.sum_bool]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  have hpull : ∀ (c : ℝ),
      ∑ g : ({k : Fin j // k ≠ i} → Bool),
        (c * ∏ k : {k : Fin j // k ≠ i}, if g k then q else 1 - q) * f true =
      c * f true * ∑ g : ({k : Fin j // k ≠ i} → Bool),
        ∏ k : {k : Fin j // k ≠ i}, if g k then q else 1 - q := fun c => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
  have hpull2 : ∀ (c : ℝ),
      ∑ g : ({k : Fin j // k ≠ i} → Bool),
        (c * ∏ k : {k : Fin j // k ≠ i}, if g k then q else 1 - q) * f false =
      c * f false * ∑ g : ({k : Fin j // k ≠ i} → Bool),
        ∏ k : {k : Fin j // k ≠ i}, if g k then q else 1 - q := fun c => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
  rw [hpull, hpull2, htail, mul_one, mul_one, add_comm]

lemma wordProb_two_coord_expect (q : ℝ) {j : ℕ} {i₁ i₂ : Fin j} (hne : i₁ ≠ i₂)
    (f₁ f₂ : Bool → ℝ) :
    ∑ a : Fin j → Bool, wordProb q a * (f₁ (a i₁) * f₂ (a i₂)) =
      ((1 - q) * f₁ false + q * f₁ true) * ((1 - q) * f₂ false + q * f₂ true) := by
  let S := {k : Fin j // k ≠ i₁ ∧ k ≠ i₂}
  let e : (Fin j → Bool) ≃ (Bool × Bool) × (S → Bool) :=
    { toFun := fun a => ((a i₁, a i₂), fun k => a k.1)
      invFun := fun p k =>
        if h1 : k = i₁ then p.1.1
        else if h2 : k = i₂ then p.1.2
        else p.2 ⟨k, h1, h2⟩
      left_inv := fun a => by
        funext k; by_cases h1 : k = i₁ <;> by_cases h2 : k = i₂ <;> simp [h1, h2, hne, Ne.symm hne]
      right_inv := fun ⟨⟨b₁, b₂⟩, g⟩ => by
        ext
        · simp
        · simp [Ne.symm hne]
        · rename_i k; simp [k.2.1, k.2.2] }
  rw [Fintype.sum_equiv e _ (fun p =>
    ((if p.1.1 then q else 1 - q) * (if p.1.2 then q else 1 - q) *
      ∏ k : S, if p.2 k then q else 1 - q) * (f₁ p.1.1 * f₂ p.1.2)) (fun a => by
      congr 1
      unfold wordProb
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i₂⟩),
        ← mul_assoc]
      congr 1
      let e' : S ≃ {k : Fin j // k ∈ (Finset.univ.erase i₁).erase i₂} :=
        Equiv.subtypeEquivRight (fun k => by simp [and_comm])
      rw [← Finset.prod_attach ((Finset.univ.erase i₁).erase i₂)]
      exact (Fintype.prod_equiv e' _ _ (fun _ => rfl)).symm)]
  rw [Fintype.sum_prod_type]
  have htail : ∑ g : (S → Bool), ∏ k : S, (if g k then q else 1 - q) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : S) (b : Bool) => if b then q else 1 - q)]
    simp [Fintype.sum_bool]
  have hpull : ∀ bb : Bool × Bool,
      ∑ g : (S → Bool),
        ((if bb.1 then q else 1 - q) * (if bb.2 then q else 1 - q) *
          ∏ k : S, if g k then q else 1 - q) * (f₁ bb.1 * f₂ bb.2) =
      ((if bb.1 then q else 1 - q) * f₁ bb.1) * ((if bb.2 then q else 1 - q) * f₂ bb.2) := by
    intro bb
    have : ∀ g : (S → Bool),
        ((if bb.1 then q else 1 - q) * (if bb.2 then q else 1 - q) *
          ∏ k : S, if g k then q else 1 - q) * (f₁ bb.1 * f₂ bb.2) =
        (((if bb.1 then q else 1 - q) * f₁ bb.1) * ((if bb.2 then q else 1 - q) * f₂ bb.2)) *
          ∏ k : S, if g k then q else 1 - q := fun g => by ring
    simp_rw [this, ← Finset.mul_sum, htail, mul_one]
  simp_rw [hpull]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  ring

lemma binomial_variance (q : ℝ) (j : ℕ) :
    ∑ a : Fin j → Bool, wordProb q a * ((wordWeight a : ℝ) - j * q) ^ 2 = j * q * (1 - q) := by
  let X : Bool → ℝ := fun b => (if b then (1 : ℝ) else 0) - q
  have hwt : ∀ a : Fin j → Bool,
      (wordWeight a : ℝ) - j * q = ∑ i : Fin j, X (a i) := by
    intro a
    have h1 : (wordWeight a : ℝ) = ∑ i : Fin j, if a i then (1 : ℝ) else 0 := by
      unfold wordWeight
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => by cases a i <;> simp
    rw [h1]
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hsq : ∀ a : Fin j → Bool,
      ((wordWeight a : ℝ) - j * q) ^ 2 =
      ∑ i₁ : Fin j, ∑ i₂ : Fin j, X (a i₁) * X (a i₂) := by
    intro a; rw [hwt a, sq, Finset.sum_mul_sum]
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ i₁ : Fin j,
      ∑ a : Fin j → Bool, ∑ i₂ : Fin j, wordProb q a * (X (a i₁) * X (a i₂)) =
      ∑ i₂ : Fin j, ∑ a : Fin j → Bool, wordProb q a * (X (a i₁) * X (a i₂)) := fun _ =>
    Finset.sum_comm
  simp_rw [hswap]
  have hinner : ∀ i₁ : Fin j,
      ∑ i₂ : Fin j, ∑ a : Fin j → Bool, wordProb q a * (X (a i₁) * X (a i₂)) = q * (1 - q) := by
    intro i₁
    rw [Finset.sum_eq_single i₁]
    · have hdiag : ∀ a : Fin j → Bool,
          wordProb q a * (X (a i₁) * X (a i₁)) = wordProb q a * (fun b => X b * X b) (a i₁) :=
        fun _ => rfl
      simp_rw [hdiag]
      rw [wordProb_coord_expect q i₁ (fun b => X b * X b)]
      dsimp only [X]; simp; ring
    · intro i₂ _ hne
      rw [wordProb_two_coord_expect q (Ne.symm hne) X X]
      dsimp only [X]; simp; ring
    · intro h; exact absurd (Finset.mem_univ i₁) h
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma shortageProbOffset_chebyshev {q ε : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hε : 0 < ε)
    {j k : ℕ} (hj : 0 < j) (hk : (k : ℝ) ≤ (j : ℝ) * (q - ε)) :
    shortageProbOffset q j 0 k ≤ q * (1 - q) / ((j : ℝ) * ε ^ 2) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hden_pos : 0 < (j : ℝ) ^ 2 * ε ^ 2 := by positivity
  have hle : shortageProbOffset q j 0 k * ((j : ℝ) * ε) ^ 2 ≤ (j : ℝ) * q * (1 - q) := by
    rw [← binomial_variance q j]
    unfold shortageProbOffset
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have hwp : 0 ≤ wordProb q a := wordProb_nonneg hq0.le hq1.le a
    split_ifs with hlt
    · refine mul_le_mul_of_nonneg_left ?_ hwp
      have ha_lt : (wordWeight a : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : wordWeight a < k)
      have hdiff : (j : ℝ) * ε ≤ (j : ℝ) * q - (wordWeight a : ℝ) := by linarith
      have hsq : ((j : ℝ) * ε) ^ 2 ≤ ((j : ℝ) * q - (wordWeight a : ℝ)) ^ 2 :=
        sq_le_sq' (by nlinarith) hdiff
      have heq : ((wordWeight a : ℝ) - (j : ℝ) * q) ^ 2 = ((j : ℝ) * q - (wordWeight a : ℝ)) ^ 2 := by
        ring
      rw [heq]; exact hsq
    · rw [zero_mul]; exact mul_nonneg hwp (sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  have h1 : shortageProbOffset q j 0 k * ((j : ℝ) * ε ^ 2) * (j : ℝ) =
      shortageProbOffset q j 0 k * ((j : ℝ) * ε) ^ 2 := by ring
  nlinarith

/-- Target pure state `|T⟩⟨T|^{⊗ k}` as a density matrix. -/
noncomputable def ketTState (k : ℕ) : DensityMatrix k where
  mat := proj (vecPow ketT k)
  posSemidef := proj_posSemidef _
  trace_eq_one := by rw [proj_trace, qNormSq_vecPow, ketT_normSq, one_pow, Complex.ofReal_one]

/-- **Corollary 2** (`cor:distill`):
For all `m, r : ℕ`, `0 < q < 1`, and `α > 1`:
1. `C^∞(ρ_r) ≤ C(ρ_r) ≤ -K log₂(1 - q)` (independent of `m` and `r`).
2. For every target rate `R < q * m`, there exists a sequence of deterministic stabilizer
   operations `I_j` mapping `ρ_r^{⊗ j}` to `n_j` qubits such that:
   - the asymptotic `T`-state rate satisfies `liminf (n_j / j) ≥ R` (in fact `n_j / j → R' ≥ R`),
   - the trace distance `traceDist (detStabilizerApply (I_j) (dmPow ρ_r j)) |T⟩⟨T|^{⊗ n_j} → 0`
     as `j → ∞`.
   In particular, the achievable asymptotic rate of `T` states from `ρ_r` with vanishing trace
   distance is at least `q * m`. -/
theorem corollary2_distillation {α q : ℝ} (hα : 1 < α) (hq0 : 0 < q) (hq1 : q < 1) (m r : ℕ) :
    (regC α (rhoFlag q hq0.le hq1.le m r) ≤ roofC α (rhoFlag q hq0.le hq1.le m r) ∧
     roofC α (rhoFlag q hq0.le hq1.le m r) ≤ -stabK α * Real.logb 2 (1 - q)) ∧
    (∀ R : ℝ, R < q * (m : ℝ) →
      ∃ (n_out : ℕ → ℕ)
        (I : ∀ j : ℕ, StabilizerInstrument (blockSize m r * j) (n_out j)),
        (∀ᶠ j : ℕ in atTop, R ≤ (n_out j : ℝ) / (j : ℝ)) ∧
        Tendsto (fun j : ℕ =>
          traceDist (detStabilizerApply (I j) (dmPow (rhoFlag q hq0.le hq1.le m r) j))
            (ketTState (n_out j))) atTop (nhds 0)) := by
  refine ⟨corollary2_roof_upper hα hq0 hq1 m r, fun R hR => ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    -- R < 0, so n_out = 0 achieves rate 0 ≥ R with trace distance 0
    refine ⟨fun _ => 0, fun j => distillInstrument 0 r j 0, ?_, ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop 1] with j hj
      simp only [Nat.cast_zero, zero_div]
      simp at hR; linarith
    · have hzero : ∀ j : ℕ,
          traceDist (detStabilizerApply (distillInstrument 0 r j 0)
            (dmPow (rhoFlag q hq0.le hq1.le 0 r) j)) (ketTState 0) = 0 := by
        intro j
        refine le_antisymm ?_ (traceDist_nonneg _ _)
        have hmat := detStabilizerApply_distillInstrument hq0 hq1 0 r j 0
        have hsp0 : shortageProbOffset q j 0 0 = 0 := by
          unfold shortageProbOffset; simp
        rw [hsp0] at hmat
        exact traceDist_convex_mix_le (le_refl 0) _ (ketTState 0) (pureZero 0).toDensityMatrix
          (by simpa [ketTState] using hmat)
      simp_rw [hzero]
      exact tendsto_const_nhds
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    -- Choose ε ∈ (0, q) such that R < (q - ε) * m
    let ε : ℝ := min (q / 2) ((q * (m : ℝ) - R) / (2 * (m : ℝ)))
    have hε_pos : 0 < ε := lt_min (by linarith) (div_pos (by linarith) (by linarith))
    have hε_lt_q : ε < q := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hR_lt : R < (q - ε) * (m : ℝ) := by
      have h1 : ε ≤ (q * (m : ℝ) - R) / (2 * (m : ℝ)) := min_le_right _ _
      have h2 : 2 * (m : ℝ) * ε ≤ q * (m : ℝ) - R := (le_div_iff₀' (by linarith)).mp h1
      nlinarith
    let k_seq : ℕ → ℕ := fun j => Nat.floor ((j : ℝ) * (q - ε))
    refine ⟨fun j => m * k_seq j, fun j => distillInstrument m r j (k_seq j), ?_, ?_⟩
    · -- Rate ≥ R eventually
      have hgap : 0 < (q - ε) * (m : ℝ) - R := sub_pos.mpr hR_lt
      have htend : Tendsto (fun j : ℕ => (m : ℝ) / (j : ℝ)) atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)
      filter_upwards [Filter.eventually_ge_atTop 1, htend.eventually (gt_mem_nhds hgap)] with j hj hmj
      have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
      have hfl : (j : ℝ) * (q - ε) - 1 < (k_seq j : ℝ) := Nat.sub_one_lt_floor _
      have hmul : (m : ℝ) * ((j : ℝ) * (q - ε) - 1) ≤ (m * k_seq j : ℝ) := by
        push_cast; nlinarith
      have hdiv : ((m : ℝ) * ((j : ℝ) * (q - ε) - 1)) / (j : ℝ) ≤ (m * k_seq j : ℝ) / (j : ℝ) :=
        div_le_div_of_nonneg_right hmul hjpos.le
      have hsimp : ((m : ℝ) * ((j : ℝ) * (q - ε) - 1)) / (j : ℝ) =
          (q - ε) * (m : ℝ) - (m : ℝ) / (j : ℝ) := by field_simp
      rw [Nat.cast_mul]
      linarith
    · -- Trace distance → 0 by Chebyshev
      have hcheb_lim : Tendsto (fun j : ℕ => (q * (1 - q) / ε ^ 2) / (j : ℝ)) atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      refine squeeze_zero' (Eventually.of_forall fun j => traceDist_nonneg _ _) ?_ hcheb_lim
      filter_upwards [Filter.eventually_ge_atTop 1] with j hj
      have hmat := detStabilizerApply_distillInstrument hq0 hq1 m r j (k_seq j)
      have htd : traceDist (detStabilizerApply (distillInstrument m r j (k_seq j))
          (dmPow (rhoFlag q hq0.le hq1.le m r) j)) (ketTState (m * k_seq j)) ≤
          shortageProbOffset q j 0 (k_seq j) :=
        traceDist_convex_mix_le (shortageProbOffset_nonneg hq0.le hq1.le j 0 (k_seq j))
          _ (ketTState (m * k_seq j)) (pureZero (m * k_seq j)).toDensityMatrix hmat
      have hk_le : (k_seq j : ℝ) ≤ (j : ℝ) * (q - ε) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg j) (by linarith))
      have hch := shortageProbOffset_chebyshev hq0 hq1 hε_pos hj hk_le
      have heq : q * (1 - q) / ((j : ℝ) * ε ^ 2) = (q * (1 - q) / ε ^ 2) / (j : ℝ) := by
        field_simp
      linarith

end InfoTheory.PaperProofs.StabilizerRoof
