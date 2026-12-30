import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.FullyDegradedCoupling

/-! # The positive-negative-positive output orthant for the fully degraded chain -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

theorem linearEntropyObj_relabel {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (σ : Fin 3 ≃ Fin 3)
    (w : Fin 4 → ℝ) (q : ProbDist X) :
    linearEntropyObj (relabelOutputs P σ) (relabelVec σ w) q = linearEntropyObj P w q := by
  unfold linearEntropyObj
  simp only [relabelVec, Fin.cases_zero, Fin.cases_succ, relabelOutputs_sourceChannel]
  congr 1
  exact Fintype.sum_equiv σ
    (fun j => w (σ j).succ * shannonEntropy (pushforward q (sourceChannel P (σ j))))
    (fun j => w j.succ * shannonEntropy (pushforward q (sourceChannel P j))) (fun _ => rfl)

theorem fullyDegraded_channel13 {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D12 : Channel (Y 0) (Y 1)) (D23 : Channel (Y 1) (Y 2))
    (h12 : sourceChannel P 1 = compChannel (sourceChannel P 0) D12)
    (h23 : sourceChannel P 2 = compChannel (sourceChannel P 1) D23) :
    sourceChannel P 2 = compChannel (sourceChannel P 0) (compChannel D12 D23) := by
  rw [h23, h12]
  funext x
  apply ProbDist.ext_pmf
  funext y
  dsimp only [compChannel, pushforward, jointOfChannel, ProbDist.snd]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sourceHY_relabel {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (σ : Fin 3 ≃ Fin 3) (j : Fin 3) :
    sourceHY (relabelOutputs P σ) j = sourceHY P (σ j) := by
  unfold sourceHY relabelOutputs
  rw [InfoTheory.Bridge.map_comp_eq] <;> rfl

/-- The positive-input-weight fully degraded `(+, -, +)` envelope. -/
noncomputable def fullyDegradedPmpEnvelope {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (b₀ b₁ a₂ b₃ : ℝ) : ℝ := by
  classical
  let w : Fin 4 → ℝ := ![b₀, b₁, -a₂, b₃]
  exact if a₂ ≤ b₀ + b₁ then dot w (Fin.cases (sourceHX P) (fun j => sourceHY P j))
    else
      let a₂' := a₂ - b₀ - b₁
      let β₃ := min a₂' b₃
      let extra₃ := max (b₃ - a₂') 0
      extra₃ * sourceHY P 2 + concaveEnvelope (linearEntropyObj P ![b₀, b₁, -a₂, β₃]) P.fst

set_option maxHeartbeats 900000 in
theorem fully_degraded_orthant_pmp_envelope {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D12 : Channel (Y 0) (Y 1)) (D23 : Channel (Y 1) (Y 2))
    (hdeg12 : sourceChannel P 1 = compChannel (sourceChannel P 0) D12)
    (hdeg23 : sourceChannel P 2 = compChannel (sourceChannel P 1) D23)
    (b₀ b₁ a₂ b₃ : ℝ) (hb0 : 0 ≤ b₀) (hb1 : 0 ≤ b₁) (ha2 : 0 ≤ a₂) (hb3 : 0 ≤ b₃) :
    let w : Fin 4 → ℝ := ![b₀, b₁, -a₂, b₃]
    kSourceSupport P w = fullyDegradedPmpEnvelope P b₀ b₁ a₂ b₃ ∧
      ∃ v ∈ RmBounded P 1 (Fintype.card X + 1), dot w v = kSourceSupport P w := by
  classical
  let w' : Fin 4 → ℝ := ![b₀, b₁, -a₂, b₃]
  let σ : Fin 3 ≃ Fin 3 :=
    { toFun := ![1, 0, 2], invFun := ![1, 0, 2]
      left_inv := fun j => by fin_cases j <;> rfl
      right_inv := fun j => by fin_cases j <;> rfl }
  let P' := relabelOutputs P σ
  have hFst : P'.fst = P.fst := relabelOutputs_fst P σ
  have hY0 : sourceHY P' 0 = sourceHY P 1 := sourceHY_relabel P σ 0
  have hY1 : sourceHY P' 1 = sourceHY P 0 := sourceHY_relabel P σ 1
  have hY2 : sourceHY P' 2 = sourceHY P 2 := sourceHY_relabel P σ 2
  have hDeg : sourceChannel P' 2 = compChannel (sourceChannel P' 1) (compChannel D12 D23) := by
    rw [relabelOutputs_sourceChannel, relabelOutputs_sourceChannel]
    exact fullyDegraded_channel13 P D12 D23 hdeg12 hdeg23
  have hw : relabelVec σ w' = ![b₀, -a₂, b₁, b₃] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨hValue, v, hv, hScore⟩ := partially_degraded_classII_prime_envelope
    P' (compChannel D12 D23) hDeg (relabelVec σ w')
    (by rw [hw]; change -a₂ ≤ 0; linarith)
    (by rw [hw]; exact hb1) (by rw [hw]; exact hb3)
    (Or.inl (by rw [hw]; change -b₁ ≤ b₀; linarith))
  refine ⟨?_, relabelVec σ.symm v, relabelOutputs_RmBounded P σ hv, ?_⟩
  · have hEq : kSourceSupport P w' = classIIPrimeEnvelopeNonneg P' b₀ a₂ b₁ b₃ := by
      rw [relabelOutputs_kSourceSupport, hw] at hValue
      simpa [classIIPrimeEnvelope, hb0] using hValue
    by_cases hBig : a₂ ≤ b₀ + b₁
    · let full : Fin 4 → ℝ := Fin.cases (sourceHX P) (fun j => sourceHY P j)
      change kSourceSupport P w' = fullyDegradedPmpEnvelope P b₀ b₁ a₂ b₃
      rw [fullyDegradedPmpEnvelope, if_pos hBig]
      have hFull : full ∈ kSourceRegion P := const_point_mem_kSourceRegion P
      apply le_antisymm _ (dot_le_kSourceSupport P w' hFull)
      change kSourceSupport P w' ≤ dot w' full
      have hDot : dot w' full =
          b₀ * sourceHX P + b₁ * sourceHY P 0 - a₂ * sourceHY P 1 + b₃ * sourceHY P 2 := by
        rw [dot, Fin.sum_univ_four]
        change b₀ * sourceHX P + b₁ * sourceHY P 0 + (-a₂) * sourceHY P 1 + b₃ * sourceHY P 2 = _
        ring
      rw [hEq, hDot]
      by_cases hSmall : a₂ ≤ b₀
      · simp only [classIIPrimeEnvelopeNonneg, if_pos hSmall, sourceHX, hFst, hY0, hY1, hY2, Fin.sum_univ_three]
        change b₀ * shannonEntropy P.fst +
          ((-a₂) * sourceHY P 1 + b₁ * sourceHY P 0 + b₃ * sourceHY P 2) ≤ _
        ring_nf <;> exact le_rfl
      · let aW : Fin 4 → ℝ := ![b₀, a₂ - b₀, -a₂, 0]
        have hWeights : relabelVec σ aW = ![b₀, -a₂, a₂ - b₀, 0] := by
          funext i
          fin_cases i <;> rfl
        have hObj : linearEntropyObj P' ![b₀, -a₂, a₂ - b₀, 0] = linearEntropyObj P aW := by
          rw [← hWeights]
          exact funext (linearEntropyObj_relabel P σ aW)
        have hUpper : concaveEnvelope (linearEntropyObj P aW) P.fst ≤
            b₀ * sourceHX P + (a₂ - b₀) * sourceHY P 0 - a₂ * sourceHY P 1 := by
          obtain ⟨μ, q, havg, hVal⟩ := concaveEnvelope_linear_attained P aW P.fst
          have hm (j : Fin 3) :
              shannonEntropy (pushforward P.fst (sourceChannel P j)) = sourceHY P j := by
            have h := congrArg ProbDist.snd (sourceChannel_joint P j)
            rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq] at h
            exact congrArg shannonEntropy h.symm
          have hX := pushforward_info_le_input μ q P.fst havg (sourceChannel P 1)
          have hY := pushforward_info_le_of_lessNoisy (sourceChannel P 0) (sourceChannel P 1)
            (degraded_eq_implies_lessNoisy _ _ D12 hdeg12) μ q P.fst havg
          rw [hm 1] at hX
          rw [hm 0, hm 1] at hY
          have hXscaled := mul_le_mul_of_nonneg_left hX hb0
          have hYscaled := mul_le_mul_of_nonneg_left hY (by linarith : 0 ≤ a₂ - b₀)
          rw [← hVal, linearEntropyObj_average, Fin.sum_univ_three]
          change b₀ * _ + ((a₂ - b₀) * _ + (-a₂) * _ + 0 * _) ≤
            b₀ * shannonEntropy P.fst + (a₂ - b₀) * sourceHY P 0 - a₂ * sourceHY P 1
          linarith only [hXscaled, hYscaled]
        simp only [classIIPrimeEnvelopeNonneg, if_neg hSmall, if_pos hBig,
          hObj, hY1, hY2, hFst]
        change (b₁ + b₀ - a₂) * sourceHY P 0 + b₃ * sourceHY P 2 +
          concaveEnvelope (linearEntropyObj P aW) P.fst ≤ _
        linarith only [hUpper]
    · have hSmall : ¬ a₂ ≤ b₀ := by intro h; apply hBig; linarith
      let β : ℝ := min (a₂ - b₀ - b₁) b₃
      have hWeights : relabelVec σ ![b₀, b₁, -a₂, β] = ![b₀, -a₂, b₁, β] := by
        funext i
        fin_cases i <;> rfl
      have hObj : linearEntropyObj P' ![b₀, -a₂, b₁, β] =
          linearEntropyObj P ![b₀, b₁, -a₂, β] := by
        rw [← hWeights]
        exact funext (linearEntropyObj_relabel P σ _)
      change kSourceSupport P w' = fullyDegradedPmpEnvelope P b₀ b₁ a₂ b₃
      rw [hEq]
      simp only [classIIPrimeEnvelopeNonneg, fullyDegradedPmpEnvelope, if_neg hSmall,
        if_neg hBig, hY2, hFst]
      change _ + concaveEnvelope (linearEntropyObj P' ![b₀, -a₂, b₁, β]) P.fst =
        _ + concaveEnvelope (linearEntropyObj P ![b₀, b₁, -a₂, β]) P.fst
      rw [hObj]
  · change dot w' (relabelVec σ.symm v) = kSourceSupport P w'
    rw [← dot_relabelVec σ w' v, hScore, relabelOutputs_kSourceSupport]

/-- Remaining orthant `(+, -, +)` for fully degraded `X - Y₁ - Y₂ - Y₃` at `w₀ ≥ 0`:
    attained in `RmBounded P 1 (|X| + 1)`. -/
theorem fully_degraded_orthant_pmp {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D12 : Channel (Y 0) (Y 1)) (D23 : Channel (Y 1) (Y 2))
    (hdeg12 : sourceChannel P 1 = compChannel (sourceChannel P 0) D12)
    (hdeg23 : sourceChannel P 2 = compChannel (sourceChannel P 1) D23)
    (b₀ b₁ a₂ b₃ : ℝ) (hb0 : 0 ≤ b₀) (hb1 : 0 ≤ b₁) (ha2 : 0 ≤ a₂) (hb3 : 0 ≤ b₃) :
    ∃ v ∈ RmBounded P 1 (Fintype.card X + 1),
      dot ![b₀, b₁, -a₂, b₃] v = kSourceSupport P ![b₀, b₁, -a₂, b₃] := by
  exact (fully_degraded_orthant_pmp_envelope P D12 D23 hdeg12 hdeg23 b₀ b₁ a₂ b₃ hb0 hb1 ha2 hb3).2

end InfoTheory.PaperProofs.FourSourceEntropyBinning
