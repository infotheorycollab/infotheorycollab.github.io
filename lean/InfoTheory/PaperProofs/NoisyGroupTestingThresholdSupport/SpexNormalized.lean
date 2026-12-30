import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexCardinality

/-! A deterministic legal decoder dominates its unnormalized version. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
variable {n T k : ℕ}

noncomputable def legal (hk : k ≤ n) (pool : Fin T → Finset (Fin n))
    (est : (Fin T → Bool) → Finset (Fin n)) : RecoveryDesign n k where
  tests := T
  pools := pool
  decoder S b := if S = repair hk (est b) then 1 else 0
  nonneg S b := by split <;> norm_num
  normalized b := by
    have h : repair hk (est b) ∈ supports k :=
      mem_powersetCard.mpr ⟨subset_univ _,repair_card hk _⟩
    simp [h]

theorem legal_dominates {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : k ≤ n)
    (pool : Fin T → Finset (Fin n)) (est : (Fin T → Bool) → Finset (Fin n)) :
    originalDecoderSuccess p pool k (fun U b => if U = est b then 1 else 0) ≤
      (legal hk pool est).success p := by
  unfold RecoveryDesign.success originalDecoderSuccess
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro S hS
  have hs : S.card = k := (mem_powersetCard.mp hS).2
  unfold originalSuccessAt
  refine sum_le_sum ?_
  intro b _
  apply mul_le_mul_of_nonneg_left
  · change (if S = est b then (1:ℝ) else 0) ≤ if S = repair hk (est b) then 1 else 0
    by_cases h : S = est b
    · rw [← h]
      simp [repair,hs]
    · rw [if_neg h]
      split <;> norm_num
  · apply prod_nonneg
    intro j _
    unfold noisyRowMass
    split
    · exact sub_nonneg.mpr hp.2
    · exact hp.1

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``legal_dominates
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
