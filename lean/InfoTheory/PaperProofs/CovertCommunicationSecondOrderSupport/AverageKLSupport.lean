import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageSupport
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageKLOperational

/-! The operational KL maximum is invariant under deleting impossible
outputs when each active row is absolutely continuous. -/

open InfoTheory InfoTheory.Bridge Finset Set
open scoped Classical

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

private theorem average_error_restrict_support [DecidableEq Y]
    (B : DMC Bool Y) (hB : AbsCont (dmcRow B true) (dmcRow B false))
    {n m : ℕ} (enc : Fin m → Fin n → Bool) (dec : (Fin n → Y) → Fin m) :
    dmcAvgError (restrictInnocentOutput B hB) n m enc (fun z => dec (fun i => z i)) =
      dmcAvgError B n m enc dec := by
  by_cases hm : m = 0
  · simp [dmcAvgError, hm]
  · unfold dmcAvgError
    rw [if_neg hm, if_neg hm]
    congr 1
    apply sum_congr rfl
    intro j _
    exact sum_supported_words B (fun z =>
      if dec z ≠ j then (B.power n).trans (enc j) z else 0) fun z hz => by
        simp [power_zero_outside_innocent B hB (enc j) z hz]

private noncomputable def extend_decoder (B : DMC Bool Y) {n m : ℕ} (hm : 0 < m)
    (dec : (Fin n → InnocentOutput B) → Fin m) (z : Fin n → Y) : Fin m :=
  if h : ∀ i, 0 < B.trans false (z i) then dec (fun i => ⟨z i,h i⟩) else ⟨0,hm⟩

private theorem extend_decoder_supported (B : DMC Bool Y) {n m : ℕ} (hm : 0 < m)
    (dec : (Fin n → InnocentOutput B) → Fin m) (z : Fin n → InnocentOutput B) :
    extend_decoder B hm dec (fun i => z i) = dec z := by
  rw [extend_decoder, dif_pos (fun i => (z i).2)] <;> rfl

private theorem keyedWardenLaw_off_support (W : DMC Bool Z)
    (hW : AbsCont (dmcRow W true) (dmcRow W false)) {n m K : ℕ}
    (enc : Fin K → Fin m → Fin n → Bool) (z : Fin n → Z)
    (hz : ¬∀ i, 0 < W.trans false (z i)) :
    keyedWardenLaw W enc z = 0 := by
  simp [keyedWardenLaw, keylessWardenLaw, power_zero_outside_innocent W hW _ _ hz]

/-- A keyed code has the same KL cost before and after deleting impossible
warden outputs. -/
theorem averageKLCover_restrict_support (W : DMC Bool Z)
    (hW : AbsCont (dmcRow W true) (dmcRow W false)) {n m K : ℕ}
    (enc : Fin K → Fin m → Fin n → Bool) (δ : ℝ) :
    averageKLCover (restrictInnocentOutput W hW) n δ
      (keyedWardenLaw (restrictInnocentOutput W hW) enc) ↔
    averageKLCover W n δ (keyedWardenLaw W enc) := by
  have hpos (z : Fin n → Z) (hz : ∀ i, 0 < W.trans false (z i)) :
      0 < innocentWardenLaw W n z := by
    change 0 < ∏ i : Fin n, W.trans false (z i)
    exact prod_pos fun i _ => hz i
  have hac (z : Fin n → Z) (hz : keyedWardenLaw W enc z ≠ 0) :
      0 < innocentWardenLaw W n z := hpos z (by
    by_contra h
    exact hz (keyedWardenLaw_off_support W hW enc z h))
  have hac' (z : Fin n → InnocentOutput W) :
      0 < innocentWardenLaw (restrictInnocentOutput W hW) n z :=
    hpos _ (fun i => (z i).2)
  have heq :
      (∑ z, keyedWardenLaw (restrictInnocentOutput W hW) enc z *
        Real.log (keyedWardenLaw (restrictInnocentOutput W hW) enc z /
          innocentWardenLaw (restrictInnocentOutput W hW) n z)) =
      ∑ z, keyedWardenLaw W enc z * Real.log (keyedWardenLaw W enc z / innocentWardenLaw W n z) := by
    let score (z : Fin n → Z) :=
      keyedWardenLaw W enc z * Real.log (keyedWardenLaw W enc z / innocentWardenLaw W n z)
    change (∑ z : Fin n → InnocentOutput W, score (fun i => z i)) = ∑ z, score z
    apply sum_supported_words W score
    intro z hz
    simp only [score, keyedWardenLaw_off_support W hW enc z hz, zero_mul]
  unfold averageKLCover
  rw [heq]
  exact ⟨fun h => ⟨hac,h.2⟩, fun h => ⟨fun z _ => hac' z,h.2⟩⟩

/-- Restricting Bob and Eve to their innocent supports preserves all feasible
message counts for average error and KL covertness. -/
theorem averageKLSizes_restrict_support [DecidableEq Y] (B : DMC Bool Y) (W : DMC Bool Z)
    (hB : AbsCont (dmcRow B true) (dmcRow B false))
    (hW : AbsCont (dmcRow W true) (dmcRow W false)) (n : ℕ) (ε δ : ℝ) :
    averageCovertSizes (restrictInnocentOutput B hB) (restrictInnocentOutput W hW) n ε
        (averageKLCover (restrictInnocentOutput W hW) n δ) =
      averageCovertSizes B W n ε (averageKLCover W n δ) := by
  ext r
  constructor
  · rintro ⟨m,K,enc,dec,hm,hK,hr,herr,hcov⟩
    let d := fun k => extend_decoder B hm (dec k)
    refine ⟨m,K,enc,d,hm,hK,hr,?_,(averageKLCover_restrict_support W hW enc δ).mp hcov⟩
    have he (k : Fin K) : dmcAvgError B n m (enc k) (d k) =
        dmcAvgError (restrictInnocentOutput B hB) n m (enc k) (dec k) := by
      rw [← average_error_restrict_support B hB]
      congr 1
      funext z
      exact extend_decoder_supported B hm (dec k) z
    simpa only [he] using herr
  · rintro ⟨m,K,enc,dec,hm,hK,hr,herr,hcov⟩
    refine ⟨m,K,enc,(fun k z => dec k (fun i => z i)),hm,hK,hr,?_ ,
      (averageKLCover_restrict_support W hW enc δ).mpr hcov⟩
    simpa only [average_error_restrict_support B hB] using herr

/-- Support restriction leaves the actual unrestricted-key maximum unchanged. -/
theorem averageKLMax_restrict_support [DecidableEq Y] (B : DMC Bool Y) (W : DMC Bool Z)
    (hB : AbsCont (dmcRow B true) (dmcRow B false))
    (hW : AbsCont (dmcRow W true) (dmcRow W false)) (n : ℕ) (ε δ : ℝ) :
    averageCovertMax (restrictInnocentOutput B hB) (restrictInnocentOutput W hW) n ε
        (averageKLCover (restrictInnocentOutput W hW) n δ) =
      averageCovertMax B W n ε (averageKLCover W n δ) := by
  unfold averageCovertMax
  rw [averageKLSizes_restrict_support B W hB hW n ε δ]

open Lean in
run_cmd do
  for result in #[``averageKLCover_restrict_support, ``averageKLSizes_restrict_support,
      ``averageKLMax_restrict_support] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
