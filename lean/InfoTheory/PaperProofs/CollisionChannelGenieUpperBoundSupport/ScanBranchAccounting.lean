import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.PotentialAccounting
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.ConditionalDriftTelescoping

/-! Pathwise potential accounting for inspected G1 and G2 cells. -/

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

open Set
open scoped NNReal


/-- The contribution of one cell known to contain at least one packet. -/
def PotentialState.oneCell (a : ℝ) (ha : 0 ≤ a) : PotentialState :=
  ⟨0, [a], [], by simpa, by simp⟩

/-- The contribution of one cell known to contain at least two packets. -/
def PotentialState.twoCell (a : ℝ) (ha : 0 ≤ a) : PotentialState :=
  ⟨0, [], [a], by simp, by simpa⟩

@[simp] theorem PotentialState.potential_oneCell {a : ℝ} (ha : 0 ≤ a) (c : ℝ)
    (ψ₁ ψ₂ : ℝ → ℝ) : (PotentialState.oneCell a ha).potential c ψ₁ ψ₂ = ψ₁ a := by
  simp [PotentialState.oneCell, PotentialState.potential]

@[simp] theorem PotentialState.potential_twoCell {a : ℝ} (ha : 0 ≤ a) (c : ℝ)
    (ψ₁ ψ₂ : ℝ → ℝ) : (PotentialState.twoCell a ha).potential c ψ₁ ψ₂ = ψ₂ a := by
  simp [PotentialState.twoCell, PotentialState.potential]

/-- The potential-bearing replacement for a scanned G1 cell. -/
noncomputable def gOnePotentialReplacement (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (counter count : ℕ) : PotentialState :=
  if 2 ≤ counter then PotentialState.oneCell (a + b) (add_nonneg ha hb)
  else if count = 0 then PotentialState.oneCell b hb
  else if counter = 1 then PotentialState.oneCell a ha
  else if count = 1 then PotentialState.singletonCell
  else PotentialState.twoCell a ha

/-- The potential-bearing replacement for a scanned G2 cell. -/
noncomputable def gTwoPotentialReplacement (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (counter count : ℕ) : PotentialState :=
  if 2 ≤ counter then PotentialState.twoCell (a + b) (add_nonneg ha hb)
  else if count = 0 then PotentialState.twoCell b hb
  else if count = 1 then PotentialState.singletonCell.append (PotentialState.oneCell b hb)
  else PotentialState.twoCell a ha

private theorem countCases (n : ℕ) :
    n = 0 ∨ n = 1 ∨ (2 ≤ n ∧ n ≠ 0 ∧ n ≠ 1) := by omega

/-- The local G1 replacement has the gain used by the count scan. -/
theorem gOne_potential_gain (rest : PotentialState) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (counter count : ℕ) :
    (rest.append (gOnePotentialReplacement a b ha hb counter count)).potential c ψ₁ ψ₂ -
      (rest.append (PotentialState.oneCell (a + b) (add_nonneg ha hb))).potential c ψ₁ ψ₂ =
        (gOneCountGains c ψ₁ ψ₂ a b).1.active 0 (counter, count) +
          (gOneCountGains c ψ₁ ψ₂ a b).2.active 1 (counter, count) := by
  classical
  rcases countCases counter with rfl | rfl | ⟨hp, hp0, hp1⟩ <;>
    rcases countCases count with rfl | rfl | ⟨hn, hn0, hn1⟩ <;>
    simp_all [gOnePotentialReplacement, gOneCountGains, CountBranchGain.active,
      PotentialState.potential_append, Set.indicator, Set.mem_Ici]

/-- The local G2 replacement has the gain used by the count scan. -/
theorem gTwo_potential_gain (rest : PotentialState) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (counter count : ℕ) :
    (rest.append (gTwoPotentialReplacement a b ha hb counter count)).potential c ψ₁ ψ₂ -
      (rest.append (PotentialState.twoCell (a + b) (add_nonneg ha hb))).potential c ψ₁ ψ₂ =
        (gTwoCountGain c ψ₁ ψ₂ a b).active 0 (counter, count) +
          (gTwoCountGain c ψ₁ ψ₂ a b).active 1 (counter, count) := by
  classical
  rcases countCases counter with rfl | rfl | ⟨hp, hp0, hp1⟩ <;>
    rcases countCases count with rfl | rfl | ⟨hn, hn0, hn1⟩ <;>
    simp_all [gTwoPotentialReplacement, gTwoCountGain, CountBranchGain.active,
      PotentialState.potential_append, Set.indicator, Set.mem_Ici]

/-- The tracked packet already found in a count-one scan contributes one
singleton before the fresh step. -/
def freshPotentialBefore (counter : ℕ) : PotentialState :=
  if counter = 1 then PotentialState.singletonCell else PotentialState.empty

/-- The potential-bearing part after the fresh step, including the earlier
singleton if the fresh slice makes the slot a collision. -/
def freshPotentialAfter (x : ℝ≥0) (counter count : ℕ) : PotentialState :=
  if counter = 0 ∧ 2 ≤ count then PotentialState.twoCell x x.property
  else if counter = 1 ∧ count ≠ 0 then
    PotentialState.singletonCell.append (PotentialState.oneCell x x.property)
  else PotentialState.empty

/-- The fresh step delivers exactly one packet in the two singleton cases. -/
noncomputable def freshSuccesses (counter count : ℕ) : ℝ :=
  if (counter = 0 ∧ count = 1) ∨ (counter = 1 ∧ count = 0) then 1 else 0

/-- The fresh step's gain in successes plus potential equals the gain used
by the conditional drift proof, including the branch with an earlier singleton. -/
theorem fresh_potential_gain (rest : PotentialState) (x : ℝ≥0)
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (counter count : ℕ) :
    freshSuccesses counter count +
      (rest.append (freshPotentialAfter x counter count)).potential c ψ₁ ψ₂ -
      (rest.append (freshPotentialBefore counter)).potential c ψ₁ ψ₂ =
      freshGainAt c ψ₁ ψ₂ x (counter, count) := by
  classical
  rcases countCases counter with rfl | rfl | ⟨hc, hc0, hc1⟩ <;>
    rcases countCases count with rfl | rfl | ⟨hn, hn0, hn1⟩ <;>
    simp_all [freshSuccesses, freshPotentialBefore, freshPotentialAfter, freshGainAt,
      freshCountGains, CountBranchGain.active, PotentialState.potential_append,
      Set.indicator, Set.mem_Ici] <;> try ring
  all_goals first | exact PotentialState.potential_oneCell _ _ _ _ | exact PotentialState.potential_twoCell _ _ _ _

open Lean Elab Command in
run_cmd do
  for name in [``PotentialState.potential_oneCell, ``PotentialState.potential_twoCell,
      ``gOne_potential_gain, ``gTwo_potential_gain, ``fresh_potential_gain] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
