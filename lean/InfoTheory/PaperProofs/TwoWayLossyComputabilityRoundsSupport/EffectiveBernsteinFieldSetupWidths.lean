import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldFootprint
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowContinuation

/-! # Fixed-width budgets for the five quotient workspaces -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank

/-- The initial bank height bounds the incoming flat-selector operands. -/
def flatWidth (B : ℕ) : ℕ := LPFlatField.prepareHeight B

/-- Includes the flat selector's final tag and the four field dispatch guards. -/
def dispatchInputWidth (B : ℕ) : ℕ := listHeight 4 (LPFlatField.tagHeight (flatWidth B))

def rowWidth (B : ℕ) : ℕ := BernsteinRowRegisters.setupHeight (dispatchInputWidth B)

def unrankWidth (B : ℕ) : ℕ := BernsteinRowContinuation.routeHeight (rowWidth B)

def columnWidth (steps B : ℕ) : ℕ := listHeight steps (unrankWidth B)

private def flatStages : List ℕ := [5]
private def rowStages : List ℕ := flatStages ++ [2, 1, 4, 6, 3]
private def unrankStages : List ℕ := rowStages ++ [2, 2, 2, 3]

/-- Starting from the same loaded width, compute each workspace's own requirement.
The column can include a fixed extra envelope for preceding coefficient phases. -/
def widthStages (steps : ℕ) : Workspace → List ℕ
  | .flat => flatStages
  | .row => rowStages
  | .simplex | .direction => unrankStages
  | .column => unrankStages ++ [steps]

def evaluateWidth : List ℕ → ℕ → ℕ
  | [], B => B
  | digits :: tail, B => evaluateWidth tail (listHeight digits B)

theorem evaluateWidth_eq (steps B : ℕ) (owner : Workspace) :
    evaluateWidth (widthStages steps owner) B =
      match owner with
      | .flat => flatWidth B
      | .row => rowWidth B
      | .simplex | .direction => unrankWidth B
      | .column => columnWidth steps B := by
  cases owner <;> rfl

private def sumSteps : List ℕ → ℕ
  | [] => 0
  | head :: tail => head + 1 + sumSteps tail

private theorem listHeight_mono (steps : ℕ) {B C : ℕ} (h : B ≤ C) :
    listHeight steps B ≤ listHeight steps C :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1)

private theorem height_compose_le (a b B : ℕ) :
    listHeight a (listHeight b B) ≤ listHeight (b + 1 + a) B := by
  have one : 1 ≤ 2 ^ b * (B + 1) := Nat.mul_pos (by positivity) (by omega)
  unfold listHeight
  rw [pow_add, pow_succ]
  have h : 2 ^ b * (B + 1) + 1 ≤ (2 ^ b * (B + 1)) * 2 := by omega
  calc
    _ ≤ 2 ^ a * ((2 ^ b * (B + 1)) * 2) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

private theorem evaluateWidth_le (stages : List ℕ) (B : ℕ) :
    evaluateWidth stages B ≤ listHeight (sumSteps stages) B := by
  induction stages generalizing B with
  | nil => exact le_listHeight _ _
  | cons head tail ih =>
    exact (ih (listHeight head B)).trans (height_compose_le _ _ _)

private theorem listHeight_self_le_pow {steps B : ℕ} (h : 6 + 2 * steps ≤ B) :
    listHeight steps B ≤ 2 ^ B := by
  have small (n : ℕ) : 2 * n + 7 ≤ 2 ^ (n + 3) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n + 1 + 3 = (n + 3) + 1 by omega, pow_succ]
      omega
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le h
  induction extra with
  | zero =>
    have hs : 6 + 2 * steps + 1 ≤ 2 ^ (steps + 3) := by
      have he : 6 + 2 * steps + 1 = 2 * steps + 7 := by omega
      rw [he]
      exact small steps
    rw [Nat.add_zero, listHeight]
    calc
      _ ≤ 2 ^ steps * 2 ^ (steps + 6) := Nat.mul_le_mul_left _ (hs.trans
        (Nat.pow_le_pow_right (by decide) (show steps + 3 ≤ steps + 6 by omega)))
      _ = _ := by rw [← pow_add]; congr 1; omega
  | succ extra ih =>
    rw [show 6 + 2 * steps + (extra + 1) = (6 + 2 * steps + extra) + 1 by omega, pow_succ]
    have ih' := ih (Nat.le_add_right _ _)
    change 2 ^ steps * ((6 + 2 * steps + extra) + 1) ≤ 2 ^ (6 + 2 * steps + extra) at ih'
    change 2 ^ steps * ((6 + 2 * steps + extra) + 1 + 1) ≤ _
    calc
      _ ≤ 2 ^ steps * (((6 + 2 * steps + extra) + 1) * 2) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = (2 ^ steps * ((6 + 2 * steps + extra) + 1)) * 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih'

/-- This fixed lower bound allows the installed natural width words to fit
inside the original bit-height. It does not depend on the contents of those words. -/
def minimumSetupHeight (steps : ℕ) : ℕ := 6 + 2 * (steps + 41)

theorem workspace_width_fits {steps B : ℕ} (h : minimumSetupHeight steps ≤ B) (owner : Workspace) :
    BernsteinRatHeight (evaluateWidth (widthStages steps owner) B : ℚ) B := by
  have lengthBound : sumSteps (widthStages steps owner) ≤ steps + 41 := by
    cases owner <;> simp [widthStages, flatStages, rowStages, unrankStages, sumSteps]
    omega
  exact BernsteinRatHeight.natCast ((evaluateWidth_le _ _).trans
    (listHeight_self_le_pow (by unfold minimumSetupHeight at h; omega)))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank
