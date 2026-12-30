import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexExprSize

/-! A uniform bound on input literals controls expression volume. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.Expr

open Finset
variable {n T : ℕ}

def Fits (M : ℕ) : Expr n T → Prop
  | .const z => z.natAbs ≤ M
  | .less x y => Fits M x ∧ Fits M y
  | .zeroCase x y z => Fits M x ∧ Fits M y ∧ Fits M z
  | .total _ f => ∀ i, Fits M (f i)
  | _ => True

theorem volume_le {M : ℕ} {a : Expr n T} (h : Fits M a) : a.volume ≤ (M+1)*a.cost := by
  induction a with
  | total k f ih =>
    rw [Fits] at h
    rw [cost,volume,mul_add,mul_sum]
    exact add_le_add (Nat.le_mul_of_pos_left _ (by positivity))
      (sum_le_sum fun i _ => ih i (h i))
  | zeroCase x y z ih jh kh =>
    rw [Fits] at h
    rw [cost,volume,mul_add,mul_add,mul_add,mul_one]
    exact add_le_add (add_le_add (add_le_add (by omega) (ih h.1)) (jh h.2.1)) (kh h.2.2)
  | less x y ih jh =>
    rw [Fits] at h
    rw [cost,volume,mul_add,mul_add,mul_one]
    exact add_le_add (add_le_add (by omega) (ih h.1)) (jh h.2)
  | const z => simp only [Fits,volume,cost,mul_one] at *; omega
  | _ => simp [cost,volume]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.Expr

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.Expr in
run_cmd do
  let axs ← collectAxioms ``volume_le
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
