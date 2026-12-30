import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.TreePath

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-- Reconstruct the ideal conversation from local input and known peer bits. -/
def aliceReconstruction {X Y : Type*} {T : ℕ} (p : AlternatingProtocol X Y T) :
    AlternatingProtocol X (Fin T → Bool) T where
  alice := p.alice
  bob t bs _ := bs t

def bobReconstruction {X Y : Type*} {T : ℕ} (p : AlternatingProtocol X Y T) :
    AlternatingProtocol (Fin T → Bool) Y T where
  alice t bs _ := bs t
  bob := p.bob

private theorem prefix_last_abs {X Y : Type*} {T k : ℕ} (p : AlternatingProtocol X Y T)
    (x : X) (y : Y) (h : k + 1 ≤ T) :
    p.prefix x y (k+1) h (Fin.last k) = p.transcript x y ⟨k, h⟩ := by
  symm
  exact p.prefix_castLE x y h le_rfl (Fin.last k)

theorem alice_reconstructs {X Y : Type*} {T k : ℕ} (p : AlternatingProtocol X Y T)
    (x : X) (y : Y) (bs : Fin T → Bool) (hk : k ≤ T)
    (hbs : ∀ i : Fin k, i.val % 2 = 1 → bs (Fin.castLE hk i) =
      p.transcript x y (Fin.castLE hk i)) :
    (aliceReconstruction p).prefix x bs k hk = p.prefix x y k hk := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    have he := ih (Nat.le_of_succ_le hk) (fun i hi => hbs i.castSucc hi)
    rw [AlternatingProtocol.prefix, AlternatingProtocol.prefix, he]
    by_cases hp : k % 2 = 0
    · simp [hp, aliceReconstruction]
    · have hp' : k % 2 = 1 := by omega
      have received := hbs (Fin.last k) hp'
      change bs ⟨k, hk⟩ = p.transcript x y ⟨k, hk⟩ at received
      have hx := prefix_last_abs p x y hk
      rw [AlternatingProtocol.prefix] at hx
      simp only [Fin.lastCases_last, hp, ↓reduceIte] at hx
      simp [hp, aliceReconstruction, received, ← hx]

theorem bob_reconstructs {X Y : Type*} {T k : ℕ} (p : AlternatingProtocol X Y T)
    (x : X) (y : Y) (bs : Fin T → Bool) (hk : k ≤ T)
    (hbs : ∀ i : Fin k, i.val % 2 = 0 → bs (Fin.castLE hk i) =
      p.transcript x y (Fin.castLE hk i)) :
    (bobReconstruction p).prefix bs y k hk = p.prefix x y k hk := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    have he := ih (Nat.le_of_succ_le hk) (fun i hi => hbs i.castSucc hi)
    rw [AlternatingProtocol.prefix, AlternatingProtocol.prefix, he]
    by_cases hp : k % 2 = 0
    · have received := hbs (Fin.last k) hp
      change bs ⟨k, hk⟩ = p.transcript x y ⟨k, hk⟩ at received
      have hx := prefix_last_abs p x y hk
      rw [AlternatingProtocol.prefix] at hx
      simp only [Fin.lastCases_last, hp, ↓reduceIte] at hx
      simp [hp, bobReconstruction, received, ← hx]
    · simp [hp, bobReconstruction]

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
