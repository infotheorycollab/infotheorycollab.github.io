import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.TreePath
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.GenieMean

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

def earlierBits {T : ℕ} (z : Fin T → Bool) (t : Fin T) : Fin t.val → Bool :=
  fun i => z (Fin.castLE t.isLt.le i)

/-- Verify a prescribed transcript through the local consistency conditions. -/
theorem transcript_eq_iff {X Y : Type*} {T : ℕ} (p : AlternatingProtocol X Y T)
    (x : X) (y : Y) (z : Fin T → Bool) :
    p.transcript x y = z ↔ ∀ t : Fin T, z t =
      if t.val % 2 = 0 then p.alice t x (earlierBits z t)
      else p.bob t y (earlierBits z t) := by
  constructor
  · rintro rfl t
    exact p.transcript_step x y t
  · intro h
    funext t
    have step (n : ℕ) : ∀ t : Fin T, t.val = n → p.transcript x y t = z t := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro t hn
        have prior : earlierBits (p.transcript x y) t = earlierBits z t :=
          funext fun i => ih i.val (hn ▸ i.isLt) (Fin.castLE t.isLt.le i) rfl
        rw [p.transcript_step x y t]
        change (if t.val % 2 = 0 then p.alice t x (earlierBits (p.transcript x y) t)
          else p.bob t y (earlierBits (p.transcript x y) t)) = z t
        rw [prior, ← h t]
    exact step t.val t rfl

theorem tree_path_label_conditions {T : ℕ} (x : TreeInput T 0) (y : TreeInput T 1) (z : Fin T → Bool) :
    (treeProtocol T).transcript x y = z ↔
      (∀ t : {t : Fin T // t.val % 2 = 0}, x t (earlierBits z t.val) = z t.val) ∧
      (∀ t : {t : Fin T // t.val % 2 = 1}, y t (earlierBits z t.val) = z t.val) := by
  rw [transcript_eq_iff]
  constructor
  · intro h
    constructor
    · rintro ⟨t, ht⟩
      simpa [treeProtocol, ht] using (h t).symm
    · rintro ⟨t, ht⟩
      simpa [treeProtocol, ht] using (h t).symm
  · rintro ⟨hx, hy⟩ t
    by_cases h : t.val % 2 = 0
    · simpa [treeProtocol, h] using (hx ⟨t, h⟩).symm
    · have h' : t.val % 2 = 1 := by omega
      simpa [treeProtocol, h'] using (hy ⟨t, h'⟩).symm

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
