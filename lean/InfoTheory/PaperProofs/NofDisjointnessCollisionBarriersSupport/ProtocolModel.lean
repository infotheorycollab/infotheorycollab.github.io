import InfoTheory.Core.Entropy
import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.SecondMoment
import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.RectangleCorruption
import Mathlib.Data.Fin.VecNotation

/-!
# Three-Player NOF and Two-Party Communication Models (Section 2)

Concrete binary communication tree models for:
- Three-player NOF deterministic and public-coin randomized protocols (`NOFDetTree`, `NOFRandProtocol`)
- Two-party deterministic and public-coin randomized protocols (`TwoPartyDetTree`, `TwoPartyRandProtocol`)
- Auxiliary two-party consistency and subprobability estimators (`AuxEstimator`, Definition 1)
- Extended-real density ratio functional (`expectedRatioENN`) with `0/0 = 0` and `a/0 = ⊤` for `a > 0`.
-/

namespace InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers

open Finset
open scoped BigOperators

/-! ### Three-player NOF deterministic communication tree -/

/-- A deterministic three-player NOF communication tree of exact depth `c` on `n`-bit inputs.
    `node1` is spoken by P1 (observing `y, z`), `node2` by P2 (observing `x, z`),
    and `node3` by P3 (observing `x, y`). -/
inductive NOFDetTree (n : ℕ) : ℕ → Type where
  | leaf : NOFDetTree n 0
  | node1 {c : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
      (l r : NOFDetTree n c) : NOFDetTree n (c + 1)
  | node2 {c : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
      (l r : NOFDetTree n c) : NOFDetTree n (c + 1)
  | node3 {c : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
      (l r : NOFDetTree n c) : NOFDetTree n (c + 1)

namespace NOFDetTree

/-- Transcript produced by executing a deterministic NOF tree on `(x, y, z)`. -/
def transcript {n : ℕ} : ∀ {c : ℕ}, NOFDetTree n c →
    (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → (Fin c → Bool)
  | 0, .leaf, _, _, _ => Fin.elim0
  | _ + 1, .node1 f l r, x, y, z =>
      let b := f y z
      Fin.cons b (if b then r.transcript x y z else l.transcript x y z)
  | _ + 1, .node2 f l r, x, y, z =>
      let b := f x z
      Fin.cons b (if b then r.transcript x y z else l.transcript x y z)
  | _ + 1, .node3 f l r, x, y, z =>
      let b := f x y
      Fin.cons b (if b then r.transcript x y z else l.transcript x y z)

/-- Consistency of P1 (holding `y, z`) with every message P1 sends along transcript `t`. -/
def p1Consistent {n : ℕ} : ∀ {c : ℕ}, NOFDetTree n c →
    (Fin n → Bool) → (Fin n → Bool) → (Fin c → Bool) → Prop
  | 0, .leaf, _, _, _ => True
  | _ + 1, .node1 f l r, y, z, t =>
      f y z = t 0 ∧ (if t 0 then r.p1Consistent y z (Fin.tail t) else l.p1Consistent y z (Fin.tail t))
  | _ + 1, .node2 _ l r, y, z, t =>
      if t 0 then r.p1Consistent y z (Fin.tail t) else l.p1Consistent y z (Fin.tail t)
  | _ + 1, .node3 _ l r, y, z, t =>
      if t 0 then r.p1Consistent y z (Fin.tail t) else l.p1Consistent y z (Fin.tail t)

/-- Consistency of P2 (holding `x, z`) with every message P2 sends along transcript `t`. -/
def p2Consistent {n : ℕ} : ∀ {c : ℕ}, NOFDetTree n c →
    (Fin n → Bool) → (Fin n → Bool) → (Fin c → Bool) → Prop
  | 0, .leaf, _, _, _ => True
  | _ + 1, .node1 _ l r, x, z, t =>
      if t 0 then r.p2Consistent x z (Fin.tail t) else l.p2Consistent x z (Fin.tail t)
  | _ + 1, .node2 f l r, x, z, t =>
      f x z = t 0 ∧ (if t 0 then r.p2Consistent x z (Fin.tail t) else l.p2Consistent x z (Fin.tail t))
  | _ + 1, .node3 _ l r, x, z, t =>
      if t 0 then r.p2Consistent x z (Fin.tail t) else l.p2Consistent x z (Fin.tail t)

/-- Consistency of P3 (holding `x, y`) with every message P3 sends along transcript `t`. -/
def p3Consistent {n : ℕ} : ∀ {c : ℕ}, NOFDetTree n c →
    (Fin n → Bool) → (Fin n → Bool) → (Fin c → Bool) → Prop
  | 0, .leaf, _, _, _ => True
  | _ + 1, .node1 _ l r, x, y, t =>
      if t 0 then r.p3Consistent x y (Fin.tail t) else l.p3Consistent x y (Fin.tail t)
  | _ + 1, .node2 _ l r, x, y, t =>
      if t 0 then r.p3Consistent x y (Fin.tail t) else l.p3Consistent x y (Fin.tail t)
  | _ + 1, .node3 f l r, x, y, t =>
      f x y = t 0 ∧ (if t 0 then r.p3Consistent x y (Fin.tail t) else l.p3Consistent x y (Fin.tail t))

/-- Fundamental factorization of an NOF transcript into per-player consistency predicates. -/
theorem transcript_eq_iff {n : ℕ} : ∀ {c : ℕ} (T : NOFDetTree n c)
    (x y z : Fin n → Bool) (t : Fin c → Bool),
    T.transcript x y z = t ↔
      T.p1Consistent y z t ∧ T.p2Consistent x z t ∧ T.p3Consistent x y t
  | 0, .leaf, _, _, _, t => by
      simp only [transcript, p1Consistent, p2Consistent, p3Consistent, and_self, iff_true]
      exact Subsingleton.elim _ _
  | _ + 1, .node1 f l r, x, y, z, t => by
      simp only [transcript, p1Consistent, p2Consistent, p3Consistent]
      constructor
      · intro h
        have h0 : f y z = t 0 := by simpa using congrFun h 0
        have htail : (if f y z then r.transcript x y z else l.transcript x y z) = Fin.tail t := by
          ext i
          simpa [Fin.tail] using congrFun h i.succ
        rw [h0] at htail
        cases ht0 : t 0 <;> simp only [ht0, Bool.false_eq_true, ↓reduceIte] at htail ⊢
        · have ih := (transcript_eq_iff l x y z (Fin.tail t)).mp htail
          exact ⟨⟨h0.trans ht0, ih.1⟩, ih.2.1, ih.2.2⟩
        · have ih := (transcript_eq_iff r x y z (Fin.tail t)).mp htail
          exact ⟨⟨h0.trans ht0, ih.1⟩, ih.2.1, ih.2.2⟩
      · rintro ⟨⟨h0, h1⟩, h2, h3⟩
        have htail : (if f y z then r.transcript x y z else l.transcript x y z) = Fin.tail t := by
          rw [h0]
          cases ht0 : t 0 <;> simp only [ht0, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 ⊢
          · exact (transcript_eq_iff l x y z (Fin.tail t)).mpr ⟨h1, h2, h3⟩
          · exact (transcript_eq_iff r x y z (Fin.tail t)).mpr ⟨h1, h2, h3⟩
        rw [htail, h0, Fin.cons_self_tail]
  | _ + 1, .node2 f l r, x, y, z, t => by
      simp only [transcript, p1Consistent, p2Consistent, p3Consistent]
      constructor
      · intro h
        have h0 : f x z = t 0 := by simpa using congrFun h 0
        have htail : (if f x z then r.transcript x y z else l.transcript x y z) = Fin.tail t := by
          ext i; simpa [Fin.tail] using congrFun h i.succ
        rw [h0] at htail
        cases ht0 : t 0 <;> simp only [ht0, Bool.false_eq_true, ↓reduceIte] at htail ⊢
        · have ih := (transcript_eq_iff l x y z (Fin.tail t)).mp htail
          exact ⟨ih.1, ⟨h0.trans ht0, ih.2.1⟩, ih.2.2⟩
        · have ih := (transcript_eq_iff r x y z (Fin.tail t)).mp htail
          exact ⟨ih.1, ⟨h0.trans ht0, ih.2.1⟩, ih.2.2⟩
      · rintro ⟨h1, ⟨h0, h2⟩, h3⟩
        have htail : (if f x z then r.transcript x y z else l.transcript x y z) = Fin.tail t := by
          rw [h0]
          cases ht0 : t 0 <;> simp only [ht0, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 ⊢
          · exact (transcript_eq_iff l x y z (Fin.tail t)).mpr ⟨h1, h2, h3⟩
          · exact (transcript_eq_iff r x y z (Fin.tail t)).mpr ⟨h1, h2, h3⟩
        rw [htail, h0, Fin.cons_self_tail]
  | _ + 1, .node3 f l r, x, y, z, t => by
      simp only [transcript, p1Consistent, p2Consistent, p3Consistent]
      constructor
      · intro h
        have h0 : f x y = t 0 := by simpa using congrFun h 0
        have htail : (if f x y then r.transcript x y z else l.transcript x y z) = Fin.tail t := by
          ext i; simpa [Fin.tail] using congrFun h i.succ
        rw [h0] at htail
        cases ht0 : t 0 <;> simp only [ht0, Bool.false_eq_true, ↓reduceIte] at htail ⊢
        · have ih := (transcript_eq_iff l x y z (Fin.tail t)).mp htail
          exact ⟨ih.1, ih.2.1, ⟨h0.trans ht0, ih.2.2⟩⟩
        · have ih := (transcript_eq_iff r x y z (Fin.tail t)).mp htail
          exact ⟨ih.1, ih.2.1, ⟨h0.trans ht0, ih.2.2⟩⟩
      · rintro ⟨h1, h2, ⟨h0, h3⟩⟩
        have htail : (if f x y then r.transcript x y z else l.transcript x y z) = Fin.tail t := by
          rw [h0]
          cases ht0 : t 0 <;> simp only [ht0, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 ⊢
          · exact (transcript_eq_iff l x y z (Fin.tail t)).mpr ⟨h1, h2, h3⟩
          · exact (transcript_eq_iff r x y z (Fin.tail t)).mpr ⟨h1, h2, h3⟩
        rw [htail, h0, Fin.cons_self_tail]

/-- Predicate that the output player `P3` sends no bits in the communication tree. -/
def IsSilentP3 {n : ℕ} : ∀ {c : ℕ}, NOFDetTree n c → Prop
  | 0, .leaf => True
  | _ + 1, .node1 _ l r => l.IsSilentP3 ∧ r.IsSilentP3
  | _ + 1, .node2 _ l r => l.IsSilentP3 ∧ r.IsSilentP3
  | _ + 1, .node3 _ _ _ => False

theorem p3Consistent_of_silent {n : ℕ} : ∀ {c : ℕ} (T : NOFDetTree n c),
    T.IsSilentP3 → ∀ x y t, T.p3Consistent x y t
  | 0, .leaf, _, _, _, _ => trivial
  | _ + 1, .node1 _ l r, h, x, y, t => by
      rcases h with ⟨hl, hr⟩
      simp only [p3Consistent]; split_ifs
      · exact p3Consistent_of_silent r hr x y (Fin.tail t)
      · exact p3Consistent_of_silent l hl x y (Fin.tail t)
  | _ + 1, .node2 _ l r, h, x, y, t => by
      rcases h with ⟨hl, hr⟩
      simp only [p3Consistent]; split_ifs
      · exact p3Consistent_of_silent r hr x y (Fin.tail t)
      · exact p3Consistent_of_silent l hl x y (Fin.tail t)
  | _ + 1, .node3 _ _ _, h, _, _, _ => h.elim

/-- Independent-`Z` execution of a tree: P1 uses `z₁` and P2 uses `z₂`. -/
def runSplit {n : ℕ} : ∀ {c : ℕ}, NOFDetTree n c →
    (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → (Fin c → Bool)
  | 0, .leaf, _, _, _, _ => Fin.elim0
  | _ + 1, .node1 f l r, x, y, z₁, z₂ =>
      let b := f y z₁
      Fin.cons b (if b then r.runSplit x y z₁ z₂ else l.runSplit x y z₁ z₂)
  | _ + 1, .node2 f l r, x, y, z₁, z₂ =>
      let b := f x z₂
      Fin.cons b (if b then r.runSplit x y z₁ z₂ else l.runSplit x y z₁ z₂)
  | _ + 1, .node3 f l r, x, y, z₁, z₂ =>
      let b := f x y
      Fin.cons b (if b then r.runSplit x y z₁ z₂ else l.runSplit x y z₁ z₂)

theorem runSplit_diag {n : ℕ} : ∀ {c : ℕ} (T : NOFDetTree n c) (x y z : Fin n → Bool),
    T.runSplit x y z z = T.transcript x y z
  | 0, .leaf, _, _, _ => rfl
  | _ + 1, .node1 _ l r, x, y, z => by
      simp only [runSplit, transcript]; split_ifs <;> simp [runSplit_diag]
  | _ + 1, .node2 _ l r, x, y, z => by
      simp only [runSplit, transcript]; split_ifs <;> simp [runSplit_diag]
  | _ + 1, .node3 _ l r, x, y, z => by
      simp only [runSplit, transcript]; split_ifs <;> simp [runSplit_diag]

theorem runSplit_eq_iff_of_silent {n : ℕ} : ∀ {c : ℕ} (T : NOFDetTree n c),
    T.IsSilentP3 → ∀ (x y z₁ z₂ : Fin n → Bool) (t : Fin c → Bool),
    T.runSplit x y z₁ z₂ = t ↔ T.p1Consistent y z₁ t ∧ T.p2Consistent x z₂ t
  | 0, .leaf, _, _, _, _, _, _ => by
      simp only [runSplit, p1Consistent, p2Consistent, and_self, iff_true]
      exact Subsingleton.elim _ _
  | _ + 1, .node1 f l r, h, x, y, z₁, z₂, t => by
      rcases h with ⟨hl, hr⟩
      simp only [runSplit, p1Consistent, p2Consistent]
      constructor
      · intro h
        have h0 : f y z₁ = t 0 := by simpa using congrFun h 0
        have htail : (if f y z₁ then r.runSplit x y z₁ z₂ else l.runSplit x y z₁ z₂) = Fin.tail t := by
          ext i; simpa [Fin.tail] using congrFun h i.succ
        rw [h0] at htail
        cases ht0 : t 0 <;> simp only [ht0, Bool.false_eq_true, ↓reduceIte] at htail ⊢
        · have ih := (runSplit_eq_iff_of_silent l hl x y z₁ z₂ (Fin.tail t)).mp htail
          exact ⟨⟨h0.trans ht0, ih.1⟩, ih.2⟩
        · have ih := (runSplit_eq_iff_of_silent r hr x y z₁ z₂ (Fin.tail t)).mp htail
          exact ⟨⟨h0.trans ht0, ih.1⟩, ih.2⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩
        have htail : (if f y z₁ then r.runSplit x y z₁ z₂ else l.runSplit x y z₁ z₂) = Fin.tail t := by
          rw [h0]
          cases ht0 : t 0 <;> simp only [ht0, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
          · exact (runSplit_eq_iff_of_silent l hl x y z₁ z₂ (Fin.tail t)).mpr ⟨h1, h2⟩
          · exact (runSplit_eq_iff_of_silent r hr x y z₁ z₂ (Fin.tail t)).mpr ⟨h1, h2⟩
        rw [htail, h0, Fin.cons_self_tail]
  | _ + 1, .node2 f l r, h, x, y, z₁, z₂, t => by
      rcases h with ⟨hl, hr⟩
      simp only [runSplit, p1Consistent, p2Consistent]
      constructor
      · intro h
        have h0 : f x z₂ = t 0 := by simpa using congrFun h 0
        have htail : (if f x z₂ then r.runSplit x y z₁ z₂ else l.runSplit x y z₁ z₂) = Fin.tail t := by
          ext i; simpa [Fin.tail] using congrFun h i.succ
        rw [h0] at htail
        cases ht0 : t 0 <;> simp only [ht0, Bool.false_eq_true, ↓reduceIte] at htail ⊢
        · have ih := (runSplit_eq_iff_of_silent l hl x y z₁ z₂ (Fin.tail t)).mp htail
          exact ⟨ih.1, ⟨h0.trans ht0, ih.2⟩⟩
        · have ih := (runSplit_eq_iff_of_silent r hr x y z₁ z₂ (Fin.tail t)).mp htail
          exact ⟨ih.1, ⟨h0.trans ht0, ih.2⟩⟩
      · rintro ⟨h1, ⟨h0, h2⟩⟩
        have htail : (if f x z₂ then r.runSplit x y z₁ z₂ else l.runSplit x y z₁ z₂) = Fin.tail t := by
          rw [h0]
          cases ht0 : t 0 <;> simp only [ht0, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
          · exact (runSplit_eq_iff_of_silent l hl x y z₁ z₂ (Fin.tail t)).mpr ⟨h1, h2⟩
          · exact (runSplit_eq_iff_of_silent r hr x y z₁ z₂ (Fin.tail t)).mpr ⟨h1, h2⟩
        rw [htail, h0, Fin.cons_self_tail]
  | _ + 1, .node3 _ _ _, h, _, _, _, _, _ => h.elim

/-- Build a silent-P3 tree where P1 sends a `c₁`-bit message `f₁ y z` non-adaptively. -/
def ofP1Msg {n : ℕ} : ∀ {c₁ : ℕ}, ((Fin n → Bool) → (Fin n → Bool) → (Fin c₁ → Bool)) →
    NOFDetTree n c₁
  | 0, _ => .leaf
  | _ + 1, f =>
      let sub := ofP1Msg (fun y z => Fin.tail (f y z))
      .node1 (fun y z => f y z 0) sub sub

theorem ofP1Msg_silent {n : ℕ} : ∀ {c₁ : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → (Fin c₁ → Bool)),
    (ofP1Msg f).IsSilentP3
  | 0, _ => trivial
  | _ + 1, f => ⟨ofP1Msg_silent _, ofP1Msg_silent _⟩

theorem ofP1Msg_runSplit {n : ℕ} : ∀ {c₁ : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → (Fin c₁ → Bool))
    (x y z₁ z₂ : Fin n → Bool),
    (ofP1Msg f).runSplit x y z₁ z₂ = f y z₁
  | 0, _, _, _, _, _ => Subsingleton.elim _ _
  | _ + 1, f, x, y, z₁, z₂ => by
      simp only [ofP1Msg, runSplit, ite_self, ofP1Msg_runSplit, Fin.cons_self_tail]

/-- Build a silent-P3 tree where P2 sends a `c₂`-bit message `f₂ x z` non-adaptively. -/
def ofP2Msg {n : ℕ} : ∀ {c₂ : ℕ}, ((Fin n → Bool) → (Fin n → Bool) → (Fin c₂ → Bool)) →
    NOFDetTree n c₂
  | 0, _ => .leaf
  | _ + 1, f =>
      let sub := ofP2Msg (fun x z => Fin.tail (f x z))
      .node2 (fun x z => f x z 0) sub sub

theorem ofP2Msg_silent {n : ℕ} : ∀ {c₂ : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → (Fin c₂ → Bool)),
    (ofP2Msg f).IsSilentP3
  | 0, _ => trivial
  | _ + 1, f => ⟨ofP2Msg_silent _, ofP2Msg_silent _⟩

theorem ofP2Msg_runSplit {n : ℕ} : ∀ {c₂ : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → (Fin c₂ → Bool))
    (x y z₁ z₂ : Fin n → Bool),
    (ofP2Msg f).runSplit x y z₁ z₂ = f x z₂
  | 0, _, _, _, _, _ => Subsingleton.elim _ _
  | _ + 1, f, x, y, z₁, z₂ => by
      simp only [ofP2Msg, runSplit, ite_self, ofP2Msg_runSplit, Fin.cons_self_tail]

/-- Sequential composition of two NOF trees of depths `c₁` and `c₂`, yielding depth `c₁ + c₂`. -/
def append {n : ℕ} : ∀ {c₁ c₂ : ℕ}, NOFDetTree n c₁ → NOFDetTree n c₂ → NOFDetTree n (c₁ + c₂)
  | 0, _, .leaf, T₂ => by simpa using T₂
  | _ + 1, c₂, .node1 f l r, T₂ =>
      (Nat.succ_add _ c₂).symm ▸ .node1 f (l.append T₂) (r.append T₂)
  | _ + 1, c₂, .node2 f l r, T₂ =>
      (Nat.succ_add _ c₂).symm ▸ .node2 f (l.append T₂) (r.append T₂)
  | _ + 1, c₂, .node3 f l r, T₂ =>
      (Nat.succ_add _ c₂).symm ▸ .node3 f (l.append T₂) (r.append T₂)

private theorem isSilentP3_cast {n c₁ c₂ : ℕ} (h : c₁ = c₂) (T : NOFDetTree n c₁) :
    (h ▸ T).IsSilentP3 ↔ T.IsSilentP3 := by
  cases h; rfl

private theorem runSplit_cast {n c₁ c₂ : ℕ} (h : c₁ = c₂) (T : NOFDetTree n c₁)
    (x y z₁ z₂ : Fin n → Bool) :
    (h ▸ T).runSplit x y z₁ z₂ = fun i => T.runSplit x y z₁ z₂ (i.cast h.symm) := by
  cases h; rfl

/-- Simultaneous silent-P3 tree where P1 sends `f₁ y z : Fin c₁ → Bool` and
    P2 sends `f₂ x z : Fin c₂ → Bool`, with transcript `Fin.append (f₁ y z) (f₂ x z)`. -/
def ofSimultaneous {n c₁ c₂ : ℕ}
    (f₁ : (Fin n → Bool) → (Fin n → Bool) → (Fin c₁ → Bool))
    (f₂ : (Fin n → Bool) → (Fin n → Bool) → (Fin c₂ → Bool)) :
    NOFDetTree n (c₁ + c₂) :=
  let rec go : ∀ {k : ℕ}, ((Fin n → Bool) → (Fin n → Bool) → (Fin k → Bool)) →
      NOFDetTree n (k + c₂)
    | 0, _ => (Nat.zero_add c₂).symm ▸ ofP2Msg f₂
    | k + 1, g =>
        let sub := go (fun y z => Fin.tail (g y z))
        (Nat.succ_add k c₂).symm ▸ .node1 (fun y z => g y z 0) sub sub
  go f₁

theorem ofSimultaneous_silent {n c₁ c₂ : ℕ}
    (f₁ : (Fin n → Bool) → (Fin n → Bool) → (Fin c₁ → Bool))
    (f₂ : (Fin n → Bool) → (Fin n → Bool) → (Fin c₂ → Bool)) :
    (ofSimultaneous f₁ f₂).IsSilentP3 := by
  induction c₁ with
  | zero =>
    dsimp only [ofSimultaneous, ofSimultaneous.go]
    rw [isSilentP3_cast]
    exact ofP2Msg_silent f₂
  | succ k ih =>
    have hsub := ih (fun y z => Fin.tail (f₁ y z))
    dsimp only [ofSimultaneous, ofSimultaneous.go] at hsub ⊢
    rw [isSilentP3_cast]
    exact ⟨hsub, hsub⟩

theorem ofSimultaneous_runSplit {n c₁ c₂ : ℕ}
    (f₁ : (Fin n → Bool) → (Fin n → Bool) → (Fin c₁ → Bool))
    (f₂ : (Fin n → Bool) → (Fin n → Bool) → (Fin c₂ → Bool))
    (x y z₁ z₂ : Fin n → Bool) :
    (ofSimultaneous f₁ f₂).runSplit x y z₁ z₂ = Fin.append (f₁ y z₁) (f₂ x z₂) := by
  induction c₁ with
  | zero =>
    dsimp only [ofSimultaneous, ofSimultaneous.go]
    rw [runSplit_cast, ofP2Msg_runSplit]
    ext i
    simp [Fin.append, Fin.addCases]
  | succ k ih =>
    have hsub := ih (fun y z => Fin.tail (f₁ y z))
    dsimp only [ofSimultaneous, ofSimultaneous.go] at hsub ⊢
    rw [runSplit_cast]
    ext i
    simp only [runSplit, ite_self, hsub]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · cases a using Fin.cases with
      | zero =>
        have h0 : Fin.cast (Nat.succ_add k c₂) (Fin.castAdd c₂ (0 : Fin (k + 1))) = 0 :=
          Fin.ext (by simp)
        rw [h0, Fin.cons_zero, Fin.append_left]
      | succ a' =>
        have hs : Fin.cast (Nat.succ_add k c₂) (Fin.castAdd c₂ a'.succ) = (Fin.castAdd c₂ a').succ :=
          Fin.ext (by simp)
        rw [hs, Fin.cons_succ, Fin.append_left, Fin.append_left]; rfl
    · have hs : Fin.cast (Nat.succ_add k c₂) (Fin.natAdd (k + 1) b) = (Fin.natAdd k b).succ :=
        Fin.ext (by simp; omega)
      rw [hs, Fin.cons_succ, Fin.append_right, Fin.append_right]

end NOFDetTree

/-! ### Three-player randomized NOF protocol and set disjointness -/

/-- Three-player set disjointness `DISJ_{n, 3}(x, y, z) = 1[∀ i, ¬(x_i ∧ y_i ∧ z_i)]`. -/
def disj3 {n : ℕ} (x y z : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, ¬(x i = true ∧ y i = true ∧ z i = true))

/-- A `c`-bit public-coin randomized three-player NOF protocol on `n`-bit inputs. -/
structure NOFRandProtocol (n c : ℕ) where
  R : Type
  [instFintype : Fintype R]
  probR : ProbDist R
  tree : R → NOFDetTree n c
  decide : (Fin n → Bool) → (Fin n → Bool) → R → (Fin c → Bool) → Bool

attribute [instance] NOFRandProtocol.instFintype

namespace NOFRandProtocol

/-- Output player `P3` is silent in `prot`. -/
def IsSilentP3 {n c : ℕ} (prot : NOFRandProtocol n c) : Prop :=
  ∀ r : prot.R, (prot.tree r).IsSilentP3

/-- Leaf transcript probability `p_t(x, y, r) = Pr_Z[T(x, y, Z; r) = t]`. -/
noncomputable def pLeaf {n c : ℕ} (prot : NOFRandProtocol n c)
    (x y : Fin n → Bool) (r : prot.R) (t : Fin c → Bool) : ℝ :=
  ((ProbDist.uniform : ProbDist (Fin n → Bool)).map fun z => (prot.tree r).transcript x y z).pmf t

/-- Signed coordinate bias `d_t(x, y, r, i) = E_Z[(-1)^{Z_i} 1{T(x, y, Z; r) = t}]`. -/
noncomputable def dLeaf {n c : ℕ} (prot : NOFRandProtocol n c)
    (x y : Fin n → Bool) (r : prot.R) (i : Fin n) (t : Fin c → Bool) : ℝ :=
  signedLeafBias (ProbDist.uniform : ProbDist (Fin n → Bool))
    (fun z => (prot.tree r).transcript x y z) (fun z => z i) t

/-- Average error of `prot` on `(X, Y) ~ ν`, `Z ~ Unif({0, 1}^n)`, `r ~ probR`. -/
noncomputable def avgSingletonError {n c : ℕ} (prot : NOFRandProtocol n c) (hn : 0 < n) : ℝ :=
  ∑ xy : (Fin n → Bool) × (Fin n → Bool), (nuDist n hn).pmf xy *
    ∑ r : prot.R, prot.probR.pmf r *
      ∑ z : Fin n → Bool, (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf z *
        (if prot.decide xy.1 xy.2 r ((prot.tree r).transcript xy.1 xy.2 z) ≠ disj3 xy.1 xy.2 z
         then (1 : ℝ) else 0)

end NOFRandProtocol

/-! ### Two-party communication trees and randomized protocols -/

/-- A deterministic two-party communication tree of exact depth `s` between Alice (`α`) and Bob (`β`). -/
inductive TwoPartyDetTree (α β : Type*) : ℕ → Type _ where
  | leaf : TwoPartyDetTree α β 0
  | nodeA {s : ℕ} (f : α → Bool) (l r : TwoPartyDetTree α β s) : TwoPartyDetTree α β (s + 1)
  | nodeB {s : ℕ} (f : β → Bool) (l r : TwoPartyDetTree α β s) : TwoPartyDetTree α β (s + 1)

namespace TwoPartyDetTree

def transcript {α β : Type*} : ∀ {s : ℕ}, TwoPartyDetTree α β s → α → β → (Fin s → Bool)
  | 0, .leaf, _, _ => Fin.elim0
  | _ + 1, .nodeA f l r, x, y =>
      let b := f x
      Fin.cons b (if b then r.transcript x y else l.transcript x y)
  | _ + 1, .nodeB f l r, x, y =>
      let b := f y
      Fin.cons b (if b then r.transcript x y else l.transcript x y)

def aConsistent {α β : Type*} : ∀ {s : ℕ}, TwoPartyDetTree α β s → α → (Fin s → Bool) → Prop
  | 0, .leaf, _, _ => True
  | _ + 1, .nodeA f l r, x, τ =>
      f x = τ 0 ∧ (if τ 0 then r.aConsistent x (Fin.tail τ) else l.aConsistent x (Fin.tail τ))
  | _ + 1, .nodeB _ l r, x, τ =>
      if τ 0 then r.aConsistent x (Fin.tail τ) else l.aConsistent x (Fin.tail τ)

def bConsistent {α β : Type*} : ∀ {s : ℕ}, TwoPartyDetTree α β s → β → (Fin s → Bool) → Prop
  | 0, .leaf, _, _ => True
  | _ + 1, .nodeA _ l r, y, τ =>
      if τ 0 then r.bConsistent y (Fin.tail τ) else l.bConsistent y (Fin.tail τ)
  | _ + 1, .nodeB f l r, y, τ =>
      f y = τ 0 ∧ (if τ 0 then r.bConsistent y (Fin.tail τ) else l.bConsistent y (Fin.tail τ))

/-- Every transcript fiber of a two-party deterministic tree is a combinatorial rectangle. -/
theorem transcript_eq_iff {α β : Type*} : ∀ {s : ℕ} (T : TwoPartyDetTree α β s)
    (x : α) (y : β) (τ : Fin s → Bool),
    T.transcript x y = τ ↔ T.aConsistent x τ ∧ T.bConsistent y τ
  | 0, .leaf, _, _, _ => by
      simp only [transcript, aConsistent, bConsistent, and_self, iff_true]
      exact Subsingleton.elim _ _
  | _ + 1, .nodeA f l r, x, y, τ => by
      simp only [transcript, aConsistent, bConsistent]
      constructor
      · intro h
        have h0 : f x = τ 0 := by simpa using congrFun h 0
        have htail : (if f x then r.transcript x y else l.transcript x y) = Fin.tail τ := by
          ext i; simpa [Fin.tail] using congrFun h i.succ
        rw [h0] at htail
        cases hτ0 : τ 0 <;> simp only [hτ0, Bool.false_eq_true, ↓reduceIte] at htail ⊢
        · have ih := (transcript_eq_iff l x y (Fin.tail τ)).mp htail
          exact ⟨⟨h0.trans hτ0, ih.1⟩, ih.2⟩
        · have ih := (transcript_eq_iff r x y (Fin.tail τ)).mp htail
          exact ⟨⟨h0.trans hτ0, ih.1⟩, ih.2⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩
        have htail : (if f x then r.transcript x y else l.transcript x y) = Fin.tail τ := by
          rw [h0]
          cases hτ0 : τ 0 <;> simp only [hτ0, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
          · exact (transcript_eq_iff l x y (Fin.tail τ)).mpr ⟨h1, h2⟩
          · exact (transcript_eq_iff r x y (Fin.tail τ)).mpr ⟨h1, h2⟩
        rw [htail, h0, Fin.cons_self_tail]
  | _ + 1, .nodeB f l r, x, y, τ => by
      simp only [transcript, aConsistent, bConsistent]
      constructor
      · intro h
        have h0 : f y = τ 0 := by simpa using congrFun h 0
        have htail : (if f y then r.transcript x y else l.transcript x y) = Fin.tail τ := by
          ext i; simpa [Fin.tail] using congrFun h i.succ
        rw [h0] at htail
        cases hτ0 : τ 0 <;> simp only [hτ0, Bool.false_eq_true, ↓reduceIte] at htail ⊢
        · have ih := (transcript_eq_iff l x y (Fin.tail τ)).mp htail
          exact ⟨ih.1, ⟨h0.trans hτ0, ih.2⟩⟩
        · have ih := (transcript_eq_iff r x y (Fin.tail τ)).mp htail
          exact ⟨ih.1, ⟨h0.trans hτ0, ih.2⟩⟩
      · rintro ⟨h1, ⟨h0, h2⟩⟩
        have htail : (if f y then r.transcript x y else l.transcript x y) = Fin.tail τ := by
          rw [h0]
          cases hτ0 : τ 0 <;> simp only [hτ0, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
          · exact (transcript_eq_iff l x y (Fin.tail τ)).mpr ⟨h1, h2⟩
          · exact (transcript_eq_iff r x y (Fin.tail τ)).mpr ⟨h1, h2⟩
        rw [htail, h0, Fin.cons_self_tail]

/-- Pull back a two-party tree along input embeddings `eA : α' → α`, `eB : β' → β`. -/
def comap {α β α' β' : Type*} (eA : α' → α) (eB : β' → β) :
    ∀ {s : ℕ}, TwoPartyDetTree α β s → TwoPartyDetTree α' β' s
  | 0, .leaf => .leaf
  | _ + 1, .nodeA f l r => .nodeA (f ∘ eA) (l.comap eA eB) (r.comap eA eB)
  | _ + 1, .nodeB f l r => .nodeB (f ∘ eB) (l.comap eA eB) (r.comap eA eB)

theorem comap_transcript {α β α' β' : Type*} (eA : α' → α) (eB : β' → β) :
    ∀ {s : ℕ} (T : TwoPartyDetTree α β s) (x : α') (y : β'),
    (T.comap eA eB).transcript x y = T.transcript (eA x) (eB y)
  | 0, .leaf, _, _ => rfl
  | _ + 1, .nodeA _ l r, x, y => by
      simp only [comap, transcript, Function.comp_apply]
      split_ifs <;> simp [comap_transcript]
  | _ + 1, .nodeB _ l r, x, y => by
      simp only [comap, transcript, Function.comp_apply]
      split_ifs <;> simp [comap_transcript]

private theorem transcript_cast {α β : Type*} {s₁ s₂ : ℕ} (h : s₁ = s₂)
    (T : TwoPartyDetTree α β s₁) (x : α) (y : β) :
    (h ▸ T).transcript x y = fun i => T.transcript x y (i.cast h.symm) := by
  cases h; rfl

/-- Sequential bind: run a tree `T₁` of depth `s₁`, then depending on its transcript
    `τ₁ : Fin s₁ → Bool`, run `T₂ τ₁` of depth `s₂`, producing depth `s₁ + s₂`. -/
def bind {α β : Type*} : ∀ {s₁ s₂ : ℕ},
    TwoPartyDetTree α β s₁ → ((Fin s₁ → Bool) → TwoPartyDetTree α β s₂) →
    TwoPartyDetTree α β (s₁ + s₂)
  | 0, s₂, .leaf, T₂ => (Nat.zero_add s₂).symm ▸ T₂ Fin.elim0
  | s₁ + 1, s₂, .nodeA f l r, T₂ =>
      (Nat.succ_add s₁ s₂).symm ▸
        .nodeA f (l.bind fun τ => T₂ (Fin.cons false τ)) (r.bind fun τ => T₂ (Fin.cons true τ))
  | s₁ + 1, s₂, .nodeB f l r, T₂ =>
      (Nat.succ_add s₁ s₂).symm ▸
        .nodeB f (l.bind fun τ => T₂ (Fin.cons false τ)) (r.bind fun τ => T₂ (Fin.cons true τ))

theorem bind_transcript {α β : Type*} : ∀ {s₁ s₂ : ℕ}
    (T₁ : TwoPartyDetTree α β s₁) (T₂ : (Fin s₁ → Bool) → TwoPartyDetTree α β s₂)
    (x : α) (y : β),
    (T₁.bind T₂).transcript x y =
      Fin.append (T₁.transcript x y) ((T₂ (T₁.transcript x y)).transcript x y)
  | 0, s₂, .leaf, T₂, x, y => by
      simp only [bind, transcript_cast]
      ext i
      simp [transcript, Fin.append, Fin.addCases]
  | s₁ + 1, s₂, .nodeA f l r, T₂, x, y => by
      simp only [bind, transcript_cast]
      ext i
      simp only [transcript]
      cases hfx : f x with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_transcript]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · cases a using Fin.cases with
          | zero =>
            have h0 : Fin.cast (Nat.succ_add s₁ s₂) (Fin.castAdd s₂ (0 : Fin (s₁ + 1))) = 0 :=
              Fin.ext (by simp)
            rw [h0, Fin.cons_zero, Fin.append_left, Fin.cons_zero]
          | succ a' =>
            have hs : Fin.cast (Nat.succ_add s₁ s₂) (Fin.castAdd s₂ a'.succ) = (Fin.castAdd s₂ a').succ :=
              Fin.ext (by simp)
            rw [hs, Fin.cons_succ, Fin.append_left, Fin.append_left, Fin.cons_succ]
        · have hs : Fin.cast (Nat.succ_add s₁ s₂) (Fin.natAdd (s₁ + 1) b) = (Fin.natAdd s₁ b).succ :=
            Fin.ext (by simp; omega)
          rw [hs, Fin.cons_succ, Fin.append_right, Fin.append_right]
      | true =>
        simp only [↓reduceIte, bind_transcript]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · cases a using Fin.cases with
          | zero =>
            have h0 : Fin.cast (Nat.succ_add s₁ s₂) (Fin.castAdd s₂ (0 : Fin (s₁ + 1))) = 0 :=
              Fin.ext (by simp)
            rw [h0, Fin.cons_zero, Fin.append_left, Fin.cons_zero]
          | succ a' =>
            have hs : Fin.cast (Nat.succ_add s₁ s₂) (Fin.castAdd s₂ a'.succ) = (Fin.castAdd s₂ a').succ :=
              Fin.ext (by simp)
            rw [hs, Fin.cons_succ, Fin.append_left, Fin.append_left, Fin.cons_succ]
        · have hs : Fin.cast (Nat.succ_add s₁ s₂) (Fin.natAdd (s₁ + 1) b) = (Fin.natAdd s₁ b).succ :=
            Fin.ext (by simp; omega)
          rw [hs, Fin.cons_succ, Fin.append_right, Fin.append_right]
  | s₁ + 1, s₂, .nodeB f l r, T₂, x, y => by
      simp only [bind, transcript_cast]
      ext i
      simp only [transcript]
      cases hfy : f y with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_transcript]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · cases a using Fin.cases with
          | zero =>
            have h0 : Fin.cast (Nat.succ_add s₁ s₂) (Fin.castAdd s₂ (0 : Fin (s₁ + 1))) = 0 :=
              Fin.ext (by simp)
            rw [h0, Fin.cons_zero, Fin.append_left, Fin.cons_zero]
          | succ a' =>
            have hs : Fin.cast (Nat.succ_add s₁ s₂) (Fin.castAdd s₂ a'.succ) = (Fin.castAdd s₂ a').succ :=
              Fin.ext (by simp)
            rw [hs, Fin.cons_succ, Fin.append_left, Fin.append_left, Fin.cons_succ]
        · have hs : Fin.cast (Nat.succ_add s₁ s₂) (Fin.natAdd (s₁ + 1) b) = (Fin.natAdd s₁ b).succ :=
            Fin.ext (by simp; omega)
          rw [hs, Fin.cons_succ, Fin.append_right, Fin.append_right]
      | true =>
        simp only [↓reduceIte, bind_transcript]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · cases a using Fin.cases with
          | zero =>
            have h0 : Fin.cast (Nat.succ_add s₁ s₂) (Fin.castAdd s₂ (0 : Fin (s₁ + 1))) = 0 :=
              Fin.ext (by simp)
            rw [h0, Fin.cons_zero, Fin.append_left, Fin.cons_zero]
          | succ a' =>
            have hs : Fin.cast (Nat.succ_add s₁ s₂) (Fin.castAdd s₂ a'.succ) = (Fin.castAdd s₂ a').succ :=
              Fin.ext (by simp)
            rw [hs, Fin.cons_succ, Fin.append_left, Fin.append_left, Fin.cons_succ]
        · have hs : Fin.cast (Nat.succ_add s₁ s₂) (Fin.natAdd (s₁ + 1) b) = (Fin.natAdd s₁ b).succ :=
            Fin.ext (by simp; omega)
          rw [hs, Fin.cons_succ, Fin.append_right, Fin.append_right]

/-- Simultaneous two-party tree where Alice sends `fA x : Fin s₁ → Bool` and
    Bob sends `fB y : Fin s₂ → Bool`. -/
def ofAlice {α β : Type*} : ∀ {s₁ : ℕ}, (α → Fin s₁ → Bool) → TwoPartyDetTree α β s₁
  | 0, _ => .leaf
  | _ + 1, f =>
      let sub := ofAlice (fun x => Fin.tail (f x))
      .nodeA (fun x => f x 0) sub sub

def ofBob {α β : Type*} : ∀ {s₂ : ℕ}, (β → Fin s₂ → Bool) → TwoPartyDetTree α β s₂
  | 0, _ => .leaf
  | _ + 1, f =>
      let sub := ofBob (fun y => Fin.tail (f y))
      .nodeB (fun y => f y 0) sub sub

theorem ofAlice_transcript {α β : Type*} : ∀ {s₁ : ℕ} (f : α → Fin s₁ → Bool) (x : α) (y : β),
    (ofAlice f : TwoPartyDetTree α β s₁).transcript x y = f x
  | 0, _, _, _ => Subsingleton.elim _ _
  | _ + 1, f, x, y => by
      simp only [ofAlice, transcript, ite_self, ofAlice_transcript, Fin.cons_self_tail]

theorem ofBob_transcript {α β : Type*} : ∀ {s₂ : ℕ} (f : β → Fin s₂ → Bool) (x : α) (y : β),
    (ofBob f : TwoPartyDetTree α β s₂).transcript x y = f y
  | 0, _, _, _ => Subsingleton.elim _ _
  | _ + 1, f, x, y => by
      simp only [ofBob, transcript, ite_self, ofBob_transcript, Fin.cons_self_tail]

def ofSimultaneous {α β : Type*} {s₁ s₂ : ℕ} (fA : α → Fin s₁ → Bool) (fB : β → Fin s₂ → Bool) :
    TwoPartyDetTree α β (s₁ + s₂) :=
  (ofAlice fA).bind (fun _ => ofBob fB)

theorem ofSimultaneous_transcript {α β : Type*} {s₁ s₂ : ℕ}
    (fA : α → Fin s₁ → Bool) (fB : β → Fin s₂ → Bool) (x : α) (y : β) :
    (ofSimultaneous fA fB).transcript x y = Fin.append (fA x) (fB y) := by
  rw [ofSimultaneous, bind_transcript, ofAlice_transcript, ofBob_transcript]

end TwoPartyDetTree

/-- A `c`-bit public-coin randomized two-party protocol between Alice (`α`) and Bob (`β`)
    producing an output in `γ`. -/
structure TwoPartyRandProtocol (α β γ : Type*) (c : ℕ) where
  R : Type
  [instFintype : Fintype R]
  probR : ProbDist R
  tree : R → TwoPartyDetTree α β c
  output : R → (Fin c → Bool) → γ

attribute [instance] TwoPartyRandProtocol.instFintype

/-! ### Definition 1: Auxiliary Two-Party Consistency and Subprobability Estimator -/

/-- Definition 1 (Auxiliary Two-Party Estimator): for a `c`-bit randomized NOF protocol `prot`,
    an `s`-bit auxiliary two-party estimator consists of deterministic `s`-bit two-party trees
    `proto r t` together with consistency predicate `consistent` and subprobability estimate `q`. -/
structure AuxEstimator {n c : ℕ} (prot : NOFRandProtocol n c) (s : ℕ) where
  proto : prot.R → (Fin c → Bool) → TwoPartyDetTree (Fin n → Bool) (Fin n → Bool) s
  consistent : prot.R → (Fin c → Bool) → (Fin s → Bool) → Bool
  q : prot.R → (Fin c → Bool) → (Fin s → Bool) → ℝ
  q_nonneg : ∀ r t τ, 0 ≤ q r t τ
  consistent_iff : ∀ r t x y,
    consistent r t ((proto r t).transcript x y) = true ↔ (prot.tree r).p3Consistent x y t
  subprob : ∀ r x y, ∑ t : Fin c → Bool, q r t ((proto r t).transcript x y) ≤ 1

/-- Evaluated estimator value `q_t(x, y, r) = q(r, t, A(x, y; r, t))`. -/
def AuxEstimator.qVal {n c s : ℕ} {prot : NOFRandProtocol n c} (A : AuxEstimator prot s)
    (x y : Fin n → Bool) (r : prot.R) (t : Fin c → Bool) : ℝ :=
  A.q r t ((A.proto r t).transcript x y)

/-! ### Extended-real density ratio functional (`0/0 = 0`, `a/0 = ⊤` for `a > 0`) -/

/-- Pointwise extended-real ratio `p^2 / q` in `[0, +∞]`, obeying `0/0 = 0` and `a/0 = ⊤` (`a > 0`). -/
noncomputable def sqDivENN (p q : ℝ) : ENNReal :=
  ENNReal.ofReal (p ^ 2) / ENNReal.ofReal q

theorem sqDivENN_ge_of_le {p q h : ℝ} (hq : 0 ≤ q) (hqh : q ≤ h) (hh : 0 < h) :
    ENNReal.ofReal (p ^ 2 / h) ≤ sqDivENN p q := by
  unfold sqDivENN
  rw [ENNReal.ofReal_div_of_pos hh]
  exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hqh) _

/-- Expected weighted ratio `E_{ν, r}[∑_t p_t^2 / q_t]` in `[0, +∞]`. -/
noncomputable def expectedRatioENN {n c s : ℕ} (prot : NOFRandProtocol n c) (A : AuxEstimator prot s)
    (hn : 0 < n) : ENNReal :=
  ∑ xy : (Fin n → Bool) × (Fin n → Bool),
    ENNReal.ofReal ((nuDist n hn).pmf xy) *
      ∑ r : prot.R, ENNReal.ofReal (prot.probR.pmf r) *
        ∑ t : Fin c → Bool, sqDivENN (prot.pLeaf xy.1 xy.2 r t) (A.qVal xy.1 xy.2 r t)

end InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers
