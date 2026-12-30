import Mathlib

/-!
# Theorem 1 (core): relaxed binary box expansions

Points are integer pairs; levels are `1, …, 2m`.  `RelaxedExp m b c u v` is a relaxed
`(m; b, c)`-expansion: level `i` carries the pair `{u i, v i} ⊂ [2b] × [2c]`, the four points of
consecutive levels are pairwise `ℤ`-separated, and the four endpoint points lie on the boundary.

This file contains the walk lemmas and the two parity cases (`case1_core`, `case2_core`) of the
proof of Theorem 1; `Expansion.lean` assembles them.
-/

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Expansion

/-- `ℤ`-separation: some coordinate differs by exactly one. -/
def ZSep (p q : ℤ × ℤ) : Prop :=
  p.1 = q.1 + 1 ∨ q.1 = p.1 + 1 ∨ p.2 = q.2 + 1 ∨ q.2 = p.2 + 1

theorem ZSep.symm {p q : ℤ × ℤ} (h : ZSep p q) : ZSep q p := by
  unfold ZSep at *; omega

/-- A point of the box `[2b] × [2c]`. -/
def InBox (b c : ℕ) (p : ℤ × ℤ) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ 2 * (b : ℤ) ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * (c : ℤ)

/-- A point of the boundary `∂([2b] × [2c])`. -/
def OnBd (b c : ℕ) (p : ℤ × ℤ) : Prop :=
  p.1 = 1 ∨ p.1 = 2 * (b : ℤ) ∨ p.2 = 1 ∨ p.2 = 2 * (c : ℤ)

/-- A relaxed `(m; b, c)`-expansion. -/
structure RelaxedExp (m b c : ℕ) (u v : ℕ → ℤ × ℤ) : Prop where
  box : ∀ i, 1 ≤ i → i ≤ 2 * m → InBox b c (u i) ∧ InBox b c (v i)
  sep : ∀ i, 1 ≤ i → i < 2 * m →
    ZSep (u i) (v i) ∧ ZSep (u (i + 1)) (v (i + 1)) ∧ ZSep (u i) (u (i + 1)) ∧
      ZSep (u i) (v (i + 1)) ∧ ZSep (v i) (u (i + 1)) ∧ ZSep (v i) (v (i + 1))
  bd : OnBd b c (u 1) ∧ OnBd b c (v 1) ∧ OnBd b c (u (2 * m)) ∧ OnBd b c (v (2 * m))

/-! ## Walks -/

/-- Telescoping: steps of size at most `k` give displacement at most `k n` after `n` steps. -/
theorem walk (f : ℕ → ℤ) (k : ℤ) (s : ℕ) : ∀ n : ℕ,
    (∀ i, s ≤ i → i < s + n → f (i + 1) - f i ≤ k ∧ f i - f (i + 1) ≤ k) →
    f (s + n) - f s ≤ k * n ∧ f s - f (s + n) ≤ k * n
  | 0, _ => by simp
  | n + 1, h => by
    have ih := walk f k s n (fun i h1 h2 => h i h1 (by omega))
    have hs := h (s + n) (by omega) (by omega)
    rw [← Nat.add_assoc]
    push_cast
    constructor <;> linarith [ih.1, ih.2, hs.1, hs.2]

/-- Parity along a unit-step walk. -/
theorem walk_parity (f : ℕ → ℤ) (s : ℕ) : ∀ n : ℕ,
    (∀ i, s ≤ i → i < s + n → f (i + 1) = f i + 1 ∨ f i = f (i + 1) + 1) →
    (f (s + n) - f s - n) % 2 = 0
  | 0, _ => by simp
  | n + 1, h => by
    have ih := walk_parity f s n (fun i h1 h2 => h i h1 (by omega))
    have hs := h (s + n) (by omega) (by omega)
    rw [← Nat.add_assoc]
    push_cast
    omega

/-- Unit-step walk between levels `s ≤ t`: displacement and parity. -/
theorem unit_walk (f : ℕ → ℤ) {s t : ℕ} (hst : s ≤ t)
    (h : ∀ i, s ≤ i → i < t → f (i + 1) = f i + 1 ∨ f i = f (i + 1) + 1) :
    f t - f s ≤ (t - s : ℕ) ∧ f s - f t ≤ (t - s : ℕ) ∧ (f t - f s - (t - s : ℕ)) % 2 = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hst
  have h' : ∀ i, s ≤ i → i < s + n → f (i + 1) = f i + 1 ∨ f i = f (i + 1) + 1 := h
  have w := walk f 1 s n (fun i h1 h2 => by have := h' i h1 h2; omega)
  have p := walk_parity f s n h'
  simp only [Nat.add_sub_cancel_left]
  refine ⟨by linarith [w.1], by linarith [w.2], p⟩

/-- A unit-step walk of `2m - 1` steps inside `[1, 2B]` with `m < B` cannot join two boundary
values. -/
theorem walk_bd {f : ℕ → ℤ} {m B : ℕ} (hm : 1 ≤ m) (hB : m < B)
    (h : ∀ i, 1 ≤ i → i < 2 * m → f (i + 1) = f i + 1 ∨ f i = f (i + 1) + 1)
    (hbox : ∀ i, 1 ≤ i → i ≤ 2 * m → 1 ≤ f i ∧ f i ≤ 2 * (B : ℤ))
    (h1 : f 1 = 1 ∨ f 1 = 2 * (B : ℤ)) : ¬ (f (2 * m) = 1 ∨ f (2 * m) = 2 * (B : ℤ)) := by
  have w := unit_walk f (s := 1) (t := 2 * m) (by omega) (fun i h1 h2 => h i h1 h2)
  have e : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
  rw [e] at w
  omega

/-! ## Case 1: the two points of a level differ in both parities -/

/-- The `D_x/D_y` argument. -/
theorem d_core {f g : ℕ → ℤ} {m b c : ℕ} (hm : 1 ≤ m) (hb : m < b) (hc : m < c)
    (hf : ∀ i, 1 ≤ i → i < 2 * m → f (i + 1) - f i ≤ 2 ∧ f i - f (i + 1) ≤ 2)
    (hg : ∀ i, 1 ≤ i → i < 2 * m → g (i + 1) - g i ≤ 2 ∧ g i - g (i + 1) ≤ 2)
    (hfg : ∀ i, 1 ≤ i → i ≤ 2 * m → f i = 1 ∨ f i = -1 ∨ g i = 1 ∨ g i = -1)
    (hf1 : f 1 = 2 * (b : ℤ) - 1 ∨ f 1 = -(2 * (b : ℤ) - 1))
    (hgN : g (2 * m) = 2 * (c : ℤ) - 1 ∨ g (2 * m) = -(2 * (c : ℤ) - 1)) :
    b + c ≤ 2 * m + 2 := by
  have hN := hfg (2 * m) (by omega) le_rfl
  have hfN : f (2 * m) = 1 ∨ f (2 * m) = -1 := by omega
  have wf := walk f 2 1 (2 * m - 1) (fun i h1 h2 => hf i h1 (by omega))
  rw [show 1 + (2 * m - 1) = 2 * m by omega] at wf
  have e1 : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
  rw [e1] at wf
  have hb2 : b ≤ 2 * m := by omega
  -- level `i₀ = b - 1`
  have wf0 := walk f 2 1 (b - 2) (fun i h1 h2 => hf i h1 (by omega))
  rw [show 1 + (b - 2) = b - 1 by omega] at wf0
  have e2 : ((b - 2 : ℕ) : ℤ) = (b : ℤ) - 2 := by omega
  rw [e2] at wf0
  have hf0 : 3 ≤ f (b - 1) ∨ f (b - 1) ≤ -3 := by omega
  have h0 := hfg (b - 1) (by omega) (by omega)
  have hg0 : g (b - 1) = 1 ∨ g (b - 1) = -1 := by omega
  have wg := walk g 2 (b - 1) (2 * m - (b - 1)) (fun i h1 h2 => hg i (by omega) (by omega))
  rw [show b - 1 + (2 * m - (b - 1)) = 2 * m by omega] at wg
  have e3 : ((2 * m - (b - 1) : ℕ) : ℤ) = 2 * (m : ℤ) - b + 1 := by omega
  rw [e3] at wg
  omega

/-- Two boundary values of opposite parity differ by `±(B - 1)`. -/
theorem pm_of_sides {a a' B : ℤ} (ha : a = 1 ∨ a = B) (ha' : a' = 1 ∨ a' = B)
    (hpar : a % 2 ≠ a' % 2) : a - a' = B - 1 ∨ a - a' = -(B - 1) := by
  omega

/-- A boundary point lies on an `x`-side or on a `y`-side. -/
theorem onBd_split {b c : ℕ} {p : ℤ × ℤ} (h : OnBd b c p) :
    (p.1 = 1 ∨ p.1 = 2 * (b : ℤ)) ∨ (p.2 = 1 ∨ p.2 = 2 * (c : ℤ)) := or_assoc.mpr h

/-- A boundary point that is not on an `x`-side is on a `y`-side. -/
theorem onBd_y {b c : ℕ} {p : ℤ × ℤ} (h : OnBd b c p) (hx : ¬ (p.1 = 1 ∨ p.1 = 2 * (b : ℤ))) :
    p.2 = 1 ∨ p.2 = 2 * (c : ℤ) := (onBd_split h).resolve_left hx

/-- A boundary point that is not on a `y`-side is on an `x`-side. -/
theorem onBd_x {b c : ℕ} {p : ℤ × ℤ} (h : OnBd b c p) (hy : ¬ (p.2 = 1 ∨ p.2 = 2 * (c : ℤ))) :
    p.1 = 1 ∨ p.1 = 2 * (b : ℤ) := (onBd_split h).resolve_right hy

set_option maxHeartbeats 800000 in
/-- **Case 1** of Theorem 1, for paths `P` (`y`-parity `e`) and `Q` (`y`-parity `≠ e`) whose
`x`-parities differ at every level. -/
theorem case1_core {P Q : ℕ → ℤ × ℤ} {m b c : ℕ} {e : ℤ} (hm : 1 ≤ m) (hb : m < b) (hc : m < c)
    (hbox : ∀ i, 1 ≤ i → i ≤ 2 * m → InBox b c (P i) ∧ InBox b c (Q i))
    (hpy : ∀ i, 1 ≤ i → i ≤ 2 * m → (P i).2 % 2 = e ∧ (Q i).2 % 2 ≠ e)
    (hpx : ∀ i, 1 ≤ i → i ≤ 2 * m → (P i).1 % 2 ≠ (Q i).1 % 2)
    (hs0 : ∀ i, 1 ≤ i → i ≤ 2 * m → ZSep (P i) (Q i))
    (hs : ∀ i, 1 ≤ i → i < 2 * m → ZSep (P i) (P (i + 1)) ∧ ZSep (Q i) (Q (i + 1)) ∧
      ZSep (P i) (Q (i + 1)) ∧ ZSep (Q i) (P (i + 1)))
    (hbd : OnBd b c (P 1) ∧ OnBd b c (Q 1) ∧ OnBd b c (P (2 * m)) ∧ OnBd b c (Q (2 * m))) :
    b + c ≤ 2 * m + 2 := by
  -- unit steps in `x` along `P` and `Q`
  have xP : ∀ i, 1 ≤ i → i < 2 * m →
      (P (i + 1)).1 = (P i).1 + 1 ∨ (P i).1 = (P (i + 1)).1 + 1 := by
    intro i h1 h2
    have s := (hs i h1 h2).1
    have p1 := (hpy i h1 h2.le).1
    have p2 := (hpy (i + 1) (by omega) h2).1
    unfold ZSep at s; omega
  have xQ : ∀ i, 1 ≤ i → i < 2 * m →
      (Q (i + 1)).1 = (Q i).1 + 1 ∨ (Q i).1 = (Q (i + 1)).1 + 1 := by
    intro i h1 h2
    have s := (hs i h1 h2).2.1
    have p1 := (hpy i h1 h2.le).2
    have p2 := (hpy (i + 1) (by omega) h2).2
    have q1 := (hpy i h1 h2.le).1
    have q2 := (hpy (i + 1) (by omega) h2).1
    unfold ZSep at s; omega
  -- unit steps in `y` across the zigzags
  have yPQ : ∀ i, 1 ≤ i → i < 2 * m →
      (Q (i + 1)).2 = (P i).2 + 1 ∨ (P i).2 = (Q (i + 1)).2 + 1 := by
    intro i h1 h2
    have s := (hs i h1 h2).2.2.1
    have a1 := xP i h1 h2
    have a2 := hpx (i + 1) (by omega) h2
    unfold ZSep at s; omega
  have yQP : ∀ i, 1 ≤ i → i < 2 * m →
      (P (i + 1)).2 = (Q i).2 + 1 ∨ (Q i).2 = (P (i + 1)).2 + 1 := by
    intro i h1 h2
    have s := (hs i h1 h2).2.2.2
    have a1 := xQ i h1 h2
    have a2 := hpx (i + 1) (by omega) h2
    unfold ZSep at s; omega
  -- the two zigzag `y`-paths
  let r1 : ℕ → ℤ := fun i => if i % 2 = 1 then (P i).2 else (Q i).2
  let r2 : ℕ → ℤ := fun i => if i % 2 = 1 then (Q i).2 else (P i).2
  have hr1 : ∀ i, 1 ≤ i → i < 2 * m → r1 (i + 1) = r1 i + 1 ∨ r1 i = r1 (i + 1) + 1 := by
    intro i h1 h2
    simp only [r1]
    by_cases hi : i % 2 = 1
    · rw [if_pos hi, if_neg (by omega)]; exact yPQ i h1 h2
    · rw [if_neg hi, if_pos (by omega)]; exact yQP i h1 h2
  have hr2 : ∀ i, 1 ≤ i → i < 2 * m → r2 (i + 1) = r2 i + 1 ∨ r2 i = r2 (i + 1) + 1 := by
    intro i h1 h2
    simp only [r2]
    by_cases hi : i % 2 = 1
    · rw [if_pos hi, if_neg (by omega)]; exact yQP i h1 h2
    · rw [if_neg hi, if_pos (by omega)]; have := yPQ i h1 h2; omega
  have r1_1 : r1 1 = (P 1).2 := by simp [r1]
  have r2_1 : r2 1 = (Q 1).2 := by simp [r2]
  have r1_N : r1 (2 * m) = (Q (2 * m)).2 := by simp [r1]
  have r2_N : r2 (2 * m) = (P (2 * m)).2 := by simp [r2]
  have r1box : ∀ i, 1 ≤ i → i ≤ 2 * m → 1 ≤ r1 i ∧ r1 i ≤ 2 * (c : ℤ) := by
    intro i h1 h2
    have := hbox i h1 h2
    unfold InBox at this
    simp only [r1]; split_ifs <;> omega
  have r2box : ∀ i, 1 ≤ i → i ≤ 2 * m → 1 ≤ r2 i ∧ r2 i ≤ 2 * (c : ℤ) := by
    intro i h1 h2
    have := hbox i h1 h2
    unfold InBox at this
    simp only [r2]; split_ifs <;> omega
  have Pxbox : ∀ i, 1 ≤ i → i ≤ 2 * m → 1 ≤ (P i).1 ∧ (P i).1 ≤ 2 * (b : ℤ) := by
    intro i h1 h2; have := (hbox i h1 h2).1; unfold InBox at this; omega
  have Qxbox : ∀ i, 1 ≤ i → i ≤ 2 * m → 1 ≤ (Q i).1 ∧ (Q i).1 ≤ 2 * (b : ℤ) := by
    intro i h1 h2; have := (hbox i h1 h2).2; unfold InBox at this; omega
  -- boundary propagation
  have bP : ((P 1).1 = 1 ∨ (P 1).1 = 2 * (b : ℤ)) →
      ¬ ((P (2 * m)).1 = 1 ∨ (P (2 * m)).1 = 2 * (b : ℤ)) := walk_bd hm hb xP Pxbox
  have bQ : ((Q 1).1 = 1 ∨ (Q 1).1 = 2 * (b : ℤ)) →
      ¬ ((Q (2 * m)).1 = 1 ∨ (Q (2 * m)).1 = 2 * (b : ℤ)) := walk_bd hm hb xQ Qxbox
  have b1 : (r1 1 = 1 ∨ r1 1 = 2 * (c : ℤ)) →
      ¬ (r1 (2 * m) = 1 ∨ r1 (2 * m) = 2 * (c : ℤ)) := walk_bd hm hc hr1 r1box
  have b2 : (r2 1 = 1 ∨ r2 1 = 2 * (c : ℤ)) →
      ¬ (r2 (2 * m) = 1 ∨ r2 (2 * m) = 2 * (c : ℤ)) := walk_bd hm hc hr2 r2box
  rw [r1_1, r1_N] at b1
  rw [r2_1, r2_N] at b2
  -- the D-argument data
  let f : ℕ → ℤ := fun i => (P i).1 - (Q i).1
  let g : ℕ → ℤ := fun i => r1 i - r2 i
  have hf : ∀ i, 1 ≤ i → i < 2 * m → f (i + 1) - f i ≤ 2 ∧ f i - f (i + 1) ≤ 2 := by
    intro i h1 h2; have := xP i h1 h2; have := xQ i h1 h2; simp only [f]; omega
  have hg : ∀ i, 1 ≤ i → i < 2 * m → g (i + 1) - g i ≤ 2 ∧ g i - g (i + 1) ≤ 2 := by
    intro i h1 h2; have := hr1 i h1 h2; have := hr2 i h1 h2; simp only [g]; omega
  have hfg : ∀ i, 1 ≤ i → i ≤ 2 * m → f i = 1 ∨ f i = -1 ∨ g i = 1 ∨ g i = -1 := by
    intro i h1 h2
    have := hs0 i h1 h2
    unfold ZSep at this
    simp only [f, g, r1, r2]
    split_ifs <;> omega
  have hgf : ∀ i, 1 ≤ i → i ≤ 2 * m → g i = 1 ∨ g i = -1 ∨ f i = 1 ∨ f i = -1 := by
    intro i h1 h2; have := hfg i h1 h2; tauto
  have px1 := hpx 1 le_rfl (by omega)
  have pxN := hpx (2 * m) (by omega) le_rfl
  have py1 := hpy 1 le_rfl (by omega)
  have pyN := hpy (2 * m) (by omega) le_rfl
  have py1' : (P 1).2 % 2 ≠ (Q 1).2 % 2 := by rw [py1.1]; exact fun h => py1.2 h.symm
  have pyN' : (Q (2 * m)).2 % 2 ≠ (P (2 * m)).2 % 2 := by rw [pyN.1]; exact pyN.2
  obtain ⟨bd1, bd2, bd3, bd4⟩ := hbd
  rcases onBd_split bd1 with hP1 | hP1 <;> rcases onBd_split bd2 with hQ1 | hQ1
  · -- both level-1 points on `x`-sides
    have hPN := onBd_y bd3 (bP hP1)
    have hQN := onBd_y bd4 (bQ hQ1)
    exact d_core hm hb hc hf hg hfg (pm_of_sides hP1 hQ1 px1)
      (by show r1 (2 * m) - r2 (2 * m) = _ ∨ r1 (2 * m) - r2 (2 * m) = _; rw [r1_N, r2_N]; exact pm_of_sides hQN hPN pyN')
  · exact absurd (onBd_y bd3 (bP hP1)) (b2 hQ1)
  · exact absurd (onBd_y bd4 (bQ hQ1)) (b1 hP1)
  · -- both level-1 points on `y`-sides
    have hQN := onBd_x bd4 (b1 hP1)
    have hPN := onBd_x bd3 (b2 hQ1)
    have := d_core (f := g) (g := f) hm hc hb hg hf hgf
      (by show r1 1 - r2 1 = _ ∨ r1 1 - r2 1 = _; rw [r1_1, r2_1]; exact pm_of_sides hP1 hQ1 py1')
      (pm_of_sides hPN hQN pxN)
    omega


/-! ## Case 2: the two points of a level share their `x`-parity -/

set_option maxHeartbeats 800000 in
/-- **Case 2** of Theorem 1, oriented so that `P` starts and `Q` ends on an `x`-side. -/
theorem case2_core {P Q : ℕ → ℤ × ℤ} {m b c : ℕ} {e e' : ℤ} (hm : 1 ≤ m) (hb : m < b)
    (hc : m < c) (hee : e ≠ e')
    (hbox : ∀ i, 1 ≤ i → i ≤ 2 * m → InBox b c (P i) ∧ InBox b c (Q i))
    (hpy : ∀ i, 1 ≤ i → i ≤ 2 * m → (P i).2 % 2 = e ∧ (Q i).2 % 2 = e')
    (hpx1 : (P 1).1 % 2 = (Q 1).1 % 2)
    (xP : ∀ i, 1 ≤ i → i < 2 * m → (P (i + 1)).1 = (P i).1 + 1 ∨ (P i).1 = (P (i + 1)).1 + 1)
    (xQ : ∀ i, 1 ≤ i → i < 2 * m → (Q (i + 1)).1 = (Q i).1 + 1 ∨ (Q i).1 = (Q (i + 1)).1 + 1)
    (hyy : ∀ i, 1 ≤ i → i ≤ 2 * m → (P i).2 = (Q i).2 + 1 ∨ (Q i).2 = (P i).2 + 1)
    (hcross : ∀ i, 1 ≤ i → i < 2 * m → ZSep (P i) (Q (i + 1)) ∧ ZSep (Q i) (P (i + 1)))
    (hP1 : (P 1).1 = 1 ∨ (P 1).1 = 2 * (b : ℤ)) (hQN : (Q (2 * m)).1 = 1 ∨ (Q (2 * m)).1 = 2 * (b : ℤ))
    (hQ1 : OnBd b c (Q 1)) (hPN : OnBd b c (P (2 * m))) :
    b ≤ m + 1 ∧ c ≤ 2 * m := by
  have Pxbox : ∀ i, 1 ≤ i → i ≤ 2 * m → 1 ≤ (P i).1 ∧ (P i).1 ≤ 2 * (b : ℤ) := by
    intro i h1 h2; have := (hbox i h1 h2).1; unfold InBox at this; omega
  have Qxbox : ∀ i, 1 ≤ i → i ≤ 2 * m → 1 ≤ (Q i).1 ∧ (Q i).1 ≤ 2 * (b : ℤ) := by
    intro i h1 h2; have := (hbox i h1 h2).2; unfold InBox at this; omega
  -- endpoints in `x`
  have wQ := unit_walk (fun i => (Q i).1) (s := 1) (t := 2 * m) (by omega) xQ
  have wP := unit_walk (fun i => (P i).1) (s := 1) (t := 2 * m) (by omega) xP
  have eN : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
  rw [eN] at wQ wP
  try simp only at wQ wP
  have hPN' : ¬ ((P (2 * m)).1 = 1 ∨ (P (2 * m)).1 = 2 * (b : ℤ)) := walk_bd hm hb xP Pxbox hP1
  have bQ : ((Q 1).1 = 1 ∨ (Q 1).1 = 2 * (b : ℤ)) →
      ¬ ((Q (2 * m)).1 = 1 ∨ (Q (2 * m)).1 = 2 * (b : ℤ)) := walk_bd hm hb xQ Qxbox
  have hQ1' : ¬ ((Q 1).1 = 1 ∨ (Q 1).1 = 2 * (b : ℤ)) := fun h => bQ h hQN
  have hQ1y := onBd_y hQ1 hQ1'
  have hPNy := onBd_y hPN hPN'
  -- `P 1` and `Q (2m)` sit on opposite `x`-sides
  have hPQx : (Q (2 * m)).1 - (P 1).1 = 2 * (b : ℤ) - 1 ∨ (P 1).1 - (Q (2 * m)).1 = 2 * (b : ℤ) - 1 := by
    clear hQ1y hPNy hQ1 hPN hPN' bQ hQ1'
    omega
  clear hQ1 hPN hPN' bQ hQ1' wQ wP
  -- no `x`-separation from `P i` to `Q (i+1)`
  have noX1 : ∀ i, 1 ≤ i → i < 2 * m →
      (Q (i + 1)).2 = (P i).2 + 1 ∨ (P i).2 = (Q (i + 1)).2 + 1 := by
    intro i h1 h2
    have s := (hcross i h1 h2).1
    have w1 := unit_walk (fun j => (P j).1) (s := 1) (t := i) h1 (fun j a b => xP j a (by omega))
    have w2 := unit_walk (fun j => (Q j).1) (s := i + 1) (t := 2 * m) (by omega)
      (fun j a b => xQ j (by omega) b)
    try simp only at w1 w2
    have e1 : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
    have e2 : ((2 * m - (i + 1) : ℕ) : ℤ) = 2 * (m : ℤ) - i - 1 := by omega
    rw [e1] at w1; rw [e2] at w2
    unfold ZSep at s
    clear hQ1y hPNy
    omega
  have py1 := hpy 1 le_rfl (by omega)
  have pyN := hpy (2 * m) (by omega) le_rfl
  have yy1 := hyy 1 le_rfl (by omega)
  have yyN := hyy (2 * m) (by omega) le_rfl
  have B1 := hbox 1 le_rfl (by omega)
  have BN := hbox (2 * m) (by omega) le_rfl
  unfold InBox at B1 BN
  -- `Q 1` and `P (2m)` sit on opposite `y`-sides
  have hopp : ((Q 1).2 = 1 ∧ (P (2 * m)).2 = 2 * (c : ℤ)) ∨
      ((Q 1).2 = 2 * (c : ℤ) ∧ (P (2 * m)).2 = 1) := by
    rcases hQ1y with h | h <;> rcases hPNy with h' | h'
    · exfalso; omega
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · exfalso; omega
  -- `c ≤ 2m`
  have hc2 : c ≤ 2 * m := by
    have wy := walk (fun j => (P j).2) 2 1 (2 * m - 1) (fun i h1 h2 => by
      have := noX1 i h1 (by omega); have := hyy (i + 1) (by omega) (by omega)
      try simp only
      clear hopp yy1 yyN hPQx
      omega)
    rw [show 1 + (2 * m - 1) = 2 * m by omega, eN] at wy
    try simp only at wy
    omega
  refine ⟨?_, hc2⟩
  by_contra hb'
  -- otherwise no `x`-separation from `Q i` to `P (i+1)` either
  have noX2 : ∀ i, 1 ≤ i → i < 2 * m →
      (P (i + 1)).2 = (Q i).2 + 1 ∨ (Q i).2 = (P (i + 1)).2 + 1 := by
    intro i h1 h2
    have s := (hcross i h1 h2).2
    have w1 := unit_walk (fun j => (P j).1) (s := 1) (t := i + 1) (by omega)
      (fun j a b => xP j a (by omega))
    have w2 := unit_walk (fun j => (Q j).1) (s := i) (t := 2 * m) (by omega)
      (fun j a b => xQ j (by omega) b)
    try simp only at w1 w2
    have e1 : ((i + 1 - 1 : ℕ) : ℤ) = (i : ℤ) := by omega
    have e2 : ((2 * m - i : ℕ) : ℤ) = 2 * (m : ℤ) - i := by omega
    rw [e1] at w1; rw [e2] at w2
    unfold ZSep at s
    clear hopp hQ1y hPNy yy1 yyN py1 pyN B1 BN
    omega
  have wS := walk (fun j => (P j).2 + (Q j).2) 2 1 (2 * m - 1) (fun i h1 h2 => by
    have := noX1 i h1 (by omega); have := noX2 i h1 (by omega)
    have := hyy i h1 (by omega); have := hyy (i + 1) (by omega) (by omega)
    try simp only
    clear hopp yy1 yyN hPQx
    omega)
  rw [show 1 + (2 * m - 1) = 2 * m by omega, eN] at wS
  try simp only at wS
  clear hQ1y hPNy
  omega

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Expansion
