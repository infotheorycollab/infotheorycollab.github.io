import Mathlib

/-!
# Lemma 2: conservation law of Zhu's expansion tree

A node `(m, x)` (side `m ≥ 1`, value `x ∈ [1, 2m]`) is extremal when `x ∈ {1, 2m}`.  Zhu's step
sends `(m, x)` to the two child pairs `((m+1, x), (2m, 2x))` and `((m+1, x+2), (2m, 2x-1))`.

* `conservation_ext` — (i): for extremal `x`, each child pair has exactly one extremal child;
* `conservation_int` — (ii): for interior `x`, all four children are interior;
* `skel_ext_count` — every word of the pre-folded skeleton grown from `(1)` and `(2)` has exactly
  one extremal coordinate.
-/

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Conservation

/-- Extremal node. -/
def IsExt (m x : ℕ) : Prop := x = 1 ∨ x = 2 * m

instance (m x : ℕ) : Decidable (IsExt m x) := by unfold IsExt; infer_instance

/-- **Lemma 2(i).** -/
theorem conservation_ext {m x : ℕ} (hm : 1 ≤ m) (hx : IsExt m x) :
    (IsExt (m + 1) x ↔ ¬ IsExt (2 * m) (2 * x)) ∧
      (IsExt (m + 1) (x + 2) ↔ ¬ IsExt (2 * m) (2 * x - 1)) := by
  unfold IsExt at *; omega

/-- **Lemma 2(ii).** -/
theorem conservation_int {m x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * m) (hx : ¬ IsExt m x) :
    ¬ IsExt (m + 1) x ∧ ¬ IsExt (2 * m) (2 * x) ∧ ¬ IsExt (m + 1) (x + 2) ∧
      ¬ IsExt (2 * m) (2 * x - 1) := by
  unfold IsExt at *; omega

/-- Pre-folded skeleton words: lists of `(side, value)` coordinates. -/
def skel (k : ℕ) : ℕ → ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, m, x => [[(m, x)]]
  | f + 1, m, x =>
    if k ≤ m then [[(m, x)]] else
      ((skel k f (m + 1) x).flatMap fun u => (skel k f (2 * m) (2 * x)).map fun v => u ++ v) ++
      ((skel k f (m + 1) (x + 2)).flatMap fun u => (skel k f (2 * m) (2 * x - 1)).map
        fun v => u ++ v)

/-- Number of extremal coordinates of a skeleton word. -/
def extCount (w : List (ℕ × ℕ)) : ℕ := w.countP fun c => decide (IsExt c.1 c.2)

theorem extCount_append (u v : List (ℕ × ℕ)) : extCount (u ++ v) = extCount u + extCount v := by
  simp [extCount, List.countP_append]

/-- Every skeleton word below `(m, x)` has exactly one extremal coordinate if `(m, x)` is extremal
and none otherwise. -/
theorem skel_count (k : ℕ) : ∀ f m x, 1 ≤ m → 1 ≤ x → x ≤ 2 * m →
    ∀ w ∈ skel k f m x, extCount w = if IsExt m x then 1 else 0 := by
  intro f
  induction f with
  | zero =>
    intro m x _ _ _ w hw
    simp only [skel, List.mem_singleton] at hw
    subst hw
    by_cases h : IsExt m x <;> simp [extCount, h]
  | succ f ih =>
    intro m x hm hx1 hx2 w hw
    by_cases hk : k ≤ m
    · simp only [skel, hk, if_true, List.mem_singleton] at hw
      subst hw
      by_cases h : IsExt m x <;> simp [extCount, h]
    simp only [skel, hk, if_false, List.mem_append, List.mem_flatMap, List.mem_map] at hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩
    · rw [extCount_append, ih _ _ (by omega) hx1 (by omega) u hu,
        ih _ _ (by omega) (by omega) (by omega) v hv]
      by_cases h : IsExt m x
      · have := (conservation_ext hm h).1
        by_cases h1 : IsExt (m + 1) x <;> simp_all
      · have := conservation_int hx1 hx2 h
        simp [h, this.1, this.2.1]
    · rw [extCount_append, ih _ _ (by omega) (by omega) (by omega) u hu,
        ih _ _ (by omega) (by omega) (by omega) v hv]
      by_cases h : IsExt m x
      · have := (conservation_ext hm h).2
        by_cases h1 : IsExt (m + 1) (x + 2) <;> simp_all
      · have := conservation_int hx1 hx2 h
        simp [h, this.2.2.1, this.2.2.2]

/-- **Lemma 2, consequence.** Every word of the pre-folded skeleton grown from `(1)` and `(2)`
has exactly one extremal coordinate. -/
theorem skel_ext_count (k f : ℕ) :
    ∀ w ∈ skel k f 1 1 ++ skel k f 1 2, extCount w = 1 := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · rw [skel_count k f 1 1 le_rfl le_rfl (by norm_num) w hw]; simp [IsExt]
  · rw [skel_count k f 1 2 le_rfl (by norm_num) le_rfl w hw]; simp [IsExt]

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Conservation
