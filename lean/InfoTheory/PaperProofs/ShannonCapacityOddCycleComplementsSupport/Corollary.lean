import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Expansion
import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.SubtreeD

/-!
# Corollary 1: exact optimality of Zhu's dimension `r_k`

Side vectors are lists of positive integers.  A step either reduces a side `m` to some
`m' ∈ [1, m]`, or replaces `m` by `(b, c)` when a relaxed `(m; b, c)`-expansion exists.

* `cor_rk_lower` — every side vector reachable from `(1)` with all sides `≥ k` has length `≥ r_k`;
* `cor_rk_attained` — Zhu's `(m; m+1, 2m)` tree reaches such a vector of length exactly `r_k`.
-/

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Corollary

open Expansion Subtree

/-- One operation on side vectors. -/
def SideStep (s s' : List ℕ) : Prop :=
  ∃ l r m, s = l ++ m :: r ∧
    ((∃ m', 1 ≤ m' ∧ m' ≤ m ∧ s' = l ++ m' :: r) ∨
      (∃ b c u v, RelaxedExp m b c u v ∧ s' = l ++ b :: c :: r))

/-- Reachability by finitely many operations. -/
def Reach : List ℕ → List ℕ → Prop := Relation.ReflTransGen SideStep

/-- The potential `Φ(s) = ∑_j d_k(s_j)`. -/
def Φ (k : ℕ) (s : List ℕ) : ℕ := (s.map (d k)).sum

theorem Φ_split (k : ℕ) (l r : List ℕ) (m : ℕ) : Φ k (l ++ m :: r) = Φ k l + d k m + Φ k r := by
  simp [Φ, List.sum_append]; ring

theorem exp_side_pos {m b c : ℕ} {u v : ℕ → ℤ × ℤ} (h : RelaxedExp m b c u v) (hm : 1 ≤ m) :
    1 ≤ b ∧ 1 ≤ c := by
  have := (h.box 1 le_rfl (by omega)).1
  unfold InBox at this
  omega

/-- The potential never decreases, and sides stay positive. -/
theorem step_mono (k : ℕ) {s s' : List ℕ} (h : SideStep s s') (hpos : ∀ x ∈ s, 1 ≤ x) :
    Φ k s ≤ Φ k s' ∧ ∀ x ∈ s', 1 ≤ x := by
  obtain ⟨l, r, m, rfl, h⟩ := h
  have hm : 1 ≤ m := hpos m (by simp)
  rcases h with ⟨m', h1, h2, rfl⟩ | ⟨b, c, u, v, he, rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [Φ_split, Φ_split]
      have := d_antitone (k := k) h1 h2
      omega
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hpos x (by simp [hx])
      · exact h1
      · exact hpos x (by simp [hx])
  · obtain ⟨hb1, hc1⟩ := exp_side_pos he hm
    refine ⟨?_, ?_⟩
    · have e : Φ k (l ++ b :: c :: r) = Φ k l + d k b + d k c + Φ k r := by
        simp [Φ, List.sum_append]; ring
      rw [Φ_split, e]
      have pb := d_pos k b
      have pc := d_pos k c
      suffices d k m ≤ d k b + d k c by omega
      by_cases hkm : k ≤ m
      · rw [d_of_le hkm]; omega
      by_cases hbm : b ≤ m
      · have := d_antitone (k := k) hb1 hbm; omega
      by_cases hcm : c ≤ m
      · have := d_antitone (k := k) hc1 hcm; omega
      have hbd := expansion_bounds he hm (by omega) (by omega)
      rw [d_rec hm (by omega)]
      have hmax : b ≤ 2 * m ∧ c ≤ 2 * m := by omega
      rcases le_total b c with hbc | hbc
      · have h1 : b ≤ m + 1 := by omega
        have := d_antitone (k := k) (show 1 ≤ b from hb1) h1
        have := d_antitone (k := k) (show 1 ≤ c from hc1) hmax.2
        have := d_antitone (k := k) (show 1 ≤ m + 1 by omega) (show m + 1 ≤ b by omega)
        have := d_antitone (k := k) (show 1 ≤ 2 * m by omega) (show 2 * m ≤ 2 * m from le_rfl)
        omega
      · have h1 : c ≤ m + 1 := by omega
        have := d_antitone (k := k) (show 1 ≤ c from hc1) h1
        have := d_antitone (k := k) (show 1 ≤ b from hb1) hmax.1
        have := d_antitone (k := k) (show 1 ≤ m + 1 by omega) (show m + 1 ≤ c by omega)
        omega
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | rfl | hx
      · exact hpos x (by simp [hx])
      · exact hb1
      · exact hc1
      · exact hpos x (by simp [hx])

theorem reach_mono (k : ℕ) {s s' : List ℕ} (h : Reach s s') (hpos : ∀ x ∈ s, 1 ≤ x) :
    Φ k s ≤ Φ k s' ∧ ∀ x ∈ s', 1 ≤ x := by
  induction h with
  | refl => exact ⟨le_rfl, hpos⟩
  | tail _ hst ih =>
    have := step_mono k hst ih.2
    exact ⟨ih.1.trans this.1, this.2⟩

/-- **Corollary 1 (lower bound).** Every side vector reachable from `(1)` with all sides at
least `k` has length at least `r_k`. -/
theorem cor_rk_lower (k : ℕ) {s : List ℕ} (h : Reach [1] s) (hk : ∀ x ∈ s, k ≤ x) :
    r k ≤ s.length := by
  have := (reach_mono k h (by simp)).1
  have e1 : Φ k [1] = r k := by simp [Φ, r]
  have e2 : Φ k s = s.length := by
    unfold Φ
    rw [List.map_congr_left (fun x hx => d_of_le (hk x hx)), List.map_const', List.sum_replicate,
      smul_eq_mul, mul_one]
  omega

/-! ## Attainment by Zhu's tree -/

theorem step_context {s s' : List ℕ} (h : SideStep s s') (l r : List ℕ) :
    SideStep (l ++ s ++ r) (l ++ s' ++ r) := by
  obtain ⟨l0, r0, m, rfl, h⟩ := h
  refine ⟨l ++ l0, r0 ++ r, m, by simp, ?_⟩
  rcases h with ⟨m', h1, h2, rfl⟩ | ⟨b, c, u, v, he, rfl⟩
  · exact Or.inl ⟨m', h1, h2, by simp⟩
  · exact Or.inr ⟨b, c, u, v, he, by simp⟩

theorem reach_context {s s' : List ℕ} (h : Reach s s') (l r : List ℕ) :
    Reach (l ++ s ++ r) (l ++ s' ++ r) :=
  Relation.ReflTransGen.lift (fun t => l ++ t ++ r) (fun _ _ hst => step_context hst l r) _ _ h

/-- Leaves of Zhu's expansion tree below side `m`. -/
def leaves (k : ℕ) : ℕ → ℕ → List ℕ
  | 0, m => [m]
  | f + 1, m => if k ≤ m then [m] else leaves k f (m + 1) ++ leaves k f (2 * m)

theorem leaves_props (k : ℕ) : ∀ f m, 1 ≤ m → k ≤ m + f →
    Reach [m] (leaves k f m) ∧ (∀ x ∈ leaves k f m, k ≤ x) ∧ (leaves k f m).length = dF k f m := by
  intro f
  induction f with
  | zero =>
    intro m _ hkm
    refine ⟨Relation.ReflTransGen.refl, ?_, by simp [leaves, dF]⟩
    intro x hx; simp [leaves] at hx; omega
  | succ f ih =>
    intro m hm hkm
    by_cases h : k ≤ m
    · simp only [leaves, h, if_true]
      refine ⟨Relation.ReflTransGen.refl, ?_, by rw [dF_of_le h]; simp⟩
      intro x hx; simp at hx; omega
    simp only [leaves, h, if_false]
    obtain ⟨r1, k1, l1⟩ := ih (m + 1) (by omega) (by omega)
    obtain ⟨r2, k2, l2⟩ := ih (2 * m) (by omega) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · have step : SideStep [m] [m + 1, 2 * m] :=
        ⟨[], [], m, rfl, Or.inr ⟨m + 1, 2 * m, zhuU, zhuV, zhu_exp hm, rfl⟩⟩
      have a1 := reach_context r1 [] [2 * m]
      have a2 := reach_context r2 (leaves k f (m + 1)) []
      simp only [List.nil_append, List.append_nil, List.cons_append, List.singleton_append] at a1 a2
      exact (Relation.ReflTransGen.single step).trans (a1.trans a2)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      exacts [k1 x hx, k2 x hx]
    · rw [List.length_append, l1, l2, dF_succ_of_lt h]

/-- **Corollary 1 (attainment).** Zhu's tree reaches a side vector of length exactly `r_k`
with all sides at least `k`. -/
theorem cor_rk_attained (k : ℕ) :
    ∃ s, Reach [1] s ∧ (∀ x ∈ s, k ≤ x) ∧ s.length = r k :=
  let h := leaves_props k k 1 le_rfl (by omega)
  ⟨leaves k k 1, h.1, h.2.1, h.2.2⟩

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Corollary
