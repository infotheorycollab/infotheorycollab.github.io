import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.SubtreeL

/-!
# The leaf counts `d_k(m)`

* `dF_eq_d` — the fuelled count agrees with `d k m` once the fuel suffices.
* `d_of_le`, `d_rec` — `d_k(m) = 1` for `m ≥ k` and `d_k(m) = d_k(m+1) + d_k(2m)` for
  `1 ≤ m < k` (the paper's recursion (1)).
* `d_antitone` — `d_k` is nonincreasing on `m ≥ 1`.
-/

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree

variable {k : ℕ}

theorem dF_succ_fuel : ∀ f m, 1 ≤ m → k ≤ m + f → dF k (f + 1) m = dF k f m
  | 0, m, _, h => by simp [dF, show k ≤ m by omega]
  | f + 1, m, hm, h => by
    by_cases hle : k ≤ m
    · simp [dF, hle]
    · rw [dF_succ_of_lt hle, dF_succ_of_lt hle,
        dF_succ_fuel f (m + 1) (by omega) (by omega), dF_succ_fuel f (2 * m) (by omega) (by omega)]

theorem dF_add_fuel {f m : ℕ} (hm : 1 ≤ m) (h : k ≤ m + f) : ∀ j, dF k (f + j) m = dF k f m
  | 0 => rfl
  | j + 1 => by
    rw [← add_assoc, dF_succ_fuel _ _ hm (by omega), dF_add_fuel hm h j]

theorem dF_eq_d {f m : ℕ} (hm : 1 ≤ m) (h : k ≤ m + f) : dF k f m = d k m := by
  unfold d
  rcases le_total f k with hfk | hfk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hfk
    exact (dF_add_fuel hm h j).symm
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hfk
    exact dF_add_fuel hm (by omega) j

theorem d_of_le {m : ℕ} (h : k ≤ m) : d k m = 1 := dF_of_le h

theorem d_rec {m : ℕ} (hm : 1 ≤ m) (h : m < k) : d k m = d k (m + 1) + d k (2 * m) := by
  obtain ⟨f, hf⟩ : ∃ f, k = f + 1 := ⟨k - 1, by omega⟩
  have e : d k m = dF k (f + 1) m := by unfold d; rw [← hf]
  rw [e, dF_succ_of_lt (by omega), dF_eq_d (by omega) (by omega), dF_eq_d (by omega) (by omega)]

theorem d_pos (k m : ℕ) : 1 ≤ d k m := dF_pos k k m

theorem d_succ_le {m : ℕ} (hm : 1 ≤ m) : d k (m + 1) ≤ d k m := by
  by_cases h : k ≤ m
  · rw [d_of_le h, d_of_le (by omega)]
  · rw [d_rec hm (by omega)]; omega

theorem d_antitone {m m' : ℕ} (hm : 1 ≤ m) (hmm : m ≤ m') : d k m' ≤ d k m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmm
  clear hmm
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : d k (m + j + 1) ≤ d k (m + j) := d_succ_le (by omega)
    rw [← Nat.add_assoc]; omega

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree
