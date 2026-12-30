import InfoTheory.PaperProofs.HammingWeightSquareRootSupport.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cited External Literature Input: Hadamard Order Gap

Per §1.6 of the manuscript standards, external published theorems cited directly in
`paper/hamming-weight-square-root/main.tex` are packaged as explicit hypothesis structures
(never global `axiom` declarations), accompanied by non-vacuity lemmas.

Published source packaged here:
- **Brent, Osborn, and Smith (2016, p. 352, via Livinskyi):** The largest Hadamard order
  at most `x` is `x - O(x^{1/6})` for large `x`. The paper only uses the weaker exponent `1/4`.
-/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.HammingWeightSquareRoot

/-- **Cited (Brent–Osborn–Smith 2016, p. 352, via Livinskyi):**
    For sufficiently large real `x`, there exists a Hadamard order `h ≤ x` with
    `x - C * x^(1/4) ≤ h`. (The published theorem gives exponent `1/6`; the paper
    only uses the weaker exponent `1/4`.) -/
structure HadamardGapInput where
  C : ℝ
  X₀ : ℝ
  hC : 0 < C
  hX₀ : 1 ≤ X₀
  exists_hadamard_order :
    ∀ x : ℝ, X₀ ≤ x →
      ∃ h : ℕ, IsHadamardOrder h ∧ (h : ℝ) ≤ x ∧ x - C * x ^ ((1 : ℝ) / 4) ≤ (h : ℝ)

/-! ### Non-vacuity: Sylvester construction of Hadamard matrices of all orders `2^k` -/

theorem isHadamardOrder_one : IsHadamardOrder 1 := by
  refine ⟨Nat.one_pos, fun _ _ => 1, ?_, ?_⟩
  · intro _ _; exact Or.inl rfl
  · intro i j hne; exact absurd (Subsingleton.elim i j) hne

/-- Kronecker doubling of a Hadamard matrix: `H` of order `h` yields `H ⊗ [[1,1],[1,-1]]`
    of order `2 * h`. -/
theorem isHadamardOrder_two_mul {h : ℕ} (hh : IsHadamardOrder h) : IsHadamardOrder (2 * h) := by
  rcases hh with ⟨hpos, H, hsign, horth⟩
  refine ⟨by omega, fun i j =>
    H ⟨i.val % h, Nat.mod_lt _ hpos⟩ ⟨j.val % h, Nat.mod_lt _ hpos⟩ *
      (if h ≤ i.val ∧ h ≤ j.val then -1 else 1), ?_, ?_⟩
  · intro i j
    dsimp only
    rcases hsign ⟨i.val % h, Nat.mod_lt _ hpos⟩ ⟨j.val % h, Nat.mod_lt _ hpos⟩ with h1 | h1
    · split_ifs <;> simp [h1]
    · split_ifs <;> simp [h1]
  · intro i j hne
    -- Split the sum over `Fin (2 * h)` into the first `h` columns and the last `h` columns.
    let e : Fin (2 * h) ≃ Fin 2 × Fin h :=
      { toFun := fun c => (⟨c.val / h, Nat.div_lt_of_lt_mul (by linarith [c.isLt])⟩,
          ⟨c.val % h, Nat.mod_lt _ hpos⟩)
        invFun := fun p => ⟨p.1.val * h + p.2.val, by
          have h1 : p.1.val ≤ 1 := by omega
          have h2 : p.2.val < h := p.2.isLt
          nlinarith⟩
        left_inv := fun c => by
          ext; simp [Nat.div_add_mod']
        right_inv := fun p => by
          ext
          · simp only [Fin.val_mk]
            have h2 : p.2.val < h := p.2.isLt
            rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt h2, add_zero]
          · simp only [Fin.val_mk]
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hcol0 : ∀ c : Fin h, (e.symm (0, c)).val = c.val := fun c => by simp [e]
    have hcol1 : ∀ c : Fin h, (e.symm (1, c)).val = h + c.val := fun c => by simp [e]
    have hmod0 : ∀ c : Fin h, (e.symm (0, c)).val % h = c.val := fun c => by
      rw [hcol0, Nat.mod_eq_of_lt c.isLt]
    have hmod1 : ∀ c : Fin h, (e.symm (1, c)).val % h = c.val := fun c => by
      rw [hcol1, Nat.add_mod_left, Nat.mod_eq_of_lt c.isLt]
    have hge0 : ∀ c : Fin h, ¬ h ≤ (e.symm (0, c)).val := fun c => by
      rw [hcol0]; exact not_le.mpr c.isLt
    have hge1 : ∀ c : Fin h, h ≤ (e.symm (1, c)).val := fun c => by
      rw [hcol1]; omega
    simp only [hge0, hge1, and_false, and_true, ↓reduceIte, mul_one]
    have hsimp0 : ∀ c : Fin h,
        H ⟨i.val % h, Nat.mod_lt _ hpos⟩ ⟨(e.symm (0, c)).val % h, Nat.mod_lt _ hpos⟩ =
        H ⟨i.val % h, Nat.mod_lt _ hpos⟩ c := fun c => by
      congr 1; exact Fin.ext (hmod0 c)
    have hsimp1 : ∀ c : Fin h,
        H ⟨i.val % h, Nat.mod_lt _ hpos⟩ ⟨(e.symm (1, c)).val % h, Nat.mod_lt _ hpos⟩ =
        H ⟨i.val % h, Nat.mod_lt _ hpos⟩ c := fun c => by
      congr 1; exact Fin.ext (hmod1 c)
    have hsimp0j : ∀ c : Fin h,
        H ⟨j.val % h, Nat.mod_lt _ hpos⟩ ⟨(e.symm (0, c)).val % h, Nat.mod_lt _ hpos⟩ =
        H ⟨j.val % h, Nat.mod_lt _ hpos⟩ c := fun c => by
      congr 1; exact Fin.ext (hmod0 c)
    have hsimp1j : ∀ c : Fin h,
        H ⟨j.val % h, Nat.mod_lt _ hpos⟩ ⟨(e.symm (1, c)).val % h, Nat.mod_lt _ hpos⟩ =
        H ⟨j.val % h, Nat.mod_lt _ hpos⟩ c := fun c => by
      congr 1; exact Fin.ext (hmod1 c)
    simp_rw [hsimp0, hsimp1, hsimp0j, hsimp1j]
    by_cases hmod_eq : i.val % h = j.val % h
    · -- Same row modulo `h`, so one of `i, j` has `≥ h` and the other has `< h`.
      have hdiff_half : (h ≤ i.val ∧ ¬ h ≤ j.val) ∨ (¬ h ≤ i.val ∧ h ≤ j.val) := by
        by_contra hnot
        have hi_lt : i.val < 2 * h := i.isLt
        have hj_lt : j.val < 2 * h := j.isLt
        have hdiv_eq : ∀ a : ℕ, a < 2 * h → (a < h → a / h = 0) ∧ (h ≤ a → a / h = 1) := by
          intro a ha
          refine ⟨fun hlt => Nat.div_eq_of_lt hlt, fun hge => ?_⟩
          have h1 : a / h < 2 := Nat.div_lt_of_lt_mul (by linarith)
          have h2 : 1 ≤ a / h := (Nat.le_div_iff_mul_le hpos).mpr (by linarith)
          omega
        have hi_div : i.val / h = j.val / h := by
          by_cases hi : h ≤ i.val
          · have hj : h ≤ j.val := by tauto
            rw [(hdiv_eq i.val hi_lt).2 hi, (hdiv_eq j.val hj_lt).2 hj]
          · have hj : ¬ h ≤ j.val := by tauto
            rw [(hdiv_eq i.val hi_lt).1 (lt_of_not_ge hi), (hdiv_eq j.val hj_lt).1 (lt_of_not_ge hj)]
        have heq : i.val = j.val := by
          have h1 := Nat.div_add_mod i.val h
          have h2 := Nat.div_add_mod j.val h
          rw [hi_div, hmod_eq] at h1
          omega
        exact hne (Fin.ext heq)
      rcases hdiff_half with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · simp [hi, hj]
      · simp [hi, hj]
    · -- Distinct rows modulo `h`: both sums vanish by orthogonality of `H`.
      have hne_mod : (⟨i.val % h, Nat.mod_lt _ hpos⟩ : Fin h) ≠ ⟨j.val % h, Nat.mod_lt _ hpos⟩ :=
        fun heq => hmod_eq (congrArg Fin.val heq)
      have hz := horth _ _ hne_mod
      by_cases hi : h ≤ i.val <;> by_cases hj : h ≤ j.val <;> simp [hi, hj, hz]

theorem isHadamardOrder_two_pow (n : ℕ) : IsHadamardOrder (2 ^ n) := by
  induction n with
  | zero => simpa using isHadamardOrder_one
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hpow]
    exact isHadamardOrder_two_mul ih

theorem isHadamardOrder_two : IsHadamardOrder 2 := by
  simpa using isHadamardOrder_two_pow 1

theorem isHadamardOrder_four : IsHadamardOrder 4 := by
  simpa using isHadamardOrder_two_pow 2

end InfoTheory.PaperProofs.HammingWeightSquareRoot
