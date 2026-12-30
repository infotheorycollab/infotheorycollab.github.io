import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Patterns

/-!
# The 24-pattern recurrence for `C̄₇` (Theorem: multi-star recurrence)

* `pat7_sep` — the 24 patterns of length 5 are pairwise fixed-separated (kernel `decide`).
* `c7_recurrence` — `14 a_n + 9 a_{n+1} + a_{n+2} ≤ a_{n+5}` for `a_n = α(C̄₇^{⊠ n})`.
* `c7_a5` — `36 ≤ α(C̄₇^{⊠ 5})`; `c7_a4` — `17 ≤ α(C̄₇^{⊠ 4})`; `c7_a9` — `634 ≤ α(C̄₇^{⊠ 9})`.
* `c7_root_unique`, `c7_root_bracket`, `c7_root_le_capacity` — the unique positive root `r₇` of
  `X⁵ = X² + 9X + 14` lies in `(2.055909902827, 2.055909902828)` and `r₇ ≤ Θ(C̄₇)`.
* `c7_capacity_gt` — `2.055909902827 < Θ(C̄₇)`.
* `c7_beats_single_cycle` — `r₇` exceeds the positive root of `X⁵ = 35 + c(X − 2)` for every
  `0 ≤ c ≤ 17`.
* `pow634_gt` — `634⁵ > 36⁹`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.C7

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Patterns

/-- The 24 patterns: 14 words, 9 one-star patterns and `0*3*0`. -/
def pat7 : Fin 24 → Pattern 7 5 := ![
  ![some 4, some 5, some 5, some 6, some 6],
  ![some 6, some 6, some 5, some 5, some 0],
  ![some 1, some 0, some 0, some 0, some 4],
  ![some 5, some 3, some 1, some 2, some 1],
  ![some 4, some 1, some 5, some 5, some 6],
  ![some 2, some 4, some 5, some 6, some 6],
  ![some 2, some 2, some 3, some 5, some 6],
  ![some 6, some 5, some 5, some 5, some 5],
  ![some 3, some 4, some 1, some 0, some 1],
  ![some 3, some 1, some 1, some 1, some 6],
  ![some 5, some 2, some 2, some 0, some 3],
  ![some 3, some 1, some 0, some 3, some 6],
  ![some 1, some 6, some 0, some 4, some 4],
  ![some 5, some 3, some 2, some 2, some 3],
  ![some 1, none, some 1, some 6, some 0],
  ![some 1, none, some 6, some 0, some 2],
  ![some 2, none, some 4, some 3, some 4],
  ![some 4, none, some 6, some 4, some 1],
  ![some 6, none, some 0, some 6, some 5],
  ![some 3, some 0, none, some 1, some 6],
  ![some 5, none, some 2, some 1, some 5],
  ![some 4, none, some 4, some 5, some 3],
  ![some 0, none, some 4, some 2, some 2],
  ![some 0, none, some 3, none, some 0]]

set_option maxHeartbeats 4000000 in
theorem pat7_sepAt : ∀ i j : Fin 24, i ≠ j → ∃ k : Fin 5, sepAt (pat7 i) (pat7 j) k = true := by
  decide +kernel

theorem pat7_sep : ∀ i j : Fin 24, i ≠ j → FixedSep (pat7 i) (pat7 j) := fun i j h => by
  obtain ⟨k, hk⟩ := pat7_sepAt i j h
  exact fixedSep_of_sepAt hk

theorem stars0 : ∀ i : Fin 14, stars (pat7 (Fin.castAdd 10 i)) = 0 := by decide
theorem stars1 : ∀ i : Fin 9, stars (pat7 (Fin.natAdd 14 (Fin.castAdd 1 i))) = 1 := by decide
theorem stars2 : ∀ i : Fin 1, stars (pat7 (Fin.natAdd 14 (Fin.natAdd 9 i))) = 2 := by decide

theorem sum_pat7 {R : Type*} [CommSemiring R] (g : ℕ → R) :
    ∑ i : Fin 24, g (stars (pat7 i)) = 14 * g 0 + 9 * g 1 + g 2 := by
  rw [Fin.sum_univ_add (a := 14) (b := 10), Fin.sum_univ_add (a := 9) (b := 1)]
  simp only [stars0, stars1, stars2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

theorem stars_lt : ∀ i : Fin 24, stars (pat7 i) < 5 := by decide

/-- **Recurrence.** `14 a_n + 9 a_{n+1} + a_{n+2} ≤ a_{n+5}` for `C̄₇`. -/
theorem c7_recurrence (n : ℕ) : 14 * a 7 n + 9 * a 7 (1 + n) + a 7 (2 + n) ≤ a 7 (5 + n) := by
  have h := pattern_recurrence pat7 pat7_sep n
  rw [sum_pat7 (fun m => a 7 (m + n)), zero_add] at h
  exact h

theorem two_le_alpha : 2 ≤ indepNumber (G 7) := by
  apply le_indepNumber_iff.mpr
  refine ⟨{0, 1}, ?_, by decide⟩
  simp [IsIndepSet, G, SimpleGraph.compl_adj, cycleGraph]

theorem pow_two_le_a (m : ℕ) : 2 ^ m ≤ a 7 m :=
  (Nat.pow_le_pow_left two_le_alpha m).trans (pow_indepNumber_le_indepNumber_strongPower _ m)

/-- `a_5(7) ≥ 36`. -/
theorem c7_a5 : 36 ≤ indepNumber (strongPower (cycleGraph 7)ᶜ 5) := by
  have h0 := pow_two_le_a 0
  have h1 := pow_two_le_a 1
  have h2 := pow_two_le_a 2
  have := c7_recurrence 0
  change 36 ≤ a 7 5
  norm_num at h0 h1 h2 this
  omega

/-- A 17-word code in `C̄₇^{⊠ 4}` (Bohman–Holzman size; Zhu's skeleton folded). -/
def code17 : Fin 17 → Fin 4 → ZMod 7 := ![
  ![0, 0, 0, 0], ![1, 2, 2, 4], ![1, 2, 4, 3], ![3, 1, 2, 4], ![3, 1, 4, 3], ![3, 6, 1, 2],
  ![3, 6, 3, 1], ![5, 5, 1, 2], ![5, 5, 3, 1], ![2, 4, 4, 6], ![2, 4, 6, 5], ![4, 3, 4, 6],
  ![4, 3, 6, 5], ![4, 6, 3, 6], ![4, 6, 5, 5], ![6, 5, 3, 6], ![6, 5, 5, 5]]

theorem code17_sep : ∀ i j : Fin 17, i ≠ j → ∃ k : Fin 4,
    (cycleGraph 7).Adj (code17 i k) (code17 j k) := by
  decide +kernel

theorem code17_inj : Function.Injective code17 := fun i j h => by
  by_contra hij
  obtain ⟨k, hk⟩ := code17_sep i j hij
  exact hk.ne (congrFun h k)

/-- `a_4(7) ≥ 17`. -/
theorem c7_a4 : 17 ≤ a 7 4 := by
  classical
  apply le_indepNumber_iff.mpr
  refine ⟨Finset.univ.image code17, ?_, ?_⟩
  · intro x hx y hy hadj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := fun h => hadj.1 (by rw [h])
    obtain ⟨k, hk⟩ := code17_sep i j hij
    rcases hadj.2 k with h | h
    · exact hk.ne h
    · exact h.2 hk
  · rw [Finset.card_image_of_injective _ code17_inj]; simp

/-- `a_9(7) ≥ 634`. -/
theorem c7_a9 : 634 ≤ a 7 9 := by
  have h0 := pow_two_le_a 0
  have h1 := pow_two_le_a 1
  have h2 := pow_two_le_a 2
  have h3 := pow_two_le_a 3
  have h4 := c7_a4
  have r0 := c7_recurrence 0
  have r1 := c7_recurrence 1
  have r2 := c7_recurrence 2
  have r3 := c7_recurrence 3
  have r4 := c7_recurrence 4
  norm_num at h0 h1 h2 h3 r0 r1 r2 r3 r4
  omega

theorem pow634_gt : (36 : ℕ) ^ 9 < 634 ^ 5 := by norm_num

theorem pow634_eq : (634 : ℕ) ^ 5 = 102434508843424 ∧ (36 : ℕ) ^ 9 = 101559956668416 := by
  norm_num

/-- `ρ^5 = ∑ ρ^{sᵢ}` is `ρ^5 = ρ^2 + 9ρ + 14`. -/
theorem sum_pow (ρ : ℝ) : ∑ i : Fin 24, ρ ^ stars (pat7 i) = ρ ^ 2 + 9 * ρ + 14 := by
  rw [sum_pat7 (fun m => ρ ^ m)]; ring

theorem c7_root_unique : ∃! ρ : ℝ, 0 < ρ ∧ ρ ^ 5 = ρ ^ 2 + 9 * ρ + 14 := by
  have h := exists_unique_pos_root (fun i => stars (pat7 i)) 5 stars_lt
  simpa only [sum_pow] using h

/-- Every positive root of `X⁵ = X² + 9X + 14` lies in the stated bracket. -/
theorem c7_root_bracket {ρ : ℝ} (hρ : 0 < ρ) (h : ρ ^ 5 = ρ ^ 2 + 9 * ρ + 14) :
    (2055909902827 : ℝ) / 10 ^ 12 < ρ ∧ ρ < 2055909902828 / 10 ^ 12 := by
  have h' : ρ ^ 5 = ∑ i : Fin 24, ρ ^ stars (pat7 i) := by rw [sum_pow]; exact h
  constructor
  · apply lt_root_of_pow_lt (fun i => stars (pat7 i)) 5 stars_lt hρ h'
    rw [sum_pow]; norm_num
  · apply root_lt_of_lt_pow (fun i => stars (pat7 i)) 5 stars_lt (by norm_num) h'
    rw [sum_pow]; norm_num

/-- `r₇ ≤ Θ(C̄₇)` for the positive root `r₇`. -/
theorem c7_root_le_capacity {ρ : ℝ} (hρ : 0 < ρ) (h : ρ ^ 5 = ρ ^ 2 + 9 * ρ + 14) :
    ρ ≤ shannonCapacity (cycleGraph 7)ᶜ :=
  le_shannonCapacity_of_pattern pat7 pat7_sep stars_lt hρ (by rw [sum_pow]; exact h.le)

/-- `Θ(C̄₇) > 2.055909902827`. -/
theorem c7_capacity_gt : (2055909902827 : ℝ) / 10 ^ 12 < shannonCapacity (cycleGraph 7)ᶜ := by
  obtain ⟨ρ, ⟨hρ, h⟩, -⟩ := c7_root_unique
  exact (c7_root_bracket hρ h).1.trans_le (c7_root_le_capacity hρ h)

/-- For every `0 ≤ c ≤ 17`, the positive root of `X⁵ = (35 − 2c) + cX` is below `r₇`. -/
theorem c7_beats_single_cycle {c : ℕ} (hc : c ≤ 17) {σ ρ : ℝ} (hσ : 0 < σ)
    (hσeq : σ ^ 5 = (35 - 2 * c : ℝ) + c * σ) (hρ : 0 < ρ)
    (hρeq : ρ ^ 5 = ρ ^ 2 + 9 * ρ + 14) : σ < ρ := by
  classical
  obtain ⟨hlo, hhi⟩ := c7_root_bracket hρ hρeq
  let ι := Fin (35 - 2 * c) ⊕ Fin c
  haveI : Nonempty ι := ⟨Sum.inl ⟨0, by omega⟩⟩
  let s : ι → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hs : ∀ i, s i < 5 := by intro i; rcases i with i | i <;> simp [s]
  have hsum : ∀ x : ℝ, ∑ i, x ^ s i = (35 - 2 * c : ℝ) + c * x := by
    intro x
    simp only [ι, s, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, pow_zero, pow_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  apply root_lt_of_lt_pow s 5 hs hρ (by rw [hsum]; exact hσeq)
  rw [hsum, hρeq]
  have hc' : (c : ℝ) ≤ 17 := by exact_mod_cast hc
  have h2 : (2 : ℝ) < ρ := lt_trans (by norm_num) hlo
  nlinarith

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.C7
