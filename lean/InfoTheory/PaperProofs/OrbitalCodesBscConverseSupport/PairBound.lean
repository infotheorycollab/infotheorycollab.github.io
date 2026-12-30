import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Covers

/-! The pair-distance error floor for orbit codes at every displacement:
if some `g ∈ G` moves `v` by Hamming distance `d ≥ 1`, then the orbit code
`vG` has minimum average error at least half the testing overlap of the two
words, and hence at least `p^d`, on `BSC(p)ⁿ` with `p ≤ 1/2`. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open InfoTheory
open InfoTheory.Problems.OrbitalCodesCapacity
open InfoTheory.Known.Certificates.OrbitalCodesCapacity
open scoped BigOperators

section General

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Two distinct codewords cannot both collect the likelihood mass of an
output on which they tie: their per-codeword successes add up to at most two
minus the testing overlap `∑_y min (W(y|x), W(y|x'))`. -/
theorem wordSuccess_add_le (W : DMC X Y) {C : Finset X} {x x' : X} (hx : x ∈ C)
    (hx' : x' ∈ C) (hne : x ≠ x') :
    wordSuccess W C x + wordSuccess W C x' ≤
      2 - ∑ y, min (W.trans x y) (W.trans x' y) := by
  classical
  have hpt : ∀ y, ((if W.trans x y = maxLikelihood W C y then
        W.trans x y / ((mlWinners W C y).card : ℝ) else 0) +
      (if W.trans x' y = maxLikelihood W C y then
        W.trans x' y / ((mlWinners W C y).card : ℝ) else 0)) ≤
      W.trans x y + W.trans x' y - min (W.trans x y) (W.trans x' y) := by
    intro y
    have h0 := W.nonneg x y
    have h0' := W.nonneg x' y
    have hle : ∀ (a : X) (h : W.trans a y = maxLikelihood W C y),
        W.trans a y / ((mlWinners W C y).card : ℝ) ≤ W.trans a y := by
      intro a _
      rcases Nat.eq_zero_or_pos (mlWinners W C y).card with hz | hz
      · simp [hz, W.nonneg a y]
      · exact div_le_self (W.nonneg a y) (by exact_mod_cast hz)
    by_cases h1 : W.trans x y = maxLikelihood W C y <;>
      by_cases h2 : W.trans x' y = maxLikelihood W C y
    · rw [if_pos h1, if_pos h2]
      have hxw : x ∈ mlWinners W C y := mem_mlWinners.mpr ⟨hx, h1⟩
      have hxw' : x' ∈ mlWinners W C y := mem_mlWinners.mpr ⟨hx', h2⟩
      have htwo : (2 : ℝ) ≤ (mlWinners W C y).card := by
        have := Finset.one_lt_card.mpr ⟨x, hxw, x', hxw', hne⟩
        exact_mod_cast this
      have heq : W.trans x' y = W.trans x y := by rw [h1, h2]
      rw [heq, min_self, ← add_div]
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    · rw [if_pos h1, if_neg h2]
      have := hle x h1
      have := min_le_right (W.trans x y) (W.trans x' y)
      linarith
    · rw [if_neg h1, if_pos h2]
      have := hle x' h2
      have := min_le_left (W.trans x y) (W.trans x' y)
      linarith
    · rw [if_neg h1, if_neg h2]
      have := min_le_left (W.trans x y) (W.trans x' y)
      linarith
  unfold wordSuccess
  rw [← Finset.sum_add_distrib]
  calc _ ≤ ∑ y, (W.trans x y + W.trans x' y - min (W.trans x y) (W.trans x' y)) :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = 2 - ∑ y, min (W.trans x y) (W.trans x' y) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, W.sum_one, W.sum_one]
        norm_num

end General

section BSC

variable {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- Probability that the output agrees with `z` on the coordinates in `S`. -/
theorem sum_agree_on (x z : Fin n → Bool) (S : Finset (Fin n)) :
    ∑ y : Fin n → Bool, (if ∀ k ∈ S, y k = z k then ((bsc p hp0 hp1).power n).trans x y
      else 0) = ∏ k ∈ S, (bsc p hp0 hp1).trans (x k) (z k) := by
  classical
  set w := (bsc p hp0 hp1).trans
  let F : Fin n → Bool → ℝ := fun k t => w (x k) t * (if k ∈ S → t = z k then 1 else 0)
  have hprod : ∀ y : Fin n → Bool,
      (if ∀ k ∈ S, y k = z k then ((bsc p hp0 hp1).power n).trans x y else 0) =
        ∏ k, F k (y k) := by
    intro y
    simp only [F, Finset.prod_mul_distrib, Finset.prod_boole]
    simp only [DMC.power, Finset.mem_univ, true_implies]
    rw [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl fun y _ => hprod y, ← Fintype.prod_sum]
  have hk : ∀ k, ∑ t, F k t = if k ∈ S then w (x k) (z k) else 1 := by
    intro k
    by_cases hkS : k ∈ S
    · simp only [F, hkS, true_implies, if_true, Fintype.sum_bool]
      cases hz : z k <;> simp
    · simp only [F, hkS, false_implies, if_true, mul_one, if_false]
      exact (bsc p hp0 hp1).sum_one (x k)
  simp_rw [hk]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- Agreeing with `x` on the coordinates where `x` and `x'` differ has
probability `p^d` under `x'`, where `d` is their Hamming distance. -/
theorem sum_agree_on_diff (x x' : Fin n → Bool) :
    ∑ y : Fin n → Bool, (if ∀ k ∈ Finset.univ.filter (fun k => x k ≠ x' k), y k = x k then
      ((bsc p hp0 hp1).power n).trans x' y else 0) = p ^ hammingDist x x' := by
  rw [sum_agree_on]
  have hval : ∀ k ∈ Finset.univ.filter (fun k => x k ≠ x' k),
      (bsc p hp0 hp1).trans (x' k) (x k) = p := by
    intro k hk
    have hne : x' k ≠ x k := fun h => (Finset.mem_filter.mp hk).2 h.symm
    simp [bsc, hne]
  rw [Finset.prod_congr rfl hval, Finset.prod_const]
  rfl

/-- If `y` agrees with `x` wherever `x` and `x'` differ, then `x` is at least as
likely as `x'` (for `p ≤ 1/2`). -/
theorem trans_le_of_agree (hp : p ≤ 1/2) {x x' y : Fin n → Bool}
    (hy : ∀ k ∈ Finset.univ.filter (fun k => x k ≠ x' k), y k = x k) :
    ((bsc p hp0 hp1).power n).trans x' y ≤ ((bsc p hp0 hp1).power n).trans x y := by
  show ∏ i, (bsc p hp0 hp1).trans (x' i) (y i) ≤ ∏ i, (bsc p hp0 hp1).trans (x i) (y i)
  apply Finset.prod_le_prod₀
  · intro k _; exact (bsc p hp0 hp1).nonneg _ _
  · intro k _
    by_cases hk : x k = x' k
    · rw [hk]
    · have hyk := hy k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      have hne' : ¬ x' k = x k := fun h => hk h.symm
      rw [hyk]
      show (if x' k = x k then 1 - p else p) ≤ (if x k = x k then 1 - p else p)
      rw [if_neg hne', if_pos rfl]
      linarith

/-- The testing overlap of two words at Hamming distance `d ≥ 1` is at least
`2 p^d` (for `p ≤ 1/2`). -/
theorem two_pow_le_overlap (hp : p ≤ 1/2) {x x' : Fin n → Bool} (hne : x ≠ x') :
    2 * p ^ hammingDist x x' ≤ ∑ y : Fin n → Bool,
      min (((bsc p hp0 hp1).power n).trans x y) (((bsc p hp0 hp1).power n).trans x' y) := by
  classical
  set W := (bsc p hp0 hp1).power n
  set S := Finset.univ.filter (fun k => x k ≠ x' k)
  set S' := Finset.univ.filter (fun k => x' k ≠ x k)
  have hSS : S' = S := by
    ext k; simp [S, S', ne_comm]
  have hA := sum_agree_on_diff p hp0 hp1 x x'
  have hB := sum_agree_on_diff p hp0 hp1 x' x
  rw [hammingDist_comm] at hB
  obtain ⟨k0, hk0⟩ : ∃ k, x k ≠ x' k := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hk0S : k0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0⟩
  have hpt : ∀ y : Fin n → Bool,
      (if ∀ k ∈ S, y k = x k then W.trans x' y else 0) +
      (if ∀ k ∈ S', y k = x' k then W.trans x y else 0) ≤
        min (W.trans x y) (W.trans x' y) := by
    intro y
    by_cases h1 : ∀ k ∈ S, y k = x k
    · have h2 : ¬ ∀ k ∈ S', y k = x' k := by
        intro h2
        rw [hSS] at h2
        exact hk0 ((h1 k0 hk0S).symm.trans (h2 k0 hk0S))
      rw [if_pos h1, if_neg h2, add_zero]
      exact le_min (trans_le_of_agree p hp0 hp1 hp h1) le_rfl
    · rw [if_neg h1, zero_add]
      by_cases h2 : ∀ k ∈ S', y k = x' k
      · rw [if_pos h2]
        exact le_min le_rfl (trans_le_of_agree p hp0 hp1 hp h2)
      · rw [if_neg h2]
        exact le_min (W.nonneg _ _) (W.nonneg _ _)
  calc 2 * p ^ hammingDist x x' = p ^ hammingDist x x' + p ^ hammingDist x x' := by ring
    _ = ∑ y, ((if ∀ k ∈ S, y k = x k then W.trans x' y else 0) +
          (if ∀ k ∈ S', y k = x' k then W.trans x y else 0)) := by
        rw [Finset.sum_add_distrib, hA, hB]
    _ ≤ _ := Finset.sum_le_sum fun y _ => hpt y

/-- **Pair bound (Lemma 1(4), first display).** If `g ∈ G` moves `v`
(`d = d(v, v∘g) ≥ 1`), then the minimum average error of the orbit code `vG`
is at least half the testing overlap of `v` and `v ∘ g`, and at least `p^d`. -/
theorem overlap_half_le_codeMinError {v : Fin n → Bool} {G : Subgroup (Equiv.Perm (Fin n))}
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G) (hmove : v ∘ g ≠ v) :
    (∑ y : Fin n → Bool, min (((bsc p hp0 hp1).power n).trans v y)
        (((bsc p hp0 hp1).power n).trans (v ∘ g) y)) / 2 ≤
      codeMinError p hp0 hp1 (orbitCode v G) := by
  set W := (bsc p hp0 hp1).power n
  have hv : v ∈ orbitCode v G := self_mem_orbitCode v G
  have hvg : v ∘ g ∈ orbitCode v G := comp_mem_orbitCode hv hg
  have h := wordSuccess_add_le W hv hvg (Ne.symm hmove)
  rw [wordSuccess_orbitCode_eq p hp0 hp1 hv, wordSuccess_orbitCode_eq p hp0 hp1 hvg] at h
  linarith

theorem pow_le_codeMinError_of_move (hp : p ≤ 1/2) {v : Fin n → Bool}
    {G : Subgroup (Equiv.Perm (Fin n))} {g : Equiv.Perm (Fin n)} (hg : g ∈ G)
    (hmove : v ∘ g ≠ v) :
    p ^ hammingDist v (v ∘ g) ≤ codeMinError p hp0 hp1 (orbitCode v G) := by
  have h1 := overlap_half_le_codeMinError p hp0 hp1 hg hmove
  have h2 := two_pow_le_overlap p hp0 hp1 hp (Ne.symm hmove)
  linarith

/-- Equivalent form with any two codewords of the orbit at distance `d ≥ 1`. -/
theorem pow_le_codeMinError_of_mem {v c c' : Fin n → Bool} {G : Subgroup (Equiv.Perm (Fin n))}
    (hp : p ≤ 1/2) (hc : c ∈ orbitCode v G) (hc' : c' ∈ orbitCode v G) (hne : c ≠ c') :
    p ^ hammingDist c c' ≤ codeMinError p hp0 hp1 (orbitCode v G) := by
  set W := (bsc p hp0 hp1).power n
  have h := wordSuccess_add_le W hc hc' hne
  rw [wordSuccess_orbitCode_eq p hp0 hp1 hc, wordSuccess_orbitCode_eq p hp0 hp1 hc'] at h
  have h2 := two_pow_le_overlap p hp0 hp1 hp hne
  linarith

end BSC

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
