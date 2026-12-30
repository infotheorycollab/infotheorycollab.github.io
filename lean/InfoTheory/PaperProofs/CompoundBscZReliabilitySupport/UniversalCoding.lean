import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.FixedCompDual
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators

/-!
# Section IV.C: Universal Constant-Weight Coding, One Decoder, and Pairwise Energy Chain

Formalizes Section IV.C of `main.tex`:
- Common minimum-Hamming-distance decoder `minDistDec` with message-order tie-breaking
- Simultaneous ML optimality on `B_p` and `Z_b` for constant-weight codes
- Flip-removal coupling extending conditional error bounds simultaneously to the entire
  cleaner family `{Z_c : 0 ≤ c ≤ b} ∪ {B_v : 0 ≤ v ≤ p}`
- Expurgation of worst half of messages (preserving correct decisions on retained messages)
- Gallager random constant-weight coding bound with modal-weight cost `(n + 1)^β`
- Achievability of `E_rc(R)` (and `a - R` at `ρ = 1`) for maximal error over all cleaner states
- Pairwise Bhattacharyya bound `avgErr W C ≤ 2 F_z(C)` and puncturing/sampling chain (eq. (8)):
  `F_±(R, z) ≤ E_±(R) ≤ E_{Z,±}(R)` (with maximal error over the cleaner family)
-/

noncomputable section

namespace InfoTheory.PaperProofs.CompoundBscZReliability

open Real Finset Filter Topology

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

instance neZero_M_n (n : ℕ) (R : ℝ) : NeZero (M_n n R) :=
  ⟨Nat.ne_of_gt (Nat.ceil_pos.mpr (Real.exp_pos _))⟩

/-! ### Common Minimum-Hamming-Distance Decoder -/

/-- Lexicographic score `d_H(enc m, y) * M + m.val` (injective in `m : Fin M`). -/
def decScore {n M : ℕ} (enc : Fin M → (Fin n → Fin 2)) (y : Fin n → Fin 2) (m : Fin M) : ℕ :=
  hammingDist (enc m) y * M + m.val

lemma decScore_injective {n M : ℕ} (enc : Fin M → (Fin n → Fin 2)) (y : Fin n → Fin 2) :
    Function.Injective (decScore enc y) := by
  intro m₁ m₂ h
  unfold decScore at h
  have hmod : (hammingDist (enc m₁) y * M + m₁.val) % M =
      (hammingDist (enc m₂) y * M + m₂.val) % M := congrArg (· % M) h
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt m₁.isLt, Nat.mod_eq_of_lt m₂.isLt] at hmod
  exact Fin.ext hmod

/-- Minimum-Hamming-distance decoder with message-order tie breaking (for `M ≥ 1`). -/
def minDistDec {n M : ℕ} [NeZero M] (enc : Fin M → (Fin n → Fin 2)) (y : Fin n → Fin 2) : Fin M :=
  Classical.choose (Finset.exists_min_image Finset.univ (decScore enc y) Finset.univ_nonempty)

lemma minDistDec_le {n M : ℕ} [NeZero M] (enc : Fin M → (Fin n → Fin 2))
    (y : Fin n → Fin 2) (m : Fin M) :
    decScore enc y (minDistDec enc y) ≤ decScore enc y m :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (decScore enc y) Finset.univ_nonempty)).2 m (Finset.mem_univ m)

lemma minDistDec_ne_iff {n M : ℕ} [NeZero M] (enc : Fin M → (Fin n → Fin 2))
    (y : Fin n → Fin 2) (m : Fin M) :
    minDistDec enc y ≠ m ↔ ∃ m' : Fin M, m' ≠ m ∧ decScore enc y m' < decScore enc y m := by
  constructor
  · intro hne
    refine ⟨minDistDec enc y, hne, ?_⟩
    have hle := minDistDec_le enc y m
    have hne_s : decScore enc y (minDistDec enc y) ≠ decScore enc y m :=
      fun h => hne (decScore_injective enc y h)
    exact lt_of_le_of_ne hle hne_s
  · rintro ⟨m', _, hlt⟩ heq
    have hle := minDistDec_le enc y m'
    rw [heq] at hle
    omega

lemma minDistDec_ne_imp_dist_le {n M : ℕ} [NeZero M] (enc : Fin M → (Fin n → Fin 2))
    (y : Fin n → Fin 2) (m : Fin M) (hne : minDistDec enc y ≠ m) :
    ∃ m' : Fin M, m' ≠ m ∧ hammingDist (enc m') y ≤ hammingDist (enc m) y := by
  obtain ⟨m', hm', hlt⟩ := (minDistDec_ne_iff enc y m).mp hne
  refine ⟨m', hm', ?_⟩
  unfold decScore at hlt
  by_contra hgt
  push_neg at hgt
  have h1 : (hammingDist (enc m) y + 1) * M ≤ hammingDist (enc m') y * M :=
    Nat.mul_le_mul_right M hgt
  have h2 : hammingDist (enc m) y * M + m.val < (hammingDist (enc m) y + 1) * M := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  omega

/-- Constant-weight code equipped with the universal minimum-Hamming-distance decoder. -/
def minDistCode {n M : ℕ} [NeZero M] (enc : Fin M → (Fin n → Fin 2)) : DetCode n M :=
  ⟨enc, minDistDec enc⟩

/-! ### Simultaneous ML Optimality on `B_p` and `Z_b` -/

lemma chanProb_bsc_eq {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x y : Fin n → Fin 2) :
    chanProb n (bscChannel p) x y =
      (1 - p) ^ (n - hammingDist x y) * p ^ (hammingDist x y) := by
  unfold chanProb hammingDist bscChannel
  have hpart : Finset.univ = (Finset.univ.filter (fun k : Fin n => x k ≠ y k)) ∪
      (Finset.univ.filter (fun k : Fin n => x k = y k)) := by
    ext k; simp [em']
  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin n => x k ≠ y k))
      (Finset.univ.filter (fun k : Fin n => x k = y k)) := by
    rw [Finset.disjoint_filter]; intro k _ h1 h2; exact h1 h2
  conv_lhs => rw [hpart]; rw [Finset.prod_union hdisj]
  have h1 : ∏ k ∈ Finset.univ.filter (fun k : Fin n => x k ≠ y k), (if x k = y k then 1 - p else p) =
      p ^ (Finset.univ.filter (fun k : Fin n => x k ≠ y k)).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun k hk => if_neg (Finset.mem_filter.mp hk).2
  have h2 : ∏ k ∈ Finset.univ.filter (fun k : Fin n => x k = y k), (if x k = y k then 1 - p else p) =
      (1 - p) ^ (Finset.univ.filter (fun k : Fin n => x k = y k)).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun k hk => if_pos (Finset.mem_filter.mp hk).2
  have hcard : (Finset.univ.filter (fun k : Fin n => x k = y k)).card =
      n - (Finset.univ.filter (fun k : Fin n => x k ≠ y k)).card := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [← hpart, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  rw [h1, h2, hcard, mul_comm]

lemma bsc_ml_of_dist_le {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {x x' y : Fin n → Fin 2} (hle : hammingDist x' y ≤ hammingDist x y) :
    chanProb n (bscChannel p) x y ≤ chanProb n (bscChannel p) x' y := by
  rw [chanProb_bsc_eq hp0 (by linarith), chanProb_bsc_eq hp0 (by linarith)]
  have hdx : hammingDist x y ≤ n := by
    unfold hammingDist
    calc (Finset.univ.filter (fun k : Fin n => x k ≠ y k)).card ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ = n := by simp
  set k := hammingDist x y - hammingDist x' y
  have h1 : hammingDist x y = hammingDist x' y + k := by omega
  have h2 : n - hammingDist x' y = (n - hammingDist x y) + k := by omega
  have h3 : (1 - p) ^ (n - hammingDist x y) * p ^ (hammingDist x y) =
      (1 - p) ^ (n - hammingDist x y) * (p ^ (hammingDist x' y) * p ^ k) := by
    rw [h1, pow_add]
  have h4 : (1 - p) ^ (n - hammingDist x' y) * p ^ (hammingDist x' y) =
      (1 - p) ^ (n - hammingDist x y) * (1 - p) ^ k * p ^ (hammingDist x' y) := by
    rw [h2, pow_add]
  rw [h3, h4]
  have hpk : p ^ k ≤ (1 - p) ^ k := pow_le_pow_left₀ hp0.le (by linarith) k
  have hnn : 0 ≤ (1 - p) ^ (n - hammingDist x y) * p ^ (hammingDist x' y) :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hp0.le _)
  calc (1 - p) ^ (n - hammingDist x y) * (p ^ (hammingDist x' y) * p ^ k)
      = ((1 - p) ^ (n - hammingDist x y) * p ^ (hammingDist x' y)) * p ^ k := by ring
    _ ≤ ((1 - p) ^ (n - hammingDist x y) * p ^ (hammingDist x' y)) * (1 - p) ^ k :=
        mul_le_mul_of_nonneg_left hpk hnn
    _ = (1 - p) ^ (n - hammingDist x y) * (1 - p) ^ k * p ^ (hammingDist x' y) := by ring

lemma zChannel_pos_iff_le {n : ℕ} {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (x y : Fin n → Fin 2) :
    (0 < chanProb n (zChannel b) x y ↔ ∀ k : Fin n, y k = 1 → x k = 1) ∧
    ((∀ k : Fin n, y k = 1 → x k = 1) →
      chanProb n (zChannel b) x y = b ^ (hammingWeight x - hammingWeight y) * (1 - b) ^ (hammingWeight y) ∧
      hammingDist x y = hammingWeight x - hammingWeight y) := by
  have hcond : ∀ k : Fin n, zChannel b (x k) (y k) = 0 ↔ y k = 1 ∧ x k ≠ 1 := by
    intro k; unfold zChannel
    rcases fin2_cases (x k) with hxk | hxk <;> rcases fin2_cases (y k) with hyk | hyk <;>
      simp [hxk, hyk, hb0.ne', show 1 - b ≠ 0 by linarith]
  have hnn : ∀ k : Fin n, 0 ≤ zChannel b (x k) (y k) := by
    intro k; unfold zChannel
    rcases fin2_cases (x k) with hxk | hxk <;> rcases fin2_cases (y k) with hyk | hyk <;>
      simp [hxk, hyk] <;> linarith
  constructor
  · constructor
    · intro hpos k hyk
      by_contra hxk
      have hz : zChannel b (x k) (y k) = 0 := (hcond k).mpr ⟨hyk, hxk⟩
      have hp0 : chanProb n (zChannel b) x y = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) hz
      linarith
    · intro hcompat
      unfold chanProb
      apply Finset.prod_pos
      intro k _
      have hne : zChannel b (x k) (y k) ≠ 0 := by
        intro hz
        obtain ⟨hy1, hx1⟩ := (hcond k).mp hz
        exact hx1 (hcompat k hy1)
      exact lt_of_le_of_ne (hnn k) (Ne.symm hne)
  · intro hcompat
    have hsub : Finset.univ.filter (fun k : Fin n => y k = 1) ⊆
        Finset.univ.filter (fun k : Fin n => x k = 1) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hcompat k (Finset.mem_filter.mp hk).2⟩
    have hdist : hammingDist x y = hammingWeight x - hammingWeight y := by
      unfold hammingDist hammingWeight
      have hset : Finset.univ.filter (fun k : Fin n => x k ≠ y k) =
          (Finset.univ.filter (fun k : Fin n => x k = 1)) \
          (Finset.univ.filter (fun k : Fin n => y k = 1)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        have hk := hcompat k
        rcases fin2_cases (x k) with hxk | hxk <;> rcases fin2_cases (y k) with hyk | hyk <;> simp_all
      rw [hset, Finset.card_sdiff_of_subset hsub]
    refine ⟨?_, hdist⟩
    -- Compute product by splitting into y k = 1, (x k = 1 ∧ y k = 0), (x k = 0 ∧ y k = 0)
    unfold chanProb
    have h1 : ∀ k : Fin n, zChannel b (x k) (y k) =
        (if y k = 1 then 1 - b else if x k = 1 then b else 1) := by
      intro k; unfold zChannel
      have hk := hcompat k
      rcases fin2_cases (x k) with hxk | hxk <;> rcases fin2_cases (y k) with hyk | hyk <;> simp_all
    simp_rw [h1]
    set S1 := Finset.univ.filter (fun k : Fin n => y k = 1)
    set S2 := (Finset.univ.filter (fun k : Fin n => x k = 1)) \ S1
    set S3 := Finset.univ.filter (fun k : Fin n => x k ≠ 1)
    have hdisj12 : Disjoint S1 S2 := Finset.disjoint_sdiff
    have hdisj123 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]
      intro k hk12 hk3
      have hxk : x k = 1 := by
        rcases Finset.mem_union.mp hk12 with h | h
        · exact hcompat k (Finset.mem_filter.mp h).2
        · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
      exact (Finset.mem_filter.mp hk3).2 hxk
    have huniv : Finset.univ = (S1 ∪ S2) ∪ S3 := by
      ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
        true_and, true_iff, S1, S2, S3]
      by_cases hx : x k = 1
      · by_cases hy : y k = 1
        · exact Or.inl (Or.inl hy)
        · exact Or.inl (Or.inr ⟨hx, hy⟩)
      · exact Or.inr hx
    rw [huniv, Finset.prod_union hdisj123, Finset.prod_union hdisj12]
    have hp1 : ∏ k ∈ S1, (if y k = 1 then 1 - b else if x k = 1 then b else 1) = (1 - b) ^ S1.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2]
    have hp2 : ∏ k ∈ S2, (if y k = 1 then 1 - b else if x k = 1 then b else 1) = b ^ S2.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hmem := Finset.mem_sdiff.mp hk
      have hx1 : x k = 1 := (Finset.mem_filter.mp hmem.1).2
      have hy1 : y k ≠ 1 := fun h => hmem.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      simp [hx1, hy1]
    have hp3 : ∏ k ∈ S3, (if y k = 1 then 1 - b else if x k = 1 then b else 1) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hx1 : x k ≠ 1 := (Finset.mem_filter.mp hk).2
      have hy1 : y k ≠ 1 := fun h => hx1 (hcompat k h)
      simp [hx1, hy1]
    rw [hp1, hp2, hp3, mul_one, mul_comm]
    congr 2
    exact Finset.card_sdiff_of_subset hsub

lemma zChannel_ml_of_constWeight_dist_le {n : ℕ} {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {x x' y : Fin n → Fin 2} (hwt : hammingWeight x' = hammingWeight x)
    (hpos : 0 < chanProb n (zChannel b) x y)
    (hle : hammingDist x' y ≤ hammingDist x y) :
    chanProb n (zChannel b) x' y = chanProb n (zChannel b) x y := by
  have hcompat : ∀ k : Fin n, y k = 1 → x k = 1 := (zChannel_pos_iff_le hb0 hb1 x y).1.mp hpos
  obtain ⟨hpx, hdx⟩ := (zChannel_pos_iff_le hb0 hb1 x y).2 hcompat
  -- Show x' is also compatible with y!
  have hcompat' : ∀ k : Fin n, y k = 1 → x' k = 1 := by
    by_contra hnot; push_neg at hnot
    obtain ⟨k₀, hyk₀, hxk₀⟩ := hnot
    -- Count: wt(x') = |{x'=1 ∧ y=1}| + |{x'=1 ∧ y=0}|, wt(y) = |{x'=1 ∧ y=1}| + |{x'=0 ∧ y=1}|
    -- So d_H(x', y) = |{x'=1 ∧ y=0}| + |{x'=0 ∧ y=1}| = wt(x') - wt(y) + 2 * |{x'=0 ∧ y=1}| ≥ wt(x) - wt(y) + 2 > d_H(x, y)!
    set A := Finset.univ.filter (fun k : Fin n => x' k = 1 ∧ y k = 1)
    set B := Finset.univ.filter (fun k : Fin n => x' k = 1 ∧ y k ≠ 1)
    set C := Finset.univ.filter (fun k : Fin n => x' k ≠ 1 ∧ y k = 1)
    have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk₀, hyk₀⟩⟩
    have hwt_x' : hammingWeight x' = A.card + B.card := by
      unfold hammingWeight
      rw [← Finset.card_union_of_disjoint (by rw [Finset.disjoint_filter]; intro k _ h1 h2; exact h2.2 h1.2)]
      congr 1; ext k; simp only [A, B, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; tauto
    have hwt_y : hammingWeight y = A.card + C.card := by
      unfold hammingWeight
      rw [← Finset.card_union_of_disjoint (by rw [Finset.disjoint_filter]; intro k _ h1 h2; exact h2.1 h1.1)]
      congr 1; ext k; simp only [A, C, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; tauto
    have hdist_x' : hammingDist x' y = B.card + C.card := by
      unfold hammingDist
      rw [← Finset.card_union_of_disjoint (by rw [Finset.disjoint_filter]; intro k _ h1 h2; exact h2.1 h1.1)]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, B, C]
      rcases fin2_cases (x' k) with hx'k | hx'k <;> rcases fin2_cases (y k) with hyk | hyk <;> simp [hx'k, hyk]
    omega
  obtain ⟨hpx', _⟩ := (zChannel_pos_iff_le hb0 hb1 x' y).2 hcompat'
  rw [hpx', hpx, hwt]

/-! ### Flip-Removal Coupling to All Cleaner States -/

/-- Removing flips from `y` toward `x` (making `y'` agree with `x` wherever `y` already agrees with `x`)
    can only improve the Hamming-distance advantage of `x` over every rival `x'`. -/
lemma dist_advantage_monotone_under_flip_removal {n : ℕ} {x x' y y' : Fin n → Fin 2}
    (hagree : ∀ k : Fin n, y k = x k → y' k = x k) :
    hammingDist x' y' + hammingDist x y ≥ hammingDist x' y + hammingDist x y' := by
  -- Prove coordinatewise: for each k, 1_{x' k ≠ y' k} + 1_{x k ≠ y k} ≥ 1_{x' k ≠ y k} + 1_{x k ≠ y' k}
  have hcoord : ∀ k : Fin n,
      (if x' k ≠ y k then (1 : ℕ) else 0) + (if x k ≠ y' k then 1 else 0) ≤
      (if x' k ≠ y' k then 1 else 0) + (if x k ≠ y k then 1 else 0) := by
    intro k
    have hk := hagree k
    rcases fin2_cases (x k) with hxk | hxk <;> rcases fin2_cases (x' k) with hx'k | hx'k <;>
      rcases fin2_cases (y k) with hyk | hyk <;> rcases fin2_cases (y' k) with hy'k | hy'k <;>
      simp_all
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hcoord k)
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
  exact hsum

lemma minDistDec_error_monotone_under_flip_removal {n M : ℕ} [NeZero M]
    (enc : Fin M → (Fin n → Fin 2)) (m : Fin M) {y y' : Fin n → Fin 2}
    (hagree : ∀ k : Fin n, y k = enc m k → y' k = enc m k)
    (herr : minDistDec enc y' ≠ m) :
    minDistDec enc y ≠ m := by
  rw [minDistDec_ne_iff] at herr ⊢
  obtain ⟨m', hm', hlt⟩ := herr
  refine ⟨m', hm', ?_⟩
  have hadv := dist_advantage_monotone_under_flip_removal (x := enc m) (x' := enc m') hagree
  unfold decScore at hlt ⊢
  -- From hadv: d(m', y) + d(m, y') ≤ d(m', y') + d(m, y)
  -- Case 1: d(m', y') < d(m, y') => d(m', y) < d(m, y) => decScore m' y < decScore m y
  -- Case 2: d(m', y') = d(m, y') ∧ m' < m => d(m', y) ≤ d(m, y) ∧ m' < m => decScore m' y < decScore m y
  by_cases hlt_d : hammingDist (enc m') y' < hammingDist (enc m) y'
  · have hlt_d2 : hammingDist (enc m') y < hammingDist (enc m) y := by omega
    have h1 : (hammingDist (enc m') y + 1) * M ≤ hammingDist (enc m) y * M :=
      Nat.mul_le_mul_right M hlt_d2
    have h2 : hammingDist (enc m') y * M + m'.val < (hammingDist (enc m') y + 1) * M := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  · have hle_d' : hammingDist (enc m') y' ≤ hammingDist (enc m) y' := by
      by_contra hgt; push_neg at hgt
      have h1 : (hammingDist (enc m) y' + 1) * M ≤ hammingDist (enc m') y' * M :=
        Nat.mul_le_mul_right M hgt
      have h2 : hammingDist (enc m) y' * M + m.val < (hammingDist (enc m) y' + 1) * M := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have heq_d' : hammingDist (enc m') y' = hammingDist (enc m) y' := by omega
    have hm'_lt : m'.val < m.val := by rw [heq_d'] at hlt; omega
    have hle_d : hammingDist (enc m') y ≤ hammingDist (enc m) y := by omega
    have hmul : hammingDist (enc m') y * M ≤ hammingDist (enc m) y * M :=
      Nat.mul_le_mul_right M hle_d
    omega

/-- Flip-removal coupling for Z-channels: for `0 ≤ c ≤ b < 1`,
    `condErr (zChannel c) (minDistCode enc) m ≤ condErr (zChannel b) (minDistCode enc) m`. -/
lemma condErr_zChannel_mono {n M : ℕ} [NeZero M] (enc : Fin M → (Fin n → Fin 2)) (m : Fin M)
    {c b : ℝ} (hc0 : 0 ≤ c) (hcb : c ≤ b) (hb1 : b < 1) :
    condErr (zChannel c) (minDistCode enc) m ≤ condErr (zChannel b) (minDistCode enc) m := by
  set q := (b - c) / (1 - c)
  have h1mc : 0 < 1 - c := by linarith
  have hq0 : 0 ≤ q := div_nonneg (by linarith) h1mc.le
  have hq1 : q ≤ 1 := (div_le_one h1mc).mpr (by linarith)
  -- Channel factorization: zChannel b i z = ∑ y, zChannel c i y * zChannel q y z
  have hfac1 : ∀ i z : Fin 2, zChannel b i z = ∑ y : Fin 2, zChannel c i y * zChannel q y z := by
    intro i z; rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases z <;> simp [zChannel, q] <;> field_simp [h1mc.ne'] <;> ring
  have hfac : ∀ x z : Fin n → Fin 2,
      chanProb n (zChannel b) x z = ∑ y : Fin n → Fin 2, chanProb n (zChannel c) x y * chanProb n (zChannel q) y z := by
    intro x z
    unfold chanProb
    simp_rw [hfac1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.prod_mul_distrib]
  -- If chanProb n (zChannel c) x y > 0 and chanProb n (zChannel q) y z > 0, then z_k = x_k → y_k = x_k!
  have hstep : ∀ y : Fin n → Fin 2,
      (if minDistDec enc y ≠ m then chanProb n (zChannel c) (enc m) y else 0) ≤
      ∑ z : Fin n → Fin 2, if minDistDec enc z ≠ m then
        chanProb n (zChannel c) (enc m) y * chanProb n (zChannel q) y z else 0 := by
    intro y
    by_cases herr : minDistDec enc y ≠ m
    · rw [if_pos herr]
      have hsum_q : ∑ z : Fin n → Fin 2, chanProb n (zChannel q) y z = 1 := by
        unfold chanProb
        rw [← Fintype.prod_sum]
        refine Finset.prod_eq_one fun k _ => ?_
        rw [Fin.sum_univ_two]; rcases fin2_cases (y k) with hyk | hyk <;> simp [hyk, zChannel]
      calc chanProb n (zChannel c) (enc m) y
          = ∑ z : Fin n → Fin 2, chanProb n (zChannel c) (enc m) y * chanProb n (zChannel q) y z := by
            rw [← Finset.mul_sum, hsum_q, mul_one]
        _ ≤ ∑ z : Fin n → Fin 2, if minDistDec enc z ≠ m then
              chanProb n (zChannel c) (enc m) y * chanProb n (zChannel q) y z else 0 := by
            apply Finset.sum_le_sum
            intro z _
            by_cases hcz : chanProb n (zChannel c) (enc m) y * chanProb n (zChannel q) y z = 0
            · rw [hcz]; split_ifs <;> exact le_refl 0
            · have hc_ne : chanProb n (zChannel c) (enc m) y ≠ 0 := (mul_ne_zero_iff.mp hcz).1
              have hq_ne : chanProb n (zChannel q) y z ≠ 0 := (mul_ne_zero_iff.mp hcz).2
              -- Since both transition probabilities are nonzero, y k = 1 → x k = 1 and z k = 1 → y k = 1
              -- Hence z k = x k → y k = x k!
              have hagree : ∀ k : Fin n, z k = enc m k → y k = enc m k := by
                intro k hzk
                have hck : zChannel c (enc m k) (y k) ≠ 0 := fun h =>
                  hc_ne (Finset.prod_eq_zero (Finset.mem_univ k) h)
                have hqk : zChannel q (y k) (z k) ≠ 0 := fun h =>
                  hq_ne (Finset.prod_eq_zero (Finset.mem_univ k) h)
                rcases fin2_cases (enc m k) with hxk | hxk <;> rcases fin2_cases (y k) with hyk | hyk <;>
                  rcases fin2_cases (z k) with hzk' | hzk' <;> simp_all [zChannel]
              have herr_z : minDistDec enc z ≠ m :=
                minDistDec_error_monotone_under_flip_removal enc m hagree herr
              rw [if_pos herr_z]
    · rw [if_neg herr]
      apply Finset.sum_nonneg
      intro z _
      split_ifs
      · apply mul_nonneg
        · unfold chanProb; apply Finset.prod_nonneg; intro k _; unfold zChannel; split_ifs <;> linarith
        · unfold chanProb; apply Finset.prod_nonneg; intro k _; unfold zChannel; split_ifs <;> linarith
      · exact le_refl 0
  unfold condErr minDistCode
  calc ∑ y : Fin n → Fin 2, (if minDistDec enc y ≠ m then chanProb n (zChannel c) (enc m) y else 0)
      ≤ ∑ y : Fin n → Fin 2, ∑ z : Fin n → Fin 2,
          (if minDistDec enc z ≠ m then chanProb n (zChannel c) (enc m) y * chanProb n (zChannel q) y z else 0) :=
        Finset.sum_le_sum fun y _ => hstep y
    _ = ∑ z : Fin n → Fin 2, if minDistDec enc z ≠ m then chanProb n (zChannel b) (enc m) z else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hfac]
        split_ifs <;> simp

/-- Flip-removal coupling for BSCs: for `0 ≤ v ≤ p ≤ 1/2`,
    `condErr (bscChannel v) (minDistCode enc) m ≤ condErr (bscChannel p) (minDistCode enc) m`. -/
lemma condErr_bsc_mono {n M : ℕ} [NeZero M] (enc : Fin M → (Fin n → Fin 2)) (m : Fin M)
    {v p : ℝ} (hv0 : 0 ≤ v) (hvp : v ≤ p) (hp1 : p ≤ 1 / 2) :
    condErr (bscChannel v) (minDistCode enc) m ≤ condErr (bscChannel p) (minDistCode enc) m := by
  -- Couple flip masks e₁ ~ Bern(v)^n and e₂ ~ Bern(q)^n with q = (p - v)/(1 - v), e = e₁ ∨ e₂ ~ Bern(p)^n!
  set q := (p - v) / (1 - v)
  have h1mv : 0 < 1 - v := by linarith
  have hq0 : 0 ≤ q := div_nonneg (by linarith) h1mv.le
  have hq1 : q ≤ 1 := (div_le_one h1mv).mpr (by linarith)
  -- For any word x and channel parameter r, reindex y ↦ flip mask e (e k = true iff y k ≠ x k)
  let xorWord : (Fin n → Fin 2) → (Fin n → Bool) → (Fin n → Fin 2) :=
    fun x e k => if e k then 1 - x k else x k
  let maskProb : ℝ → (Fin n → Bool) → ℝ :=
    fun r e => ∏ k : Fin n, if e k then r else 1 - r
  have hxor_invol : ∀ x (e : Fin n → Bool) k, (xorWord x e k = x k) ↔ e k = false := by
    intro x e k; dsimp only [xorWord]
    rcases fin2_cases (x k) with hxk | hxk <;> cases hek : e k <;> simp [hxk]
  have hcond_eq : ∀ r : ℝ, condErr (bscChannel r) (minDistCode enc) m =
      ∑ e : Fin n → Bool, if minDistDec enc (xorWord (enc m) e) ≠ m then maskProb r e else 0 := by
    intro r
    unfold condErr minDistCode
    refine Finset.sum_bij (fun y _ => fun k => decide (y k ≠ enc m k))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro y₁ _ y₂ _ heq
      ext k
      have hk := congrFun heq k
      rcases fin2_cases (y₁ k) with h1 | h1 <;> rcases fin2_cases (y₂ k) with h2 | h2 <;>
        rcases fin2_cases (enc m k) with hx | hx <;> simp_all
    · intro e _
      refine ⟨xorWord (enc m) e, Finset.mem_univ _, ?_⟩
      ext k
      by_cases he : e k = true
      · have hne : xorWord (enc m) e k ≠ enc m k := by
          intro heq; have := (hxor_invol (enc m) e k).mp heq; simp [he] at this
        simp [he, hne]
      · have hf : e k = false := Bool.eq_false_iff.mpr he
        have heq : xorWord (enc m) e k = enc m k := (hxor_invol (enc m) e k).mpr hf
        simp [hf, heq]
    · intro y _
      have hy_eq : xorWord (enc m) (fun k => decide (y k ≠ enc m k)) = y := by
        ext k; dsimp only [xorWord]
        rcases fin2_cases (enc m k) with hx | hx <;> rcases fin2_cases (y k) with hy | hy <;> simp [hx, hy]
      rw [hy_eq]
      congr 1
      unfold chanProb maskProb bscChannel
      refine Finset.prod_congr rfl fun k _ => ?_
      rcases fin2_cases (enc m k) with hx | hx <;> rcases fin2_cases (y k) with hy | hy <;> simp [hx, hy]
  rw [hcond_eq v, hcond_eq p]
  -- Marginal of e₁ ∨ e₂ is maskProb p
  have hsum_q : ∑ e₂ : Fin n → Bool, maskProb q e₂ = 1 := by
    unfold maskProb; rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then q else 1 - q)]
    refine Finset.prod_eq_one fun k _ => by rw [Fintype.sum_bool]; simp
  have hmarg : ∀ e : Fin n → Bool,
      maskProb p e = ∑ e₁ : Fin n → Bool, ∑ e₂ : Fin n → Bool,
        if (fun k => e₁ k || e₂ k) = e then maskProb v e₁ * maskProb q e₂ else 0 := by
    intro e
    have h1 : ∀ k : Fin n, (if e k then p else 1 - p) =
        ∑ b₁ : Bool, ∑ b₂ : Bool, if (b₁ || b₂) = e k then
          (if b₁ then v else 1 - v) * (if b₂ then q else 1 - q) else 0 := by
      intro k; cases he : e k <;> simp [Fintype.sum_bool, q] <;> field_simp [h1mv.ne'] <;> ring
    unfold maskProb
    simp_rw [h1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    by_cases heq : (fun k => e₁ k || e₂ k) = e
    · rw [if_pos heq]
      have hterm : ∀ k : Fin n, (if (e₁ k || e₂ k) = e k then
          (if e₁ k then v else 1 - v) * (if e₂ k then q else 1 - q) else 0) =
          (if e₁ k then v else 1 - v) * (if e₂ k then q else 1 - q) := by
        intro k; rw [if_pos (congrFun heq k)]
      simp_rw [hterm, Finset.prod_mul_distrib]
    · rw [if_neg heq]
      have hex : ∃ k : Fin n, (e₁ k || e₂ k) ≠ e k := by
        by_contra hall; push_neg at hall; exact heq (funext hall)
      obtain ⟨k, hk⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  -- Now compare sums using pointwise flip-removal monotonicity!
  calc ∑ e₁ : Fin n → Bool, (if minDistDec enc (xorWord (enc m) e₁) ≠ m then maskProb v e₁ else 0)
      = ∑ e₁ : Fin n → Bool, ∑ e₂ : Fin n → Bool,
          (if minDistDec enc (xorWord (enc m) e₁) ≠ m then maskProb v e₁ * maskProb q e₂ else 0) := by
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        split_ifs <;> simp [← Finset.mul_sum, hsum_q]
    _ ≤ ∑ e₁ : Fin n → Bool, ∑ e₂ : Fin n → Bool,
          (if minDistDec enc (xorWord (enc m) (fun k => e₁ k || e₂ k)) ≠ m then
            maskProb v e₁ * maskProb q e₂ else 0) := by
        apply Finset.sum_le_sum; intro e₁ _
        apply Finset.sum_le_sum; intro e₂ _
        by_cases herr : minDistDec enc (xorWord (enc m) e₁) ≠ m
        · rw [if_pos herr]
          have hagree : ∀ k : Fin n, xorWord (enc m) (fun k => e₁ k || e₂ k) k = enc m k →
              xorWord (enc m) e₁ k = enc m k := by
            intro k hk
            dsimp only [xorWord] at hk ⊢
            rcases fin2_cases (enc m k) with hx | hx <;> cases h1 : e₁ k <;> cases h2 : e₂ k <;> simp_all
          rw [if_pos (minDistDec_error_monotone_under_flip_removal enc m hagree herr)]
        · rw [if_neg herr]
          split_ifs
          · apply mul_nonneg <;> (unfold maskProb; apply Finset.prod_nonneg; intro k _; split_ifs <;> linarith)
          · exact le_refl 0
    _ = ∑ e : Fin n → Bool, (if minDistDec enc (xorWord (enc m) e) ≠ m then maskProb p e else 0) := by
        simp_rw [hmarg]
        have hrew : ∀ e : Fin n → Bool,
            (if minDistDec enc (xorWord (enc m) e) ≠ m then
              ∑ e₁ : Fin n → Bool, ∑ e₂ : Fin n → Bool,
                if (fun k => e₁ k || e₂ k) = e then maskProb v e₁ * maskProb q e₂ else 0 else 0) =
            ∑ e₁ : Fin n → Bool, ∑ e₂ : Fin n → Bool,
              if (fun k => e₁ k || e₂ k) = e then
                (if minDistDec enc (xorWord (enc m) (fun k => e₁ k || e₂ k)) ≠ m then
                  maskProb v e₁ * maskProb q e₂ else 0) else 0 := by
          intro e
          by_cases herr : minDistDec enc (xorWord (enc m) e) ≠ m
          · rw [if_pos herr]
            refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
            by_cases heq : (fun k => e₁ k || e₂ k) = e
            · rw [if_pos heq, if_pos heq, heq, if_pos herr]
            · rw [if_neg heq, if_neg heq]
          · rw [if_neg herr]; symm
            refine Finset.sum_eq_zero fun e₁ _ => Finset.sum_eq_zero fun e₂ _ => ?_
            by_cases heq : (fun k => e₁ k || e₂ k) = e
            · rw [if_pos heq, heq, if_neg herr]
            · rw [if_neg heq]
        simp_rw [hrew]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e₂ _ => ?_
        simp

/-- Cleaner-family maximal error for a constant-weight `minDistCode` equals the larger of the
    two endpoint maximal errors. -/
lemma cleanerFamilyMaxErr_eq_endpoints {n M : ℕ} [NeZero M] (enc : Fin M → (Fin n → Fin 2))
    {b p : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    cleanerFamilyMaxErr b p (minDistCode enc) =
      max (maxErr (zChannel b) (minDistCode enc)) (maxErr (bscChannel p) (minDistCode enc)) := by
  unfold cleanerFamilyMaxErr
  congr 1
  · apply le_antisymm
    · refine csSup_le ⟨maxErr (zChannel b) (minDistCode enc), b, ⟨hb0, le_refl _⟩, rfl⟩ ?_
      rintro _ ⟨c, hc, rfl⟩
      unfold maxErr
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨m, rfl⟩
      exact le_trans (condErr_zChannel_mono enc m hc.1 hc.2 hb1)
        (le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨m, rfl⟩)
    · apply le_csSup
      · refine ⟨maxErr (zChannel b) (minDistCode enc), ?_⟩
        rintro _ ⟨c, hc, rfl⟩
        unfold maxErr
        apply csSup_le (Set.range_nonempty _)
        rintro _ ⟨m, rfl⟩
        exact le_trans (condErr_zChannel_mono enc m hc.1 hc.2 hb1)
          (le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨m, rfl⟩)
      · exact ⟨b, ⟨hb0, le_refl _⟩, rfl⟩
  · apply le_antisymm
    · refine csSup_le ⟨maxErr (bscChannel p) (minDistCode enc), p, ⟨hp0, le_refl _⟩, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      unfold maxErr
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨m, rfl⟩
      exact le_trans (condErr_bsc_mono enc m hv.1 hv.2 hp1)
        (le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨m, rfl⟩)
    · apply le_csSup
      · refine ⟨maxErr (bscChannel p) (minDistCode enc), ?_⟩
        rintro _ ⟨v, hv, rfl⟩
        unfold maxErr
        apply csSup_le (Set.range_nonempty _)
        rintro _ ⟨m, rfl⟩
        exact le_trans (condErr_bsc_mono enc m hv.1 hv.2 hp1)
          (le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨m, rfl⟩)
      · exact ⟨p, ⟨hp0, le_refl _⟩, rfl⟩

/-! ### Pairwise Bhattacharyya Energy Bound on Constant-Weight Codes -/

lemma bhattacharyya_prod_zChannel {n : ℕ} {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {x x' : Fin n → Fin 2} :
    ∑ y : Fin n → Fin 2, Real.sqrt (chanProb n (zChannel b) x y * chanProb n (zChannel b) x' y) =
      (zParam b) ^ (hammingDist x x') := by
  have h1 : ∀ k : Fin n, ∑ yk : Fin 2, Real.sqrt (zChannel b (x k) yk * zChannel b (x' k) yk) =
      if x k ≠ x' k then zParam b else 1 := by
    intro k; rw [Fin.sum_univ_two]
    rcases fin2_cases (x k) with hxk | hxk <;> rcases fin2_cases (x' k) with hx'k | hx'k <;>
      simp [hxk, hx'k, zChannel, zParam]
    · rw [Real.sqrt_mul_self (by linarith : 0 ≤ 1 - b), Real.sqrt_mul_self hb0.le]; ring
  have hprod : ∀ y : Fin n → Fin 2,
      Real.sqrt (chanProb n (zChannel b) x y * chanProb n (zChannel b) x' y) =
      ∏ k : Fin n, Real.sqrt (zChannel b (x k) (y k) * zChannel b (x' k) (y k)) := by
    intro y
    unfold chanProb
    rw [← Finset.prod_mul_distrib, Real.sqrt_prod Finset.univ (fun k _ =>
      mul_nonneg (by unfold zChannel; split_ifs <;> linarith) (by unfold zChannel; split_ifs <;> linarith))]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun k yk => Real.sqrt (zChannel b (x k) yk * zChannel b (x' k) yk))]
  simp_rw [h1]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

lemma bhattacharyya_prod_bsc {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {x x' : Fin n → Fin 2} :
    ∑ y : Fin n → Fin 2, Real.sqrt (chanProb n (bscChannel p) x y * chanProb n (bscChannel p) x' y) =
      (2 * Real.sqrt (p * (1 - p))) ^ (hammingDist x x') := by
  have h1 : ∀ k : Fin n, ∑ yk : Fin 2, Real.sqrt (bscChannel p (x k) yk * bscChannel p (x' k) yk) =
      if x k ≠ x' k then 2 * Real.sqrt (p * (1 - p)) else 1 := by
    intro k; rw [Fin.sum_univ_two]
    rcases fin2_cases (x k) with hxk | hxk <;> rcases fin2_cases (x' k) with hx'k | hx'k <;>
      simp [hxk, hx'k, bscChannel]
    · rw [Real.sqrt_mul_self (by linarith), Real.sqrt_mul_self hp0.le]; ring
    · rw [mul_comm (1 - p) p]; ring
    · rw [mul_comm (1 - p) p]; ring
    · rw [Real.sqrt_mul_self hp0.le, Real.sqrt_mul_self (by linarith)]; ring
  have hprod : ∀ y : Fin n → Fin 2,
      Real.sqrt (chanProb n (bscChannel p) x y * chanProb n (bscChannel p) x' y) =
      ∏ k : Fin n, Real.sqrt (bscChannel p (x k) (y k) * bscChannel p (x' k) (y k)) := by
    intro y
    unfold chanProb
    rw [← Finset.prod_mul_distrib, Real.sqrt_prod Finset.univ (fun k _ =>
      mul_nonneg (by unfold bscChannel; split_ifs <;> linarith) (by unfold bscChannel; split_ifs <;> linarith))]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun k yk => Real.sqrt (bscChannel p (x k) yk * bscChannel p (x' k) yk))]
  simp_rw [h1]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

lemma avgErr_le_two_F_z {n M : ℕ} [NeZero M] {b p : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp_le : p ≤ pStar b)
    (enc : Fin M → (Fin n → Fin 2)) {k : ℕ} (hwt : ∀ m, hammingWeight (enc m) = k) :
    avgErr (zChannel b) (minDistCode enc) ≤ 2 * F_z (zParam b) enc ∧
    avgErr (bscChannel p) (minDistCode enc) ≤ 2 * F_z (zParam b) enc := by
  have hp1 : p < 1 / 2 := lt_of_le_of_lt hp_le (pStar_lt_half hb1)
  have hsum_pair : ∑ m : Fin M, ∑ m' ∈ Finset.univ.filter (fun m' : Fin M => m' ≠ m),
      (zParam b) ^ (hammingDist (enc m) (enc m')) =
      2 * ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M => i < j),
        (zParam b) ^ (hammingDist (enc i) (enc j)) := by
    have hsplit : ∀ m : Fin M,
        Finset.univ.filter (fun m' : Fin M => m' ≠ m) =
        (Finset.univ.filter (fun m' : Fin M => m < m')) ∪
        (Finset.univ.filter (fun m' : Fin M => m' < m)) := by
      intro m; ext m'; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt.trans or_comm
    have hdisj : ∀ m : Fin M, Disjoint (Finset.univ.filter (fun m' : Fin M => m < m'))
        (Finset.univ.filter (fun m' : Fin M => m' < m)) := by
      intro m; rw [Finset.disjoint_filter]; intro m' _ h1 h2; exact lt_asymm h1 h2
    simp_rw [hsplit, Finset.sum_union (hdisj _), Finset.sum_add_distrib]
    have hsymm : ∑ m : Fin M, ∑ m' ∈ Finset.univ.filter (fun m' : Fin M => m' < m),
        (zParam b) ^ (hammingDist (enc m) (enc m')) =
        ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M => i < j),
        (zParam b) ^ (hammingDist (enc i) (enc j)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · congr 1; unfold hammingDist
        congr 1; ext idx; simp [ne_comm]
      · rfl
    rw [hsymm]; ring
  have hcond_bound : ∀ (W : Fin 2 → Fin 2 → ℝ),
      (∀ x y, 0 ≤ chanProb n W x y) →
      (∀ m m' y, 0 < chanProb n W (enc m) y → hammingDist (enc m') y ≤ hammingDist (enc m) y →
        chanProb n W (enc m) y ≤ chanProb n W (enc m') y) →
      (∀ x x', ∑ y : Fin n → Fin 2, Real.sqrt (chanProb n W x y * chanProb n W x' y) ≤
        (zParam b) ^ (hammingDist x x')) →
      avgErr W (minDistCode enc) ≤ 2 * F_z (zParam b) enc := by
    intro W hWnn hML hBhat
    unfold avgErr F_z
    rw [mul_left_comm, ← hsum_pair]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg M))
    apply Finset.sum_le_sum
    intro m _
    unfold condErr minDistCode
    calc ∑ y : Fin n → Fin 2, (if minDistDec enc y ≠ m then chanProb n W (enc m) y else 0)
        ≤ ∑ y : Fin n → Fin 2, ∑ m' ∈ Finset.univ.filter (fun m' : Fin M => m' ≠ m),
            Real.sqrt (chanProb n W (enc m) y * chanProb n W (enc m') y) := by
          apply Finset.sum_le_sum
          intro y _
          by_cases herr : minDistDec enc y ≠ m
          · rw [if_pos herr]
            rcases eq_or_lt_of_le (hWnn (enc m) y) with h0 | hpos
            · rw [← h0]; exact Finset.sum_nonneg fun m' _ => Real.sqrt_nonneg _
            · obtain ⟨m', hm', hdist⟩ := minDistDec_ne_imp_dist_le enc y m herr
              have hle := hML m m' y hpos hdist
              have hrt : chanProb n W (enc m) y ≤
                  Real.sqrt (chanProb n W (enc m) y * chanProb n W (enc m') y) := by
                conv_lhs => rw [← Real.sqrt_mul_self hpos.le]
                exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hpos.le)
              exact le_trans hrt (Finset.single_le_sum (fun m'' _ => Real.sqrt_nonneg _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ m', hm'⟩))
          · rw [if_neg herr]; exact Finset.sum_nonneg fun m' _ => Real.sqrt_nonneg _
      _ = ∑ m' ∈ Finset.univ.filter (fun m' : Fin M => m' ≠ m),
            ∑ y : Fin n → Fin 2, Real.sqrt (chanProb n W (enc m) y * chanProb n W (enc m') y) :=
          Finset.sum_comm
      _ ≤ ∑ m' ∈ Finset.univ.filter (fun m' : Fin M => m' ≠ m),
            (zParam b) ^ (hammingDist (enc m) (enc m')) :=
          Finset.sum_le_sum fun m' _ => hBhat (enc m) (enc m')
  constructor
  · refine hcond_bound (zChannel b)
      (fun x y => Finset.prod_nonneg fun k _ => by unfold zChannel; split_ifs <;> linarith)
      (fun m m' y hpos hdist => (zChannel_ml_of_constWeight_dist_le hb0 hb1 (by rw [hwt m', hwt m]) hpos hdist).ge)
      (fun x x' => (bhattacharyya_prod_zChannel hb0 hb1).le)
  · refine hcond_bound (bscChannel p)
      (fun x y => Finset.prod_nonneg fun k _ => by unfold bscChannel; split_ifs <;> linarith)
      (fun m m' y _ hdist => bsc_ml_of_dist_le hp0 hp1 hdist)
      (fun x x' => by
        rw [bhattacharyya_prod_bsc hp0 hp1]
        have haff : 2 * Real.sqrt (p * (1 - p)) ≤ zParam b := by
          rw [← two_sqrt_pStar_eq_z hb0.le hb1.le]
          have h1 : p * (1 - p) ≤ pStar b * (1 - pStar b) := by
            have := pStar_lt_half hb1; nlinarith
          linarith [Real.sqrt_le_sqrt h1]
        exact pow_le_pow_left₀ (by positivity) haff _)

/-! ### Expurgation of Worst Half (Maximal Error over Cleaner Family) -/

lemma expurgate_minDistCode {n M : ℕ} [NeZero M] {b p : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (enc : Fin (2 * M) → (Fin n → Fin 2)) :
    ∃ ι : Fin M → Fin (2 * M), StrictMono ι ∧
      cleanerFamilyMaxErr b p (minDistCode (enc ∘ ι)) ≤
        2 * (avgErr (zChannel b) (minDistCode enc) + avgErr (bscChannel p) (minDistCode enc)) := by
  haveI : NeZero (2 * M) := ⟨by have := NeZero.ne M; omega⟩
  let s : Fin (2 * M) → ℝ := fun m =>
    condErr (zChannel b) (minDistCode enc) m + condErr (bscChannel p) (minDistCode enc) m
  have hs_nn : ∀ m, 0 ≤ s m := by
    intro m; apply add_nonneg <;>
    · unfold condErr; apply Finset.sum_nonneg; intro y _
      split_ifs
      · unfold chanProb; apply Finset.prod_nonneg; intro k _
        first | (unfold zChannel; split_ifs <;> linarith) | (unfold bscChannel; split_ifs <;> linarith)
      · exact le_refl 0
  set A := avgErr (zChannel b) (minDistCode enc) + avgErr (bscChannel p) (minDistCode enc)
  have hsum_s : ∑ m : Fin (2 * M), s m = (2 * M : ℝ) * A := by
    dsimp only [s, A]
    unfold avgErr
    rw [Finset.sum_add_distrib]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hcast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
    rw [hcast]
    field_simp [hM0]
  set G := Finset.univ.filter (fun m : Fin (2 * M) => s m ≤ 2 * A)
  have hG_card : M ≤ G.card := by
    by_contra hlt; push_neg at hlt
    have hGc_card : M < Gᶜ.card := by
      have := Finset.card_compl_add_card G
      rw [Fintype.card_fin] at this
      omega
    have hA_nn : 0 ≤ A := by
      have h1 : 0 ≤ ∑ m : Fin (2 * M), s m := Finset.sum_nonneg fun m _ => hs_nn m
      rw [hsum_s] at h1
      have h2M : (0 : ℝ) < 2 * M := by
        have : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M); positivity
      nlinarith
    have hsum_gt : (Gᶜ.card : ℝ) * (2 * A) < ∑ m ∈ Gᶜ, s m := by
      have hne : Gᶜ.Nonempty := Finset.card_pos.mp (by omega)
      calc (Gᶜ.card : ℝ) * (2 * A) = ∑ _m ∈ Gᶜ, (2 * A) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ m ∈ Gᶜ, s m := by
            apply Finset.sum_lt_sum_of_nonempty hne
            intro m hm
            have hm' := Finset.mem_compl.mp hm
            simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm'
            exact hm'
    have hsum_le : ∑ m ∈ Gᶜ, s m ≤ ∑ m : Fin (2 * M), s m :=
      Finset.sum_le_univ_sum_of_nonneg hs_nn
    have hcard_ge : (M : ℝ) < (Gᶜ.card : ℝ) := by exact_mod_cast hGc_card
    nlinarith
  obtain ⟨S, hSG, hScard⟩ := Finset.exists_subset_card_eq hG_card
  let emb := S.orderEmbOfFin hScard
  refine ⟨fun i => emb i, emb.strictMono, ?_⟩
  rw [cleanerFamilyMaxErr_eq_endpoints (enc ∘ fun i => emb i) hb0 hb1 hp0 hp1]
  have hstep : ∀ (W : Fin 2 → Fin 2 → ℝ) (i : Fin M),
      (∀ x y, 0 ≤ chanProb n W x y) →
      condErr W (minDistCode (enc ∘ fun i => emb i)) i ≤ condErr W (minDistCode enc) (emb i) := by
    intro W i hWnn
    unfold condErr minDistCode
    apply Finset.sum_le_sum
    intro y _
    by_cases herr : minDistDec (enc ∘ fun i => emb i) y ≠ i
    · rw [if_pos herr]
      have herr_orig : minDistDec enc y ≠ emb i := by
        rw [minDistDec_ne_iff] at herr ⊢
        obtain ⟨j, hji, hlt⟩ := herr
        refine ⟨emb j, fun h => hji (emb.injective h), ?_⟩
        unfold decScore at hlt ⊢
        simp only [Function.comp_apply] at hlt
        by_cases hdist_lt : hammingDist (enc (emb j)) y < hammingDist (enc (emb i)) y
        · have h1 : (hammingDist (enc (emb j)) y + 1) * (2 * M) ≤ hammingDist (enc (emb i)) y * (2 * M) :=
            Nat.mul_le_mul_right (2 * M) hdist_lt
          have h2 : hammingDist (enc (emb j)) y * (2 * M) + (emb j).val <
              (hammingDist (enc (emb j)) y + 1) * (2 * M) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          omega
        · have hdist_le : hammingDist (enc (emb j)) y ≤ hammingDist (enc (emb i)) y := by
            by_contra hgt; push_neg at hgt
            have h1 : (hammingDist (enc (emb i)) y + 1) * M ≤ hammingDist (enc (emb j)) y * M :=
              Nat.mul_le_mul_right M hgt
            have h2 : hammingDist (enc (emb i)) y * M + i.val < (hammingDist (enc (emb i)) y + 1) * M := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            omega
          have hdist_eq : hammingDist (enc (emb j)) y = hammingDist (enc (emb i)) y := by omega
          have hji_lt : j < i := by rw [hdist_eq] at hlt; exact Fin.lt_def.mpr (by omega)
          have hemb_lt : (emb j).val < (emb i).val := emb.strictMono hji_lt
          rw [hdist_eq]; omega
      rw [if_pos herr_orig]
      rfl
    · rw [if_neg herr]
      split_ifs
      · exact hWnn _ _
      · exact le_refl 0
  have hmax_le : ∀ (W : Fin 2 → Fin 2 → ℝ),
      (∀ x y, 0 ≤ chanProb n W x y) →
      (∀ m, condErr W (minDistCode enc) m ≤ s m) →
      maxErr W (minDistCode (enc ∘ fun i => emb i)) ≤ 2 * A := by
    intro W hWnn hle_s
    unfold maxErr
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    have hiG : emb i ∈ G := hSG (S.orderEmbOfFin_mem hScard i)
    have hsi : s (emb i) ≤ 2 * A := (Finset.mem_filter.mp hiG).2
    exact le_trans (hstep W i hWnn) (le_trans (hle_s (emb i)) hsi)
  refine max_le ?_ ?_
  · refine hmax_le (zChannel b)
      (fun x y => Finset.prod_nonneg fun k _ => by unfold zChannel; split_ifs <;> linarith)
      (fun m => by
        dsimp only [s]
        have : 0 ≤ condErr (bscChannel p) (minDistCode enc) m := by
          unfold condErr; apply Finset.sum_nonneg; intro y _
          split_ifs
          · unfold chanProb; apply Finset.prod_nonneg; intro k _; unfold bscChannel; split_ifs <;> linarith
          · exact le_refl 0
        linarith)
  · refine hmax_le (bscChannel p)
      (fun x y => Finset.prod_nonneg fun k _ => by unfold bscChannel; split_ifs <;> linarith)
      (fun m => by
        dsimp only [s]
        have : 0 ≤ condErr (zChannel b) (minDistCode enc) m := by
          unfold condErr; apply Finset.sum_nonneg; intro y _
          split_ifs
          · unfold chanProb; apply Finset.prod_nonneg; intro k _; unfold zChannel; split_ifs <;> linarith
          · exact le_refl 0
        linarith)

/-! ### Gallager Random Constant-Weight Coding Bound -/

/-- For any `n ≥ 1`, `M ≥ 1`, `w ∈ (0, 1)`, `ρ ∈ [0, 1]`, `0 < b < 1`, `0 < p ≤ p_*`,
    there exists a constant-weight codebook `enc : Fin M → (Fin n → Fin 2)` whose
    minimum-Hamming-distance decoder achieves the Gallager bound simultaneously on
    the entire cleaner family `{Z_c : c ≤ b} ∪ {B_v : v ≤ p}`. -/
lemma exists_constWeight_minDistCode_gallager {n M : ℕ} [NeZero M] {b p w ρ : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hp0 : 0 < p) (hp_le : p ≤ pStar b)
    (hw0 : 0 < w) (hw1 : w < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ (k : ℕ) (enc : Fin M → (Fin n → Fin 2)),
      (∀ m, hammingWeight (enc m) = k) ∧
      cleanerFamilyMaxErr b p (minDistCode enc) ≤
        2 * ((n : ℝ) + 1) ^ (1 + ρ) * ((2 * M : ℝ) ^ ρ) *
          (Real.exp (-(n : ℝ) * E0 w ρ (zChannel b)) +
           Real.exp (-(n : ℝ) * E0 w ρ (bscChannel p))) := by
  have hp1 : p < 1 / 2 := lt_of_le_of_lt hp_le (pStar_lt_half hb1)
  set β := 1 + ρ
  have hβ0 : 0 < β := by dsimp only [β]; linarith
  -- Product input distribution Q_w^n on (Fin n → Fin 2)
  let Qn : (Fin n → Fin 2) → ℝ := fun x => ∏ i : Fin n, inputProb w (x i)
  have hQn_pos : ∀ x, 0 < Qn x := fun x => Finset.prod_pos fun i _ => by
    unfold inputProb; split_ifs <;> linarith
  have hQn_sum : ∑ x : Fin n → Fin 2, Qn x = 1 := by
    dsimp only [Qn]; rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fin.sum_univ_two]; simp [inputProb]
  -- Shell decomposition by Hamming weight k ∈ {0, ..., n}
  let shell : ℕ → Finset (Fin n → Fin 2) := fun k =>
    Finset.univ.filter (fun x : Fin n → Fin 2 => hammingWeight x = k)
  have hwt_le : ∀ x : Fin n → Fin 2, hammingWeight x ≤ n := fun x => by
    unfold hammingWeight
    calc (Finset.univ.filter (fun i : Fin n => x i = 1)).card ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ = n := by simp
  have hshell_sum : ∑ k ∈ Finset.range (n + 1), ∑ x ∈ shell k, Qn x = 1 := by
    rw [← hQn_sum]
    symm
    rw [Finset.sum_fiberwise_of_maps_to (g := hammingWeight) (t := Finset.range (n + 1))
      (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hwt_le x)))]
  -- Pick modal weight k₀ maximizing Qn(shell k)
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ :=
    Finset.exists_max_image (Finset.range (n + 1)) (fun k => ∑ x ∈ shell k, Qn x)
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  have hshell_ge : (1 : ℝ) / ((n : ℝ) + 1) ≤ ∑ x ∈ shell k₀, Qn x := by
    have hle : (1 : ℝ) ≤ ((n : ℝ) + 1) * ∑ x ∈ shell k₀, Qn x := by
      calc (1 : ℝ) = ∑ k ∈ Finset.range (n + 1), ∑ x ∈ shell k, Qn x := hshell_sum.symm
        _ ≤ ∑ _k ∈ Finset.range (n + 1), ∑ x ∈ shell k₀, Qn x :=
            Finset.sum_le_sum fun k hk => hk₀_max k hk
        _ = ((n : ℝ) + 1) * ∑ x ∈ shell k₀, Qn x := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
  have hshell_ne : (shell k₀).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hshell_ge
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  -- Qn is constant on shell k₀
  have hQn_const : ∀ x ∈ shell k₀, Qn x = (1 - w) ^ (n - k₀) * w ^ k₀ := by
    intro x hx
    have hwt : hammingWeight x = k₀ := (Finset.mem_filter.mp hx).2
    dsimp only [Qn]
    have hpart : Finset.univ = (Finset.univ.filter (fun i : Fin n => x i = 1)) ∪
        (Finset.univ.filter (fun i : Fin n => x i ≠ 1)) := by
      ext i; simp [em]
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => x i = 1))
        (Finset.univ.filter (fun i : Fin n => x i ≠ 1)) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
    conv_lhs => rw [hpart]; rw [Finset.prod_union hdisj]
    have hp1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => x i = 1), inputProb w (x i) = w ^ k₀ := by
      rw [← hwt]; unfold hammingWeight
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi => by simp [inputProb, (Finset.mem_filter.mp hi).2]
    have hp0' : ∏ i ∈ Finset.univ.filter (fun i : Fin n => x i ≠ 1), inputProb w (x i) = (1 - w) ^ (n - k₀) := by
      have hcard : (Finset.univ.filter (fun i : Fin n => x i ≠ 1)).card = n - k₀ := by
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [← hpart, Finset.card_univ, Fintype.card_fin] at hsum
        unfold hammingWeight at hwt; omega
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi => by
        have hne : x i ≠ 1 := (Finset.mem_filter.mp hi).2
        have h0 : x i = 0 := by
          rcases fin2_cases (x i) with hxi | hxi
          · exact hxi
          · exact absurd hxi hne
        unfold inputProb; rw [if_pos h0]
    rw [hp1, hp0', mul_comm]
  have hQk_le : ∀ x ∈ shell k₀, ((shell k₀).card : ℝ)⁻¹ ≤ ((n : ℝ) + 1) * Qn x := by
    intro x hx
    have hsum_eq : ∑ x' ∈ shell k₀, Qn x' = ((shell k₀).card : ℝ) * Qn x := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun x' hx' => by rw [hQn_const x' hx', hQn_const x hx]
    rw [hsum_eq] at hshell_ge
    have hcard_pos : (0 : ℝ) < (shell k₀).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hshell_ne)
    rw [inv_le_iff_one_le_mul₀ hcard_pos]
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hshell_ge
    linarith
  -- Random coding average over all codebooks enc : Fin (2 * M) → shell k₀
  let S_ty := {x : Fin n → Fin 2 // x ∈ shell k₀}
  haveI : Nonempty S_ty := ⟨⟨hshell_ne.choose, hshell_ne.choose_spec⟩⟩
  have hS_card : Fintype.card S_ty = (shell k₀).card := Fintype.card_coe (shell k₀)
  have hS_pos : (0 : ℝ) < Fintype.card S_ty := by rw [hS_card]; exact Nat.cast_pos.mpr (Finset.card_pos.mpr hshell_ne)
  haveI : NeZero (2 * M) := ⟨by have := NeZero.ne M; omega⟩
  -- For any channel W with ML on shell k₀, bound the ensemble average of avgErr
  have hens_bound : ∀ (W : Fin 2 → Fin 2 → ℝ),
      (∀ i y, 0 ≤ W i y) →
      (∀ x ∈ shell k₀, ∀ x' ∈ shell k₀, ∀ y,
        0 < chanProb n W x y → hammingDist x' y ≤ hammingDist x y →
        chanProb n W x y ≤ chanProb n W x' y) →
      ((Fintype.card (Fin (2 * M) → S_ty) : ℝ)⁻¹ *
        ∑ f : Fin (2 * M) → S_ty, avgErr W (minDistCode (fun m => (f m).1))) ≤
        ((n : ℝ) + 1) ^ β * ((2 * M : ℝ) ^ ρ) * Real.exp (-(n : ℝ) * E0 w ρ W) := by
    intro W hWnn hML
    have hWprod_nn : ∀ x y, 0 ≤ chanProb n W x y := fun x y =>
      Finset.prod_nonneg fun i _ => hWnn _ _
    -- Step 1: bound condErr W (minDistCode (fun m => (f m).1)) m for each f and m
    have hcond_gallager : ∀ (f : Fin (2 * M) → S_ty) (m : Fin (2 * M)),
        condErr W (minDistCode (fun m => (f m).1)) m ≤
        ∑ y : Fin n → Fin 2, (chanProb n W (f m).1 y) ^ (1 / β) *
          (∑ m' ∈ Finset.univ.filter (fun m' : Fin (2 * M) => m' ≠ m),
            (chanProb n W (f m').1 y) ^ (1 / β)) ^ ρ := by
      intro f m
      unfold condErr minDistCode
      apply Finset.sum_le_sum
      intro y _
      by_cases herr : minDistDec (fun m => (f m).1) y ≠ m
      · rw [if_pos herr]
        rcases eq_or_lt_of_le (hWprod_nn (f m).1 y) with h0 | hpos
        · rw [← h0]
          exact mul_nonneg (Real.rpow_nonneg le_rfl _)
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hWprod_nn _ _) _) _)
        · obtain ⟨m', hm', hdist⟩ := minDistDec_ne_imp_dist_le (fun m => (f m).1) y m herr
          have hle := hML (f m).1 (f m).2 (f m').1 (f m').2 y hpos hdist
          have hpow_le : (chanProb n W (f m).1 y) ^ (1 / β) ≤ (chanProb n W (f m').1 y) ^ (1 / β) :=
            Real.rpow_le_rpow hpos.le hle (by positivity)
          have hsum_ge : (chanProb n W (f m).1 y) ^ (1 / β) ≤
              ∑ m'' ∈ Finset.univ.filter (fun m'' : Fin (2 * M) => m'' ≠ m),
                (chanProb n W (f m'').1 y) ^ (1 / β) :=
            le_trans hpow_le (Finset.single_le_sum
              (fun _ _ => Real.rpow_nonneg (hWprod_nn _ _) _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ m', hm'⟩))
          have hpow_ρ : ((chanProb n W (f m).1 y) ^ (1 / β)) ^ ρ ≤
              (∑ m'' ∈ Finset.univ.filter (fun m'' : Fin (2 * M) => m'' ≠ m),
                (chanProb n W (f m'').1 y) ^ (1 / β)) ^ ρ :=
            Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) hsum_ge hρ0
          have hcomb : (chanProb n W (f m).1 y) ^ (1 / β) * ((chanProb n W (f m).1 y) ^ (1 / β)) ^ ρ =
              chanProb n W (f m).1 y := by
            rw [← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
            have hexp : 1 / β + 1 / β * ρ = 1 := by dsimp only [β]; field_simp [hβ0.ne']
            rw [hexp, Real.rpow_one]
          calc chanProb n W (f m).1 y
              = (chanProb n W (f m).1 y) ^ (1 / β) * ((chanProb n W (f m).1 y) ^ (1 / β)) ^ ρ := hcomb.symm
            _ ≤ (chanProb n W (f m).1 y) ^ (1 / β) *
                  (∑ m'' ∈ Finset.univ.filter (fun m'' : Fin (2 * M) => m'' ≠ m),
                    (chanProb n W (f m'').1 y) ^ (1 / β)) ^ ρ :=
                mul_le_mul_of_nonneg_left hpow_ρ (Real.rpow_nonneg hpos.le _)
      · rw [if_neg herr]
        exact mul_nonneg (Real.rpow_nonneg (hWprod_nn _ _) _)
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hWprod_nn _ _) _) _)
    -- Step 2: average over f and m using Jensen for t ↦ t^ρ on each (m, y, x) slice
    set C_M := Fintype.card (Fin (2 * M) → S_ty)
    have hC_M_pos : (0 : ℝ) < C_M := Nat.cast_pos.mpr Fintype.card_pos
    have h2M_pos : (0 : ℝ) < (2 * M : ℕ) := by
      have : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M); positivity
    -- Bound for fixed m and y:
    have hslice : ∀ (m : Fin (2 * M)) (y : Fin n → Fin 2),
        (C_M : ℝ)⁻¹ * ∑ f : Fin (2 * M) → S_ty,
          (chanProb n W (f m).1 y) ^ (1 / β) *
            (∑ m' ∈ Finset.univ.filter (fun m' : Fin (2 * M) => m' ≠ m),
              (chanProb n W (f m').1 y) ^ (1 / β)) ^ ρ ≤
        ((2 * M : ℝ) ^ ρ) *
          ((Fintype.card S_ty : ℝ)⁻¹ * ∑ x : S_ty, (chanProb n W x.1 y) ^ (1 / β)) ^ β := by
      intro m y
      -- Split f into (x := f m, g := f on {m' ≠ m})
      let Rest := {m' : Fin (2 * M) // m' ≠ m} → S_ty
      let eqv : (Fin (2 * M) → S_ty) ≃ S_ty × Rest :=
        { toFun := fun f => (f m, fun m' => f m'.1)
          invFun := fun ⟨x, g⟩ m' => if h : m' = m then x else g ⟨m', h⟩
          left_inv := fun f => by ext m'; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
          right_inv := fun ⟨x, g⟩ => by
            ext1
            · simp
            · ext ⟨m', hm'⟩; simp [hm'] }
      have hcard_eq : (C_M : ℝ) = (Fintype.card S_ty : ℝ) * (Fintype.card Rest : ℝ) := by
        dsimp only [C_M]
        rw [Fintype.card_congr eqv, Fintype.card_prod, Nat.cast_mul]
      have hRest_pos : (0 : ℝ) < Fintype.card Rest := Nat.cast_pos.mpr Fintype.card_pos
      have hsum_split : ∑ f : Fin (2 * M) → S_ty,
            (chanProb n W (f m).1 y) ^ (1 / β) *
              (∑ m' ∈ Finset.univ.filter (fun m' : Fin (2 * M) => m' ≠ m),
                (chanProb n W (f m').1 y) ^ (1 / β)) ^ ρ =
          (∑ x : S_ty, (chanProb n W x.1 y) ^ (1 / β)) *
          (∑ g : Rest, (∑ m' : {m' : Fin (2 * M) // m' ≠ m},
            (chanProb n W (g m').1 y) ^ (1 / β)) ^ ρ) := by
        rw [Fintype.sum_equiv eqv _ (fun p => (chanProb n W p.1.1 y) ^ (1 / β) *
            (∑ m' : {m' : Fin (2 * M) // m' ≠ m}, (chanProb n W (p.2 m').1 y) ^ (1 / β)) ^ ρ)]
        · rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
        · intro f
          dsimp only [eqv, Equiv.coe_fn_mk]
          congr 2
          exact Finset.sum_subtype (Finset.univ.filter (fun m' : Fin (2 * M) => m' ≠ m))
            (fun _ => by simp) (fun m' => (chanProb n W (f m').1 y) ^ (1 / β))
      rw [hsum_split, hcard_eq, mul_inv]
      -- Apply Jensen to average over g : Rest of (∑_{m' ≠ m} ...)^ρ
      have hjensen : (Fintype.card Rest : ℝ)⁻¹ *
            ∑ g : Rest, (∑ m' : {m' : Fin (2 * M) // m' ≠ m},
              (chanProb n W (g m').1 y) ^ (1 / β)) ^ ρ ≤
          ((Fintype.card Rest : ℝ)⁻¹ *
            ∑ g : Rest, ∑ m' : {m' : Fin (2 * M) // m' ≠ m},
              (chanProb n W (g m').1 y) ^ (1 / β)) ^ ρ := by
        have hconc := Real.concaveOn_rpow hρ0 hρ1
        have h1 := hconc.le_map_sum
          (t := Finset.univ)
          (w := fun _ : Rest => (Fintype.card Rest : ℝ)⁻¹)
          (p := fun g : Rest => ∑ m' : {m' : Fin (2 * M) // m' ≠ m},
            (chanProb n W (g m').1 y) ^ (1 / β))
          (fun _ _ => inv_nonneg.mpr hRest_pos.le)
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hRest_pos.ne'])
          (fun g _ => Set.mem_Ici.mpr (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hWprod_nn _ _) _))
        simpa only [smul_eq_mul, ← Finset.mul_sum] using h1
      -- Compute the inner expectation over g : Rest
      have hinner : (Fintype.card Rest : ℝ)⁻¹ *
            ∑ g : Rest, ∑ m' : {m' : Fin (2 * M) // m' ≠ m},
              (chanProb n W (g m').1 y) ^ (1 / β) =
          ((Fintype.card {m' : Fin (2 * M) // m' ≠ m} : ℝ)) *
            ((Fintype.card S_ty : ℝ)⁻¹ * ∑ x : S_ty, (chanProb n W x.1 y) ^ (1 / β)) := by
        rw [Finset.sum_comm]
        have heach : ∀ m' : {m' : Fin (2 * M) // m' ≠ m},
            (Fintype.card Rest : ℝ)⁻¹ * ∑ g : Rest, (chanProb n W (g m').1 y) ^ (1 / β) =
            (Fintype.card S_ty : ℝ)⁻¹ * ∑ x : S_ty, (chanProb n W x.1 y) ^ (1 / β) := by
          intro m'
          let Rest2 := {m'' : {m' : Fin (2 * M) // m' ≠ m} // m'' ≠ m'} → S_ty
          let eqv2 : Rest ≃ S_ty × Rest2 :=
            { toFun := fun g => (g m', fun m'' => g m''.1)
              invFun := fun ⟨x, h⟩ m'' => if hm'' : m'' = m' then x else h ⟨m'', hm''⟩
              left_inv := fun g => by ext m''; dsimp only; split_ifs with hm'' <;> [subst hm''; skip] <;> rfl
              right_inv := fun ⟨x, h⟩ => by
                ext1
                · simp
                · ext ⟨m'', hm''⟩; simp [hm''] }
          have hcr : (Fintype.card Rest : ℝ) = (Fintype.card S_ty : ℝ) * (Fintype.card Rest2 : ℝ) := by
            rw [Fintype.card_congr eqv2, Fintype.card_prod, Nat.cast_mul]
          have hsum2 : ∑ g : Rest, (chanProb n W (g m').1 y) ^ (1 / β) =
              (Fintype.card Rest2 : ℝ) * ∑ x : S_ty, (chanProb n W x.1 y) ^ (1 / β) := by
            rw [Fintype.sum_equiv eqv2 (fun g => (chanProb n W (g m').1 y) ^ (1 / β))
              (fun p => (chanProb n W p.1.1 y) ^ (1 / β)) (fun _ => rfl)]
            rw [Fintype.sum_prod_type]
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          rw [hsum2, hcr]
          have hR2 : (Fintype.card Rest2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp [hS_pos.ne', hR2]
        rw [Finset.mul_sum]
        simp_rw [heach]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_le : (Fintype.card {m' : Fin (2 * M) // m' ≠ m} : ℝ) ≤ (2 * M : ℝ) := by
        have h1 : Fintype.card {m' : Fin (2 * M) // m' ≠ m} ≤ Fintype.card (Fin (2 * M)) :=
          Fintype.card_subtype_le _
        rw [Fintype.card_fin] at h1
        exact_mod_cast h1
      set μ := (Fintype.card S_ty : ℝ)⁻¹ * ∑ x : S_ty, (chanProb n W x.1 y) ^ (1 / β)
      have hμ_nn : 0 ≤ μ := mul_nonneg (inv_nonneg.mpr hS_pos.le)
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hWprod_nn _ _) _)
      rw [hinner] at hjensen
      have hpow_le : ((Fintype.card {m' : Fin (2 * M) // m' ≠ m} : ℝ) * μ) ^ ρ ≤ ((2 * M : ℝ) * μ) ^ ρ :=
        Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) hμ_nn)
          (mul_le_mul_of_nonneg_right hcard_le hμ_nn) hρ0
      have hle_j := le_trans hjensen hpow_le
      rw [Real.mul_rpow (by positivity) hμ_nn] at hle_j
      have hcomb : μ * ((2 * M : ℝ) ^ ρ * μ ^ ρ) = (2 * M : ℝ) ^ ρ * μ ^ β := by
        rcases eq_or_lt_of_le hμ_nn with hμ0 | hμpos
        · rw [← hμ0, zero_mul, Real.zero_rpow hβ0.ne', mul_zero]
        · rw [mul_left_comm, ← Real.rpow_one_add' hμpos.le hβ0.ne']
      calc (Fintype.card S_ty : ℝ)⁻¹ * (Fintype.card Rest : ℝ)⁻¹ *
              ((∑ x : S_ty, (chanProb n W x.1 y) ^ (1 / β)) *
                ∑ g : Rest, (∑ m' : {m' : Fin (2 * M) // m' ≠ m},
                  (chanProb n W (g m').1 y) ^ (1 / β)) ^ ρ)
          = μ * ((Fintype.card Rest : ℝ)⁻¹ *
              ∑ g : Rest, (∑ m' : {m' : Fin (2 * M) // m' ≠ m},
                (chanProb n W (g m').1 y) ^ (1 / β)) ^ ρ) := by dsimp only [μ]; ring
        _ ≤ μ * ((2 * M : ℝ) ^ ρ * μ ^ ρ) := mul_le_mul_of_nonneg_left hle_j hμ_nn
        _ = (2 * M : ℝ) ^ ρ * μ ^ β := hcomb
    -- Step 3: sum over y and replace Q_k by (n + 1) * Q_w^n
    have hsum_y : ∑ y : Fin n → Fin 2,
          ((Fintype.card S_ty : ℝ)⁻¹ * ∑ x : S_ty, (chanProb n W x.1 y) ^ (1 / β)) ^ β ≤
        ((n : ℝ) + 1) ^ β * Real.exp (-(n : ℝ) * E0 w ρ W) := by
      have hterm : ∀ y : Fin n → Fin 2,
          ((Fintype.card S_ty : ℝ)⁻¹ * ∑ x : S_ty, (chanProb n W x.1 y) ^ (1 / β)) ^ β ≤
          ((n : ℝ) + 1) ^ β * (∑ x : Fin n → Fin 2, Qn x * (chanProb n W x y) ^ (1 / β)) ^ β := by
        intro y
        rw [← Real.mul_rpow (by positivity) (Finset.sum_nonneg fun x _ =>
          mul_nonneg (hQn_pos x).le (Real.rpow_nonneg (hWprod_nn x y) _))]
        refine Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hS_pos.le)
          (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hWprod_nn _ _) _)) ?_ hβ0.le
        rw [Finset.mul_sum, Finset.mul_sum, hS_card]
        calc ∑ x : S_ty, ((shell k₀).card : ℝ)⁻¹ * (chanProb n W x.1 y) ^ (1 / β)
            = ∑ x ∈ shell k₀, ((shell k₀).card : ℝ)⁻¹ * (chanProb n W x y) ^ (1 / β) :=
              Finset.sum_coe_sort (shell k₀) (fun x => ((shell k₀).card : ℝ)⁻¹ * (chanProb n W x y) ^ (1 / β))
          _ ≤ ∑ x ∈ shell k₀, ((n : ℝ) + 1) * Qn x * (chanProb n W x y) ^ (1 / β) :=
              Finset.sum_le_sum fun x hx =>
                mul_le_mul_of_nonneg_right (hQk_le x hx) (Real.rpow_nonneg (hWprod_nn x y) _)
          _ ≤ ∑ x : Fin n → Fin 2, ((n : ℝ) + 1) * Qn x * (chanProb n W x y) ^ (1 / β) :=
              Finset.sum_le_univ_sum_of_nonneg fun x =>
                mul_nonneg (mul_nonneg (by positivity) (hQn_pos x).le) (Real.rpow_nonneg (hWprod_nn x y) _)
          _ = ∑ x : Fin n → Fin 2, ((n : ℝ) + 1) * (Qn x * (chanProb n W x y) ^ (1 / β)) := by
              refine Finset.sum_congr rfl fun x _ => by ring
      calc ∑ y : Fin n → Fin 2,
              ((Fintype.card S_ty : ℝ)⁻¹ * ∑ x : S_ty, (chanProb n W x.1 y) ^ (1 / β)) ^ β
          ≤ ∑ y : Fin n → Fin 2,
              ((n : ℝ) + 1) ^ β * (∑ x : Fin n → Fin 2, Qn x * (chanProb n W x y) ^ (1 / β)) ^ β :=
            Finset.sum_le_sum fun y _ => hterm y
        _ = ((n : ℝ) + 1) ^ β *
              ∑ y : Fin n → Fin 2, (∑ x : Fin n → Fin 2, Qn x * (chanProb n W x y) ^ (1 / β)) ^ β := by
            rw [← Finset.mul_sum]
        _ ≤ ((n : ℝ) + 1) ^ β * Real.exp (-(n : ℝ) * E0 w ρ W) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            -- Factorize ∑_y (∑_x Q_w^n(x) W^n(y|x)^{1/β})^β = (∑_{y₁} (∑_{x₁} Q_w(x₁) W(y₁|x₁)^{1/β})^β)^n
            have hprod_rpow : ∀ {ι : Type} (s : Finset ι) (g : ι → ℝ) (e : ℝ),
                (∀ i ∈ s, 0 ≤ g i) → (∏ i ∈ s, g i) ^ e = ∏ i ∈ s, (g i) ^ e := by
              intro ι s g e hg
              induction s using Finset.cons_induction with
              | empty => simp
              | cons a s ha ih =>
                rw [Finset.prod_cons, Finset.prod_cons,
                  Real.mul_rpow (hg a (Finset.mem_cons_self a s))
                    (Finset.prod_nonneg fun i hi => hg i (Finset.mem_cons_of_mem hi)),
                  ih (fun i hi => hg i (Finset.mem_cons_of_mem hi))]
            have hfac_y : ∀ y : Fin n → Fin 2,
                (∑ x : Fin n → Fin 2, Qn x * (chanProb n W x y) ^ (1 / β)) ^ β =
                ∏ i : Fin n, (∑ a : Fin 2, inputProb w a * (W a (y i)) ^ (1 / β)) ^ β := by
              intro y
              have hinner_fac : ∑ x : Fin n → Fin 2, Qn x * (chanProb n W x y) ^ (1 / β) =
                  ∏ i : Fin n, ∑ a : Fin 2, inputProb w a * (W a (y i)) ^ (1 / β) := by
                rw [Fintype.prod_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                dsimp only [Qn, chanProb]
                rw [hprod_rpow Finset.univ (fun k => W (x k) (y k)) (1 / β) (fun k _ => hWnn (x k) (y k)),
                  ← Finset.prod_mul_distrib]
              rw [hinner_fac]
              exact hprod_rpow Finset.univ (fun i => ∑ a : Fin 2, inputProb w a * (W a (y i)) ^ (1 / β)) β (fun i _ =>
                Finset.sum_nonneg fun a _ => mul_nonneg (by unfold inputProb; split_ifs <;> linarith)
                  (Real.rpow_nonneg (hWnn a (y i)) _))
            simp_rw [hfac_y]
            rw [← Fintype.prod_sum (fun (_ : Fin n) (y₁ : Fin 2) =>
              (∑ a : Fin 2, inputProb w a * (W a y₁) ^ (1 / β)) ^ β),
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            -- Now show (∑_{y₁} (∑_{x₁} ...)^β)^n ≤ exp(-n * E0 w ρ W)
            unfold E0
            set S1 := ∑ y₁ : Fin 2, (∑ a : Fin 2, inputProb w a * (W a y₁) ^ (1 / β)) ^ β
            have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun y₁ _ =>
              Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
                mul_nonneg (by unfold inputProb; split_ifs <;> linarith) (Real.rpow_nonneg (hWnn a y₁) _)) _
            rcases eq_or_lt_of_le hS1_nn with hS0 | hSpos
            · rw [← hS0, Real.log_zero, neg_zero, mul_zero, Real.exp_zero]
              rcases eq_or_ne n 0 with rfl | hn0
              · simp
              · rw [zero_pow hn0]; norm_num
            · rw [show -(n : ℝ) * -Real.log S1 = (n : ℝ) * Real.log S1 by ring,
                Real.exp_nat_mul, Real.exp_log hSpos]
    -- Combine steps 1, 2, 3
    calc (C_M : ℝ)⁻¹ * ∑ f : Fin (2 * M) → S_ty, avgErr W (minDistCode (fun m => (f m).1))
        = ((2 * M : ℕ) : ℝ)⁻¹ * ∑ m : Fin (2 * M),
            (C_M : ℝ)⁻¹ * ∑ f : Fin (2 * M) → S_ty, condErr W (minDistCode (fun m => (f m).1)) m := by
          unfold avgErr
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [← Finset.mul_sum]
          ring
      _ ≤ ((2 * M : ℕ) : ℝ)⁻¹ * ∑ m : Fin (2 * M),
            ∑ y : Fin n → Fin 2, (C_M : ℝ)⁻¹ * ∑ f : Fin (2 * M) → S_ty,
              (chanProb n W (f m).1 y) ^ (1 / β) *
                (∑ m' ∈ Finset.univ.filter (fun m' : Fin (2 * M) => m' ≠ m),
                  (chanProb n W (f m').1 y) ^ (1 / β)) ^ ρ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (inv_nonneg.mpr h2M_pos.le)
          rw [← Finset.mul_sum, Finset.sum_comm]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => hcond_gallager f m) (inv_nonneg.mpr hC_M_pos.le)
      _ ≤ ((2 * M : ℕ) : ℝ)⁻¹ * ∑ m : Fin (2 * M),
            ∑ y : Fin n → Fin 2, ((2 * M : ℝ) ^ ρ) *
              ((Fintype.card S_ty : ℝ)⁻¹ * ∑ x : S_ty, (chanProb n W x.1 y) ^ (1 / β)) ^ β := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
            Finset.sum_le_sum fun y _ => hslice m y) (inv_nonneg.mpr h2M_pos.le)
      _ = ((2 * M : ℝ) ^ ρ) * ∑ y : Fin n → Fin 2,
            ((Fintype.card S_ty : ℝ)⁻¹ * ∑ x : S_ty, (chanProb n W x.1 y) ^ (1 / β)) ^ β := by
          simp_rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [h2M_pos.ne']
      _ ≤ ((2 * M : ℝ) ^ ρ) * (((n : ℝ) + 1) ^ β * Real.exp (-(n : ℝ) * E0 w ρ W)) :=
          mul_le_mul_of_nonneg_left hsum_y (by positivity)
      _ = ((n : ℝ) + 1) ^ β * ((2 * M : ℝ) ^ ρ) * Real.exp (-(n : ℝ) * E0 w ρ W) := by ring
  -- Apply hens_bound to Z_b and B_p and pick a codebook f₀ achieving ≤ average
  have hZ := hens_bound (zChannel b)
    (fun i y => by unfold zChannel; split_ifs <;> linarith)
    (fun x hx x' hx' y hpos hdist =>
      (zChannel_ml_of_constWeight_dist_le hb0 hb1
        (by rw [(Finset.mem_filter.mp hx').2, (Finset.mem_filter.mp hx).2]) hpos hdist).ge)
  have hB := hens_bound (bscChannel p)
    (fun i y => by unfold bscChannel; split_ifs <;> linarith)
    (fun x _ x' _ y _ hdist => bsc_ml_of_dist_le hp0 hp1 hdist)
  set B_tot := ((n : ℝ) + 1) ^ β * ((2 * M : ℝ) ^ ρ) *
    (Real.exp (-(n : ℝ) * E0 w ρ (zChannel b)) + Real.exp (-(n : ℝ) * E0 w ρ (bscChannel p)))
  have havg_tot : (Fintype.card (Fin (2 * M) → S_ty) : ℝ)⁻¹ *
      ∑ f : Fin (2 * M) → S_ty,
        (avgErr (zChannel b) (minDistCode (fun m => (f m).1)) +
         avgErr (bscChannel p) (minDistCode (fun m => (f m).1))) ≤ B_tot := by
    rw [Finset.sum_add_distrib, mul_add]
    dsimp only [B_tot]; linarith
  have hex_f : ∃ f : Fin (2 * M) → S_ty,
      avgErr (zChannel b) (minDistCode (fun m => (f m).1)) +
      avgErr (bscChannel p) (minDistCode (fun m => (f m).1)) ≤ B_tot := by
    by_contra hall; push_neg at hall
    have hCpos : (0 : ℝ) < Fintype.card (Fin (2 * M) → S_ty) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_gt : (Fintype.card (Fin (2 * M) → S_ty) : ℝ) * B_tot <
        ∑ f : Fin (2 * M) → S_ty,
          (avgErr (zChannel b) (minDistCode (fun m => (f m).1)) +
           avgErr (bscChannel p) (minDistCode (fun m => (f m).1))) := by
      calc (Fintype.card (Fin (2 * M) → S_ty) : ℝ) * B_tot
          = ∑ _f : Fin (2 * M) → S_ty, B_tot := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ < ∑ f : Fin (2 * M) → S_ty,
              (avgErr (zChannel b) (minDistCode (fun m => (f m).1)) +
               avgErr (bscChannel p) (minDistCode (fun m => (f m).1))) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ => hall f
    have hmul := mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hCpos)
    rw [inv_mul_cancel_left₀ hCpos.ne'] at hmul
    linarith
  obtain ⟨f₀, hf₀⟩ := hex_f
  obtain ⟨ι, _, hmax_le⟩ := expurgate_minDistCode hb0.le hb1 hp0.le hp1.le (fun m => (f₀ m).1)
  refine ⟨k₀, (fun m => (f₀ m).1) ∘ ι, fun m => (Finset.mem_filter.mp (f₀ (ι m)).2).2, ?_⟩
  exact le_trans hmax_le (by linarith)

/-! ### Asymptotic Achievability and Pairwise-Energy Chain (eq. (8)) -/

lemma avgErr_le_maxErr {n M : ℕ} [NeZero M] (W : Fin 2 → Fin 2 → ℝ) (C : DetCode n M) :
    avgErr W C ≤ maxErr W C := by
  unfold avgErr maxErr
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  calc (M : ℝ)⁻¹ * ∑ m : Fin M, condErr W C m
      ≤ (M : ℝ)⁻¹ * ∑ _m : Fin M, sSup (Set.range (condErr W C)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (inv_nonneg.mpr hMpos.le)
        exact le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨m, rfl⟩
    _ = sSup (Set.range (condErr W C)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hMpos.ne']

lemma P_n_le_cleanerFamilyMaxErr {n : ℕ} {b p R : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (C : DetCode n (M_n n R)) :
    P_n b p n R ≤ cleanerFamilyMaxErr b p C := by
  unfold P_n
  have hbdd : BddBelow {e : ℝ | ∃ C' : DetCode n (M_n n R),
      e = max (avgErr (zChannel b) C') (avgErr (bscChannel p) C')} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨C', rfl⟩
    exact le_max_of_le_left (by
      unfold avgErr condErr; apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_nonneg; intro m _; apply Finset.sum_nonneg; intro y _
      split_ifs
      · unfold chanProb; apply Finset.prod_nonneg; intro k _; unfold zChannel; split_ifs <;> linarith
      · exact le_refl 0)
  refine le_trans (csInf_le hbdd ⟨C, rfl⟩) ?_
  unfold cleanerFamilyMaxErr
  refine max_le (le_max_of_le_left ?_) (le_max_of_le_right ?_)
  · refine le_trans (avgErr_le_maxErr (zChannel b) C) ?_
    refine le_csSup ?_ ⟨b, ⟨hb0, le_refl _⟩, rfl⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    unfold maxErr
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨m, rfl⟩
    unfold condErr
    calc ∑ y : Fin n → Fin 2, (if C.dec y ≠ m then chanProb n (zChannel c) (C.enc m) y else 0)
        ≤ ∑ y : Fin n → Fin 2, chanProb n (zChannel c) (C.enc m) y :=
          Finset.sum_le_sum fun y _ => by
            split_ifs
            · exact le_refl _
            · unfold chanProb; apply Finset.prod_nonneg; intro k _; unfold zChannel
              split_ifs <;> linarith [hc.1, hc.2]
      _ = 1 := by
          unfold chanProb; rw [← Fintype.prod_sum]
          refine Finset.prod_eq_one fun k _ => ?_
          rw [Fin.sum_univ_two]; rcases fin2_cases (C.enc m k) with hxk | hxk <;> simp [hxk, zChannel]
  · refine le_trans (avgErr_le_maxErr (bscChannel p) C) ?_
    refine le_csSup ?_ ⟨p, ⟨hp0, le_refl _⟩, rfl⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    unfold maxErr
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨m, rfl⟩
    unfold condErr
    calc ∑ y : Fin n → Fin 2, (if C.dec y ≠ m then chanProb n (bscChannel v) (C.enc m) y else 0)
        ≤ ∑ y : Fin n → Fin 2, chanProb n (bscChannel v) (C.enc m) y :=
          Finset.sum_le_sum fun y _ => by
            split_ifs
            · exact le_refl _
            · unfold chanProb; apply Finset.prod_nonneg; intro k _; unfold bscChannel
              split_ifs <;> linarith [hv.1, hv.2]
      _ = 1 := by
          unfold chanProb; rw [← Fintype.prod_sum]
          refine Finset.prod_eq_one fun k _ => ?_
          rw [Fin.sum_univ_two]; rcases fin2_cases (C.enc m k) with hxk | hxk <;> simp [hxk, bscChannel]

/-- For `M ≥ 2` and `0 < b < 1`, every deterministic code has strictly positive average error
    on `Z_b` (since all codewords map to the all-zero output with probability `≥ b^n`). -/
lemma avgErr_zChannel_pos {n M : ℕ} (hM : 2 ≤ M) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (C : DetCode n M) :
    0 < avgErr (zChannel b) C := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let y0 : Fin n → Fin 2 := fun _ => 0
  have hzero_prob : ∀ x : Fin n → Fin 2, b ^ n ≤ chanProb n (zChannel b) x y0 := by
    intro x
    unfold chanProb
    calc b ^ n = ∏ _i : Fin n, b := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin n, zChannel b (x i) (y0 i) := by
          gcongr with i _
          dsimp only [y0]; unfold zChannel
          rcases fin2_cases (x i) with hxi | hxi <;> simp [hxi, hb1.le]
  -- Pick a message m₀ ≠ C.dec y0 (exists since M ≥ 2)
  have hex_m : ∃ m : Fin M, C.dec y0 ≠ m := by
    let m0 : Fin M := ⟨0, by omega⟩
    let m1 : Fin M := ⟨1, by omega⟩
    by_cases h : C.dec y0 = m0
    · exact ⟨m1, by rw [h]; intro heq; have := congrArg Fin.val heq; simp [m0, m1] at this⟩
    · exact ⟨m0, h⟩
  obtain ⟨m₀, hm₀⟩ := hex_m
  have hcond_pos : b ^ n ≤ condErr (zChannel b) C m₀ := by
    unfold condErr
    have hnn : ∀ y : Fin n → Fin 2, 0 ≤ if C.dec y ≠ m₀ then chanProb n (zChannel b) (C.enc m₀) y else 0 := by
      intro y; split_ifs
      · exact Finset.prod_nonneg fun i _ => by unfold zChannel; split_ifs <;> linarith
      · exact le_refl 0
    have hsingle := Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ y0)
    rw [if_pos hm₀] at hsingle
    exact le_trans (hzero_prob (C.enc m₀)) hsingle
  have hcond_nn : ∀ m : Fin M, 0 ≤ condErr (zChannel b) C m := by
    intro m; unfold condErr
    apply Finset.sum_nonneg; intro y _; split_ifs
    · exact Finset.prod_nonneg fun i _ => by unfold zChannel; split_ifs <;> linarith
    · exact le_refl 0
  unfold avgErr
  have hsum_ge : b ^ n ≤ ∑ m : Fin M, condErr (zChannel b) C m :=
    le_trans hcond_pos (Finset.single_le_sum (fun m _ => hcond_nn m) (Finset.mem_univ m₀))
  have hbn_pos : 0 < b ^ n := pow_pos hb0 n
  have h1 : 0 < (M : ℝ)⁻¹ * b ^ n := mul_pos (inv_pos.mpr hMpos) hbn_pos
  have h2 := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hMpos.le)
  linarith

lemma M_n_ge_two {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (hR : 0 < R) : 2 ≤ M_n n R := by
  unfold M_n
  have h1 : (1 : ℝ) < Real.exp ((n : ℝ) * R) :=
    Real.one_lt_exp_iff.mpr (mul_pos (Nat.cast_pos.mpr hn) hR)
  have hle : Real.exp ((n : ℝ) * R) ≤ (Nat.ceil (Real.exp ((n : ℝ) * R)) : ℝ) :=
    Nat.le_ceil _
  have hgt1 : (1 : ℝ) < (Nat.ceil (Real.exp ((n : ℝ) * R)) : ℝ) := lt_of_lt_of_le h1 hle
  have hgt1' : 1 < Nat.ceil (Real.exp ((n : ℝ) * R)) := by exact_mod_cast hgt1
  omega

lemma P_Zn_lb {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hb0 : 0 < b) (hb1 : b < 1) (hR : 0 < R) :
    (M_n n R : ℝ)⁻¹ * b ^ n ≤ P_Zn b n R := by
  have hM := M_n_ge_two hn hR
  have hMpos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (by omega)
  unfold P_Zn
  refine le_csInf ⟨avgErr (zChannel b) ⟨fun _ _ => 0, fun _ => ⟨0, by omega⟩⟩,
    ⟨fun _ _ => 0, fun _ => ⟨0, by omega⟩⟩, rfl⟩ ?_
  rintro _ ⟨C, rfl⟩
  let y0 : Fin n → Fin 2 := fun _ => 0
  have hzero_prob : ∀ x : Fin n → Fin 2, b ^ n ≤ chanProb n (zChannel b) x y0 := by
    intro x; unfold chanProb
    calc b ^ n = ∏ _i : Fin n, b := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin n, zChannel b (x i) (y0 i) := by
          gcongr with i _
          dsimp only [y0]; unfold zChannel
          rcases fin2_cases (x i) with hxi | hxi <;> simp [hxi, hb1.le]
  have hex_m : ∃ m : Fin (M_n n R), C.dec y0 ≠ m := by
    let m0 : Fin (M_n n R) := ⟨0, by omega⟩
    let m1 : Fin (M_n n R) := ⟨1, by omega⟩
    by_cases h : C.dec y0 = m0
    · exact ⟨m1, by rw [h]; intro heq; have := congrArg Fin.val heq; simp [m0, m1] at this⟩
    · exact ⟨m0, h⟩
  obtain ⟨m₀, hm₀⟩ := hex_m
  have hcond_nn : ∀ m : Fin (M_n n R), 0 ≤ condErr (zChannel b) C m := by
    intro m; unfold condErr; apply Finset.sum_nonneg; intro y _; split_ifs
    · exact Finset.prod_nonneg fun i _ => by unfold zChannel; split_ifs <;> linarith
    · exact le_refl 0
  have hcond_pos : b ^ n ≤ condErr (zChannel b) C m₀ := by
    unfold condErr
    have hsingle := Finset.single_le_sum
      (f := fun y : Fin n → Fin 2 => if C.dec y ≠ m₀ then chanProb n (zChannel b) (C.enc m₀) y else 0)
      (fun y _ => by
        split_ifs
        · exact Finset.prod_nonneg fun i _ => by unfold zChannel; split_ifs <;> linarith
        · exact le_refl 0) (Finset.mem_univ y0)
    rw [if_pos hm₀] at hsingle
    exact le_trans (hzero_prob (C.enc m₀)) hsingle
  unfold avgErr
  exact mul_le_mul_of_nonneg_left
    (le_trans hcond_pos (Finset.single_le_sum (fun m _ => hcond_nn m) (Finset.mem_univ m₀)))
    (inv_nonneg.mpr hMpos.le)

lemma P_Zn_pos {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hb0 : 0 < b) (hb1 : b < 1) (hR : 0 < R) :
    0 < P_Zn b n R := by
  have hM := M_n_ge_two hn hR
  have hMpos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (by omega)
  exact lt_of_lt_of_le (mul_pos (inv_pos.mpr hMpos) (pow_pos hb0 n)) (P_Zn_lb hn hb0 hb1 hR)

lemma P_Zn_le_P_n {n : ℕ} {b p R : ℝ} (hn : 1 ≤ n) (hb0 : 0 < b) (hb1 : b < 1) (hR : 0 < R) :
    P_Zn b n R ≤ P_n b p n R := by
  have hM := M_n_ge_two hn hR
  unfold P_Zn P_n
  have hbdd : BddBelow {e : ℝ | ∃ C : DetCode n (M_n n R), e = avgErr (zChannel b) C} :=
    ⟨0, by rintro _ ⟨C, rfl⟩; exact (avgErr_zChannel_pos hM hb0 hb1 C).le⟩
  refine le_csInf ⟨max (avgErr (zChannel b) ⟨fun _ _ => 0, fun _ => ⟨0, by omega⟩⟩)
      (avgErr (bscChannel p) ⟨fun _ _ => 0, fun _ => ⟨0, by omega⟩⟩),
    ⟨fun _ _ => 0, fun _ => ⟨0, by omega⟩⟩, rfl⟩ ?_
  rintro _ ⟨C, rfl⟩
  exact le_trans (csInf_le hbdd ⟨C, rfl⟩) (le_max_left _ _)

lemma P_n_pos {n : ℕ} {b p R : ℝ} (hn : 1 ≤ n) (hb0 : 0 < b) (hb1 : b < 1) (hR : 0 < R) :
    0 < P_n b p n R :=
  lt_of_lt_of_le (P_Zn_pos hn hb0 hb1 hR) (P_Zn_le_P_n hn hb0 hb1 hR)

lemma cleanerFamilyMaxErr_pos {n : ℕ} {b p R : ℝ} (hn : 1 ≤ n)
    (hb0 : 0 < b) (hb1 : b < 1) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hR : 0 < R)
    (C : DetCode n (M_n n R)) :
    0 < cleanerFamilyMaxErr b p C :=
  lt_of_lt_of_le (P_n_pos hn hb0 hb1 hR) (P_n_le_cleanerFamilyMaxErr hb0.le hb1 hp0.le hp1 C)

/-- Achievability of `A_func b ρ - ρ * R` for any `ρ ∈ (0, 1]` and `R > 0` using a single
    constant-weight minimum-Hamming-distance decoder over the entire cleaner family
    `{Z_c : c ≤ b} ∪ {B_v : v ≤ p}`. -/
theorem achievability_A_sub_rho_R {b p R ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp_le : p ≤ pStar b) (hR0 : 0 < R) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    A_func b ρ - ρ * R ≤ E_minus b p R ∧
    ∃ (k : ℕ → ℕ) (enc : ∀ n : ℕ, Fin (M_n n R) → (Fin n → Fin 2)),
      (∀ n m, hammingWeight (enc n m) = k n) ∧
      A_func b ρ - ρ * R ≤
        Filter.liminf (fun n : ℕ =>
          -((n : ℝ)⁻¹) * Real.log (cleanerFamilyMaxErr b p (minDistCode (enc n)))) atTop := by
  have hp1 : p < 1 / 2 := lt_of_le_of_lt hp_le (pStar_lt_half hb1)
  set w := w_Z b ρ
  have hw_mem := w_Z_mem_interval hb0 hb1 hρ0 hρ1
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw_mem.1
  have hw1 : w < 1 := by linarith [hw_mem.2]
  have hE0_Z : E0 w ρ (zChannel b) = A_func b ρ := by
    rw [A_func_eq_A_closed hb0 hb1 hρ0]
    exact E0_zChannel_at_w_Z hb0 hb1 hρ0
  have hE0_le : E0 w ρ (zChannel b) ≤ E0 w ρ (bscChannel p) := by
    rcases eq_or_lt_of_le hρ1 with rfl | hρ_lt1
    · exact (E0_at_one_eq_and_lt hb0 hb1 hp0 hp_le hw0.le hw1.le).2.1
    · exact (E0_bsc_gt_zChannel hb0 hb1 hp0 hp_le hw_mem.1 hw_mem.2 hρ0 hρ_lt1).le
  have hex : ∀ n : ℕ, ∃ (k : ℕ) (enc : Fin (M_n n R) → (Fin n → Fin 2)),
      (∀ m, hammingWeight (enc m) = k) ∧
      cleanerFamilyMaxErr b p (minDistCode enc) ≤
        4 * ((n : ℝ) + 1) ^ (1 + ρ) * ((2 * M_n n R : ℝ) ^ ρ) * Real.exp (-(n : ℝ) * A_func b ρ) := by
    intro n
    haveI : NeZero (M_n n R) := ⟨by unfold M_n; positivity⟩
    obtain ⟨k, enc, hwt, hbound⟩ :=
      exists_constWeight_minDistCode_gallager (n := n) (M := M_n n R) hb0 hb1 hp0 hp_le hw0 hw1 hρ0.le hρ1
    refine ⟨k, enc, hwt, le_trans hbound ?_⟩
    have hexp_le : Real.exp (-(n : ℝ) * E0 w ρ (bscChannel p)) ≤ Real.exp (-(n : ℝ) * E0 w ρ (zChannel b)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [hE0_Z] at hexp_le ⊢
    have hfac_nn : 0 ≤ ((n : ℝ) + 1) ^ (1 + ρ) * ((2 * M_n n R : ℝ) ^ ρ) := by positivity
    nlinarith
  choose k enc hwt hbound using hex
  let errTerm : ℕ → ℝ := fun n =>
    (Real.log 4 + (1 + ρ) * Real.log ((n : ℝ) + 1) + ρ * Real.log 4) / (n : ℝ)
  have hlog_ge : ∀ n : ℕ, 1 ≤ n →
      A_func b ρ - ρ * R - errTerm n ≤
      -((n : ℝ)⁻¹) * Real.log (cleanerFamilyMaxErr b p (minDistCode (enc n))) := by
    intro n hn
    haveI : NeZero (M_n n R) := ⟨by unfold M_n; positivity⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hMn_le : (M_n n R : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
      unfold M_n
      have he1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R) := Real.one_le_exp (by positivity)
      have hceil : (Nat.ceil (Real.exp ((n : ℝ) * R)) : ℝ) < Real.exp ((n : ℝ) * R) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have h2Mn_le : (2 * M_n n R : ℝ) ≤ 4 * Real.exp ((n : ℝ) * R) := by linarith
    have hpow_le : ((2 * M_n n R : ℝ) ^ ρ) ≤ (4 : ℝ) ^ ρ * Real.exp (ρ * ((n : ℝ) * R)) := by
      calc ((2 * M_n n R : ℝ) ^ ρ)
          ≤ (4 * Real.exp ((n : ℝ) * R)) ^ ρ := Real.rpow_le_rpow (by positivity) h2Mn_le hρ0.le
        _ = (4 : ℝ) ^ ρ * (Real.exp ((n : ℝ) * R)) ^ ρ := Real.mul_rpow (by norm_num) (Real.exp_pos _).le
        _ = (4 : ℝ) ^ ρ * Real.exp (ρ * ((n : ℝ) * R)) := by rw [← Real.exp_mul, mul_comm ((n : ℝ) * R) ρ]
    have hU_le : cleanerFamilyMaxErr b p (minDistCode (enc n)) ≤
        4 * ((n : ℝ) + 1) ^ (1 + ρ) * ((4 : ℝ) ^ ρ * Real.exp (ρ * ((n : ℝ) * R))) *
          Real.exp (-(n : ℝ) * A_func b ρ) :=
      le_trans (hbound n) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (Real.exp_pos _).le)
    have herr_pos : 0 < cleanerFamilyMaxErr b p (minDistCode (enc n)) :=
      cleanerFamilyMaxErr_pos hn hb0 hb1 hp0 hp1.le hR0 (minDistCode (enc n))
    have hlog_le := Real.log_le_log herr_pos hU_le
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_rpow (by positivity : (0 : ℝ) < (n : ℝ) + 1),
      Real.log_rpow (by norm_num : (0 : ℝ) < 4),
      Real.log_exp, Real.log_exp] at hlog_le
    have hdiv := mul_le_mul_of_nonpos_left hlog_le (neg_nonpos.mpr (inv_nonneg.mpr hn_pos.le))
    have hrhs : -(n : ℝ)⁻¹ * (Real.log 4 + (1 + ρ) * Real.log ((n : ℝ) + 1) +
        (ρ * Real.log 4 + ρ * ((n : ℝ) * R)) + -(n : ℝ) * A_func b ρ) =
        A_func b ρ - ρ * R - errTerm n := by
      dsimp only [errTerm]; field_simp [hn_pos.ne']; ring
    linarith
  -- errTerm n → 0 as n → ∞
  have herr_lim : Tendsto errTerm atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      have hlog_o : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hshift : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
      have hcomp := hlog_o.comp hshift
      have hrat : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have h1' := tendsto_const_nhds (x := (1 : ℝ)) |>.add hinv
        rw [add_zero] at h1'
        refine h1'.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
      have hprod := hcomp.mul hrat
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [Function.comp_def]
      field_simp [hn1]
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hsum := ((hinv.const_mul (Real.log 4 + ρ * Real.log 4)).add (h1.const_mul (1 + ρ)))
    rw [mul_zero, mul_zero, add_zero] at hsum
    refine hsum.congr fun n => ?_
    dsimp only [errTerm]; ring
  have hlim_lb : Tendsto (fun n : ℕ => A_func b ρ - ρ * R - errTerm n) atTop (𝓝 (A_func b ρ - ρ * R)) := by
    simpa using tendsto_const_nhds.sub herr_lim
  -- Upper bound on -n⁻¹ log(cleanerFamilyMaxErr) so liminf is bounded above
  have hclean_bdd_above : IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ => -((n : ℝ)⁻¹) * Real.log (cleanerFamilyMaxErr b p (minDistCode (enc n)))) := by
    refine IsBoundedUnder.isCoboundedUnder_ge ⟨-Real.log b + R + Real.log 2, ?_⟩
    simp only [Filter.eventually_map]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hMn_le : (M_n n R : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
      unfold M_n
      have he1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R) := Real.one_le_exp (by positivity)
      have hceil : (Nat.ceil (Real.exp ((n : ℝ) * R)) : ℝ) < Real.exp ((n : ℝ) * R) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have hlb_err : (2 * Real.exp ((n : ℝ) * R))⁻¹ * b ^ n ≤
        cleanerFamilyMaxErr b p (minDistCode (enc n)) := by
      have h1 := P_n_le_cleanerFamilyMaxErr hb0.le hb1 hp0.le hp1.le (minDistCode (enc n))
      have h2 := P_Zn_le_P_n (p := p) hn hb0 hb1 hR0
      have hMpos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (by have := M_n_ge_two hn hR0; omega)
      have hPZn := P_Zn_lb hn hb0 hb1 hR0
      have hinv_le : (2 * Real.exp ((n : ℝ) * R))⁻¹ ≤ (M_n n R : ℝ)⁻¹ :=
        inv_anti₀ hMpos hMn_le
      exact le_trans (mul_le_mul_of_nonneg_right hinv_le (pow_nonneg hb0.le n)) (le_trans hPZn (le_trans h2 h1))
    have hlog_ge' := Real.log_le_log (by positivity) hlb_err
    rw [Real.log_mul (by positivity) (pow_pos hb0 n).ne', Real.log_inv,
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at hlog_ge'
    have hmul := mul_le_mul_of_nonpos_left hlog_ge' (neg_nonpos.mpr (inv_nonneg.mpr hn_pos.le))
    have h1 : -(n : ℝ)⁻¹ * (-(Real.log 2 + (n : ℝ) * R) + (n : ℝ) * Real.log b) ≤
        -Real.log b + R + Real.log 2 := by
      have hrew : -(n : ℝ)⁻¹ * (-(Real.log 2 + (n : ℝ) * R) + (n : ℝ) * Real.log b) =
          -Real.log b + R + Real.log 2 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
      rw [hrew]
      have hdiv_le : Real.log 2 / (n : ℝ) ≤ Real.log 2 :=
        div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast hn)
      linarith
    linarith
  have hliminf_max : A_func b ρ - ρ * R ≤
      Filter.liminf (fun n : ℕ =>
        -((n : ℝ)⁻¹) * Real.log (cleanerFamilyMaxErr b p (minDistCode (enc n)))) atTop := by
    rw [← hlim_lb.liminf_eq]
    exact Filter.liminf_le_liminf
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact hlog_ge n hn)
      hlim_lb.isBoundedUnder_ge hclean_bdd_above
  refine ⟨?_, k, enc, hwt, hliminf_max⟩
  -- Deduce A_func b ρ - ρ * R ≤ E_minus b p R from P_n ≤ cleanerFamilyMaxErr
  unfold E_minus
  simp_rw [one_div]
  refine le_trans hliminf_max ?_
  have hPn_bdd_above : IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ => -((n : ℝ)⁻¹) * Real.log (P_n b p n R)) := by
    refine IsBoundedUnder.isCoboundedUnder_ge ⟨-Real.log b + R + Real.log 2, ?_⟩
    simp only [Filter.eventually_map]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hMn_le : (M_n n R : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
      unfold M_n
      have he1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R) := Real.one_le_exp (by positivity)
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp ((n : ℝ) * R))]
    have hMpos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (by have := M_n_ge_two hn hR0; omega)
    have hlb_err : (2 * Real.exp ((n : ℝ) * R))⁻¹ * b ^ n ≤ P_n b p n R :=
      le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hMpos hMn_le) (pow_nonneg hb0.le n))
        (le_trans (P_Zn_lb hn hb0 hb1 hR0) (P_Zn_le_P_n hn hb0 hb1 hR0))
    have hlog_ge' := Real.log_le_log (by positivity) hlb_err
    rw [Real.log_mul (by positivity) (pow_pos hb0 n).ne', Real.log_inv,
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at hlog_ge'
    have hmul := mul_le_mul_of_nonpos_left hlog_ge' (neg_nonpos.mpr (inv_nonneg.mpr hn_pos.le))
    have hrew : -(n : ℝ)⁻¹ * (-(Real.log 2 + (n : ℝ) * R) + (n : ℝ) * Real.log b) =
        -Real.log b + R + Real.log 2 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
    have hdiv_le : Real.log 2 / (n : ℝ) ≤ Real.log 2 :=
      div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast hn)
    linarith
  have hclean_bdd_below : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ => -((n : ℝ)⁻¹) * Real.log (cleanerFamilyMaxErr b p (minDistCode (enc n)))) := by
    refine ⟨A_func b ρ - ρ * R - 1, ?_⟩
    have hev : ∀ᶠ n : ℕ in atTop, errTerm n ≤ 1 := by
      have h := herr_lim.eventually (Iio_mem_nhds one_pos)
      filter_upwards [h] with n hn; exact hn.le
    simp only [Filter.eventually_map]
    filter_upwards [Filter.eventually_ge_atTop 1, hev] with n hn h1
    linarith [hlog_ge n hn]
  refine Filter.liminf_le_liminf ?_ hclean_bdd_below hPn_bdd_above
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hle := P_n_le_cleanerFamilyMaxErr hb0.le hb1 hp0.le hp1.le (minDistCode (enc n))
  have hlog := Real.log_le_log (P_n_pos hn hb0 hb1 hR0) hle
  exact mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg n)))

/-- Random-coding achievability: `E_rc b p R ≤ E_minus b p R` for all `R > 0`. -/
theorem E_rc_le_E_minus {b p R : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp_le : p ≤ pStar b) (hR0 : 0 < R) :
    E_rc b p R ≤ E_minus b p R := by
  rw [E_rc_eq_max_A hb0 hb1 hp0 hp_le hR0]
  refine csSup_le ⟨A_func b 1 - 1 * R, 1, ⟨zero_le_one, le_refl _⟩, rfl⟩ ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
  · rw [A_func_zero hb0 hb1, zero_mul, sub_zero]
    unfold E_minus; simp_rw [one_div]
    have hnn : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ -((n : ℝ)⁻¹) * Real.log (P_n b p n R) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hP1 : P_n b p n R ≤ 1 := by
        let hC0 : DetCode n (M_n n R) := ⟨fun _ _ => 0, fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
        have hC : cleanerFamilyMaxErr b p hC0 ≤ 1 := by
          unfold cleanerFamilyMaxErr
          refine max_le ?_ ?_
          · refine csSup_le ⟨maxErr (zChannel b) hC0, b, ⟨hb0.le, le_refl _⟩, rfl⟩ ?_
            rintro _ ⟨c, hc, rfl⟩
            unfold maxErr; apply csSup_le (Set.range_nonempty _)
            rintro _ ⟨m, rfl⟩; unfold condErr
            calc ∑ y : Fin n → Fin 2, (if hC0.dec y ≠ m then chanProb n (zChannel c) (hC0.enc m) y else 0)
                ≤ ∑ y : Fin n → Fin 2, chanProb n (zChannel c) (hC0.enc m) y :=
                  Finset.sum_le_sum fun y _ => by
                    split_ifs
                    · exact le_refl _
                    · exact Finset.prod_nonneg fun k _ => by unfold zChannel; split_ifs <;> linarith [hc.1, hc.2]
              _ = 1 := by
                  unfold chanProb; rw [← Fintype.prod_sum]
                  refine Finset.prod_eq_one fun k _ => by rw [Fin.sum_univ_two]; simp [hC0, zChannel]
          · refine csSup_le ⟨maxErr (bscChannel p) hC0, p, ⟨hp0.le, le_refl _⟩, rfl⟩ ?_
            rintro _ ⟨v, hv, rfl⟩
            unfold maxErr; apply csSup_le (Set.range_nonempty _)
            rintro _ ⟨m, rfl⟩; unfold condErr
            calc ∑ y : Fin n → Fin 2, (if hC0.dec y ≠ m then chanProb n (bscChannel v) (hC0.enc m) y else 0)
                ≤ ∑ y : Fin n → Fin 2, chanProb n (bscChannel v) (hC0.enc m) y :=
                  Finset.sum_le_sum fun y _ => by
                    split_ifs
                    · exact le_refl _
                    · exact Finset.prod_nonneg fun k _ => by unfold bscChannel; split_ifs <;> linarith [hv.1, hv.2, pStar_lt_half hb1]
              _ = 1 := by
                  unfold chanProb; rw [← Fintype.prod_sum]
                  refine Finset.prod_eq_one fun k _ => by rw [Fin.sum_univ_two]; simp [hC0, bscChannel]
        exact le_trans (P_n_le_cleanerFamilyMaxErr hb0.le hb1 hp0.le (le_trans hp_le (pStar_lt_half hb1).le) hC0) hC
      have hlog : Real.log (P_n b p n R) ≤ 0 := Real.log_nonpos (P_n_pos hn hb0 hb1 hR0).le hP1
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg n))) hlog
    have hbdd_above : IsCoboundedUnder (· ≥ ·) atTop
        (fun n : ℕ => -((n : ℝ)⁻¹) * Real.log (P_n b p n R)) := by
      refine IsBoundedUnder.isCoboundedUnder_ge ⟨-Real.log b + R + Real.log 2, ?_⟩
      simp only [Filter.eventually_map]
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hMpos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (by have := M_n_ge_two hn hR0; omega)
      have hMn_le : (M_n n R : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
        unfold M_n
        have he1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R) := Real.one_le_exp (by positivity)
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp ((n : ℝ) * R))]
      have hlb : (2 * Real.exp ((n : ℝ) * R))⁻¹ * b ^ n ≤ P_n b p n R :=
        le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hMpos hMn_le) (pow_nonneg hb0.le n))
          (le_trans (P_Zn_lb hn hb0 hb1 hR0) (P_Zn_le_P_n hn hb0 hb1 hR0))
      have hlog := Real.log_le_log (by positivity) hlb
      rw [Real.log_mul (by positivity) (pow_pos hb0 n).ne', Real.log_inv,
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at hlog
      have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (inv_nonneg.mpr hn_pos.le))
      have hrew : -(n : ℝ)⁻¹ * (-(Real.log 2 + (n : ℝ) * R) + (n : ℝ) * Real.log b) =
          -Real.log b + R + Real.log 2 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
      have hdiv_le : Real.log 2 / (n : ℝ) ≤ Real.log 2 :=
        div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast hn)
      linarith
    exact Filter.le_liminf_of_le hbdd_above hnn
  · exact (achievability_A_sub_rho_R hb0 hb1 hp0 hp_le hR0 hρ_pos hρ.2).1

/-! ### Puncturing, Weight-Class Extraction, and Subset Sampling for `F_± ≤ E_±` -/

/-- Subset sampling of pairwise energy: from a code of size `N ≥ K ≥ 2`, there exists an
    order-preserving subcode of size `K` with `F_z` at most `((K - 1) / (N - 1)) * F_z ≤ F_z`. -/
lemma exists_subcode_F_z_le {n N K : ℕ} (hK : 2 ≤ K) (hKN : K ≤ N)
    {z : ℝ} (hz0 : 0 ≤ z) (enc : Fin N → (Fin n → Fin 2)) :
    ∃ ι : Fin K → Fin N, StrictMono ι ∧ F_z z (enc ∘ ι) ≤ F_z z enc := by
  -- Average F_z(enc|_S) over all K-element subsets S ∈ univ.powersetCard K
  let U : Finset (Finset (Fin N)) := Finset.univ.powersetCard K
  have hU_card : U.card = Nat.choose N K := by
    dsimp only [U]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hU_pos : 0 < U.card := by rw [hU_card]; exact Nat.choose_pos hKN
  have hU_ne : U.Nonempty := Finset.card_pos.mp hU_pos
  -- For each S ∈ U, define pairSum S = ∑ i ∈ S, ∑ j ∈ S with i < j, z^{d(i, j)}
  let pairSum : Finset (Fin N) → ℝ := fun S =>
    ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), z ^ (hammingDist (enc i) (enc j))
  -- Double counting: ∑_{S ∈ U} pairSum S = choose (N - 2) (K - 2) * pairSum univ
  have hdouble : ∑ S ∈ U, pairSum S = (Nat.choose (N - 2) (K - 2) : ℝ) * pairSum Finset.univ := by
    have hrew : ∀ S ∈ U, pairSum S =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          if (i ∈ S ∧ j ∈ S) then z ^ (hammingDist (enc i) (enc j)) else 0 := by
      intro S _
      dsimp only [pairSum]
      have h1 : ∀ i : Fin N,
          (if i ∈ S then ∑ j ∈ S.filter (fun j => i < j), z ^ (hammingDist (enc i) (enc j)) else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            if (i ∈ S ∧ j ∈ S) then z ^ (hammingDist (enc i) (enc j)) else 0 := by
        intro i
        by_cases hi : i ∈ S
        · rw [if_pos hi]
          have hsub : S.filter (fun j => i < j) = (Finset.univ.filter (fun j => i < j)).filter (fun j => j ∈ S) := by
            ext j; simp [and_comm]
          rw [hsub, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => by simp [hi]
        · rw [if_neg hi]; symm; refine Finset.sum_eq_zero fun j _ => by simp [hi]
      calc ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), z ^ (hammingDist (enc i) (enc j))
          = ∑ i : Fin N, if i ∈ S then ∑ j ∈ S.filter (fun j => i < j), z ^ (hammingDist (enc i) (enc j)) else 0 := by
            rw [Finset.sum_ite_mem Finset.univ S, Finset.univ_inter]
        _ = ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
              if (i ∈ S ∧ j ∈ S) then z ^ (hammingDist (enc i) (enc j)) else 0 :=
            Finset.sum_congr rfl fun i _ => h1 i
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    have hswap : ∀ i : Fin N,
        ∑ S ∈ U, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (if (i ∈ S ∧ j ∈ S) then z ^ (hammingDist (enc i) (enc j)) else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          ((U.filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) * z ^ (hammingDist (enc i) (enc j)) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hswap]
    -- For every pair i < j, |{S ∈ U : i ∈ S ∧ j ∈ S}| = choose (N - 2) (K - 2)
    have hcount : ∀ i j : Fin N, i < j →
        (U.filter (fun S => i ∈ S ∧ j ∈ S)).card = Nat.choose (N - 2) (K - 2) := by
      intro i j hij
      let rest : Finset (Fin N) := (Finset.univ.erase i).erase j
      have hrest_card : rest.card = N - 2 := by
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩
        rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]; omega
      rw [← hrest_card, ← Finset.card_powersetCard (K - 2) rest]
      refine Finset.card_bij (fun S _ => (S.erase i).erase j) ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSU, hiS, hjS⟩ := Finset.mem_filter.mp hS
        obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hSU
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_erase] at hx
          exact Finset.mem_erase.mpr ⟨hx.1, Finset.mem_erase.mpr ⟨hx.2.1, Finset.mem_univ x⟩⟩
        · have hj_er : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.ne', hjS⟩
          rw [Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem hiS, hScard]; omega
      · intro S₁ hS₁ S₂ hS₂ heq
        obtain ⟨_, hi₁, hj₁⟩ := Finset.mem_filter.mp hS₁
        obtain ⟨_, hi₂, hj₂⟩ := Finset.mem_filter.mp hS₂
        ext x
        by_cases hxi : x = i
        · subst hxi; simp [hi₁, hi₂]
        · by_cases hxj : x = j
          · subst hxj; simp [hj₁, hj₂]
          · have h1 := Finset.ext_iff.mp heq x
            simp only [Finset.mem_erase] at h1
            exact ⟨fun hx => (h1.mp ⟨hxj, hxi, hx⟩).2.2, fun hx => (h1.mpr ⟨hxj, hxi, hx⟩).2.2⟩
      · intro T hT
        obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
        have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).2 |> Finset.mem_erase.mp |>.1 rfl
        have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
        refine ⟨insert j (insert i T), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
            Finset.mem_insert_of_mem (Finset.mem_insert_self i T), Finset.mem_insert_self j _⟩
          have hj_ni : j ∉ insert i T := by simp [hij.ne', hjT]
          rw [Finset.card_insert_of_notMem hj_ni, Finset.card_insert_of_notMem hiT, hTcard]; omega
        · ext x; simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxj, hxi, rfl | rfl | hxT⟩ <;> simp_all
          · intro hxT
            exact ⟨fun h => hjT (h ▸ hxT), fun h => hiT (h ▸ hxT), Or.inr (Or.inr hxT)⟩
    have hsum_eq : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          ((U.filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) * z ^ (hammingDist (enc i) (enc j)) =
        (Nat.choose (N - 2) (K - 2) : ℝ) * pairSum Finset.univ := by
      dsimp only [pairSum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hcount i j (Finset.mem_filter.mp hj).2]
    exact hsum_eq
  -- Ratio: choose (N - 2) (K - 2) / choose N K = (K * (K - 1)) / (N * (N - 1)) ≤ K / N
  have hratio_le : (Nat.choose (N - 2) (K - 2) : ℝ) / (U.card : ℝ) ≤ (K : ℝ) / (N : ℝ) := by
    rw [hU_card]
    have hchoose_id : Nat.choose N K * (K * (K - 1)) = Nat.choose (N - 2) (K - 2) * (N * (N - 1)) := by
      have hch : ∀ a b : ℕ, (a + 1) * Nat.choose a b = Nat.choose (a + 1) (b + 1) * (b + 1) := by
        intro a
        induction a with
        | zero =>
          intro b; cases b with
          | zero => simp
          | succ b => simp [Nat.choose_eq_zero_of_lt]
        | succ a ih =>
          intro b
          cases b with
          | zero => simp [Nat.choose_one_right]
          | succ b =>
            have h1 := ih (b + 1)
            have h2 := ih b
            have h3 : (a + 1).choose (b + 1) = a.choose b + a.choose (b + 1) := Nat.choose_succ_succ a b
            have h4 : (a + 1 + 1).choose (b + 1 + 1) = (a + 1).choose (b + 1) + (a + 1).choose (b + 1 + 1) :=
              Nat.choose_succ_succ (a + 1) (b + 1)
            calc (a + 1 + 1) * (a + 1).choose (b + 1)
                = (a + 1) * a.choose b + (a + 1) * a.choose (b + 1) + (a + 1).choose (b + 1) := by
                  rw [h3]; ring
              _ = (a + 1).choose (b + 1) * (b + 1) + (a + 1).choose (b + 1 + 1) * (b + 1 + 1) +
                    (a + 1).choose (b + 1) := by rw [h1, h2]
              _ = (a + 1 + 1).choose (b + 1 + 1) * (b + 1 + 1) := by rw [h4]; ring
      have h1 := hch (N - 1) (K - 1)
      have h2 := hch (N - 2) (K - 2)
      have hN1 : N - 1 + 1 = N := by omega
      have hK1 : K - 1 + 1 = K := by omega
      have hN2 : N - 2 + 1 = N - 1 := by omega
      have hK2 : K - 2 + 1 = K - 1 := by omega
      rw [hN1, hK1] at h1
      rw [hN2, hK2] at h2
      -- h1 : N * choose (N - 1) (K - 1) = choose N K * K
      -- h2 : (N - 1) * choose (N - 2) (K - 2) = choose (N - 1) (K - 1) * (K - 1)
      calc Nat.choose N K * (K * (K - 1))
          = (Nat.choose N K * K) * (K - 1) := by ring
        _ = (N * Nat.choose (N - 1) (K - 1)) * (K - 1) := by rw [← h1]
        _ = N * (Nat.choose (N - 1) (K - 1) * (K - 1)) := by ring
        _ = N * ((N - 1) * Nat.choose (N - 2) (K - 2)) := by rw [← h2]
        _ = Nat.choose (N - 2) (K - 2) * (N * (N - 1)) := by ring
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hU_pos' : (0 : ℝ) < Nat.choose N K := Nat.cast_pos.mpr (Nat.choose_pos hKN)
    rw [div_le_div_iff₀ hU_pos' hN_pos]
    have hcast : (Nat.choose N K : ℝ) * ((K : ℝ) * ((K - 1 : ℕ) : ℝ)) =
        (Nat.choose (N - 2) (K - 2) : ℝ) * ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by exact_mod_cast hchoose_id
    have hK1_le : ((K - 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K - 1 ≤ N - 1)
    have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    refine le_of_mul_le_mul_right ?_ hN1_pos
    calc (Nat.choose (N - 2) (K - 2) : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ)
        = (Nat.choose N K : ℝ) * ((K : ℝ) * ((K - 1 : ℕ) : ℝ)) := by linarith
      _ ≤ (Nat.choose N K : ℝ) * ((K : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
          gcongr
      _ = (K : ℝ) * (Nat.choose N K : ℝ) * ((N - 1 : ℕ) : ℝ) := by ring
  -- Pick S₀ ∈ U with pairSum S₀ ≤ (K / N) * pairSum univ
  have hex_S : ∃ S ∈ U, pairSum S ≤ ((K : ℝ) / (N : ℝ)) * pairSum Finset.univ := by
    by_contra hall; push_neg at hall
    have hgt : (U.card : ℝ) * (((K : ℝ) / (N : ℝ)) * pairSum Finset.univ) < ∑ S ∈ U, pairSum S := by
      calc (U.card : ℝ) * (((K : ℝ) / (N : ℝ)) * pairSum Finset.univ)
          = ∑ _S ∈ U, ((K : ℝ) / (N : ℝ)) * pairSum Finset.univ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ S ∈ U, pairSum S := Finset.sum_lt_sum_of_nonempty hU_ne hall
    have hps_nn : 0 ≤ pairSum Finset.univ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hz0 _
    have hU_posR : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU_pos
    have hmul := mul_le_mul_of_nonneg_right hratio_le hU_posR.le
    rw [div_mul_cancel₀ _ hU_posR.ne'] at hmul
    have hle := mul_le_mul_of_nonneg_right hmul hps_nn
    linarith
  obtain ⟨S₀, hS₀U, hS₀_le⟩ := hex_S
  have hS₀_card : S₀.card = K := (Finset.mem_powersetCard.mp hS₀U).2
  let emb := S₀.orderEmbOfFin hS₀_card
  refine ⟨fun i => emb i, emb.strictMono, ?_⟩
  -- F_z z (enc ∘ emb) = K⁻¹ * pairSum S₀ ≤ N⁻¹ * pairSum univ = F_z z enc
  have hFz_eq : F_z z (enc ∘ fun i => emb i) = (K : ℝ)⁻¹ * pairSum S₀ := by
    unfold F_z; congr 1
    dsimp only [pairSum]
    refine Finset.sum_bij (fun i _ => emb i) (fun i _ => S₀.orderEmbOfFin_mem hS₀_card i)
      (fun _ _ _ _ h => emb.injective h)
      (fun a ha => ⟨(S₀.orderIsoOfFin hS₀_card).symm ⟨a, ha⟩, Finset.mem_univ _, by simp [emb, Finset.orderEmbOfFin]⟩) ?_
    intro i _
    refine Finset.sum_bij (fun j _ => emb j)
      (fun j hj => Finset.mem_filter.mpr ⟨S₀.orderEmbOfFin_mem hS₀_card j, emb.strictMono (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => emb.injective h) ?_ (fun _ _ => rfl)
    intro b hb
    obtain ⟨hbS, hlt⟩ := Finset.mem_filter.mp hb
    let j := (S₀.orderIsoOfFin hS₀_card).symm ⟨b, hbS⟩
    have hj_eq : emb j = b := by simp [emb, j, Finset.orderEmbOfFin]
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, hj_eq⟩
    exact emb.strictMono.lt_iff_lt.mp (hj_eq.symm ▸ hlt)
  rw [hFz_eq]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have h1 := mul_le_mul_of_nonneg_left hS₀_le (inv_nonneg.mpr hK_pos.le)
  have h2 : (K : ℝ)⁻¹ * ((K : ℝ) / (N : ℝ) * pairSum Finset.univ) = F_z z enc := by
    unfold F_z; dsimp only [pairSum]; field_simp [hK_pos.ne']
  linarith

/-- Puncturing + largest-weight-class + subset sampling bound:
    for `n ≤ m` with `M_n(n, R) * (n + 1) ≤ M_n(m, R)`,
    `P_n b p n R ≤ 2 * (n + 1) * z^{-(m - n)} * F_min m (M_n m R) z`. -/
lemma P_n_le_puncture_F_min {n m : ℕ} {b p R : ℝ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hb0 : 0 < b) (hb1 : b < 1) (hp0 : 0 < p) (hp_le : p ≤ pStar b) (hR0 : 0 < R)
    (hsize : M_n n R * (n + 1) ≤ M_n m R) :
    P_n b p n R ≤ 2 * ((n : ℝ) + 1) * (zParam b) ^ (-((m - n : ℕ) : ℝ)) * F_min m (M_n m R) (zParam b) := by
  have hz0 : 0 < zParam b := zParam_pos hb0
  have hz1 : zParam b < 1 := zParam_lt_one hb1
  have hMn := M_n_ge_two hn hR0
  have hMm : 2 ≤ M_n m R := by nlinarith
  have hbdd_P : BddBelow {e : ℝ | ∃ C : DetCode n (M_n n R),
      e = max (avgErr (zChannel b) C) (avgErr (bscChannel p) C)} :=
    ⟨0, by rintro _ ⟨C, rfl⟩; exact le_max_of_le_left (avgErr_zChannel_pos hMn hb0 hb1 C).le⟩
  set factor := 2 * ((n : ℝ) + 1) * (zParam b) ^ (-((m - n : ℕ) : ℝ))
  have hfac_pos : 0 < factor := by dsimp only [factor]; positivity
  rw [← div_le_iff₀' hfac_pos]
  unfold F_min
  refine le_csInf ⟨F_z (zParam b) (fun _ _ => 0), fun _ _ => 0, rfl⟩ ?_
  rintro _ ⟨enc, rfl⟩
  rw [div_le_iff₀' hfac_pos]
  -- Step 1: Puncture enc : Fin (M_n m R) → (Fin m → Fin 2) to length n
  let encP : Fin (M_n m R) → (Fin n → Fin 2) := fun i j => enc i ⟨j.val, lt_of_lt_of_le j.isLt hnm⟩
  -- Step 2: Keep largest weight class S_k of encP (size N ≥ M_n m R / (n + 1) ≥ M_n n R)
  let Sk : ℕ → Finset (Fin (M_n m R)) := fun k =>
    Finset.univ.filter (fun i => hammingWeight (encP i) = k)
  have hwt_le : ∀ i, hammingWeight (encP i) ≤ n := fun i => by
    unfold hammingWeight
    calc (Finset.univ.filter (fun j : Fin n => encP i j = 1)).card ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ = n := by simp
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image (Finset.range (n + 1)) (fun k => (Sk k).card)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  have hsum_card : ∑ k ∈ Finset.range (n + 1), (Sk k).card = M_n m R := by
    rw [← Finset.card_biUnion]
    · have huniv : Finset.biUnion (Finset.range (n + 1)) Sk = Finset.univ := by ext i; simp [Sk, hwt_le i]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · intro k₁ _ k₂ _ hne; dsimp only [Function.onFun, Sk]; rw [Finset.disjoint_filter]; intro i _ h1 h2; exact hne (h1.symm.trans h2)
  have hN_ge : M_n n R ≤ (Sk k₀).card := by
    have h1 : M_n m R ≤ (n + 1) * (Sk k₀).card := by
      calc M_n m R = ∑ k ∈ Finset.range (n + 1), (Sk k).card := hsum_card.symm
        _ ≤ ∑ _k ∈ Finset.range (n + 1), (Sk k₀).card := Finset.sum_le_sum fun k hk => hk₀_max k hk
        _ = (n + 1) * (Sk k₀).card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith
  have hN_ge_frac : (M_n m R : ℝ) / ((n : ℝ) + 1) ≤ ((Sk k₀).card : ℝ) := by
    have h1 : M_n m R ≤ (n + 1) * (Sk k₀).card := by
      calc M_n m R = ∑ k ∈ Finset.range (n + 1), (Sk k).card := hsum_card.symm
        _ ≤ ∑ _k ∈ Finset.range (n + 1), (Sk k₀).card := Finset.sum_le_sum fun k hk => hk₀_max k hk
        _ = (n + 1) * (Sk k₀).card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h1' : (M_n m R : ℝ) ≤ ((n : ℝ) + 1) * ((Sk k₀).card : ℝ) := by exact_mod_cast h1
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
  -- Reindex Sk k₀ as encW : Fin N → (Fin n → Fin 2) of constant weight k₀
  let embW := (Sk k₀).orderEmbOfFin rfl
  let encW : Fin (Sk k₀).card → (Fin n → Fin 2) := fun i => encP (embW i)
  have hwtW : ∀ i, hammingWeight (encW i) = k₀ := fun i =>
    (Finset.mem_filter.mp ((Sk k₀).orderEmbOfFin_mem rfl i)).2
  -- Step 3: Sample a subcode of size M_n n R from encW
  obtain ⟨ι, _, hFz_sub⟩ := exists_subcode_F_z_le hMn hN_ge hz0.le encW
  -- Step 4: Apply avgErr_le_two_F_z on encW ∘ ι (constant weight k₀)
  obtain ⟨hZ, hB⟩ := avgErr_le_two_F_z hb0 hb1 hp0 hp_le (encW ∘ ι) (fun i => hwtW (ι i))
  have hP_le : P_n b p n R ≤ 2 * F_z (zParam b) encW := by
    unfold P_n
    exact le_trans (csInf_le hbdd_P ⟨minDistCode (encW ∘ ι), rfl⟩) (le_trans (max_le hZ hB) (by linarith))
  -- Step 5: Bound F_z (zParam b) encW ≤ (n + 1) * z^{-(m - n)} * F_z (zParam b) enc
  have hdist_punc : ∀ i j : Fin (M_n m R), hammingDist (enc i) (enc j) ≤ hammingDist (encP i) (encP j) + (m - n) := by
    intro i j
    unfold hammingDist
    set A := Finset.univ.filter (fun idx : Fin m => enc i idx ≠ enc j idx)
    set A₁ := A.filter (fun idx : Fin m => idx.val < n)
    set A₂ := A.filter (fun idx : Fin m => ¬ idx.val < n)
    have hpart : A.card = A₁.card + A₂.card := (Finset.card_filter_add_card_filter_not _).symm
    have hA1 : A₁.card ≤ (Finset.univ.filter (fun idx : Fin n => encP i idx ≠ encP j idx)).card := by
      refine Finset.card_le_card_of_injOn (fun idx => if h : idx.val < n then ⟨idx.val, h⟩ else ⟨0, hn⟩) ?_ ?_
      · intro idx hidx
        obtain ⟨hA, hlt⟩ := Finset.mem_filter.mp hidx
        simp only [dif_pos hlt]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩
      · intro a ha b hb heq
        have ha' : a.val < n := (Finset.mem_filter.mp ha).2
        have hb' : b.val < n := (Finset.mem_filter.mp hb).2
        simp only [dif_pos ha', dif_pos hb'] at heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
    have hA2 : A₂.card ≤ m - n := by
      have hsub : A₂ ⊆ Finset.univ.filter (fun idx : Fin m => n ≤ idx.val) := by
        intro idx hidx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hidx).2; omega⟩
      have hcard_ge : (Finset.univ.filter (fun idx : Fin m => n ≤ idx.val)).card = m - n := by
        have hlt_card : (Finset.univ.filter (fun idx : Fin m => idx.val < n)).card = n := by
          have hbij : (Finset.univ.filter (fun idx : Fin m => idx.val < n)).card = (Finset.univ : Finset (Fin n)).card :=
            Finset.card_bij (fun idx h => ⟨idx.val, (Finset.mem_filter.mp h).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hnm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          simpa using hbij
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (fun idx => idx.val < n)
        rw [Finset.card_univ, Fintype.card_fin, hlt_card] at htot
        have heq_f : Finset.univ.filter (fun idx : Fin m => n ≤ idx.val) =
            Finset.univ.filter (fun idx : Fin m => ¬ idx.val < n) := by ext idx; simp [not_lt]
        rw [heq_f]; omega
      exact le_trans (Finset.card_le_card hsub) hcard_ge.le
    omega
  have hFzW_le : F_z (zParam b) encW ≤ ((n : ℝ) + 1) * (zParam b) ^ (-((m - n : ℕ) : ℝ)) * F_z (zParam b) enc := by
    unfold F_z
    have hN_pos : (0 : ℝ) < (Sk k₀).card := Nat.cast_pos.mpr (by omega)
    have hMm_pos : (0 : ℝ) < M_n m R := Nat.cast_pos.mpr (by omega)
    have hinv_le : ((Sk k₀).card : ℝ)⁻¹ ≤ ((n : ℝ) + 1) * (M_n m R : ℝ)⁻¹ := by
      have h1 := inv_anti₀ (div_pos hMm_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)) hN_ge_frac
      rw [inv_div, div_eq_mul_inv] at h1; exact h1
    have hsum_le : ∑ i : Fin (Sk k₀).card, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (zParam b) ^ (hammingDist (encW i) (encW j)) ≤
        (zParam b) ^ (-((m - n : ℕ) : ℝ)) *
          ∑ i : Fin (M_n m R), ∑ j ∈ Finset.univ.filter (fun j => i < j),
            (zParam b) ^ (hammingDist (enc i) (enc j)) := by
      have hpow_le : ∀ i j : Fin (M_n m R),
          (zParam b) ^ (hammingDist (encP i) (encP j)) ≤
          (zParam b) ^ (-((m - n : ℕ) : ℝ)) * (zParam b) ^ (hammingDist (enc i) (enc j)) := by
        intro i j
        have hd := hdist_punc i j
        have h1 : (zParam b) ^ (hammingDist (enc i) (enc j)) ≥
            (zParam b) ^ (hammingDist (encP i) (encP j) + (m - n)) :=
          pow_le_pow_of_le_one hz0.le hz1.le hd
        rw [pow_add] at h1
        rw [Real.rpow_neg hz0.le, Real.rpow_natCast]
        have hpos_mn : 0 < (zParam b) ^ (m - n) := pow_pos hz0 _
        have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos_mn.le)
        rwa [mul_comm ((zParam b) ^ (hammingDist (encP i) (encP j))), inv_mul_cancel_left₀ hpos_mn.ne'] at hmul
      -- Inject pairs (i < j) in Fin (Sk k₀).card into pairs (embW i < embW j) in Fin (M_n m R)
      have h1 : ∑ i : Fin (Sk k₀).card, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            (zParam b) ^ (hammingDist (encW i) (encW j)) ≤
          ∑ i : Fin (M_n m R), ∑ j ∈ Finset.univ.filter (fun j => i < j),
            (zParam b) ^ (hammingDist (encP i) (encP j)) := by
        have hsum_emb : ∑ i : Fin (Sk k₀).card, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              (zParam b) ^ (hammingDist (encW i) (encW j)) =
            ∑ i ∈ Sk k₀, ∑ j ∈ (Sk k₀).filter (fun j => i < j),
              (zParam b) ^ (hammingDist (encP i) (encP j)) := by
          refine Finset.sum_bij (fun i _ => embW i) (fun i _ => (Sk k₀).orderEmbOfFin_mem rfl i)
            (fun _ _ _ _ h => embW.injective h)
            (fun a ha => ⟨((Sk k₀).orderIsoOfFin rfl).symm ⟨a, ha⟩, Finset.mem_univ _, by simp [embW, Finset.orderEmbOfFin]⟩) ?_
          intro i _
          refine Finset.sum_bij (fun j _ => embW j)
            (fun j hj => Finset.mem_filter.mpr ⟨(Sk k₀).orderEmbOfFin_mem rfl j, embW.strictMono (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h => embW.injective h) ?_ (fun _ _ => rfl)
          intro b hb
          obtain ⟨hbS, hlt⟩ := Finset.mem_filter.mp hb
          let j := ((Sk k₀).orderIsoOfFin rfl).symm ⟨b, hbS⟩
          have hj_eq : embW j = b := by simp [embW, j, Finset.orderEmbOfFin]
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, embW.strictMono.lt_iff_lt.mp (hj_eq.symm ▸ hlt)⟩, hj_eq⟩
        rw [hsum_emb]
        calc ∑ i ∈ Sk k₀, ∑ j ∈ (Sk k₀).filter (fun j => i < j), (zParam b) ^ (hammingDist (encP i) (encP j))
            ≤ ∑ i ∈ Sk k₀, ∑ j ∈ Finset.univ.filter (fun j => i < j), (zParam b) ^ (hammingDist (encP i) (encP j)) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
                (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ _ => pow_nonneg hz0.le _)
          _ ≤ ∑ i : Fin (M_n m R), ∑ j ∈ Finset.univ.filter (fun j => i < j), (zParam b) ^ (hammingDist (encP i) (encP j)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => pow_nonneg hz0.le _
      refine le_trans h1 ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hpow_le i j
    have hsum_nn : 0 ≤ ∑ i : Fin (M_n m R), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (zParam b) ^ (hammingDist (enc i) (enc j)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hz0.le _
    calc ((Sk k₀).card : ℝ)⁻¹ * ∑ i : Fin (Sk k₀).card, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            (zParam b) ^ (hammingDist (encW i) (encW j))
        ≤ (((n : ℝ) + 1) * (M_n m R : ℝ)⁻¹) *
            ((zParam b) ^ (-((m - n : ℕ) : ℝ)) * ∑ i : Fin (M_n m R), ∑ j ∈ Finset.univ.filter (fun j => i < j),
              (zParam b) ^ (hammingDist (enc i) (enc j))) :=
          mul_le_mul hinv_le hsum_le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hz0.le _) (by positivity)
      _ = ((n : ℝ) + 1) * (zParam b) ^ (-((m - n : ℕ) : ℝ)) *
            ((M_n m R : ℝ)⁻¹ * ∑ i : Fin (M_n m R), ∑ j ∈ Finset.univ.filter (fun j => i < j),
              (zParam b) ^ (hammingDist (enc i) (enc j))) := by ring
  dsimp only [factor]; linarith

/-- Pairwise energy chain (eq. (8) of `main.tex`):
    `F_-(R, z) ≤ E_-(b, p, R) ≤ E_{Z,-}(b, R)` and `F_+(R, z) ≤ E_+(b, p, R) ≤ E_{Z,+}(b, R)`. -/
theorem pairwise_energy_chain {b p R : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp_le : p ≤ pStar b) (hR0 : 0 < R) :
    F_minus R (zParam b) ≤ E_minus b p R ∧
    E_minus b p R ≤ E_Z_minus b R ∧
    F_plus R (zParam b) ≤ E_plus b p R ∧
    E_plus b p R ≤ E_Z_plus b R := by
  have hz0 : 0 < zParam b := zParam_pos hb0
  have hz1 : zParam b < 1 := zParam_lt_one hb1
  -- Right half: E_minus ≤ E_Z_minus and E_plus ≤ E_Z_plus (immediate from P_Zn ≤ P_n)
  have hseq_ub_PZn : ∀ n : ℕ, 1 ≤ n →
      -(1 / (n : ℝ)) * Real.log (P_Zn b n R) ≤ -Real.log b + R + Real.log 2 := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hMpos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (by have := M_n_ge_two hn hR0; omega)
    have hMn_le : (M_n n R : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
      unfold M_n
      have he1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R) := Real.one_le_exp (by positivity)
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp ((n : ℝ) * R))]
    have hlb : (2 * Real.exp ((n : ℝ) * R))⁻¹ * b ^ n ≤ P_Zn b n R :=
      le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hMpos hMn_le) (pow_nonneg hb0.le n)) (P_Zn_lb hn hb0 hb1 hR0)
    have hlog := Real.log_le_log (by positivity) hlb
    rw [Real.log_mul (by positivity) (pow_pos hb0 n).ne', Real.log_inv,
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at hlog
    rw [one_div]
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (inv_nonneg.mpr hn_pos.le))
    have hrew : -(n : ℝ)⁻¹ * (-(Real.log 2 + (n : ℝ) * R) + (n : ℝ) * Real.log b) =
        -Real.log b + R + Real.log 2 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
    have hdiv_le : Real.log 2 / (n : ℝ) ≤ Real.log 2 :=
      div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast hn)
    linarith
  have hseq_Pn_le_PZn : ∀ n : ℕ, 1 ≤ n →
      -(1 / (n : ℝ)) * Real.log (P_n b p n R) ≤ -(1 / (n : ℝ)) * Real.log (P_Zn b n R) := by
    intro n hn
    exact mul_le_mul_of_nonpos_left
      (Real.log_le_log (P_Zn_pos hn hb0 hb1 hR0) (P_Zn_le_P_n hn hb0 hb1 hR0))
      (neg_nonpos.mpr (one_div_nonneg.mpr (Nat.cast_nonneg n)))
  have hseq_Pn_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ -(1 / (n : ℝ)) * Real.log (P_n b p n R) := by
    intro n hn
    let hC0 : DetCode n (M_n n R) := ⟨fun _ _ => 0, fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
    have hP1 : P_n b p n R ≤ 1 := by
      have hC : cleanerFamilyMaxErr b p hC0 ≤ 1 := by
        unfold cleanerFamilyMaxErr
        refine max_le ?_ ?_
        · refine csSup_le ⟨maxErr (zChannel b) hC0, b, ⟨hb0.le, le_refl _⟩, rfl⟩ ?_
          rintro _ ⟨c, hc, rfl⟩
          unfold maxErr; apply csSup_le (Set.range_nonempty _)
          rintro _ ⟨m, rfl⟩; unfold condErr
          calc ∑ y : Fin n → Fin 2, (if hC0.dec y ≠ m then chanProb n (zChannel c) (hC0.enc m) y else 0)
              ≤ ∑ y : Fin n → Fin 2, chanProb n (zChannel c) (hC0.enc m) y :=
                Finset.sum_le_sum fun y _ => by
                  split_ifs
                  · exact le_refl _
                  · exact Finset.prod_nonneg fun k _ => by unfold zChannel; split_ifs <;> linarith [hc.1, hc.2]
            _ = 1 := by
                unfold chanProb; rw [← Fintype.prod_sum]
                exact Finset.prod_eq_one fun _ _ => by rw [Fin.sum_univ_two]; dsimp only [hC0]; simp [zChannel]
        · refine csSup_le ⟨maxErr (bscChannel p) hC0, p, ⟨hp0.le, le_refl _⟩, rfl⟩ ?_
          rintro _ ⟨v, hv, rfl⟩
          unfold maxErr; apply csSup_le (Set.range_nonempty _)
          rintro _ ⟨m, rfl⟩; unfold condErr
          calc ∑ y : Fin n → Fin 2, (if hC0.dec y ≠ m then chanProb n (bscChannel v) (hC0.enc m) y else 0)
              ≤ ∑ y : Fin n → Fin 2, chanProb n (bscChannel v) (hC0.enc m) y :=
                Finset.sum_le_sum fun y _ => by
                  split_ifs
                  · exact le_refl _
                  · exact Finset.prod_nonneg fun k _ => by unfold bscChannel; split_ifs <;> linarith [hv.1, hv.2, pStar_lt_half hb1]
            _ = 1 := by
                unfold chanProb; rw [← Fintype.prod_sum]
                exact Finset.prod_eq_one fun _ _ => by rw [Fin.sum_univ_two]; dsimp only [hC0]; simp [bscChannel]
      exact le_trans (P_n_le_cleanerFamilyMaxErr hb0.le hb1 hp0.le (le_trans hp_le (pStar_lt_half hb1).le) hC0) hC
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr (Nat.cast_nonneg n)))
      (Real.log_nonpos (P_n_pos hn hb0 hb1 hR0).le hP1)
  have hbdd_Pn_le : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (P_n b p n R)) :=
    ⟨-Real.log b + R + Real.log 2, by simp only [Filter.eventually_map]; filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact le_trans (hseq_Pn_le_PZn n hn) (hseq_ub_PZn n hn)⟩
  have hbdd_Pn_ge : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (P_n b p n R)) :=
    ⟨0, by simp only [Filter.eventually_map]; filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact hseq_Pn_nn n hn⟩
  have hbdd_PZn_le : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (P_Zn b n R)) :=
    ⟨-Real.log b + R + Real.log 2, by simp only [Filter.eventually_map]; filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact hseq_ub_PZn n hn⟩
  -- Left half: F_minus ≤ E_minus and F_plus ≤ E_plus via puncturing m(n) = n + ⌈√n⌉ + 1
  -- For n large enough: M_n n R * (n + 1) ≤ M_n (n + ⌈√n⌉ + 1) R!
  let mOf : ℕ → ℕ := fun n => n + Nat.ceil (Real.sqrt (n : ℝ)) + 1
  have hm_ge : ∀ n : ℕ, n ≤ mOf n := fun n => by dsimp only [mOf]; omega
  have hm_sub : ∀ n : ℕ, mOf n - n = Nat.ceil (Real.sqrt (n : ℝ)) + 1 := fun n => by dsimp only [mOf]; omega
  have hm_mono : StrictMono mOf := by
    intro a b hab
    dsimp only [mOf]
    have hceil : Nat.ceil (Real.sqrt (a : ℝ)) ≤ Nat.ceil (Real.sqrt (b : ℝ)) :=
      Nat.ceil_mono (Real.sqrt_le_sqrt (Nat.cast_le.mpr hab.le))
    omega
  have hev_size : ∀ᶠ n : ℕ in atTop, M_n n R * (n + 1) ≤ M_n (mOf n) R := by
    -- M_n n R * (n + 1) ≤ 2 exp(n R) * (n + 1) ≤ exp((n + √n) R) ≤ exp(mOf n * R) ≤ M_n (mOf n) R
    have hlim : Tendsto (fun x : ℝ => 2 * (x + 1) * Real.exp (-Real.sqrt x * R)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => 2 * (t ^ 2 + 1) * Real.exp (-t * R)) atTop (𝓝 0) := by
        have h2 : Tendsto (fun y : ℝ => y ^ 2 * Real.exp (-y)) atTop (𝓝 0) :=
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
        have h0 : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        have hc2 := (h2.comp (Tendsto.atTop_mul_const hR0 tendsto_id)).const_mul (2 / R ^ 2)
        have hc0 := (h0.comp (Tendsto.atTop_mul_const hR0 tendsto_id)).const_mul 2
        rw [mul_zero] at hc2 hc0
        have hsum := hc2.add hc0
        rw [add_zero] at hsum
        refine hsum.congr fun t => ?_
        dsimp only [Function.comp_def, id_eq]
        rw [show -(t * R) = -t * R by ring]; field_simp [hR0.ne']
      have hcomp := h1.comp Real.tendsto_sqrt_atTop
      refine hcomp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      dsimp only [Function.comp_def]; rw [Real.sq_sqrt hx]
    have hev := (hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (Iio_mem_nhds one_pos)
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn h1
    dsimp only [Function.comp_def] at hn
    have hMn_le : (M_n n R : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
      unfold M_n
      have he1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R) := Real.one_le_exp (by positivity)
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp ((n : ℝ) * R))]
    have hprod_le : (M_n n R : ℝ) * ((n : ℝ) + 1) ≤ Real.exp (((n : ℝ) + Real.sqrt (n : ℝ)) * R) := by
      have hmul := mul_le_mul_of_nonneg_right hn.le (Real.exp_pos (((n : ℝ) + Real.sqrt (n : ℝ)) * R)).le
      rw [mul_assoc, ← Real.exp_add, show -Real.sqrt (n : ℝ) * R + ((n : ℝ) + Real.sqrt (n : ℝ)) * R = (n : ℝ) * R by ring,
        one_mul] at hmul
      nlinarith [Real.exp_pos ((n : ℝ) * R)]
    have hm_le : (n : ℝ) + Real.sqrt (n : ℝ) ≤ (mOf n : ℝ) := by
      dsimp only [mOf]; push_cast; linarith [Nat.le_ceil (Real.sqrt (n : ℝ))]
    have hMm_ge : Real.exp (((n : ℝ) + Real.sqrt (n : ℝ)) * R) ≤ (M_n (mOf n) R : ℝ) :=
      le_trans (Real.exp_le_exp.mpr (by nlinarith)) (Nat.le_ceil _)
    have hcast : ((M_n n R * (n + 1) : ℕ) : ℝ) ≤ (M_n (mOf n) R : ℝ) := by push_cast; linarith
    exact_mod_cast hcast
  -- Pointwise exponent comparison between n and mOf n (for eventually all n):
  -- -(1/mOf n) log F_min(mOf n) * (mOf n / n) - err(n) ≤ -(1/n) log P_n(n)
  have hF_pos_m : ∀ᶠ n : ℕ in atTop, 0 < F_min (mOf n) (M_n (mOf n) R) (zParam b) := by
    filter_upwards [hev_size, Filter.eventually_ge_atTop 1] with n hsz hn
    have h1 := P_n_pos (p := p) hn hb0 hb1 hR0
    have h2 := P_n_le_puncture_F_min hn (hm_ge n) hb0 hb1 hp0 hp_le hR0 hsz
    have hfac : 0 < 2 * ((n : ℝ) + 1) * (zParam b) ^ (-((mOf n - n : ℕ) : ℝ)) := by positivity
    nlinarith
  have hrat_lim : Tendsto (fun n : ℕ => (mOf n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hsq : Tendsto (fun x : ℝ => Real.sqrt x / x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      field_simp [(Real.sqrt_pos.mpr hx).ne', hx.ne']; linarith
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlo : Tendsto (fun n : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hhi : Tendsto (fun n : ℕ => 1 + Real.sqrt (n : ℝ) / (n : ℝ) + 2 * (n : ℝ)⁻¹) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hsq.comp tendsto_natCast_atTop_atTop) |>.add (hinv.const_mul 2)
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact (one_le_div (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (hm_ge n))
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      dsimp only [mOf]; push_cast
      have hceil : (Nat.ceil (Real.sqrt (n : ℝ)) : ℝ) < Real.sqrt (n : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
      rw [div_le_iff₀ hn_pos]; field_simp [hn_pos.ne']; linarith
  have herr_punc_lim : Tendsto (fun n : ℕ =>
      (Real.log 2 + Real.log ((n : ℝ) + 1) + ((mOf n - n : ℕ) : ℝ) * (-Real.log (zParam b))) / (n : ℝ)) atTop (𝓝 0) := by
    have hlog1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      have hlog_o : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hcomp := hlog_o.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have hrat : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
        have h1' := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [add_zero] at h1'
        refine h1'.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        dsimp only [Function.comp_def]; field_simp [(Nat.cast_pos.mpr hn).ne']
      have hp := hcomp.mul hrat; rw [zero_mul] at hp
      refine hp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      dsimp only [Function.comp_def]; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hdiff : Tendsto (fun n : ℕ => ((mOf n - n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have h := hrat_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))
      rw [sub_self] at h
      refine h.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Nat.cast_sub (hm_ge n)]; field_simp [(Nat.cast_pos.mpr hn).ne']
    have hcomb := (hinv.const_mul (Real.log 2)).add hlog1 |>.add (hdiff.const_mul (-Real.log (zParam b)))
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr fun n => by ring
  -- Pointwise comparison: for eventually all n,
  -- (mOf n / n) * (-(1/mOf n) log F_min(mOf n)) - err_punc(n) ≤ -(1/n) log P_n(n)
  let gF : ℕ → ℝ := fun m => -(1 / (m : ℝ)) * Real.log (F_min m (M_n m R) (zParam b))
  let gP : ℕ → ℝ := fun n => -(1 / (n : ℝ)) * Real.log (P_n b p n R)
  have hstep_n : ∀ᶠ n : ℕ in atTop,
      ((mOf n : ℝ) / (n : ℝ)) * gF (mOf n) -
        (Real.log 2 + Real.log ((n : ℝ) + 1) + ((mOf n - n : ℕ) : ℝ) * (-Real.log (zParam b))) / (n : ℝ) ≤
      gP n := by
    filter_upwards [hev_size, hF_pos_m, Filter.eventually_ge_atTop 1] with n hsz hFpos hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm_pos : (0 : ℝ) < mOf n := Nat.cast_pos.mpr (lt_of_lt_of_le hn (hm_ge n))
    have hle := P_n_le_puncture_F_min hn (hm_ge n) hb0 hb1 hp0 hp_le hR0 hsz
    have hlog := Real.log_le_log (P_n_pos hn hb0 hb1 hR0) hle
    rw [Real.log_mul (by positivity) hFpos.ne', Real.log_mul (by positivity) (Real.rpow_pos_of_pos hz0 _).ne',
      Real.log_mul (by norm_num) (by positivity), Real.log_rpow hz0] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hn_pos.le))
    dsimp only [gF, gP]
    have hrew : -(1 / (n : ℝ)) * (Real.log 2 + Real.log ((n : ℝ) + 1) + -((mOf n - n : ℕ) : ℝ) * Real.log (zParam b) +
          Real.log (F_min (mOf n) (M_n (mOf n) R) (zParam b))) =
        ((mOf n : ℝ) / (n : ℝ)) * (-(1 / (mOf n : ℝ)) * Real.log (F_min (mOf n) (M_n (mOf n) R) (zParam b))) -
          (Real.log 2 + Real.log ((n : ℝ) + 1) + ((mOf n - n : ℕ) : ℝ) * (-Real.log (zParam b))) / (n : ℝ) := by
      field_simp [hn_pos.ne', hm_pos.ne']; ring
    linarith
  -- Boundedness of gF (for liminf/limsup transfer)
  have hF_le_M : ∀ m : ℕ, 1 ≤ m → F_min m (M_n m R) (zParam b) ≤ (M_n m R : ℝ) := by
    intro m hm
    unfold F_min
    have hbdd : BddBelow {e : ℝ | ∃ C : Fin (M_n m R) → (Fin m → Fin 2), e = F_z (zParam b) C} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨C, rfl⟩
      unfold F_z
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hz0.le _)
    refine le_trans (csInf_le hbdd ⟨fun _ _ => 0, rfl⟩) ?_
    unfold F_z
    have hMp : (0 : ℝ) < M_n m R := Nat.cast_pos.mpr (by have := M_n_ge_two hm hR0; omega)
    have hsum_le : ∑ i : Fin (M_n m R), ∑ j ∈ Finset.univ.filter (fun j : Fin (M_n m R) => i < j),
        (zParam b) ^ (hammingDist (fun _ : Fin m => (0 : Fin 2)) (fun _ => 0)) ≤ (M_n m R : ℝ) * (M_n m R : ℝ) := by
      calc _ ≤ ∑ _i : Fin (M_n m R), ∑ _j : Fin (M_n m R), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => le_trans (Finset.sum_le_sum fun _ _ => pow_le_one₀ hz0.le hz1.le)
              (Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le_one)
        _ = (M_n m R : ℝ) * (M_n m R : ℝ) := by simp
    calc (M_n m R : ℝ)⁻¹ * _ ≤ (M_n m R : ℝ)⁻¹ * ((M_n m R : ℝ) * (M_n m R : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hMp.le)
      _ = (M_n m R : ℝ) := by field_simp [hMp.ne']
  have hbdd_gF_ge : IsBoundedUnder (· ≥ ·) atTop gF := by
    refine ⟨-(R + Real.log 2), ?_⟩
    simp only [Filter.eventually_map]
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hMn_le : (M_n m R : ℝ) ≤ 2 * Real.exp ((m : ℝ) * R) := by
      unfold M_n
      have he1 : (1 : ℝ) ≤ Real.exp ((m : ℝ) * R) := Real.one_le_exp (by positivity)
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp ((m : ℝ) * R))]
    have hF_nn : 0 ≤ F_min m (M_n m R) (zParam b) := by
      unfold F_min
      refine le_csInf ⟨F_z (zParam b) (fun _ _ => 0), fun _ _ => 0, rfl⟩ ?_
      rintro _ ⟨C, rfl⟩; unfold F_z
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hz0.le _)
    dsimp only [gF]
    rcases eq_or_lt_of_le hF_nn with hF0 | hFpos
    · rw [← hF0, Real.log_zero, mul_zero]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    · have hlog := Real.log_le_log hFpos (le_trans (hF_le_M m hm) hMn_le)
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hm_pos.le))
      have hrew : -(1 / (m : ℝ)) * (Real.log 2 + (m : ℝ) * R) = -(R + Real.log 2 / (m : ℝ)) := by
        field_simp [hm_pos.ne']; ring
      have hdiv_le : Real.log 2 / (m : ℝ) ≤ Real.log 2 :=
        div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast hm)
      linarith
  -- Now deduce F_minus ≤ E_minus:
  -- For any L < F_minus, eventually gF m > L, so eventually gF (mOf n) > L, hence liminf gP ≥ L!
  have hF_minus_le : F_minus R (zParam b) ≤ E_minus b p R := by
    refine le_of_forall_lt_imp_le_of_dense fun L hL => ?_
    have hev_F : ∀ᶠ m : ℕ in atTop, L < gF m := Filter.eventually_lt_of_lt_liminf hL hbdd_gF_ge
    have hev_Fm : ∀ᶠ n : ℕ in atTop, L < gF (mOf n) := hm_mono.tendsto_atTop.eventually hev_F
    -- Show L ≤ liminf gP
    have hlim_L : Tendsto (fun n : ℕ => ((mOf n : ℝ) / (n : ℝ)) * L -
        (Real.log 2 + Real.log ((n : ℝ) + 1) + ((mOf n - n : ℕ) : ℝ) * (-Real.log (zParam b))) / (n : ℝ))
        atTop (𝓝 L) := by
      simpa using (hrat_lim.mul_const L).sub herr_punc_lim
    unfold E_minus
    rw [← hlim_L.liminf_eq]
    refine Filter.liminf_le_liminf ?_ hlim_L.isBoundedUnder_ge hbdd_Pn_le.isCoboundedUnder_ge
    filter_upwards [hev_Fm, hstep_n, Filter.eventually_ge_atTop 1] with n hFm hst hn
    have hrat_pos : 0 < (mOf n : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hn (hm_ge n))) (Nat.cast_pos.mpr hn)
    have hmul := mul_le_mul_of_nonneg_left hFm.le hrat_pos.le
    linarith
  -- Deduce F_plus ≤ E_plus:
  -- Notice for any m ≥ 4, letting n = m - ⌈√m⌉ satisfies mOf n? Simpler: for any m large enough,
  -- let n(m) = m - ⌈√m⌉ (as in main.tex line 287!): n(m) ≤ m, n(m) → ∞, m / n(m) → 1, and M_n(n(m), R)*(n(m)+1) ≤ M_n(m, R)!
  have hF_plus_le : F_plus R (zParam b) ≤ E_plus b p R := by
    refine le_of_forall_lt_imp_le_of_dense fun L hL => ?_
    -- Since L < F_plus = limsup gF, there are infinitely many m with L < gF m!
    have hfreq_F : ∃ᶠ m : ℕ in atTop, L < gF m := Filter.frequently_lt_of_lt_limsup hbdd_gF_ge.isCoboundedUnder_le hL
    let nOf : ℕ → ℕ := fun m => m - Nat.ceil (Real.sqrt (m : ℝ))
    have hn_le : ∀ m : ℕ, nOf m ≤ m := fun m => Nat.sub_le _ _
    have hn_top : Tendsto nOf atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro B
      refine ⟨(B + 2) ^ 2, fun m hm => ?_⟩
      dsimp only [nOf]
      have hrt_le : Real.sqrt (m : ℝ) + 1 ≤ (m : ℝ) - (B : ℝ) := by
        have hmR : ((B + 2 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm
        have hrt_ge : (B : ℝ) + 2 ≤ Real.sqrt (m : ℝ) := by
          rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg m)]; push_cast at hmR; linarith
        have hsq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
        nlinarith
      have hceil : (Nat.ceil (Real.sqrt (m : ℝ)) : ℝ) < Real.sqrt (m : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
      have hnat : B + Nat.ceil (Real.sqrt (m : ℝ)) ≤ m := by
        have : (B : ℝ) + (Nat.ceil (Real.sqrt (m : ℝ)) : ℝ) ≤ (m : ℝ) := by linarith
        exact_mod_cast this
      omega
    have hev_sz_m : ∀ᶠ m : ℕ in atTop, 1 ≤ nOf m ∧ M_n (nOf m) R * (nOf m + 1) ≤ M_n m R := by
      have hlim : Tendsto (fun x : ℝ => 2 * (x + 1) * Real.exp (-Real.sqrt x * R)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => 2 * (t ^ 2 + 1) * Real.exp (-t * R)) atTop (𝓝 0) := by
          have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
          have h0 : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
          have hc2 := (h2.comp (Tendsto.atTop_mul_const hR0 tendsto_id)).const_mul (2 / R ^ 2)
          have hc0 := (h0.comp (Tendsto.atTop_mul_const hR0 tendsto_id)).const_mul 2
          rw [mul_zero] at hc2 hc0
          have hsum := hc2.add hc0; rw [add_zero] at hsum
          refine hsum.congr fun t => ?_; dsimp only [Function.comp_def, id_eq]
          rw [show -(t * R) = -t * R by ring]; field_simp [hR0.ne']
        refine (h1.comp Real.tendsto_sqrt_atTop).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx; dsimp only [Function.comp_def]; rw [Real.sq_sqrt hx]
      have hev1 := (hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (Iio_mem_nhds one_pos)
      have hev2 := hn_top.eventually (Filter.eventually_ge_atTop 1)
      filter_upwards [hev1, hev2] with m hm hn1
      refine ⟨hn1, ?_⟩
      dsimp only [Function.comp_def] at hm
      have hMn_le : (M_n (nOf m) R : ℝ) ≤ 2 * Real.exp ((nOf m : ℝ) * R) := by
        unfold M_n
        have he1 : (1 : ℝ) ≤ Real.exp ((nOf m : ℝ) * R) := Real.one_le_exp (by positivity)
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp ((nOf m : ℝ) * R))]
      have hdiff_ge : Real.sqrt (m : ℝ) ≤ (m : ℝ) - (nOf m : ℝ) := by
        dsimp only [nOf]
        have hle : Nat.ceil (Real.sqrt (m : ℝ)) ≤ m := by dsimp only [nOf] at hn1; omega
        rw [Nat.cast_sub hle]; linarith [Nat.le_ceil (Real.sqrt (m : ℝ))]
      have hmul := mul_le_mul_of_nonneg_right hm.le (Real.exp_pos ((m : ℝ) * R)).le
      have hno_le : (nOf m : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast (by have := hn_le m; omega : nOf m + 1 ≤ m + 1)
      have hexp_le : Real.exp ((nOf m : ℝ) * R) ≤ Real.exp (-Real.sqrt (m : ℝ) * R) * Real.exp ((m : ℝ) * R) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hprod_le : (M_n (nOf m) R : ℝ) * ((nOf m : ℝ) + 1) ≤ (M_n m R : ℝ) := by
        have h1 : (M_n (nOf m) R : ℝ) * ((nOf m : ℝ) + 1) ≤ 2 * ((m : ℝ) + 1) * Real.exp ((nOf m : ℝ) * R) := by
          nlinarith [Real.exp_pos ((nOf m : ℝ) * R)]
        have h2 : 2 * ((m : ℝ) + 1) * Real.exp ((nOf m : ℝ) * R) ≤ Real.exp ((m : ℝ) * R) := by
          have := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 2 * ((m : ℝ) + 1))
          linarith
        exact le_trans h1 (le_trans h2 (Nat.le_ceil _))
      exact_mod_cast hprod_le
    -- For every ε > 0, there are infinitely many n with L - ε < gP n, so L - ε ≤ limsup gP!
    refine le_of_forall_pos_le_add fun ε hε => ?_
    suffices hfreq_P : ∃ᶠ n : ℕ in atTop, L - ε < gP n by
      have hle : L - ε ≤ E_plus b p R := by
        unfold E_plus
        exact Filter.le_limsup_of_frequently_le (hfreq_P.mono fun _ h => h.le) hbdd_Pn_le
      linarith
    -- Show that for eventually all m, if L < gF m then L - ε < gP (nOf m)
    have hrat_m : Tendsto (fun m : ℕ => (m : ℝ) / (nOf m : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun m : ℕ => (nOf m : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
        have hsq : Tendsto (fun x : ℝ => Real.sqrt x / x) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
          refine h1.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
          have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
          field_simp [(Real.sqrt_pos.mpr hx).ne', hx.ne']; linarith
        have hlo : Tendsto (fun m : ℕ => 1 - Real.sqrt (m : ℝ) / (m : ℝ) - (m : ℝ)⁻¹) atTop (𝓝 1) := by
          have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hsq.comp tendsto_natCast_atTop_atTop) |>.sub
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          simpa using h
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
        · filter_upwards [hev_sz_m] with m ⟨hn1, _⟩
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le hn1 (hn_le m))
          have hle : Nat.ceil (Real.sqrt (m : ℝ)) ≤ m := by dsimp only [nOf] at hn1; omega
          have hceil : (Nat.ceil (Real.sqrt (m : ℝ)) : ℝ) < Real.sqrt (m : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
          dsimp only [nOf]; rw [Nat.cast_sub hle, le_div_iff₀ hm_pos]; field_simp [hm_pos.ne']; linarith
        · filter_upwards [hev_sz_m] with m ⟨hn1, _⟩
          exact (div_le_one (Nat.cast_pos.mpr (lt_of_lt_of_le hn1 (hn_le m)))).mpr (Nat.cast_le.mpr (hn_le m))
      simpa using (hinv.inv₀ one_ne_zero).congr fun m => by rw [inv_div]
    have herr_m : Tendsto (fun m : ℕ =>
        (Real.log 2 + Real.log ((nOf m : ℝ) + 1) + ((m - nOf m : ℕ) : ℝ) * (-Real.log (zParam b))) / (nOf m : ℝ)) atTop (𝓝 0) := by
      have hlog1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
        have hlog_o : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have hcomp := hlog_o.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        have hrat : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
          have h1' := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          rw [add_zero] at h1'
          refine h1'.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n hn; dsimp only [Function.comp_def]; field_simp [(Nat.cast_pos.mpr hn).ne']
        have hp := hcomp.mul hrat; rw [zero_mul] at hp
        refine hp.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        dsimp only [Function.comp_def]; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
      have hinv : Tendsto (fun m : ℕ => (nOf m : ℝ)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hn_top
      have hdiff : Tendsto (fun m : ℕ => ((m - nOf m : ℕ) : ℝ) / (nOf m : ℝ)) atTop (𝓝 0) := by
        have h := hrat_m.sub (tendsto_const_nhds (x := (1 : ℝ))); rw [sub_self] at h
        refine h.congr' ?_
        filter_upwards [hev_sz_m] with m ⟨hn1, _⟩
        rw [Nat.cast_sub (hn_le m)]; field_simp [(Nat.cast_pos.mpr hn1).ne']
      have hcomb := (hinv.const_mul (Real.log 2)).add (hlog1.comp hn_top) |>.add (hdiff.const_mul (-Real.log (zParam b)))
      simp only [mul_zero, add_zero] at hcomb
      refine hcomb.congr fun m => by dsimp only [Function.comp_def]; ring
    have hev_L : ∀ᶠ m : ℕ in atTop, L - ε < ((m : ℝ) / (nOf m : ℝ)) * L -
        (Real.log 2 + Real.log ((nOf m : ℝ) + 1) + ((m - nOf m : ℕ) : ℝ) * (-Real.log (zParam b))) / (nOf m : ℝ) :=
      ((hrat_m.mul_const L).sub herr_m).eventually (Ioi_mem_nhds (by linarith))
    have hfreq_m : ∃ᶠ m : ℕ in atTop, L - ε < gP (nOf m) := by
      refine (hfreq_F.and_eventually (hev_sz_m.and hev_L)).mono fun m ⟨hFm, ⟨hn1, hsz⟩, hLm⟩ => ?_
      have hn_pos : (0 : ℝ) < nOf m := Nat.cast_pos.mpr hn1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le hn1 (hn_le m))
      have hle := P_n_le_puncture_F_min hn1 (hn_le m) hb0 hb1 hp0 hp_le hR0 hsz
      have hFpos : 0 < F_min m (M_n m R) (zParam b) := by
        have h1 := P_n_pos (p := p) hn1 hb0 hb1 hR0
        have hfac : 0 < 2 * ((nOf m : ℝ) + 1) * (zParam b) ^ (-((m - nOf m : ℕ) : ℝ)) := by positivity
        nlinarith
      have hlog := Real.log_le_log (P_n_pos hn1 hb0 hb1 hR0) hle
      rw [Real.log_mul (by positivity) hFpos.ne', Real.log_mul (by positivity) (Real.rpow_pos_of_pos hz0 _).ne',
        Real.log_mul (by norm_num) (by positivity), Real.log_rpow hz0] at hlog
      have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hn_pos.le))
      dsimp only [gF, gP] at hFm ⊢
      have hrew : -(1 / (nOf m : ℝ)) * (Real.log 2 + Real.log ((nOf m : ℝ) + 1) + -((m - nOf m : ℕ) : ℝ) * Real.log (zParam b) +
            Real.log (F_min m (M_n m R) (zParam b))) =
          ((m : ℝ) / (nOf m : ℝ)) * (-(1 / (m : ℝ)) * Real.log (F_min m (M_n m R) (zParam b))) -
            (Real.log 2 + Real.log ((nOf m : ℝ) + 1) + ((m - nOf m : ℕ) : ℝ) * (-Real.log (zParam b))) / (nOf m : ℝ) := by
        field_simp [hn_pos.ne', hm_pos.ne']; ring
      have hmul2 := mul_lt_mul_of_pos_left hFm (div_pos hm_pos hn_pos)
      linarith
    -- Push frequently along nOf m → ∞ to frequently in n
    rw [Filter.frequently_atTop] at hfreq_m ⊢
    intro N
    obtain ⟨M₀, hM₀⟩ := Filter.tendsto_atTop_atTop.mp hn_top N
    obtain ⟨m, hmM₀, hmP⟩ := hfreq_m M₀
    exact ⟨nOf m, hM₀ m hmM₀, hmP⟩
  refine ⟨hF_minus_le, ?_, hF_plus_le, ?_⟩
  · unfold E_minus E_Z_minus
    exact Filter.liminf_le_liminf
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact hseq_Pn_le_PZn n hn)
      hbdd_Pn_ge hbdd_PZn_le.isCoboundedUnder_ge
  · unfold E_plus E_Z_plus
    exact Filter.limsup_le_limsup
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact hseq_Pn_le_PZn n hn)
      hbdd_Pn_ge.isCoboundedUnder_le hbdd_PZn_le

end InfoTheory.PaperProofs.CompoundBscZReliability
