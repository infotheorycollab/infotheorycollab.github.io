import Mathlib
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Core
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Prior
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Degree2Cover
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.NineRules
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.NonlinearCurve

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds

/-! ### Section 3.2: Sub-Plotkin Every-Advantage Exponential Bound (Theorem 1) -/

private lemma ruleQ_nonneg (r : Fin 9) (w : Fin 4 → Bool) : 0 ≤ ruleQ r w :=
  (ruleQ_bounds r w).1

private lemma ruleQ_le_one (r : Fin 9) (w : Fin 4 → Bool) : ruleQ r w ≤ 1 :=
  (ruleQ_bounds r w).2

private lemma ruleWeight_nonneg (r : Fin 9) : 0 ≤ ruleWeight r :=
  (ruleWeight_pos r).le

private lemma ruleWeight_sum : ∑ r : Fin 9, ruleWeight r = 1 :=
  sum_ruleWeight

private lemma sum_piFinset_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (s : ι → Finset α) (f : ι → α → ℝ) :
    ∑ w ∈ Fintype.piFinset s, ∏ i : ι, f i (w i) = ∏ i : ι, ∑ a ∈ s i, f i a := by
  have h1 : ∀ i : ι, ∑ a ∈ s i, f i a = ∑ a : α, if a ∈ s i then f i a else 0 := fun i => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [h1]; rw [Fintype.prod_sum, ← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset s))]
  · apply Finset.sum_congr rfl; intro w hw; apply Finset.prod_congr rfl; intro i _
    rw [if_pos ((Fintype.mem_piFinset.mp hw) i)]
  · intro w _ hw
    have hex : ∃ i : ι, w i ∉ s i := by
      by_contra h; push Not at h; exact hw (Fintype.mem_piFinset.mpr h)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-! #### Part 1: Pointwise Uniform Random Flip Trimming (Step 4) -/

/-- Set of coordinates queried by a deterministic decision tree `t` on input word `Y`. -/
def queriedPath {n : ℕ} : DecisionTree n → (Fin n → Bool) → Finset (Fin n)
  | DecisionTree.leaf _, _ => ∅
  | DecisionTree.query j l r, Y =>
    insert j (if Y j then queriedPath r Y else queriedPath l Y)

lemma card_queriedPath_le_depth {n : ℕ} : ∀ (t : DecisionTree n) (Y : Fin n → Bool),
    (queriedPath t Y).card ≤ t.depth
  | DecisionTree.leaf _, _ => by simp [queriedPath, DecisionTree.depth]
  | DecisionTree.query j l r, Y => by
    simp only [queriedPath, DecisionTree.depth]
    split_ifs
    · have h1 := Finset.card_insert_le j (queriedPath r Y)
      have h2 := card_queriedPath_le_depth r Y
      have h3 : r.depth ≤ max l.depth r.depth := le_max_right _ _
      omega
    · have h1 := Finset.card_insert_le j (queriedPath l Y)
      have h2 := card_queriedPath_le_depth l Y
      have h3 : l.depth ≤ max l.depth r.depth := le_max_left _ _
      omega

lemma eval_eq_of_eq_on_queriedPath {n : ℕ} :
    ∀ (t : DecisionTree n) (Y Y' : Fin n → Bool),
      (∀ j ∈ queriedPath t Y, Y' j = Y j) → t.eval Y' = t.eval Y
  | DecisionTree.leaf b, _, _, _ => rfl
  | DecisionTree.query j l r, Y, Y', h => by
    have hj : Y' j = Y j := h j (by simp [queriedPath])
    simp only [DecisionTree.eval, hj]
    cases hYj : Y j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply eval_eq_of_eq_on_queriedPath l Y Y'
      intro u hu; exact h u (by simp [queriedPath, hYj, hu])
    · simp only [↓reduceIte]
      apply eval_eq_of_eq_on_queriedPath r Y Y'
      intro u hu; exact h u (by simp [queriedPath, hYj, hu])

/-- Word obtained from `Y` by undoing the flips on a subset `U` (restoring `c` on `U`). -/
def trimWord {n : ℕ} (c Y : Fin n → Bool) (U : Finset (Fin n)) (j : Fin n) : Bool :=
  if j ∈ U then c j else Y j

lemma hammingDist_trimWord {n : ℕ} (c Y : Fin n → Bool) (S U : Finset (Fin n))
    (hU : U ⊆ (Finset.univ \ S).filter fun j => Y j ≠ c j) :
    hammingDist c (trimWord c Y U) ≤
      S.card + ((Finset.univ \ S).filter fun j => Y j ≠ c j).card - U.card := by
  set Kset := (Finset.univ \ S).filter fun j => Y j ≠ c j
  have hsub : (Finset.univ.filter fun j : Fin n => c j ≠ trimWord c Y U j) ⊆ S ∪ (Kset \ U) := by
    intro j hj
    have hne := (Finset.mem_filter.mp hj).2
    by_cases hjS : j ∈ S
    · exact Finset.mem_union_left _ hjS
    · apply Finset.mem_union_right
      rw [Finset.mem_sdiff]
      have hjU : j ∉ U := by
        intro hmem; unfold trimWord at hne; rw [if_pos hmem] at hne; exact hne rfl
      refine ⟨?_, hjU⟩
      unfold trimWord at hne; rw [if_neg hjU] at hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩, hne.symm⟩
  unfold hammingDist
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le S (Kset \ U))
  rw [Finset.card_sdiff_of_subset hU] at h1
  have hU_le : U.card ≤ Kset.card := Finset.card_le_card hU
  omega

/-- Counting lemma: among all `r`-element subsets of a `K`-element set `Kset`, at most
    `Q.card * Nat.choose (K - 1) (r - 1)` intersect `Q`. -/
lemma card_powersetCard_inter_le {α : Type*} [DecidableEq α] (Kset Q : Finset α) {r : ℕ} (hr : 1 ≤ r) :
    ((Kset.powersetCard r).filter fun U => ¬ Disjoint Q U).card ≤
      Q.card * Nat.choose (Kset.card - 1) (r - 1) := by
  have hsub : (Kset.powersetCard r).filter (fun U => ¬ Disjoint Q U) ⊆
      Q.biUnion fun j => (Kset.powersetCard r).filter fun U => j ∈ U := by
    intro U hU
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hU ⊢
    rcases Finset.not_disjoint_iff.mp hU.2 with ⟨j, hjQ, hjU⟩
    exact ⟨j, hjQ, hU.1, hjU⟩
  calc ((Kset.powersetCard r).filter fun U => ¬ Disjoint Q U).card
      ≤ (Q.biUnion fun j => (Kset.powersetCard r).filter fun U => j ∈ U).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Q, ((Kset.powersetCard r).filter fun U => j ∈ U).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Q, Nat.choose (Kset.card - 1) (r - 1) := by
        apply Finset.sum_le_sum; intro j _
        by_cases hj : j ∈ Kset
        · -- Bijection with (Kset.erase j).powersetCard (r - 1) via U ↦ U.erase j
          have hbij : ((Kset.powersetCard r).filter fun U => j ∈ U).card ≤
              ((Kset.erase j).powersetCard (r - 1)).card := by
            apply Finset.card_le_card_of_injOn (fun U => U.erase j)
            · intro U hU
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
              refine ⟨Finset.erase_subset_erase j hU.1.1, ?_⟩
              rw [Finset.card_erase_of_mem hU.2, hU.1.2]
            · intro U1 hU1 U2 hU2 heq
              have h1 := (Finset.mem_filter.mp hU1).2
              have h2 := (Finset.mem_filter.mp hU2).2
              dsimp only at heq
              rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
          rw [Finset.card_powersetCard, Finset.card_erase_of_mem hj] at hbij
          exact hbij
        · have hempty : ((Kset.powersetCard r).filter fun U => j ∈ U) = ∅ := by
            ext U; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
            intro hU hjU; exact hj (hU.1 hjU)
          rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    _ = Q.card * Nat.choose (Kset.card - 1) (r - 1) := by simp

/-- **Pointwise Uniform Random Flip Trimming (Step 4)**:
    For any adaptive 3-LDC `(C, D)` with radius `δ` and correctness `s`, any codeword `C x`,
    any corrupted word `Y`, and any masked set `S` with `|S| < ⌊δ n⌋`, letting `K` be the
    number of flips of `Y` relative to `C x` on `S^c`,
    `s - D.successProb i Y (x i) ≤ 3 * max(K + |S| - ⌊δ n⌋, 0) / max(K, 1)`. -/
lemma trim_success_lower {k n : ℕ} (C : (Fin k → Bool) → (Fin n → Bool))
    (D : RandAdaptiveDecoder k n 3) {δ s : ℝ} (hLDC : AdaptiveLDC C D δ s)
    (i : Fin k) (x : Fin k → Bool) (Y : Fin n → Bool) (S : Finset (Fin n))
    (hSlt : S.card < Nat.floor (δ * (n : ℝ))) :
    let K := ((Finset.univ \ S).filter fun j => Y j ≠ C x j).card
    s - D.successProb i Y (x i) ≤
      3 * max ((K + S.card : ℝ) - (Nat.floor (δ * (n : ℝ)) : ℝ)) 0 / max (K : ℝ) 1 := by
  classical
  intro K
  set Kset := (Finset.univ \ S).filter fun j => Y j ≠ C x j
  set M := Nat.floor (δ * (n : ℝ)) - S.card
  have hM_pos : 1 ≤ M := by omega
  have hδn_nn : 0 ≤ δ * (n : ℝ) := by
    by_contra hlt; push Not at hlt
    have hfl : Nat.floor (δ * (n : ℝ)) = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega
  by_cases hK_le : K ≤ M
  · -- No trimming needed: hammingDist (C x) Y ≤ S.card + K ≤ ⌊δ n⌋ ≤ δ n
    have hhd : (hammingDist (C x) Y : ℝ) ≤ δ * (n : ℝ) := by
      have h1 := hammingDist_trimWord (C x) Y S ∅ (Finset.empty_subset _)
      have htrim : trimWord (C x) Y ∅ = Y := by ext j; simp [trimWord]
      rw [htrim, Finset.card_empty, Nat.sub_zero] at h1
      have h2 : S.card + K ≤ Nat.floor (δ * (n : ℝ)) := by omega
      have h3 : (hammingDist (C x) Y : ℝ) ≤ (Nat.floor (δ * (n : ℝ)) : ℝ) := by exact_mod_cast h1.trans h2
      exact h3.trans (Nat.floor_le hδn_nn)
    have hs_le := hLDC i x Y (by rw [hammingDist_comm]; exact hhd)
    have hrhs_nn : 0 ≤ 3 * max ((K + S.card : ℝ) - (Nat.floor (δ * (n : ℝ)) : ℝ)) 0 / max (K : ℝ) 1 := by
      apply div_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (le_trans (by norm_num) (le_max_right _ _))
    linarith
  · push Not at hK_le
    -- Trimming needed: 1 ≤ r := K - M < K
    set r := K - M
    have hr_pos : 1 ≤ r := by omega
    have hr_le_K : r ≤ K := by omega
    have hK_pos : 1 ≤ K := by omega
    set P := Kset.powersetCard r
    have hP_card : P.card = Nat.choose K r := Finset.card_powersetCard r Kset
    have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
      rw [hP_card]; exact_mod_cast Nat.choose_pos hr_le_K
    -- On every U ∈ P, hammingDist (C x) (trimWord (C x) Y U) ≤ ⌊δ n⌋ ≤ δ n, so s ≤ D.successProb
    have havg_ge : s ≤ (∑ U ∈ P, D.successProb i (trimWord (C x) Y U) (x i)) / (P.card : ℝ) := by
      rw [le_div_iff₀ hP_pos]
      calc s * (P.card : ℝ) = ∑ _U ∈ P, s := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ U ∈ P, D.successProb i (trimWord (C x) Y U) (x i) := by
            apply Finset.sum_le_sum; intro U hU
            have hUsub : U ⊆ Kset := (Finset.mem_powersetCard.mp hU).1
            have hUcard : U.card = r := (Finset.mem_powersetCard.mp hU).2
            have h1 := hammingDist_trimWord (C x) Y S U hUsub
            rw [hUcard] at h1
            have h2 : S.card + K - r = Nat.floor (δ * (n : ℝ)) := by omega
            have hhd : (hammingDist (C x) (trimWord (C x) Y U) : ℝ) ≤ δ * (n : ℝ) :=
              le_trans (by exact_mod_cast (by omega : hammingDist (C x) (trimWord (C x) Y U) ≤ Nat.floor (δ * (n : ℝ))))
                (Nat.floor_le hδn_nn)
            exact hLDC i x (trimWord (C x) Y U) (by rw [hammingDist_comm]; exact hhd)
    -- On every deterministic tree t of depth ≤ 3, averaging over U ∈ P shifts eval by at most 3 * r / K
    have htree_avg : ∀ (t : DecisionTree n), t.depth ≤ 3 →
        (∑ U ∈ P, (if t.eval (trimWord (C x) Y U) = x i then (1 : ℝ) else 0)) / (P.card : ℝ) ≤
        (if t.eval Y = x i then (1 : ℝ) else 0) + 3 * (r : ℝ) / (K : ℝ) := by
      intro t ht
      set Q := queriedPath t Y
      have hQ3 : Q.card ≤ 3 := (card_queriedPath_le_depth t Y).trans ht
      have hpt : ∀ U ∈ P, (if t.eval (trimWord (C x) Y U) = x i then (1 : ℝ) else 0) ≤
          (if t.eval Y = x i then (1 : ℝ) else 0) + (if ¬ Disjoint Q U then (1 : ℝ) else 0) := by
        intro U _
        by_cases hdisj : Disjoint Q U
        · have heq : t.eval (trimWord (C x) Y U) = t.eval Y := by
            apply eval_eq_of_eq_on_queriedPath; intro j hj
            unfold trimWord; rw [if_neg (Finset.disjoint_left.mp hdisj hj)]
          rw [heq]; simp [hdisj]
        · rw [if_pos hdisj]; split_ifs <;> norm_num
      have hsum_le : ∑ U ∈ P, (if t.eval (trimWord (C x) Y U) = x i then (1 : ℝ) else 0) ≤
          (P.card : ℝ) * (if t.eval Y = x i then (1 : ℝ) else 0) +
          ((P.filter fun U => ¬ Disjoint Q U).card : ℝ) := by
        calc _ ≤ ∑ U ∈ P, ((if t.eval Y = x i then (1 : ℝ) else 0) + (if ¬ Disjoint Q U then (1 : ℝ) else 0)) :=
              Finset.sum_le_sum hpt
          _ = (P.card : ℝ) * (if t.eval Y = x i then (1 : ℝ) else 0) +
              ((P.filter fun U => ¬ Disjoint Q U).card : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole]
      have hbad_le : ((P.filter fun U => ¬ Disjoint Q U).card : ℝ) / (P.card : ℝ) ≤ 3 * (r : ℝ) / (K : ℝ) := by
        have hcnt := card_powersetCard_inter_le Kset Q hr_pos
        have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
        rw [div_le_div_iff₀ hP_pos hK_posR, hP_card]
        -- Binomial identity: K * choose (K - 1) (r - 1) = r * choose K r
        have hbin : K * Nat.choose (K - 1) (r - 1) = r * Nat.choose K r := by
          have h1 := Nat.add_one_mul_choose_eq (K - 1) (r - 1)
          have hKeq : K - 1 + 1 = K := by omega
          have hreq : r - 1 + 1 = r := by omega
          rw [hKeq, hreq] at h1
          linarith
        have hbinR : (K : ℝ) * (Nat.choose (K - 1) (r - 1) : ℝ) = (r : ℝ) * (Nat.choose K r : ℝ) := by
          exact_mod_cast hbin
        have hcntR : ((P.filter fun U => ¬ Disjoint Q U).card : ℝ) ≤
            (Q.card : ℝ) * (Nat.choose (K - 1) (r - 1) : ℝ) := by exact_mod_cast hcnt
        have hQ3R : (Q.card : ℝ) ≤ 3 := by exact_mod_cast hQ3
        calc ((P.filter fun U => ¬ Disjoint Q U).card : ℝ) * (K : ℝ)
            ≤ (Q.card : ℝ) * (Nat.choose (K - 1) (r - 1) : ℝ) * (K : ℝ) :=
              mul_le_mul_of_nonneg_right hcntR hK_posR.le
          _ = (Q.card : ℝ) * ((K : ℝ) * (Nat.choose (K - 1) (r - 1) : ℝ)) := by ring
          _ = (Q.card : ℝ) * ((r : ℝ) * (Nat.choose K r : ℝ)) := by rw [hbinR]
          _ ≤ 3 * ((r : ℝ) * (Nat.choose K r : ℝ)) := by
              apply mul_le_mul_of_nonneg_right hQ3R; positivity
          _ = 3 * (r : ℝ) * (Nat.choose K r : ℝ) := by ring
      calc (∑ U ∈ P, (if t.eval (trimWord (C x) Y U) = x i then (1 : ℝ) else 0)) / (P.card : ℝ)
          ≤ ((P.card : ℝ) * (if t.eval Y = x i then (1 : ℝ) else 0) +
              ((P.filter fun U => ¬ Disjoint Q U).card : ℝ)) / (P.card : ℝ) :=
            div_le_div_of_nonneg_right hsum_le hP_pos.le
        _ = (if t.eval Y = x i then (1 : ℝ) else 0) +
              ((P.filter fun U => ¬ Disjoint Q U).card : ℝ) / (P.card : ℝ) := by
            rw [add_div, mul_div_cancel_left₀ _ hP_pos.ne']
        _ ≤ (if t.eval Y = x i then (1 : ℝ) else 0) + 3 * (r : ℝ) / (K : ℝ) := by linarith
    -- Average htree_avg over D's internal randomness ω
    have hD_avg : (∑ U ∈ P, D.successProb i (trimWord (C x) Y U) (x i)) / (P.card : ℝ) ≤
        D.successProb i Y (x i) + 3 * (r : ℝ) / (K : ℝ) := by
      unfold RandAdaptiveDecoder.successProb
      rw [Finset.sum_comm, Finset.sum_div]
      calc ∑ ω : D.Ω, (∑ U ∈ P, D.weight i ω * (if (D.tree i ω).eval (trimWord (C x) Y U) = x i then 1 else 0)) / (P.card : ℝ)
          = ∑ ω : D.Ω, D.weight i ω *
              ((∑ U ∈ P, (if (D.tree i ω).eval (trimWord (C x) Y U) = x i then (1 : ℝ) else 0)) / (P.card : ℝ)) := by
            apply Finset.sum_congr rfl; intro ω _; rw [← Finset.mul_sum, mul_div_assoc]
        _ ≤ ∑ ω : D.Ω, D.weight i ω *
              ((if (D.tree i ω).eval Y = x i then (1 : ℝ) else 0) + 3 * (r : ℝ) / (K : ℝ)) := by
            apply Finset.sum_le_sum; intro ω _
            exact mul_le_mul_of_nonneg_left (htree_avg (D.tree i ω) (D.depth_le i ω)) (D.weight_nonneg i ω)
        _ = (∑ ω : D.Ω, D.weight i ω * (if (D.tree i ω).eval Y = x i then 1 else 0)) + 3 * (r : ℝ) / (K : ℝ) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, D.weight_sum i, one_mul]
    have hmaxK : max (K : ℝ) 1 = (K : ℝ) := max_eq_left (by exact_mod_cast hK_pos)
    have hr_cast : (r : ℝ) = (K + S.card : ℝ) - (Nat.floor (δ * (n : ℝ)) : ℝ) := by
      have : r + Nat.floor (δ * (n : ℝ)) = K + S.card := by omega
      have hR : (r : ℝ) + (Nat.floor (δ * (n : ℝ)) : ℝ) = (K : ℝ) + (S.card : ℝ) := by exact_mod_cast this
      linarith
    have hmaxr : max ((K + S.card : ℝ) - (Nat.floor (δ * (n : ℝ)) : ℝ)) 0 = (r : ℝ) := by
      rw [← hr_cast]; exact max_eq_left (Nat.cast_nonneg r)
    rw [hmaxK, hmaxr]; linarith

/-! #### Part 2: Four-Message Nine-Rule Adversary & Pre-Trimming Decoding Bound (Step 2) -/

/-- Flip probability at coordinate `j` under rule `r : Fin 9` given true message `x` and
    3 auxiliary messages `aux : Fin 3 → (Fin k → Bool)` (`0` on `S`, `ruleQ r` on `S^c`). -/
noncomputable def ruleFlipProb {k n : ℕ} (F : (Fin k → Bool) → (Fin n → Bool))
    (S : Finset (Fin n)) (r : Fin 9) (x : Fin k → Bool) (aux : Fin 3 → (Fin k → Bool)) (j : Fin n) : ℝ :=
  if j ∈ S then 0
  else ruleQ r ![F x j, F (aux 0) j, F (aux 1) j, F (aux 2) j]

lemma ruleFlipProb_bounds {k n : ℕ} (F : (Fin k → Bool) → (Fin n → Bool))
    (S : Finset (Fin n)) (r : Fin 9) (x : Fin k → Bool) (aux : Fin 3 → (Fin k → Bool)) (j : Fin n) :
    0 ≤ ruleFlipProb F S r x aux j ∧ ruleFlipProb F S r x aux j ≤ 1 := by
  unfold ruleFlipProb; split_ifs
  · exact ⟨le_refl 0, by norm_num⟩
  · exact ⟨ruleQ_nonneg r _, ruleQ_le_one r _⟩

/-- Slice `A_s(x)` for auxiliary copy `ℓ ∈ {0, 1, 2}` under rule `r`:
    `A` filtered to messages whose `i`-th bit has sign `ruleSign r (ℓ.succ) * bitSign (x i)`. -/
def ruleAuxSlice {k : ℕ} (A : Finset (Fin k → Bool)) (i : Fin k) (r : Fin 9)
    (x : Fin k → Bool) (ℓ : Fin 3) : Finset (Fin k → Bool) :=
  A.filter fun y => if ruleSign r ℓ.succ = 1 then y i = x i else y i ≠ x i

/-- Expectation operator for a single rule `r : Fin 9` of the nine-rule adversary. -/
noncomputable def ruleExpOver {k n : ℕ} (F : (Fin k → Bool) → (Fin n → Bool))
    (A : Finset (Fin k → Bool)) (i : Fin k) (S : Finset (Fin n)) (r : Fin 9)
    (g : (Fin k → Bool) → (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x ∈ A,
    (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
      ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B * g x B) /
    (∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ))) / (A.card : ℝ)

/-- Mixture expectation operator over the 9 rules weighted by `ruleWeight r`. -/
noncomputable def mixExpOver {k n : ℕ} (F : (Fin k → Bool) → (Fin n → Bool))
    (A : Finset (Fin k → Bool)) (i : Fin k) (S : Finset (Fin n))
    (g : (Fin k → Bool) → (Fin n → Bool) → ℝ) : ℝ :=
  ∑ r : Fin 9, ruleWeight r * ruleExpOver F A i S r g

/-- Helper: 4-factor product perturbation bound `|∏ a_ℓ - ∏ b_ℓ| ≤ ∑ |a_ℓ - b_ℓ|` when `|a_ℓ|, |b_ℓ| ≤ 1`. -/
lemma prod4_diff_le (a b : Fin 4 → ℝ) (ha : ∀ ℓ, |a ℓ| ≤ 1) (hb : ∀ ℓ, |b ℓ| ≤ 1) :
    |∏ ℓ : Fin 4, a ℓ - ∏ ℓ : Fin 4, b ℓ| ≤ ∑ ℓ : Fin 4, |a ℓ - b ℓ| := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.sum_univ_four]
  have htel : a 0 * a 1 * a 2 * a 3 - b 0 * b 1 * b 2 * b 3 =
      (a 0 - b 0) * a 1 * a 2 * a 3 + b 0 * (a 1 - b 1) * a 2 * a 3 +
      b 0 * b 1 * (a 2 - b 2) * a 3 + b 0 * b 1 * b 2 * (a 3 - b 3) := by ring
  rw [htel]
  have habs_mul1 : ∀ x y : ℝ, |y| ≤ 1 → |x * y| ≤ |x| := fun x y hy => by
    rw [abs_mul]; nlinarith [abs_nonneg x]
  have habs_mul2 : ∀ x y : ℝ, |x| ≤ 1 → |x * y| ≤ |y| := fun x y hx => by
    rw [abs_mul]; nlinarith [abs_nonneg y]
  have h1 : |(a 0 - b 0) * a 1 * a 2 * a 3| ≤ |a 0 - b 0| :=
    (habs_mul1 _ _ (ha 3)).trans ((habs_mul1 _ _ (ha 2)).trans (habs_mul1 _ _ (ha 1)))
  have h2 : |b 0 * (a 1 - b 1) * a 2 * a 3| ≤ |a 1 - b 1| :=
    (habs_mul1 _ _ (ha 3)).trans ((habs_mul1 _ _ (ha 2)).trans (habs_mul2 _ _ (hb 0)))
  have h3 : |b 0 * b 1 * (a 2 - b 2) * a 3| ≤ |a 2 - b 2| := by
    have hbb : |b 0 * b 1| ≤ 1 := (habs_mul1 _ _ (hb 1)).trans (hb 0)
    exact (habs_mul1 _ _ (ha 3)).trans (habs_mul2 _ _ hbb)
  have h4 : |b 0 * b 1 * b 2 * (a 3 - b 3)| ≤ |a 3 - b 3| := by
    have hbbb : |b 0 * b 1 * b 2| ≤ 1 := (habs_mul1 _ _ (hb 2)).trans ((habs_mul1 _ _ (hb 1)).trans (hb 0))
    exact habs_mul2 _ _ hbbb
  have ht1 := abs_add_le ((a 0 - b 0) * a 1 * a 2 * a 3 + b 0 * (a 1 - b 1) * a 2 * a 3 +
    b 0 * b 1 * (a 2 - b 2) * a 3) (b 0 * b 1 * b 2 * (a 3 - b 3))
  have ht2 := abs_add_le ((a 0 - b 0) * a 1 * a 2 * a 3 + b 0 * (a 1 - b 1) * a 2 * a 3)
    (b 0 * b 1 * (a 2 - b 2) * a 3)
  have ht3 := abs_add_le ((a 0 - b 0) * a 1 * a 2 * a 3) (b 0 * (a 1 - b 1) * a 2 * a 3)
  linarith

set_option maxHeartbeats 1200000 in
/-- **Step 2 (Pre-Trimming Decoding Bound)**:
    Under the nine-rule mixture adversary, if `|E_A[Z]| ≤ h0` and `|E_A[Z F_U]| ≤ h0` for all
    nonempty `U ⊆ S^c` with `|U| ≤ 2` (`h0 ≤ 1/100`), then for every randomized adaptive 3-query
    decoder `D`, `mixExpOver F A i S (D.successProb i (unanCorruptWord F S x B) (x i)) ≤ 1/2 + 452 h0`. -/
lemma subplotkin_pretrim_bound {k n : ℕ}
    (F : (Fin k → Bool) → (Fin n → Bool)) (D : RandAdaptiveDecoder k n 3)
    (A : Finset (Fin k → Bool)) (hA : A.Nonempty)
    (i : Fin k) (S : Finset (Fin n))
    {h0 : ℝ} (hh0 : 0 < h0) (hh0_le : h0 ≤ 1 / 100)
    (hZ : |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ h0)
    (hno_corr : ∀ U : Finset (Fin n), 1 ≤ U.card → U.card ≤ 2 → Disjoint U S →
      |(∑ x ∈ A, bitSign (x i) * ∏ j ∈ U, bitSign (F x j)) / (A.card : ℝ)| ≤ h0) :
    mixExpOver F A i S (fun x B => D.successProb i (unanCorruptWord F S x B) (x i)) ≤
      1 / 2 + 452 * h0 := by
  classical
  have hcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  obtain ⟨hAp_ne, hAm_ne, hmom⟩ := cond_slice_nonempty_and_moments F A hA i hh0 (by linarith) hZ
  let Ap := A.filter fun x => x i = false
  let Am := A.filter fun x => x i = true
  have hAp_pos : (0 : ℝ) < (Ap.card : ℝ) := Nat.cast_pos.mpr hAp_ne.card_pos
  have hAm_pos : (0 : ℝ) < (Am.card : ℝ) := Nat.cast_pos.mpr hAm_ne.card_pos
  have hpart : A = Ap ∪ Am := by
    ext x; simp only [Ap, Am, Finset.mem_union, Finset.mem_filter]; cases x i <;> simp
  have hdisj : Disjoint Ap Am := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
  -- Identify ruleAuxSlice A i r x ℓ with Ap or Am
  let sliceOf (z : Bool) : Finset (Fin k → Bool) := if z then Am else Ap
  have hslice_pos : ∀ z : Bool, (0 : ℝ) < ((sliceOf z).card : ℝ) := by
    intro z; cases z <;> simp [sliceOf, hAp_pos, hAm_pos]
  have haux_eq : ∀ (r : Fin 9) (x : Fin k → Bool) (ℓ : Fin 3),
      ruleAuxSlice A i r x ℓ = sliceOf (if ruleSign r ℓ.succ = 1 then x i else !x i) := by
    intro r x ℓ; ext y
    simp only [ruleAuxSlice, sliceOf, Ap, Am, Finset.mem_filter]
    by_cases hs : ruleSign r ℓ.succ = 1
    · simp only [hs, ↓reduceIte]; cases hxi : x i <;> cases hyi : y i <;> simp [hxi, hyi]
    · simp only [hs, ↓reduceIte]; cases hxi : x i <;> cases hyi : y i <;> simp [hxi, hyi]
  -- Package the mixture as a single weighted finite space α = Fin 9 × (Fin k → Bool) × (Fin 3 → Fin k → Bool) × (Fin n → Bool)
  let α := Fin 9 × (Fin k → Bool) × (Fin 3 → (Fin k → Bool)) × (Fin n → Bool)
  let w (p : α) : ℝ :=
    let r := p.1; let x := p.2.1; let aux := p.2.2.1; let B := p.2.2.2
    if x ∈ A ∧ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ) then
      ruleWeight r * flipWeight (ruleFlipProb F S r x aux) B /
        ((∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ)) * (A.card : ℝ))
    else 0
  have hw_sum_g : ∀ g : (Fin k → Bool) → (Fin n → Bool) → ℝ,
      ∑ p : α, w p * g p.2.1 p.2.2.2 = mixExpOver F A i S g := by
    intro g
    rw [Fintype.sum_prod_type]
    unfold mixExpOver ruleExpOver
    apply Finset.sum_congr rfl; intro r _
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · apply Finset.sum_congr rfl; intro x hx
      rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      rw [← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ)))]
      · rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro aux haux
        rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
        apply Finset.sum_congr rfl; intro B _
        simp only [w, hx, haux, and_self, ↓reduceIte]; ring
      · intro aux _ haux; apply Finset.sum_eq_zero; intro B _
        simp only [w, haux, and_false, ↓reduceIte, zero_mul]
    · intro x _ hx; apply Finset.sum_eq_zero; intro aux _; apply Finset.sum_eq_zero; intro B _
      simp only [w, hx, false_and, ↓reduceIte, zero_mul]
  have hw_sum1 : ∑ p : α, w p = 1 := by
    have h := hw_sum_g (fun _ _ => 1)
    simp only [mul_one] at h; rw [h]; unfold mixExpOver ruleExpOver
    have h1 : ∀ r : Fin 9,
        (∑ x ∈ A, (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
          ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B * 1) /
          ∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ)) / (A.card : ℝ) = 1 := by
      intro r
      have hin : ∀ x ∈ A,
          (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
            ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B * 1) /
            ∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ) = 1 := by
        intro x _
        simp_rw [mul_one, sum_flipWeight, Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul, mul_one, Nat.cast_prod]
        apply div_self; apply Finset.prod_ne_zero_iff.mpr; intro ℓ _
        rw [haux_eq]; exact (hslice_pos _).ne'
      rw [Finset.sum_congr rfl hin, Finset.sum_const, nsmul_eq_mul, mul_one, div_self hcard.ne']
    simp_rw [h1, mul_one]; exact ruleWeight_sum
  have hw_Z : ∑ p : α, w p * bitSign (p.2.1 i) = (∑ x ∈ A, bitSign (x i)) / (A.card : ℝ) := by
    have h := hw_sum_g (fun x _ => bitSign (x i))
    rw [h]; unfold mixExpOver ruleExpOver
    have h1 : ∀ r : Fin 9,
        (∑ x ∈ A, (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
          ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B * bitSign (x i)) /
          ∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ)) / (A.card : ℝ) =
        (∑ x ∈ A, bitSign (x i)) / (A.card : ℝ) := by
      intro r; congr 1; apply Finset.sum_congr rfl; intro x _
      have hB1 : ∀ aux : Fin 3 → (Fin k → Bool),
          ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B * bitSign (x i) = bitSign (x i) := fun aux => by
        rw [← Finset.sum_mul, sum_flipWeight, one_mul]
      simp_rw [hB1]
      rw [Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul, Nat.cast_prod]
      apply mul_div_cancel_left₀; apply Finset.prod_ne_zero_iff.mpr; intro ℓ _
      rw [haux_eq]; exact (hslice_pos _).ne'
    simp_rw [h1, ← Finset.sum_mul, ruleWeight_sum, one_mul]
  -- Empirical conditional moments μ_{U, z} on sliceOf z, fair moments m_U^fair, and half-diff t_U
  let empMom (U : Finset (Fin n)) (z : Bool) : ℝ :=
    (∑ x ∈ sliceOf z, ∏ j ∈ U, bitSign (F x j)) / ((sliceOf z).card : ℝ)
  let fairMom (U : Finset (Fin n)) : ℝ := (empMom U false + empMom U true) / 2
  have hemp_le1 : ∀ U z, |empMom U z| ≤ 1 := by
    intro U z
    simp only [empMom, abs_div, abs_of_pos (hslice_pos z), div_le_one (hslice_pos z)]
    calc |∑ x ∈ sliceOf z, ∏ j ∈ U, bitSign (F x j)|
        ≤ ∑ x ∈ sliceOf z, |∏ j ∈ U, bitSign (F x j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ((sliceOf z).card : ℝ) := by
          have h1 : ∀ x ∈ sliceOf z, |∏ j ∈ U, bitSign (F x j)| = 1 := fun x _ => by
            rw [Finset.abs_prod]
            have h2 : ∀ j ∈ U, |bitSign (F x j)| = 1 := fun j _ => by cases F x j <;> simp [bitSign]
            rw [Finset.prod_congr rfl h2, Finset.prod_const_one]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfair_le1 : ∀ U, |fairMom U| ≤ 1 := fun U => by
    simp only [fairMom, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (empMom U false) (empMom U true), hemp_le1 U false, hemp_le1 U true]
  have hemp_empty : ∀ z, empMom ∅ z = 1 := fun z => by
    simp only [empMom, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one, div_self (hslice_pos z).ne']
  -- For 1 ≤ |U| ≤ 2, U ⊆ S^c: |empMom U z - fairMom U| ≤ 2 h0!
  have hemp_close : ∀ (U : Finset (Fin n)), 1 ≤ U.card → U.card ≤ 2 → Disjoint U S → ∀ z : Bool,
      |empMom U z - fairMom U| ≤ 2 * h0 := by
    intro U hU1 hU2 hUdisj z
    -- Since E_A[Z F_U] = t_U + β * fairMom U where β = E_A[Z] and t_U = (empMom U false - empMom U true)/2
    set β := (∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)
    set tU := (empMom U false - empMom U true) / 2
    have hE_eq : (∑ x ∈ A, bitSign (x i) * ∏ j ∈ U, bitSign (F x j)) / (A.card : ℝ) =
        tU + β * fairMom U := by
      have hpp_pm_sum : (Ap.card : ℝ) + (Am.card : ℝ) = (A.card : ℝ) := by
        exact_mod_cast (by rw [hpart, Finset.card_union_of_disjoint hdisj] : Ap.card + Am.card = A.card)
      have hpp_pm_diff : (Ap.card : ℝ) - (Am.card : ℝ) = β * (A.card : ℝ) := by
        have hsumZ : ∑ x ∈ A, bitSign (x i) = (Ap.card : ℝ) - (Am.card : ℝ) := by
          rw [hpart, Finset.sum_union hdisj]
          have hp : ∑ x ∈ Ap, bitSign (x i) = (Ap.card : ℝ) := by
            have h1 : ∀ x ∈ Ap, bitSign (x i) = 1 := fun x hx => by simp [(Finset.mem_filter.mp hx).2, bitSign]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hm : ∑ x ∈ Am, bitSign (x i) = -(Am.card : ℝ) := by
            have h1 : ∀ x ∈ Am, bitSign (x i) = -1 := fun x hx => by simp [(Finset.mem_filter.mp hx).2, bitSign]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
          rw [hp, hm]; ring
        simp only [β, hsumZ, div_mul_cancel₀ _ hcard.ne']
      have hAp_c : (Ap.card : ℝ) = (1 + β) / 2 * (A.card : ℝ) := by linarith
      have hAm_c : (Am.card : ℝ) = (1 - β) / 2 * (A.card : ℝ) := by linarith
      rw [show ∑ x ∈ A, bitSign (x i) * ∏ j ∈ U, bitSign (F x j) =
          ∑ x ∈ Ap ∪ Am, bitSign (x i) * ∏ j ∈ U, bitSign (F x j) by rw [hpart],
        Finset.sum_union hdisj, add_div]
      have hp : ∑ x ∈ Ap, bitSign (x i) * ∏ j ∈ U, bitSign (F x j) = (Ap.card : ℝ) * empMom U false := by
        have h1 : ∀ x ∈ Ap, bitSign (x i) * ∏ j ∈ U, bitSign (F x j) = ∏ j ∈ U, bitSign (F x j) :=
          fun x hx => by simp [(Finset.mem_filter.mp hx).2, bitSign]
        rw [Finset.sum_congr rfl h1]; simp only [empMom, sliceOf, Bool.false_eq_true, ↓reduceIte]
        exact (mul_div_cancel₀ _ hAp_pos.ne').symm
      have hm : ∑ x ∈ Am, bitSign (x i) * ∏ j ∈ U, bitSign (F x j) = -(Am.card : ℝ) * empMom U true := by
        have h1 : ∀ x ∈ Am, bitSign (x i) * ∏ j ∈ U, bitSign (F x j) = -(∏ j ∈ U, bitSign (F x j)) :=
          fun x hx => by simp [(Finset.mem_filter.mp hx).2, bitSign]
        rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib]; simp only [empMom, sliceOf, ↓reduceIte]
        rw [neg_mul, mul_div_cancel₀ _ hAm_pos.ne']
      rw [hp, hm, hAp_c, hAm_c]
      have h1 : (1 + β) / 2 * (A.card : ℝ) * empMom U false / (A.card : ℝ) = (1 + β) / 2 * empMom U false := by
        rw [mul_right_comm, mul_div_cancel_right₀ _ hcard.ne']
      have h2 : -((1 - β) / 2 * (A.card : ℝ)) * empMom U true / (A.card : ℝ) = -((1 - β) / 2 * empMom U true) := by
        rw [neg_mul, neg_div, mul_right_comm, mul_div_cancel_right₀ _ hcard.ne']
      rw [h1, h2]; dsimp only [tU, fairMom]; ring
    have htU_le : |tU| ≤ 2 * h0 := by
      have hnc := hno_corr U hU1 hU2 hUdisj
      rw [hE_eq] at hnc
      have hβf : |β * fairMom U| ≤ h0 := by
        rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_left (hfair_le1 U) (abs_nonneg _)) (by linarith [hZ])
      have htri := abs_sub_le (tU + β * fairMom U) 0 (β * fairMom U)
      simp only [sub_zero] at htri
      have heq : tU = (tU + β * fairMom U) - β * fairMom U := by ring
      rw [heq]; linarith [abs_sub (tU + β * fairMom U) (β * fairMom U)]
    cases z
    · have : empMom U false - fairMom U = tU := by simp only [tU, fairMom]; ring
      rwa [this]
    · have : empMom U true - fairMom U = -tU := by simp only [tU, fairMom]; ring
      rwa [this, abs_neg]
  -- For any nonempty T ⊆ S^c with |T| ≤ 3, bound |mixExpOver (Z Y_T)| ≤ 129 h0!
  have hcorr_T : ∀ (T : Finset (Fin n)), 1 ≤ T.card → T.card ≤ 3 → Disjoint T S →
      |mixExpOver F A i S (fun x B => bitSign (x i) * ∏ j ∈ T, bitSign (unanCorruptWord F S x B j))| ≤
      129 * h0 := by
    intro T hT1 hT3 hTdisj
    -- Express ruleExpOver for each r as pp * E(r, false) - pm * E(r, true)
    let pp : ℝ := (Ap.card : ℝ) / (A.card : ℝ)
    let pm : ℝ := (Am.card : ℝ) / (A.card : ℝ)
    have hpp_pm_sum : pp + pm = 1 := by
      simp only [pp, pm, ← add_div]
      have : (Ap.card : ℝ) + (Am.card : ℝ) = (A.card : ℝ) := by
        exact_mod_cast (by rw [hpart, Finset.card_union_of_disjoint hdisj] : Ap.card + Am.card = A.card)
      rw [this, div_self hcard.ne']
    have hpp_pm_diff : |pp - pm| ≤ h0 := by
      have hZeq : (∑ x ∈ A, bitSign (x i)) / (A.card : ℝ) = pp - pm := by
        rw [show ∑ x ∈ A, bitSign (x i) = ∑ x ∈ Ap ∪ Am, bitSign (x i) by rw [hpart],
          Finset.sum_union hdisj, add_div]
        have hp : ∑ x ∈ Ap, bitSign (x i) = (Ap.card : ℝ) := by
          have h1 : ∀ x ∈ Ap, bitSign (x i) = 1 := fun x hx => by simp [(Finset.mem_filter.mp hx).2, bitSign]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hm : ∑ x ∈ Am, bitSign (x i) = -(Am.card : ℝ) := by
          have h1 : ∀ x ∈ Am, bitSign (x i) = -1 := fun x hx => by simp [(Finset.mem_filter.mp hx).2, bitSign]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hp, hm, neg_div]; simp [pp, pm]; ring
      rwa [← hZeq]
    -- Conditional expectation E_T(r, z) = E[∏_{j ∈ T} Y_j | Z = z, r]
    let ET (r : Fin 9) (z : Bool) : ℝ :=
      ∑ f : T → Finset (Fin 4),
        (∏ j : T, ruleWalsh r (f j)) *
        ∏ ℓ : Fin 4, empMom (T.filter fun j => if hj : j ∈ T then ℓ ∈ f ⟨j, hj⟩ else False)
          (if ruleSign r ℓ = 1 then z else !z)
    have hET_avg : ∀ (r : Fin 9) (z : Bool), ET r z =
        (∑ x ∈ sliceOf z,
          (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => sliceOf (if ruleSign r ℓ.succ = 1 then z else !z)),
            ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B *
              ∏ j ∈ T, bitSign (unanCorruptWord F S x B j)) /
          (∏ ℓ : Fin 3, ((sliceOf (if ruleSign r ℓ.succ = 1 then z else !z)).card : ℝ))) /
        ((sliceOf z).card : ℝ) := by
      intro r z
      have hB : ∀ (x : Fin k → Bool) (aux : Fin 3 → (Fin k → Bool)),
          ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B *
            ∏ j ∈ T, bitSign (unanCorruptWord F S x B j) =
          ∑ f : T → Finset (Fin 4),
            (∏ j : T, ruleWalsh r (f j)) *
            (∏ j ∈ T.filter (fun j => if hj : j ∈ T then (0 : Fin 4) ∈ f ⟨j, hj⟩ else False), bitSign (F x j)) *
            ∏ ℓ : Fin 3,
              ∏ j ∈ T.filter (fun j => if hj : j ∈ T then ℓ.succ ∈ f ⟨j, hj⟩ else False), bitSign (F (aux ℓ) j) := by
        intro x aux
        have hsub : ∀ B : Fin n → Bool,
            ∏ j ∈ T, bitSign (unanCorruptWord F S x B j) =
            ∏ j ∈ T, (if B j then -bitSign (F x j) else bitSign (F x j)) := by
          intro B; apply Finset.prod_congr rfl; intro j hj
          have hjS : j ∉ S := Finset.disjoint_left.mp hTdisj hj
          unfold unanCorruptWord; rw [if_neg hjS]
          cases F x j <;> cases B j <;> simp [bitSign]
        simp_rw [hsub]
        rw [sum_flipWeight_mul_prod (ruleFlipProb F S r x aux) T (fun j b => if b then -bitSign (F x j) else bitSign (F x j))]
        simp only [↓reduceIte, Bool.false_eq_true]
        have hwalsh : ∀ j ∈ T,
            ruleFlipProb F S r x aux j * -bitSign (F x j) + (1 - ruleFlipProb F S r x aux j) * bitSign (F x j) =
            ∑ U : Finset (Fin 4), ruleWalsh r U *
              ∏ ℓ ∈ U, bitSign ((![F x j, F (aux 0) j, F (aux 1) j, F (aux 2) j] : Fin 4 → Bool) ℓ) := by
          intro j hj
          have hjS : j ∉ S := Finset.disjoint_left.mp hTdisj hj
          unfold ruleFlipProb; rw [if_neg hjS]
          have h1 : ruleQ r ![F x j, F (aux 0) j, F (aux 1) j, F (aux 2) j] * -bitSign (F x j) +
              (1 - ruleQ r ![F x j, F (aux 0) j, F (aux 1) j, F (aux 2) j]) * bitSign (F x j) =
              bitSign ((![F x j, F (aux 0) j, F (aux 1) j, F (aux 2) j] : Fin 4 → Bool) 0) *
              (1 - 2 * ruleQ r ![F x j, F (aux 0) j, F (aux 1) j, F (aux 2) j]) := by simp; ring
          rw [h1]
          exact ruleWalsh_expansion r ![F x j, F (aux 0) j, F (aux 1) j, F (aux 2) j]
        rw [Finset.prod_congr rfl hwalsh]
        rw [← Finset.prod_coe_sort T, Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro f _
        rw [Finset.prod_mul_distrib, mul_assoc]; congr 1
        have hreg : ∏ j : T, ∏ ℓ ∈ f j, bitSign ((![F x j.1, F (aux 0) j.1, F (aux 1) j.1, F (aux 2) j.1] : Fin 4 → Bool) ℓ) =
            ∏ ℓ : Fin 4, ∏ j ∈ T.filter (fun j => if hj : j ∈ T then ℓ ∈ f ⟨j, hj⟩ else False),
              bitSign ((![F x j, F (aux 0) j, F (aux 1) j, F (aux 2) j] : Fin 4 → Bool) ℓ) := by
          have hite : ∀ j : T,
              ∏ ℓ ∈ f j, bitSign ((![F x j.1, F (aux 0) j.1, F (aux 1) j.1, F (aux 2) j.1] : Fin 4 → Bool) ℓ) =
              ∏ ℓ : Fin 4, if ℓ ∈ f j then bitSign ((![F x j.1, F (aux 0) j.1, F (aux 1) j.1, F (aux 2) j.1] : Fin 4 → Bool) ℓ) else 1 := by
            intro j; rw [Finset.prod_ite_mem, Finset.univ_inter]
          simp_rw [hite]; rw [Finset.prod_comm]
          apply Finset.prod_congr rfl; intro ℓ _
          rw [Finset.prod_filter, ← Finset.prod_coe_sort T]
          apply Finset.prod_congr rfl; intro j _
          simp [j.2]
        rw [hreg, Fin.prod_univ_succ]; rfl
      simp_rw [hB]
      have hswap1 : ∀ x : Fin k → Bool,
          ∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => sliceOf (if ruleSign r ℓ.succ = 1 then z else !z)),
            ∑ f : T → Finset (Fin 4),
              (∏ j : T, ruleWalsh r (f j)) *
              (∏ j ∈ T.filter (fun j => if hj : j ∈ T then (0 : Fin 4) ∈ f ⟨j, hj⟩ else False), bitSign (F x j)) *
              ∏ ℓ : Fin 3,
                ∏ j ∈ T.filter (fun j => if hj : j ∈ T then ℓ.succ ∈ f ⟨j, hj⟩ else False), bitSign (F (aux ℓ) j) =
          ∑ f : T → Finset (Fin 4),
            ∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => sliceOf (if ruleSign r ℓ.succ = 1 then z else !z)),
              (∏ j : T, ruleWalsh r (f j)) *
              (∏ j ∈ T.filter (fun j => if hj : j ∈ T then (0 : Fin 4) ∈ f ⟨j, hj⟩ else False), bitSign (F x j)) *
              ∏ ℓ : Fin 3,
                ∏ j ∈ T.filter (fun j => if hj : j ∈ T then ℓ.succ ∈ f ⟨j, hj⟩ else False), bitSign (F (aux ℓ) j) :=
        fun _ => Finset.sum_comm
      simp_rw [hswap1]
      have hdiv1 : ∀ x ∈ sliceOf z,
          (∑ f : T → Finset (Fin 4),
            ∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => sliceOf (if ruleSign r ℓ.succ = 1 then z else !z)),
              (∏ j : T, ruleWalsh r (f j)) *
              (∏ j ∈ T.filter (fun j => if hj : j ∈ T then (0 : Fin 4) ∈ f ⟨j, hj⟩ else False), bitSign (F x j)) *
              ∏ ℓ : Fin 3,
                ∏ j ∈ T.filter (fun j => if hj : j ∈ T then ℓ.succ ∈ f ⟨j, hj⟩ else False), bitSign (F (aux ℓ) j)) /
            (∏ ℓ : Fin 3, ((sliceOf (if ruleSign r ℓ.succ = 1 then z else !z)).card : ℝ)) =
          ∑ f : T → Finset (Fin 4),
            (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => sliceOf (if ruleSign r ℓ.succ = 1 then z else !z)),
              (∏ j : T, ruleWalsh r (f j)) *
              (∏ j ∈ T.filter (fun j => if hj : j ∈ T then (0 : Fin 4) ∈ f ⟨j, hj⟩ else False), bitSign (F x j)) *
              ∏ ℓ : Fin 3,
                ∏ j ∈ T.filter (fun j => if hj : j ∈ T then ℓ.succ ∈ f ⟨j, hj⟩ else False), bitSign (F (aux ℓ) j)) /
            (∏ ℓ : Fin 3, ((sliceOf (if ruleSign r ℓ.succ = 1 then z else !z)).card : ℝ)) :=
        fun _ _ => Finset.sum_div _ _ _
      rw [Finset.sum_congr rfl hdiv1, Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl; intro f _
      have hfactor : ∀ x ∈ sliceOf z,
          (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => sliceOf (if ruleSign r ℓ.succ = 1 then z else !z)),
            (∏ j : T, ruleWalsh r (f j)) *
            (∏ j ∈ T.filter (fun j => if hj : j ∈ T then (0 : Fin 4) ∈ f ⟨j, hj⟩ else False), bitSign (F x j)) *
            ∏ ℓ : Fin 3,
              ∏ j ∈ T.filter (fun j => if hj : j ∈ T then ℓ.succ ∈ f ⟨j, hj⟩ else False), bitSign (F (aux ℓ) j)) /
          (∏ ℓ : Fin 3, ((sliceOf (if ruleSign r ℓ.succ = 1 then z else !z)).card : ℝ)) =
          (∏ j : T, ruleWalsh r (f j)) *
          (∏ j ∈ T.filter (fun j => if hj : j ∈ T then (0 : Fin 4) ∈ f ⟨j, hj⟩ else False), bitSign (F x j)) *
          ∏ ℓ : Fin 3, empMom (T.filter fun j => if hj : j ∈ T then ℓ.succ ∈ f ⟨j, hj⟩ else False)
            (if ruleSign r ℓ.succ = 1 then z else !z) := by
        intro x _
        simp_rw [← Finset.mul_sum]
        rw [sum_piFinset_prod (fun ℓ : Fin 3 => sliceOf (if ruleSign r ℓ.succ = 1 then z else !z))
            (fun ℓ y => ∏ j ∈ T.filter (fun j => if hj : j ∈ T then ℓ.succ ∈ f ⟨j, hj⟩ else False), bitSign (F y j)),
          mul_div_assoc, ← Finset.prod_div_distrib]
      rw [Finset.sum_congr rfl hfactor]
      have hpull : ∑ x ∈ sliceOf z,
          (∏ j : T, ruleWalsh r (f j)) *
          (∏ j ∈ T.filter (fun j => if hj : j ∈ T then (0 : Fin 4) ∈ f ⟨j, hj⟩ else False), bitSign (F x j)) *
          ∏ ℓ : Fin 3, empMom (T.filter fun j => if hj : j ∈ T then ℓ.succ ∈ f ⟨j, hj⟩ else False)
            (if ruleSign r ℓ.succ = 1 then z else !z) =
          (∏ j : T, ruleWalsh r (f j)) *
          (∑ x ∈ sliceOf z, ∏ j ∈ T.filter (fun j => if hj : j ∈ T then (0 : Fin 4) ∈ f ⟨j, hj⟩ else False), bitSign (F x j)) *
          ∏ ℓ : Fin 3, empMom (T.filter fun j => if hj : j ∈ T then ℓ.succ ∈ f ⟨j, hj⟩ else False)
            (if ruleSign r ℓ.succ = 1 then z else !z) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hpull, Fin.prod_univ_succ]
      have hs0 : ruleSign r 0 = 1 := by fin_cases r <;> decide
      simp only [hs0, ↓reduceIte, empMom]; ring
    have hET_le1 : ∀ r z, |ET r z| ≤ 1 := by
      intro r z
      rw [hET_avg r z]
      rw [abs_div, abs_of_pos (hslice_pos z), div_le_one (hslice_pos z)]
      calc |∑ x ∈ sliceOf z, _|
          ≤ ∑ x ∈ sliceOf z, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ sliceOf z, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro x _
            have hden : 0 < ∏ ℓ : Fin 3, ((sliceOf (if ruleSign r ℓ.succ = 1 then z else !z)).card : ℝ) :=
              Finset.prod_pos fun ℓ _ => hslice_pos _
            rw [abs_div, abs_of_pos hden, div_le_one hden]
            calc |∑ aux ∈ _, ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B * ∏ j ∈ T, bitSign (unanCorruptWord F S x B j)|
                ≤ ∑ aux ∈ _, ∑ B : Fin n → Bool, |flipWeight (ruleFlipProb F S r x aux) B * ∏ j ∈ T, bitSign (unanCorruptWord F S x B j)| :=
                  le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
              _ = ∑ aux ∈ _, ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B := by
                  apply Finset.sum_congr rfl; intro aux _; apply Finset.sum_congr rfl; intro B _
                  rw [abs_mul, abs_of_nonneg (flipWeight_nonneg (ruleFlipProb_bounds F S r x aux) B), Finset.abs_prod]
                  have h1 : ∀ j ∈ T, |bitSign (unanCorruptWord F S x B j)| = 1 := fun j _ => by cases unanCorruptWord F S x B j <;> simp [bitSign]
                  rw [Finset.prod_congr rfl h1, Finset.prod_const_one, mul_one]
              _ = ∏ ℓ : Fin 3, ((sliceOf (if ruleSign r ℓ.succ = 1 then z else !z)).card : ℝ) := by
                  simp_rw [sum_flipWeight, Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul, mul_one, Nat.cast_prod]
        _ = ((sliceOf z).card : ℝ) := by simp
    -- Split ruleExpOver r = pp * ET r false - pm * ET r true
    have hrule_split : ∀ r : Fin 9,
        ruleExpOver F A i S r (fun x B => bitSign (x i) * ∏ j ∈ T, bitSign (unanCorruptWord F S x B j)) =
        pp * ET r false - pm * ET r true := by
      intro r
      have hB : ∀ (x : Fin k → Bool) (aux : Fin 3 → (Fin k → Bool)),
          ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B *
            (bitSign (x i) * ∏ j ∈ T, bitSign (unanCorruptWord F S x B j)) =
          bitSign (x i) * ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B *
            ∏ j ∈ T, bitSign (unanCorruptWord F S x B j) := by
        intro x aux; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B _; ring
      unfold ruleExpOver
      simp_rw [hB]
      rw [show ∑ x ∈ A, (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
            bitSign (x i) * ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B *
              ∏ j ∈ T, bitSign (unanCorruptWord F S x B j)) /
            ∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ) =
          ∑ x ∈ Ap ∪ Am, (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
            bitSign (x i) * ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B *
              ∏ j ∈ T, bitSign (unanCorruptWord F S x B j)) /
            ∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ) by rw [hpart],
        Finset.sum_union hdisj, add_div]
      have hAp_t : (∑ x ∈ Ap, (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
            bitSign (x i) * ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B *
              ∏ j ∈ T, bitSign (unanCorruptWord F S x B j)) /
            ∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ)) / (A.card : ℝ) = pp * ET r false := by
        have hcongr : ∀ x ∈ Ap,
            (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
              bitSign (x i) * ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B *
                ∏ j ∈ T, bitSign (unanCorruptWord F S x B j)) /
              ∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ) =
            (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => sliceOf (if ruleSign r ℓ.succ = 1 then false else !false)),
              ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B *
                ∏ j ∈ T, bitSign (unanCorruptWord F S x B j)) /
              ∏ ℓ : Fin 3, ((sliceOf (if ruleSign r ℓ.succ = 1 then false else !false)).card : ℝ) := by
          intro x hx; have hxi : x i = false := (Finset.mem_filter.mp hx).2
          simp only [haux_eq, hxi, bitSign_false, one_mul]
        rw [Finset.sum_congr rfl hcongr, hET_avg r false]
        dsimp only [pp, sliceOf]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [div_mul_div_comm, mul_comm (Ap.card : ℝ), mul_div_mul_right _ _ hAp_pos.ne']
      have hAm_t : (∑ x ∈ Am, (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
            bitSign (x i) * ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B *
              ∏ j ∈ T, bitSign (unanCorruptWord F S x B j)) /
            ∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ)) / (A.card : ℝ) = -(pm * ET r true) := by
        have hcongr : ∀ x ∈ Am,
            (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
              bitSign (x i) * ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B *
                ∏ j ∈ T, bitSign (unanCorruptWord F S x B j)) /
              ∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ) =
            -((∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => sliceOf (if ruleSign r ℓ.succ = 1 then true else !true)),
                ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B *
                  ∏ j ∈ T, bitSign (unanCorruptWord F S x B j)) /
              ∏ ℓ : Fin 3, ((sliceOf (if ruleSign r ℓ.succ = 1 then true else !true)).card : ℝ)) := by
          intro x hx; have hxi : x i = true := (Finset.mem_filter.mp hx).2
          simp only [haux_eq, hxi, bitSign_true, neg_one_mul, Finset.sum_neg_distrib, neg_div]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_neg_distrib, neg_div, hET_avg r true]
        dsimp only [pm, sliceOf]; simp only [↓reduceIte]
        rw [div_mul_div_comm, mul_comm (Am.card : ℝ), mul_div_mul_right _ _ hAm_pos.ne']
      rw [hAp_t, hAm_t]; ring
    -- Idealized ET_fair(r, z): replace every proper subset U (1 ≤ |U| ≤ 2) by fairMom U!
    let idealMom (U : Finset (Fin n)) (z : Bool) : ℝ :=
      if U.card = 3 then empMom U z else fairMom U
    let ET_fair (r : Fin 9) (z : Bool) : ℝ :=
      ∑ f : T → Finset (Fin 4),
        (∏ j : T, ruleWalsh r (f j)) *
        ∏ ℓ : Fin 4, idealMom (T.filter fun j => if hj : j ∈ T then ℓ ∈ f ⟨j, hj⟩ else False)
          (if ruleSign r ℓ = 1 then z else !z)
    -- Replacing empMom by idealMom changes ET r z by at most 128 h0!
    have hET_diff : ∀ r z, |ET r z - ET_fair r z| ≤ 128 * h0 := by
      intro r z
      have hsub : ET r z - ET_fair r z =
          ∑ f : T → Finset (Fin 4),
            (∏ j : T, ruleWalsh r (f j)) *
            (∏ ℓ : Fin 4, empMom (T.filter fun j => if hj : j ∈ T then ℓ ∈ f ⟨j, hj⟩ else False)
                (if ruleSign r ℓ = 1 then z else !z) -
             ∏ ℓ : Fin 4, idealMom (T.filter fun j => if hj : j ∈ T then ℓ ∈ f ⟨j, hj⟩ else False)
                (if ruleSign r ℓ = 1 then z else !z)) := by
        simp only [ET, ET_fair, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro f _; ring
      rw [hsub]
      have hterm_le : ∀ f : T → Finset (Fin 4),
          |∏ ℓ : Fin 4, empMom (T.filter fun j => if hj : j ∈ T then ℓ ∈ f ⟨j, hj⟩ else False)
              (if ruleSign r ℓ = 1 then z else !z) -
           ∏ ℓ : Fin 4, idealMom (T.filter fun j => if hj : j ∈ T then ℓ ∈ f ⟨j, hj⟩ else False)
              (if ruleSign r ℓ = 1 then z else !z)| ≤ 8 * h0 := by
        intro f
        have h4 := prod4_diff_le
          (fun ℓ => empMom (T.filter fun j => if hj : j ∈ T then ℓ ∈ f ⟨j, hj⟩ else False)
            (if ruleSign r ℓ = 1 then z else !z))
          (fun ℓ => idealMom (T.filter fun j => if hj : j ∈ T then ℓ ∈ f ⟨j, hj⟩ else False)
            (if ruleSign r ℓ = 1 then z else !z))
          (fun ℓ => hemp_le1 _ _)
          (fun ℓ => by
            by_cases hc : (T.filter fun j => if hj : j ∈ T then ℓ ∈ f ⟨j, hj⟩ else False).card = 3
            · simp only [idealMom, hc, ↓reduceIte]; exact hemp_le1 _ _
            · simp only [idealMom, hc, ↓reduceIte]; exact hfair_le1 _)
        refine le_trans h4 ?_
        have hle2 : ∀ ℓ : Fin 4,
            |empMom (T.filter fun j => if hj : j ∈ T then ℓ ∈ f ⟨j, hj⟩ else False)
                (if ruleSign r ℓ = 1 then z else !z) -
             idealMom (T.filter fun j => if hj : j ∈ T then ℓ ∈ f ⟨j, hj⟩ else False)
                (if ruleSign r ℓ = 1 then z else !z)| ≤ 2 * h0 := by
          intro ℓ
          set U := T.filter fun j => if hj : j ∈ T then ℓ ∈ f ⟨j, hj⟩ else False
          have hUsub : U ⊆ T := Finset.filter_subset _ T
          have hUcard : U.card ≤ 3 := (Finset.card_le_card hUsub).trans hT3
          by_cases h3 : U.card = 3
          · simp only [idealMom, h3, ↓reduceIte, sub_self, abs_zero]; positivity
          · simp only [idealMom, h3, ↓reduceIte]
            by_cases h0c : U.card = 0
            · have hUempty : U = ∅ := Finset.card_eq_zero.mp h0c
              rw [hUempty]; simp only [fairMom, hemp_empty]; norm_num; positivity
            · exact hemp_close U (by omega) (by omega) (Disjoint.mono_left hUsub hTdisj) _
        calc ∑ ℓ : Fin 4, _ ≤ ∑ _ℓ : Fin 4, (2 * h0) := Finset.sum_le_sum fun ℓ _ => hle2 ℓ
          _ = 8 * h0 := by simp; ring
      have hl1 : ∑ f : T → Finset (Fin 4), |∏ j : T, ruleWalsh r (f j)| ≤ 16 := by
        simp_rw [Finset.abs_prod]
        rw [← Fintype.prod_sum (fun (_ : T) (U : Finset (Fin 4)) => |ruleWalsh r U|),
          Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        have h1 := lem_nine_rules_walsh_l1 r
        have hle52 : ∑ U : Finset (Fin 4), |ruleWalsh r U| ≤ 5 / 2 := by linarith
        have hpow : (∑ U : Finset (Fin 4), |ruleWalsh r U|) ^ T.card ≤ (5 / 2 : ℝ) ^ T.card :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hle52 T.card
        have h52 : (5 / 2 : ℝ) ^ T.card ≤ (5 / 2 : ℝ) ^ 3 :=
          pow_le_pow_right₀ (by norm_num) hT3
        linarith [show (5 / 2 : ℝ) ^ 3 ≤ 16 by norm_num]
      calc |∑ f : T → Finset (Fin 4), _|
          ≤ ∑ f : T → Finset (Fin 4), |(∏ j : T, ruleWalsh r (f j)) * _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ f : T → Finset (Fin 4), |∏ j : T, ruleWalsh r (f j)| * (8 * h0) := by
            apply Finset.sum_le_sum; intro f _; rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hterm_le f) (abs_nonneg _)
        _ = (∑ f : T → Finset (Fin 4), |∏ j : T, ruleWalsh r (f j)|) * (8 * h0) := by rw [← Finset.sum_mul]
        _ ≤ 16 * (8 * h0) := mul_le_mul_of_nonneg_right hl1 (by positivity)
        _ = 128 * h0 := by ring
    -- Now show ∑ r, ruleWeight r * ((1/2) * (ET_fair r false - ET_fair r true)) = 0!
    have hfair_zero : ∑ r : Fin 9, ruleWeight r * ((1 / 2 : ℝ) * (ET_fair r false - ET_fair r true)) = 0 := by
      by_cases hT_lt3 : T.card < 3
      · -- For |T| ≤ 2, every U ⊆ T has |U| < 3, so idealMom U z = fairMom U is independent of z!
        apply Finset.sum_eq_zero; intro r _
        have heq : ET_fair r false = ET_fair r true := by
          apply Finset.sum_congr rfl; intro f _; congr 1
          apply Finset.prod_congr rfl; intro ℓ _
          have hcard_lt : (T.filter fun j => if hj : j ∈ T then ℓ ∈ f ⟨j, hj⟩ else False).card ≠ 3 := by
            have := Finset.card_le_card (Finset.filter_subset (fun j => if hj : j ∈ T then ℓ ∈ f ⟨j, hj⟩ else False) T)
            omega
          simp only [idealMom, hcard_lt, ↓reduceIte]
        rw [heq, sub_self, mul_zero, mul_zero]
      · -- For |T| = 3, T = {j0, j1, j2}: ET_fair r false - ET_fair r true = 2 * ruleTriplePoly r μ t!
        have hT3eq : T.card = 3 := by omega
        rcases Finset.card_eq_three.mp hT3eq with ⟨j0, j1, j2, h01, h02, h12, hTeq⟩
        -- Define μ : Fin 8 → ℝ with μ 0 = 1 and t = (empMom T false - empMom T true) / 2
        let subOfMask (m : Fin 8) : Finset (Fin n) :=
          (if (m.val &&& 1) ≠ 0 then {j0} else ∅) ∪
          (if (m.val &&& 2) ≠ 0 then {j1} else ∅) ∪
          (if (m.val &&& 4) ≠ 0 then {j2} else ∅)
        let μ (m : Fin 8) : ℝ := fairMom (subOfMask m)
        let tJ : ℝ := (empMom T false - empMom T true) / 2
        have hμ0 : μ 0 = 1 := by
          simp only [μ, subOfMask, Fin.val_zero, Nat.zero_and, ne_eq, not_true_eq_false, ↓reduceIte,
            Finset.empty_union, fairMom, hemp_empty]; norm_num
        have hpoly_match : ∀ r : Fin 9, (1 / 2 : ℝ) * (ET_fair r false - ET_fair r true) = ruleTriplePoly r μ tJ := by
          intro r
          -- Reindex f : T → Finset (Fin 4) by (S0, S1, S2) : Finset (Fin 4) × Finset (Fin 4) × Finset (Fin 4)
          have hET_reidx : ∀ z : Bool, ET_fair r z =
              ∑ S0 : Finset (Fin 4), ∑ S1 : Finset (Fin 4), ∑ S2 : Finset (Fin 4),
                ruleWalsh r S0 * ruleWalsh r S1 * ruleWalsh r S2 *
                ∏ ℓ : Fin 4,
                  let u : Fin 8 := ⟨(if ℓ ∈ S0 then 1 else 0) + (if ℓ ∈ S1 then 2 else 0) + (if ℓ ∈ S2 then 4 else 0), by split_ifs <;> omega⟩
                  if u.val = 7 then μ 7 + (ruleSign r ℓ : ℝ) * bitSign z * tJ else μ u := by
            intro z
            have hj0T : j0 ∈ T := by rw [hTeq]; simp
            have hj1T : j1 ∈ T := by rw [hTeq]; simp
            have hj2T : j2 ∈ T := by rw [hTeq]; simp
            let eF : (Finset (Fin 4) × Finset (Fin 4) × Finset (Fin 4)) ≃ (T → Finset (Fin 4)) :=
              { toFun := fun p j => if j.1 = j0 then p.1 else if j.1 = j1 then p.2.1 else p.2.2
                invFun := fun f => (f ⟨j0, hj0T⟩, f ⟨j1, hj1T⟩, f ⟨j2, hj2T⟩)
                left_inv := fun ⟨S0, S1, S2⟩ => by simp [h01.symm, h02.symm, h12.symm]
                right_inv := fun f => by
                  funext j
                  have hj : j.1 ∈ ({j0, j1, j2} : Finset (Fin n)) := hTeq ▸ j.2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                  rcases hj with h | h | h
                  · have : j = ⟨j0, hj0T⟩ := Subtype.ext h; subst this; simp
                  · have : j = ⟨j1, hj1T⟩ := Subtype.ext h; subst this; simp [h01.symm]
                  · have : j = ⟨j2, hj2T⟩ := Subtype.ext h; subst this; simp [h02.symm, h12.symm] }
            unfold ET_fair
            rw [← Equiv.sum_comp eF, Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro S0 _
            apply Finset.sum_congr rfl; intro S1 _
            apply Finset.sum_congr rfl; intro S2 _
            have hprodW : ∏ j : T, ruleWalsh r (eF (S0, S1, S2) j) = ruleWalsh r S0 * ruleWalsh r S1 * ruleWalsh r S2 := by
              have hT_attach : (Finset.univ : Finset T) = {⟨j0, hj0T⟩, ⟨j1, hj1T⟩, ⟨j2, hj2T⟩} := by
                ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
                have hj : j.1 ∈ ({j0, j1, j2} : Finset (Fin n)) := hTeq ▸ j.2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                rcases hj with h | h | h <;> [left; (right; left); (right; right)] <;> exact Subtype.ext h
              rw [hT_attach, Finset.prod_insert (by simp [Subtype.ext_iff, h01, h02]),
                Finset.prod_pair (by simp [Subtype.ext_iff, h12])]
              simp [eF, h01.symm, h02.symm, h12.symm, mul_assoc]
            rw [hprodW]; congr 1
            apply Finset.prod_congr rfl; intro ℓ _
            set u : Fin 8 := ⟨(if ℓ ∈ S0 then 1 else 0) + (if ℓ ∈ S1 then 2 else 0) + (if ℓ ∈ S2 then 4 else 0), by split_ifs <;> omega⟩
            have hU_eq : (T.filter fun j => if hj : j ∈ T then ℓ ∈ eF (S0, S1, S2) ⟨j, hj⟩ else False) = subOfMask u := by
              ext j
              have h0b : (u.val &&& 1 ≠ 0) ↔ ℓ ∈ S0 := by
                simp only [u]; by_cases b0 : ℓ ∈ S0 <;> by_cases b1 : ℓ ∈ S1 <;> by_cases b2 : ℓ ∈ S2 <;>
                  simp [b0, b1, b2]
              have h1b : (u.val &&& 2 ≠ 0) ↔ ℓ ∈ S1 := by
                simp only [u]; by_cases b0 : ℓ ∈ S0 <;> by_cases b1 : ℓ ∈ S1 <;> by_cases b2 : ℓ ∈ S2 <;>
                  simp [b0, b1, b2]
              have h2b : (u.val &&& 4 ≠ 0) ↔ ℓ ∈ S2 := by
                simp only [u]; by_cases b0 : ℓ ∈ S0 <;> by_cases b1 : ℓ ∈ S1 <;> by_cases b2 : ℓ ∈ S2 <;>
                  simp [b0, b1, b2]
              have hmem_ite : ∀ (P : Prop) [Decidable P] (a : Fin n),
                  (j ∈ if P then ({a} : Finset (Fin n)) else ∅) ↔ P ∧ j = a := by
                intro P _ a; by_cases hP : P <;> simp [hP]
              simp only [subOfMask, Finset.mem_filter, Finset.mem_union, hmem_ite, h0b, h1b, h2b]
              constructor
              · rintro ⟨hjT, hmem⟩
                have hj' : j ∈ ({j0, j1, j2} : Finset (Fin n)) := hTeq ▸ hjT
                simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
                rcases hj' with rfl | rfl | rfl
                · simp [hjT, eF] at hmem; left; left; exact ⟨hmem, rfl⟩
                · simp [hjT, eF, h01.symm] at hmem; left; right; exact ⟨hmem, rfl⟩
                · simp [hjT, eF, h02.symm, h12.symm] at hmem; right; exact ⟨hmem, rfl⟩
              · rintro ((⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨h, rfl⟩)
                · exact ⟨hj0T, by simp [hj0T, eF, h]⟩
                · exact ⟨hj1T, by simp [hj1T, eF, h01.symm, h]⟩
                · exact ⟨hj2T, by simp [hj2T, eF, h02.symm, h12.symm, h]⟩
            rw [hU_eq]
            have h7_iff : (subOfMask u).card = 3 ↔ u.val = 7 := by
              have hsubT : subOfMask u = T ↔ u.val = 7 := by
                have h0b : (u.val &&& 1 ≠ 0) ↔ ℓ ∈ S0 := by
                  simp only [u]; by_cases b0 : ℓ ∈ S0 <;> by_cases b1 : ℓ ∈ S1 <;> by_cases b2 : ℓ ∈ S2 <;> simp [b0, b1, b2]
                have h1b : (u.val &&& 2 ≠ 0) ↔ ℓ ∈ S1 := by
                  simp only [u]; by_cases b0 : ℓ ∈ S0 <;> by_cases b1 : ℓ ∈ S1 <;> by_cases b2 : ℓ ∈ S2 <;> simp [b0, b1, b2]
                have h2b : (u.val &&& 4 ≠ 0) ↔ ℓ ∈ S2 := by
                  simp only [u]; by_cases b0 : ℓ ∈ S0 <;> by_cases b1 : ℓ ∈ S1 <;> by_cases b2 : ℓ ∈ S2 <;> simp [b0, b1, b2]
                have hu7 : u.val = 7 ↔ ℓ ∈ S0 ∧ ℓ ∈ S1 ∧ ℓ ∈ S2 := by
                  by_cases b0 : ℓ ∈ S0 <;> by_cases b1 : ℓ ∈ S1 <;> by_cases b2 : ℓ ∈ S2 <;> simp [u, b0, b1, b2]
                rw [hu7]; constructor
                · intro heq
                  have hm0 : j0 ∈ subOfMask u := heq.symm ▸ hj0T
                  have hm1 : j1 ∈ subOfMask u := heq.symm ▸ hj1T
                  have hm2 : j2 ∈ subOfMask u := heq.symm ▸ hj2T
                  by_cases b0 : ℓ ∈ S0 <;> by_cases b1 : ℓ ∈ S1 <;> by_cases b2 : ℓ ∈ S2
                  · exact ⟨b0, b1, b2⟩
                  all_goals
                    simp only [subOfMask, h0b, h1b, h2b, b0, b1, b2, ↓reduceIte, Finset.mem_union,
                      Finset.mem_singleton, Finset.notMem_empty, or_false, false_or,
                      h01, h02, h12, h01.symm, h02.symm, h12.symm] at hm0 hm1 hm2
                · rintro ⟨h0, h1, h2⟩; rw [hTeq]; ext j
                  simp only [subOfMask, h0b, h1b, h2b, h0, h1, h2, ↓reduceIte, Finset.mem_union,
                    Finset.mem_singleton, Finset.mem_insert]; tauto
              have hle : subOfMask u ⊆ T := by rw [← hU_eq]; exact Finset.filter_subset _ T
              constructor
              · intro hc; exact hsubT.mp (Finset.eq_of_subset_of_card_le hle (by omega))
              · intro hu7; rw [hsubT.mpr hu7, hT3eq]
            by_cases hu7 : u.val = 7
            · have hu7' : ((if ℓ ∈ S0 then 1 else 0) + (if ℓ ∈ S1 then 2 else 0) + (if ℓ ∈ S2 then 4 else 0)) = 7 := hu7
              simp only [idealMom, h7_iff, hu7, hu7', ↓reduceIte]
              have hsub7 : subOfMask u = T := by
                have hle : subOfMask u ⊆ T := by rw [← hU_eq]; exact Finset.filter_subset _ T
                exact Finset.eq_of_subset_of_card_le hle (by rw [h7_iff.mpr hu7, hT3eq])
              have hμ7 : μ 7 = fairMom T := by
                have hu_eq : u = 7 := Fin.ext hu7
                simp only [μ, ← hu_eq, hsub7]
              rw [hsub7, hμ7]
              have hsgn : ruleSign r ℓ = 1 ∨ ruleSign r ℓ = -1 := by fin_cases r <;> fin_cases ℓ <;> decide
              rcases hsgn with hs | hs
              · simp only [hs, ↓reduceIte]; cases z <;> simp [fairMom, tJ, bitSign] <;> ring
              · have hne : ruleSign r ℓ ≠ 1 := by omega
                simp only [hne, hs, ↓reduceIte]; cases z <;> simp [fairMom, tJ, bitSign] <;> ring
            · have hu7' : ¬ ((if ℓ ∈ S0 then 1 else 0) + (if ℓ ∈ S1 then 2 else 0) + (if ℓ ∈ S2 then 4 else 0)) = 7 := hu7
              simp only [idealMom, h7_iff, hu7, hu7', ↓reduceIte]; rfl
          unfold ruleTriplePoly
          rw [Fintype.sum_bool, hET_reidx false, hET_reidx true]
          simp only [bitSign, ↓reduceIte, Bool.false_eq_true]
          ring
        simp_rw [hpoly_match]
        exact lem_nine_rules_annihilate μ hμ0 tJ
    -- Combine: |∑ r, ruleWeight r * (pp * ET r false - pm * ET r true)| ≤ 129 h0!
    unfold mixExpOver
    simp_rw [hrule_split]
    have hsplit : ∑ r : Fin 9, ruleWeight r * (pp * ET r false - pm * ET r true) =
        ∑ r : Fin 9, ruleWeight r * ((pp - 1 / 2) * ET r false - (pm - 1 / 2) * ET r true) +
        ∑ r : Fin 9, ruleWeight r * ((1 / 2 : ℝ) * (ET r false - ET_fair r false) - (1 / 2 : ℝ) * (ET r true - ET_fair r true)) +
        ∑ r : Fin 9, ruleWeight r * ((1 / 2 : ℝ) * (ET_fair r false - ET_fair r true)) := by
      simp_rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _; ring
    rw [hsplit, hfair_zero, add_zero]
    have hpp_half : |pp - 1 / 2| ≤ h0 / 2 := by
      have : pp - 1 / 2 = (pp - pm) / 2 := by linarith
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right hpp_pm_diff (by norm_num)
    have hpm_half : |pm - 1 / 2| ≤ h0 / 2 := by
      have : pm - 1 / 2 = -(pp - pm) / 2 := by linarith
      rw [this, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right hpp_pm_diff (by norm_num)
    have hsum1 : |∑ r : Fin 9, ruleWeight r * ((pp - 1 / 2) * ET r false - (pm - 1 / 2) * ET r true)| ≤ h0 := by
      calc _ ≤ ∑ r : Fin 9, |ruleWeight r * ((pp - 1 / 2) * ET r false - (pm - 1 / 2) * ET r true)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin 9, ruleWeight r * h0 := by
            apply Finset.sum_le_sum; intro r _
            rw [abs_mul, abs_of_nonneg (ruleWeight_nonneg r)]
            apply mul_le_mul_of_nonneg_left _ (ruleWeight_nonneg r)
            have h1 : |(pp - 1 / 2) * ET r false| ≤ h0 / 2 := by
              rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_left (hET_le1 r false) (abs_nonneg _)) (by linarith)
            have h2 : |(pm - 1 / 2) * ET r true| ≤ h0 / 2 := by
              rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_left (hET_le1 r true) (abs_nonneg _)) (by linarith)
            have ht := abs_sub_le ((pp - 1 / 2) * ET r false) 0 ((pm - 1 / 2) * ET r true)
            simp only [sub_zero, zero_sub, abs_neg] at ht; linarith
        _ = h0 := by rw [← Finset.sum_mul, ruleWeight_sum, one_mul]
    have hsum2 : |∑ r : Fin 9, ruleWeight r * ((1 / 2 : ℝ) * (ET r false - ET_fair r false) -
          (1 / 2 : ℝ) * (ET r true - ET_fair r true))| ≤ 128 * h0 := by
      calc _ ≤ ∑ r : Fin 9, |ruleWeight r * ((1 / 2 : ℝ) * (ET r false - ET_fair r false) -
              (1 / 2 : ℝ) * (ET r true - ET_fair r true))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin 9, ruleWeight r * (128 * h0) := by
            apply Finset.sum_le_sum; intro r _
            rw [abs_mul, abs_of_nonneg (ruleWeight_nonneg r)]
            apply mul_le_mul_of_nonneg_left _ (ruleWeight_nonneg r)
            have h1 : |(1 / 2 : ℝ) * (ET r false - ET_fair r false)| ≤ 64 * h0 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [hET_diff r false]
            have h2 : |(1 / 2 : ℝ) * (ET r true - ET_fair r true)| ≤ 64 * h0 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [hET_diff r true]
            have ht := abs_sub_le ((1 / 2 : ℝ) * (ET r false - ET_fair r false)) 0 ((1 / 2 : ℝ) * (ET r true - ET_fair r true))
            simp only [sub_zero, zero_sub, abs_neg] at ht; linarith
        _ = 128 * h0 := by rw [← Finset.sum_mul, ruleWeight_sum, one_mul]
    linarith [abs_add_le
      (∑ r : Fin 9, ruleWeight r * ((pp - 1 / 2) * ET r false - (pm - 1 / 2) * ET r true))
      (∑ r : Fin 9, ruleWeight r * ((1 / 2 : ℝ) * (ET r false - ET_fair r false) - (1 / 2 : ℝ) * (ET r true - ET_fair r true)))]
  -- Apply Lemma 4 (`lem_tree_bound`) with α0 = h0, α1 = α2 = α3 = 129 h0 → 1/2 + (1 + 7*129)/2 * h0 = 1/2 + 452 h0!
  have hrew : mixExpOver F A i S (fun x B => D.successProb i (unanCorruptWord F S x B) (x i)) =
      ∑ p : α, w p * D.successProb i (unanCorruptWord F S p.2.1 p.2.2.2) (p.2.1 i) :=
    (hw_sum_g _).symm
  rw [hrew]
  have htree := lem_tree_bound D i w hw_sum1 (fun p => p.2.1 i) (fun p => unanCorruptWord F S p.2.1 p.2.2.2)
    S (fun _ => false) (fun p _ j hj => by unfold unanCorruptWord; rw [if_pos hj])
    h0 (129 * h0) (129 * h0) (129 * h0) hh0.le (by positivity) (by positivity) (by positivity)
    (by rw [hw_Z]; exact hZ)
    (by intro j hj; have h := hcorr_T {j} (by simp) (by simp) (Finset.disjoint_singleton_left.mpr hj)
        rw [← hw_sum_g] at h; simpa [mul_assoc] using h)
    (by intro T hTsub hTcard
        have hdisj : Disjoint T S := Finset.disjoint_right.mpr fun j hjS hjT => (Finset.mem_compl.mp (hTsub hjT)) hjS
        have h := hcorr_T T (by omega) (by omega) hdisj
        rw [← hw_sum_g] at h; simpa [mul_assoc] using h)
    (by intro T hTsub hTcard
        have hdisj : Disjoint T S := Finset.disjoint_right.mpr fun j hjS hjT => (Finset.mem_compl.mp (hTsub hjT)) hjS
        have h := hcorr_T T (by omega) (by omega) hdisj
        rw [← hw_sum_g] at h; simpa [mul_assoc] using h)
  linarith

/-! #### Part 3: Expected Budget Excess (Step 3: Case 3a and Case 3b) -/

/-- Slice covariance comparison: if `D ⊆ A` has `A.card ≤ 3 * D.card`, then
    `0 ⪯ covMat F D ⪯ 3 * covMat F A` in Loewner order and `‖C_D‖_F^2 ≤ 9 ‖C_A‖_F^2`. -/
lemma slice_cov_op_and_frob {k n : ℕ} (F : (Fin k → Bool) → (Fin n → ℝ))
    (A D : Finset (Fin k → Bool)) (hD_ne : D.Nonempty) (hDA : D ⊆ A)
    (hcard3 : (A.card : ℝ) ≤ 3 * (D.card : ℝ)) :
    (∀ u : Fin n → ℝ, 0 ≤ ∑ j : Fin n, ∑ l : Fin n, u j * covMat F D j l * u l) ∧
    (∀ u : Fin n → ℝ,
      ∑ j : Fin n, ∑ l : Fin n, u j * covMat F D j l * u l ≤
        3 * ∑ j : Fin n, ∑ l : Fin n, u j * covMat F A j l * u l) ∧
    frobNormSq (covMat F D) ≤ 9 * frobNormSq (covMat F A) := by
  have hA_ne : A.Nonempty := hD_ne.mono hDA
  have hDc : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD_ne.card_pos
  have hAc : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  -- Quadratic form of covMat F S equals Var_S(∑ j, u j * F x j)
  have hquad_eq : ∀ (S : Finset (Fin k → Bool)) (u : Fin n → ℝ),
      ∑ j : Fin n, ∑ l : Fin n, u j * covMat F S j l * u l =
      (∑ x ∈ S, (∑ j : Fin n, u j * (F x j - meanVec F S j)) ^ 2) / (S.card : ℝ) := by
    intro S u
    unfold covMat
    simp_rw [← mul_div_assoc, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    have hpt : ∀ x ∈ S, (∑ j : Fin n, u j * (F x j - meanVec F S j)) ^ 2 =
        ∑ j : Fin n, ∑ l : Fin n, u j * ((F x j - meanVec F S j) * (F x l - meanVec F S l)) * u l := by
      intro x _; rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
    rw [Finset.sum_congr rfl hpt]
    symm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.mul_sum, Finset.sum_mul]
  have hpsd : ∀ u : Fin n → ℝ, 0 ≤ ∑ j : Fin n, ∑ l : Fin n, u j * covMat F D j l * u l := by
    intro u; rw [hquad_eq]; exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hDc.le
  have hloewner : ∀ u : Fin n → ℝ,
      ∑ j : Fin n, ∑ l : Fin n, u j * covMat F D j l * u l ≤
        3 * ∑ j : Fin n, ∑ l : Fin n, u j * covMat F A j l * u l := by
    intro u
    rw [hquad_eq D u, hquad_eq A u]
    -- Var_D(g) ≤ E_D[(g - μ_A)^2] since μ_D minimizes E_D[(g - c)^2]
    set g : (Fin k → Bool) → ℝ := fun x => ∑ j : Fin n, u j * F x j
    set μD : ℝ := ∑ j : Fin n, u j * meanVec F D j
    set μA : ℝ := ∑ j : Fin n, u j * meanVec F A j
    have hD_avg : ∑ x ∈ D, (g x - μD) = 0 := by
      have h1 : ∀ x ∈ D, g x - μD = ∑ j : Fin n, u j * (F x j - meanVec F D j) := fun x _ => by
        simp only [g, μD, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_eq_zero; intro j _
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      unfold meanVec; rw [mul_div_cancel₀ _ hDc.ne', sub_self, mul_zero]
    have hmin : ∑ x ∈ D, (∑ j : Fin n, u j * (F x j - meanVec F D j)) ^ 2 ≤
        ∑ x ∈ D, (∑ j : Fin n, u j * (F x j - meanVec F A j)) ^ 2 := by
      have h1 : ∀ x ∈ D, ∑ j : Fin n, u j * (F x j - meanVec F D j) = g x - μD := fun x _ => by
        simp only [g, μD, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      have h2 : ∀ x ∈ D, ∑ j : Fin n, u j * (F x j - meanVec F A j) = (g x - μD) + (μD - μA) := fun x _ => by
        have hga : ∑ j : Fin n, u j * (F x j - meanVec F A j) = g x - μA := by
          simp only [g, μA, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
        linarith
      rw [Finset.sum_congr rfl (fun x hx => by rw [h1 x hx])]
      conv_rhs => rw [Finset.sum_congr rfl (fun x hx => by rw [h2 x hx])]
      have hexp : ∑ x ∈ D, ((g x - μD) + (μD - μA)) ^ 2 =
          ∑ x ∈ D, (g x - μD) ^ 2 + 2 * (μD - μA) * (∑ x ∈ D, (g x - μD)) + (D.card : ℝ) * (μD - μA) ^ 2 := by
        have h3 : ∀ x ∈ D, ((g x - μD) + (μD - μA)) ^ 2 = (g x - μD) ^ 2 + 2 * (μD - μA) * (g x - μD) + (μD - μA) ^ 2 :=
          fun _ _ => by ring
        rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
      rw [hexp, hD_avg, mul_zero, add_zero]
      have : 0 ≤ (D.card : ℝ) * (μD - μA) ^ 2 := mul_nonneg hDc.le (sq_nonneg _)
      linarith
    have hsub : ∑ x ∈ D, (∑ j : Fin n, u j * (F x j - meanVec F A j)) ^ 2 ≤
        ∑ x ∈ A, (∑ j : Fin n, u j * (F x j - meanVec F A j)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hDA (fun _ _ _ => sq_nonneg _)
    rw [div_le_iff₀ hDc, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hAc]
    have hsum_nn : 0 ≤ ∑ x ∈ A, (∑ j : Fin n, u j * (F x j - meanVec F A j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ x ∈ D, (∑ j : Fin n, u j * (F x j - meanVec F D j)) ^ 2) * (A.card : ℝ)
        ≤ (∑ x ∈ A, (∑ j : Fin n, u j * (F x j - meanVec F A j)) ^ 2) * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_right (hmin.trans hsub) hAc.le
      _ ≤ (∑ x ∈ A, (∑ j : Fin n, u j * (F x j - meanVec F A j)) ^ 2) * (3 * (D.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard3 hsum_nn
      _ = 3 * (∑ x ∈ A, (∑ j : Fin n, u j * (F x j - meanVec F A j)) ^ 2) * (D.card : ℝ) := by ring
  refine ⟨hpsd, hloewner, ?_⟩
  -- Prove frobNormSq (covMat F D) ≤ 9 * frobNormSq (covMat F A) via Spectral Theorem on M_D!
  let MD : Matrix (Fin n) (Fin n) ℝ := Matrix.of (covMat F D)
  let MA : Matrix (Fin n) (Fin n) ℝ := Matrix.of (covMat F A)
  have hMD_herm : MD.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, MD, Matrix.of_apply, covMat]
    congr 1; apply Finset.sum_congr rfl; intro x _; ring
  have hMA_herm : MA.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, MA, Matrix.of_apply, covMat]
    congr 1; apply Finset.sum_congr rfl; intro x _; ring
  let ev := hMD_herm.eigenvalues
  let U : Matrix (Fin n) (Fin n) ℝ := (hMD_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hspec : MD = U * Matrix.diagonal ev * Uᵀ := by
    have h := hMD_herm.spectral_theorem
    simpa [U, ev, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using h
  have hUU : Uᵀ * U = 1 := by
    have h : star U * U = 1 := hMD_herm.eigenvectorUnitary.2.1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUUt : U * Uᵀ = 1 := by
    have h : U * star U = 1 := hMD_herm.eigenvectorUnitary.2.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  -- Note: frobNormSq C = tr(C * C) for symmetric C!
  have hfrob_tr : ∀ (C : Fin n → Fin n → ℝ), (∀ i j, C i j = C j i) →
      frobNormSq C = Matrix.trace (Matrix.of C * Matrix.of C) := by
    intro C hsym
    unfold frobNormSq Matrix.trace Matrix.diag
    apply Finset.sum_congr rfl; intro i _
    simp only [Matrix.mul_apply, Matrix.of_apply]
    apply Finset.sum_congr rfl; intro j _
    rw [hsym j i, sq]
  have hMD_frob : frobNormSq (covMat F D) = ∑ j : Fin n, (ev j) ^ 2 := by
    rw [hfrob_tr (covMat F D) (fun i j => by unfold covMat; congr 1; apply Finset.sum_congr rfl; intro x _; ring)]
    change Matrix.trace (MD * MD) = _
    rw [hspec]
    have hprod : U * Matrix.diagonal ev * Uᵀ * (U * Matrix.diagonal ev * Uᵀ) =
        U * Matrix.diagonal (fun j => (ev j) ^ 2) * Uᵀ := by
      calc U * Matrix.diagonal ev * Uᵀ * (U * Matrix.diagonal ev * Uᵀ)
          = U * Matrix.diagonal ev * (Uᵀ * U) * Matrix.diagonal ev * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal ev * Matrix.diagonal ev) * Uᵀ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun j => (ev j) ^ 2) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext j; ring
    rw [hprod, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  -- Let B = Uᵀ * MA * U (symmetric); then tr(B * B) = tr(MA * MA) = frobNormSq (covMat F A),
  -- and for each j, 0 ≤ ev j = u_jᵀ MD u_j ≤ 3 u_jᵀ MA u_j = 3 B_{jj}!
  let B : Matrix (Fin n) (Fin n) ℝ := Uᵀ * MA * U
  have hB_sym : ∀ i j, B i j = B j i := by
    intro i j
    have hBh : B.IsHermitian := by
      have hMAt : MAᵀ = MA := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hMA_herm.eq
      rw [Matrix.IsHermitian]
      simp only [B, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, hMAt, Matrix.mul_assoc]
    have h := congrFun (congrFun hBh.eq j) i
    simpa [Matrix.conjTranspose_apply] using h
  have hMA_frob : frobNormSq (covMat F A) = ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 := by
    rw [hfrob_tr (covMat F A) (fun i j => by unfold covMat; congr 1; apply Finset.sum_congr rfl; intro x _; ring)]
    change Matrix.trace (MA * MA) = _
    have htrB : Matrix.trace (B * B) = Matrix.trace (MA * MA) := by
      calc Matrix.trace (B * B)
          = Matrix.trace (Uᵀ * MA * (U * Uᵀ) * MA * U) := by simp only [B, Matrix.mul_assoc]
        _ = Matrix.trace (Uᵀ * (MA * MA) * U) := by rw [hUUt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((U * Uᵀ) * (MA * MA)) := by
            rw [Matrix.trace_mul_cycle]
        _ = Matrix.trace (MA * MA) := by rw [hUUt, Matrix.one_mul]
    rw [← htrB]
    unfold Matrix.trace Matrix.diag
    apply Finset.sum_congr rfl; intro i _
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro j _
    rw [hB_sym j i, sq]
  have hev_le : ∀ j : Fin n, 0 ≤ ev j ∧ ev j ≤ 3 * B j j := by
    intro j
    let u : Fin n → ℝ := fun i => U i j
    have huMD : ∑ i : Fin n, ∑ l : Fin n, u i * covMat F D i l * u l = ev j := by
      have h1 : ∑ i : Fin n, ∑ l : Fin n, u i * covMat F D i l * u l = (Uᵀ * MD * U) j j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, MD, Matrix.of_apply, u, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [h1, hspec]
      have h2 : Uᵀ * (U * Matrix.diagonal ev * Uᵀ) * U = Matrix.diagonal ev := by
        calc Uᵀ * (U * Matrix.diagonal ev * Uᵀ) * U
            = (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal ev := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      rw [h2, Matrix.diagonal_apply_eq]
    have huMA : ∑ i : Fin n, ∑ l : Fin n, u i * covMat F A i l * u l = B j j := by
      simp only [B, Matrix.mul_apply, Matrix.transpose_apply, MA, Matrix.of_apply, u, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    exact ⟨huMD ▸ hpsd u, huMD ▸ huMA ▸ hloewner u⟩
  rw [hMD_frob, hMA_frob, Finset.mul_sum]
  apply Finset.sum_le_sum; intro j _
  have h1 := hev_le j
  have hsq : (ev j) ^ 2 ≤ 9 * (B j j) ^ 2 := by nlinarith
  have hdiag : (B j j) ^ 2 ≤ ∑ l : Fin n, (B j l) ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (B j l)) (Finset.mem_univ j)
  linarith

/-- Walsh coefficients of `ruleQ r` on `Fin 4 → Bool`. -/
noncomputable def qWalsh (r : Fin 9) (U : Finset (Fin 4)) : ℝ :=
  (∑ w : Fin 4 → Bool, ruleQ r w * ∏ ℓ ∈ U, bitSign (w ℓ)) / 16

lemma ruleQ_walsh_props (r : Fin 9) :
    (∀ w : Fin 4 → Bool, ruleQ r w = ∑ U : Finset (Fin 4), qWalsh r U * ∏ ℓ ∈ U, bitSign (w ℓ)) ∧
    (∀ U : Finset (Fin 4), U.card % 2 = 1 → qWalsh r U = 0) ∧
    (∑ U : Finset (Fin 4), |qWalsh r U| ≤ 4) := by
  have horth : ∀ (w v : Fin 4 → Bool),
      ∑ U : Finset (Fin 4), (∏ ℓ ∈ U, bitSign (v ℓ)) * (∏ ℓ ∈ U, bitSign (w ℓ)) =
      if v = w then (16 : ℝ) else 0 := by
    intro w v
    have hmul : ∀ U : Finset (Fin 4),
        (∏ ℓ ∈ U, bitSign (v ℓ)) * (∏ ℓ ∈ U, bitSign (w ℓ)) = ∏ ℓ ∈ U, (bitSign (v ℓ) * bitSign (w ℓ)) :=
      fun U => (Finset.prod_mul_distrib).symm
    simp_rw [hmul]
    have hprod : ∑ U : Finset (Fin 4), ∏ ℓ ∈ U, (bitSign (v ℓ) * bitSign (w ℓ)) =
        ∏ ℓ : Fin 4, (1 + bitSign (v ℓ) * bitSign (w ℓ)) := by
      have h1 := (Fintype.prod_add (fun ℓ : Fin 4 => bitSign (v ℓ) * bitSign (w ℓ)) (fun _ => (1 : ℝ))).symm
      simpa [add_comm] using h1
    rw [hprod]
    by_cases hvw : v = w
    · subst hvw; rw [if_pos rfl]
      have h2 : ∀ ℓ : Fin 4, 1 + bitSign (v ℓ) * bitSign (v ℓ) = 2 := fun ℓ => by
        cases v ℓ <;> simp [bitSign] <;> norm_num
      rw [Finset.prod_congr rfl (fun ℓ _ => h2 ℓ), Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
    · rw [if_neg hvw]
      have hex : ∃ ℓ : Fin 4, v ℓ ≠ w ℓ := by by_contra h; push Not at h; exact hvw (funext h)
      rcases hex with ⟨ℓ0, hℓ0⟩
      apply Finset.prod_eq_zero (Finset.mem_univ ℓ0)
      cases hv : v ℓ0 <;> cases hw : w ℓ0 <;> rw [hv, hw] at hℓ0 <;> simp [bitSign] at hℓ0 ⊢
  have hinv : ∀ w : Fin 4 → Bool, ruleQ r w = ∑ U : Finset (Fin 4), qWalsh r U * ∏ ℓ ∈ U, bitSign (w ℓ) := by
    intro w
    simp only [qWalsh, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ v : Fin 4 → Bool,
        ∑ U : Finset (Fin 4), ruleQ r v * (∏ ℓ ∈ U, bitSign (v ℓ)) * (∏ ℓ ∈ U, bitSign (w ℓ)) =
        ruleQ r v * (if v = w then (16 : ℝ) else 0) := by
      intro v; simp_rw [mul_assoc, ← Finset.mul_sum, horth w v]
    simp_rw [h1]
    rw [Finset.sum_eq_single w]
    · simp
    · intro v _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ w) h
  have hodd : ∀ U : Finset (Fin 4), U.card % 2 = 1 → qWalsh r U = 0 := by
    intro U hUodd
    unfold qWalsh
    have hflip_q : ∀ w : Fin 4 → Bool, ruleQ r (fun ℓ => !w ℓ) = ruleQ r w :=
      fun w => ruleQ_even r w
    let e : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
      { toFun := fun w ℓ => !w ℓ, invFun := fun w ℓ => !w ℓ,
        left_inv := fun w => by ext ℓ; simp, right_inv := fun w => by ext ℓ; simp }
    have hneg : ∑ w : Fin 4 → Bool, ruleQ r w * ∏ ℓ ∈ U, bitSign (w ℓ) =
        -(∑ w : Fin 4 → Bool, ruleQ r w * ∏ ℓ ∈ U, bitSign (w ℓ)) := by
      conv_lhs => rw [← Equiv.sum_comp e]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro w _
      simp only [e, Equiv.coe_fn_mk, hflip_q]
      have hprod_neg : ∏ ℓ ∈ U, bitSign (!w ℓ) = -(∏ ℓ ∈ U, bitSign (w ℓ)) := by
        have h1 : ∀ ℓ ∈ U, bitSign (!w ℓ) = (-1 : ℝ) * bitSign (w ℓ) := fun ℓ _ => by cases w ℓ <;> simp [bitSign]
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
        have hpow : (-1 : ℝ) ^ U.card = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hUodd)
        rw [hpow]; ring
      rw [hprod_neg]; ring
    linarith
  have hl1 : ∑ U : Finset (Fin 4), |qWalsh r U| ≤ 4 := by
    -- Parseval: ∑ U, (qWalsh r U)^2 = (1/16) ∑ w, (ruleQ r w)^2 ≤ 1
    have hparseval : ∑ U : Finset (Fin 4), (qWalsh r U) ^ 2 ≤ 1 := by
      have hpar_eq : ∑ U : Finset (Fin 4), (qWalsh r U) ^ 2 = (∑ w : Fin 4 → Bool, (ruleQ r w) ^ 2) / 16 := by
        have h1 : ∑ w : Fin 4 → Bool, (ruleQ r w) ^ 2 =
            ∑ w : Fin 4 → Bool, ruleQ r w * (∑ U : Finset (Fin 4), qWalsh r U * ∏ ℓ ∈ U, bitSign (w ℓ)) := by
          apply Finset.sum_congr rfl; intro w _; rw [← hinv w, sq]
        rw [h1]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        have h2 : ∀ U : Finset (Fin 4),
            ∑ w : Fin 4 → Bool, ruleQ r w * (qWalsh r U * ∏ ℓ ∈ U, bitSign (w ℓ)) = 16 * (qWalsh r U) ^ 2 := by
          intro U
          have : ∑ w : Fin 4 → Bool, ruleQ r w * (qWalsh r U * ∏ ℓ ∈ U, bitSign (w ℓ)) =
              qWalsh r U * ∑ w : Fin 4 → Bool, ruleQ r w * ∏ ℓ ∈ U, bitSign (w ℓ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
          rw [this]; unfold qWalsh; ring
        simp_rw [h2, ← Finset.mul_sum]; ring
      rw [hpar_eq, div_le_one (by norm_num)]
      calc ∑ w : Fin 4 → Bool, (ruleQ r w) ^ 2 ≤ ∑ _w : Fin 4 → Bool, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro w _
            have h0 := ruleQ_nonneg r w; have h1 := ruleQ_le_one r w; nlinarith
        _ = 16 := by simp
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Finset (Fin 4))))
      (f := fun U => |qWalsh r U|)
    have hcard16 : ((Finset.univ : Finset (Finset (Fin 4))).card : ℝ) = 16 := by simp
    rw [hcard16] at hcs
    simp_rw [sq_abs] at hcs
    have hsq : (∑ U : Finset (Fin 4), |qWalsh r U|) ^ 2 ≤ 16 := by linarith
    nlinarith [sq_nonneg ((∑ U : Finset (Fin 4), |qWalsh r U|) - 4),
      Finset.sum_nonneg (s := (Finset.univ : Finset (Finset (Fin 4)))) (fun U _ => abs_nonneg (qWalsh r U))]
  exact ⟨hinv, hodd, hl1⟩

/-- Centered Walsh expansion of `ruleQ r w` around means `μ : Fin 4 → ℝ` (`|μ ℓ| ≤ 1`). -/
lemma ruleQ_centered_expansion (r : Fin 9) (μ : Fin 4 → ℝ) (hμ : ∀ ℓ, |μ ℓ| ≤ 1) :
    let α (T : Finset (Fin 4)) : ℝ :=
      ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin 4) => T ⊆ U),
        qWalsh r U * ∏ ℓ ∈ U \ T, μ ℓ
    (∀ w : Fin 4 → Bool, ruleQ r w = ∑ T : Finset (Fin 4), α T * ∏ ℓ ∈ T, (bitSign (w ℓ) - μ ℓ)) ∧
    (∀ T : Finset (Fin 4), |α T| ≤ 4) ∧
    (∀ (M : ℝ), 0 ≤ M → (∀ ℓ, |μ ℓ| ≤ M) → ∀ ℓ0 : Fin 4, |α {ℓ0}| ≤ 4 * M) := by
  intro α
  obtain ⟨hinv, hodd, hl1⟩ := ruleQ_walsh_props r
  refine ⟨?_, ?_, ?_⟩
  · intro w
    rw [hinv w]
    have hexp : ∀ U : Finset (Fin 4),
        ∏ ℓ ∈ U, bitSign (w ℓ) = ∑ T ∈ U.powerset, (∏ ℓ ∈ U \ T, μ ℓ) * (∏ ℓ ∈ T, (bitSign (w ℓ) - μ ℓ)) := by
      intro U
      have h1 : ∀ ℓ ∈ U, bitSign (w ℓ) = (bitSign (w ℓ) - μ ℓ) + μ ℓ := fun _ _ => by ring
      rw [Finset.prod_congr rfl h1, Finset.prod_add]
      apply Finset.sum_congr rfl; intro T _; ring
    simp_rw [hexp, Finset.mul_sum]
    have hite : ∀ U : Finset (Fin 4),
        ∑ T ∈ U.powerset, qWalsh r U * ((∏ ℓ ∈ U \ T, μ ℓ) * ∏ ℓ ∈ T, (bitSign (w ℓ) - μ ℓ)) =
        ∑ T : Finset (Fin 4), if T ⊆ U then qWalsh r U * (∏ ℓ ∈ U \ T, μ ℓ) * ∏ ℓ ∈ T, (bitSign (w ℓ) - μ ℓ) else 0 := by
      intro U
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter fun T : Finset (Fin 4) => T ⊆ U) = U.powerset := by
        ext T; simp [Finset.mem_powerset]
      rw [hf]; apply Finset.sum_congr rfl; intro T _; ring
    simp_rw [hite]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro T _
    simp only [α, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro U _; split_ifs <;> ring
  · intro T
    calc |α T| ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin 4) => T ⊆ U),
            |qWalsh r U * ∏ ℓ ∈ U \ T, μ ℓ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin 4) => T ⊆ U), |qWalsh r U| := by
          apply Finset.sum_le_sum; intro U _
          rw [abs_mul, Finset.abs_prod]
          exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun ℓ _ => hμ ℓ))
      _ ≤ ∑ U : Finset (Fin 4), |qWalsh r U| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ 4 := hl1
  · intro M hM hμM ℓ0
    calc |α {ℓ0}| ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin 4) => {ℓ0} ⊆ U),
            |qWalsh r U * ∏ ℓ ∈ U \ {ℓ0}, μ ℓ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin 4) => {ℓ0} ⊆ U), |qWalsh r U| * M := by
          apply Finset.sum_le_sum; intro U hU
          by_cases hoddU : U.card % 2 = 1
          · rw [hodd U hoddU]; simp
          · have hsub : {ℓ0} ⊆ U := (Finset.mem_filter.mp hU).2
            have hge1 : 1 ≤ U.card := by simpa using Finset.card_le_card hsub
            have hge2 : 2 ≤ U.card := by omega
            have hsdiff_ne : (U \ {ℓ0}).Nonempty := by
              rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub]; simp; omega
            rcases hsdiff_ne with ⟨ℓ1, hℓ1⟩
            rw [abs_mul, Finset.abs_prod]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            rw [← Finset.mul_prod_erase _ _ hℓ1]
            calc |μ ℓ1| * ∏ x ∈ (U \ {ℓ0}).erase ℓ1, |μ x|
                ≤ |μ ℓ1| * 1 := mul_le_mul_of_nonneg_left
                  (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun ℓ _ => hμ ℓ)) (abs_nonneg _)
              _ ≤ M := by linarith [hμM ℓ1]
      _ = (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin 4) => {ℓ0} ⊆ U), |qWalsh r U|) * M := by
          rw [← Finset.sum_mul]
      _ ≤ (∑ U : Finset (Fin 4), |qWalsh r U|) * M := by
          apply mul_le_mul_of_nonneg_right _ hM
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ 4 * M := mul_le_mul_of_nonneg_right hl1 hM

/-- Elementary inequality: for any `x : ℝ` and `b > 0`, `max (x - b) 0 ≤ x^2 / (4 * b)`. -/
lemma max_sub_le_sq_div_four (x b : ℝ) (hb : 0 < b) :
    max (x - b) 0 ≤ x ^ 2 / (4 * b) := by
  apply max_le _ (by positivity)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * b)]
  nlinarith [sq_nonneg (x - 2 * b)]

/-- Coin-concentration and coordinate-mean bounds for a single rule `r` and target sign `z`. -/
lemma subplotkin_coin_and_mean {k n : ℕ} (hn : 1 ≤ n)
    (F : (Fin k → Bool) → (Fin n → Bool))
    (A : Finset (Fin k → Bool)) (hA : A.Nonempty)
    (i : Fin k) (S : Finset (Fin n)) (r : Fin 9) (z : Bool)
    {h0 : ℝ} (hh0 : 0 < h0) (hh0_le : h0 ≤ 1 / 100)
    (hZ : |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ h0)
    (hno_corr : ∀ U : Finset (Fin n), 1 ≤ U.card → U.card ≤ 2 → Disjoint U S →
      |(∑ x ∈ A, bitSign (x i) * ∏ j ∈ U, bitSign (F x j)) / (A.card : ℝ)| ≤ h0) :
    let Ap := A.filter fun x => x i = false
    let Am := A.filter fun x => x i = true
    let sliceOf (b : Bool) : Finset (Fin k → Bool) := if b then Am else Ap
    let sliceZ (ℓ : Fin 4) : Finset (Fin k → Bool) := sliceOf (if ruleSign r ℓ = 1 then z else !z)
    let Fsign : (Fin k → Bool) → (Fin n → ℝ) := fun x j => bitSign (F x j)
    -- (1) For any fixed (x, aux), E_B[|B_frac - W_frac|] ≤ 1 / (2 √n)
    (∀ (x : Fin k → Bool) (aux : Fin 3 → (Fin k → Bool)),
      ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r x aux) B *
        |((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) -
          ∑ j ∈ Finset.univ \ S, ruleFlipProb F S r x aux j) / (n : ℝ)| ≤
        1 / (2 * Real.sqrt (n : ℝ))) ∧
    -- (2) For every j ∉ S, E_{w ~ sliceZ}[ruleQ r (F w j)] ≤ 189/800 - m_j^2 / 25 + 6 h0
    (∀ j ∉ S,
      (∑ w ∈ Fintype.piFinset sliceZ, ruleQ r (fun ℓ => F (w ℓ) j)) /
        (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) ≤
      189 / 800 - (meanVec Fsign A j) ^ 2 / 25 + 6 * h0) := by
  classical
  intro Ap Am sliceOf sliceZ Fsign
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hAp_ne, hAm_ne, hmom⟩ := cond_slice_nonempty_and_moments F A hA i hh0 (by linarith) hZ
  have hslice_ne : ∀ b : Bool, (sliceOf b).Nonempty := fun b => by cases b <;> assumption
  have hslice_pos : ∀ b : Bool, (0 : ℝ) < ((sliceOf b).card : ℝ) := fun b => Nat.cast_pos.mpr (hslice_ne b).card_pos
  have hsliceZ_pos : ∀ ℓ : Fin 4, (0 : ℝ) < ((sliceZ ℓ).card : ℝ) := fun ℓ => hslice_pos _
  refine ⟨?_, ?_⟩
  · -- Part (1): Cauchy-Schwarz on flipWeight + Bernoulli variance ∑ p_j(1-p_j) ≤ n/4
    intro x aux
    set p := ruleFlipProb F S r x aux
    have hp := ruleFlipProb_bounds F S r x aux
    let diff (B : Fin n → Bool) : ℝ :=
      (∑ j ∈ Finset.univ \ S, ((if B j then (1 : ℝ) else 0) - p j)) / (n : ℝ)
    have hdiff_eq : ∀ B : Fin n → Bool,
        ((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) - ∑ j ∈ Finset.univ \ S, p j) / (n : ℝ) = diff B := by
      intro B; simp only [diff, Finset.sum_sub_distrib]
    simp_rw [hdiff_eq]
    have hvar : ∑ B : Fin n → Bool, flipWeight p B * (diff B) ^ 2 ≤ 1 / (4 * (n : ℝ)) := by
      -- Expand (∑_{j ∉ S} (1_{B j} - p j))^2 = ∑_j ∑_l (1_{B j} - p j)(1_{B l} - p l)
      have hexp : ∑ B : Fin n → Bool, flipWeight p B * (∑ j ∈ Finset.univ \ S, ((if B j then (1 : ℝ) else 0) - p j)) ^ 2 =
          ∑ j ∈ Finset.univ \ S, p j * (1 - p j) := by
        have hsq : ∀ B : Fin n → Bool,
            flipWeight p B * (∑ j ∈ Finset.univ \ S, ((if B j then (1 : ℝ) else 0) - p j)) ^ 2 =
            ∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S,
              flipWeight p B * (((if B j then (1 : ℝ) else 0) - p j) * ((if B l then (1 : ℝ) else 0) - p l)) := by
          intro B; rw [sq, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [hsq]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j hj
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single j]
        · have h1 := sum_flipWeight_mul_prod p {j} (fun u b => ((if b then (1 : ℝ) else 0) - p u) ^ 2)
          simp only [Finset.prod_singleton, ↓reduceIte, Bool.false_eq_true] at h1
          have h2 : ∑ B : Fin n → Bool, flipWeight p B * (((if B j then (1 : ℝ) else 0) - p j) * ((if B j then (1 : ℝ) else 0) - p j)) =
              ∑ B : Fin n → Bool, flipWeight p B * ((if B j then (1 : ℝ) else 0) - p j) ^ 2 := by
            apply Finset.sum_congr rfl; intro B _; rw [sq]
          rw [h2, h1]; ring
        · intro l _ hlj
          have h1 := sum_flipWeight_mul_prod p {j, l} (fun u b => (if b then (1 : ℝ) else 0) - p u)
          simp_rw [Finset.prod_pair (Ne.symm hlj)] at h1
          simp only [↓reduceIte, Bool.false_eq_true] at h1
          have h2 : ∑ B : Fin n → Bool, flipWeight p B * (((if B j then (1 : ℝ) else 0) - p j) * ((if B l then (1 : ℝ) else 0) - p l)) =
              (p j * (1 - p j) + (1 - p j) * (0 - p j)) * (p l * (1 - p l) + (1 - p l) * (0 - p l)) := by
            simpa using h1
          rw [h2]; ring
        · intro h; exact absurd hj h
      have hsum_le : ∑ j ∈ Finset.univ \ S, p j * (1 - p j) ≤ (n : ℝ) / 4 := by
        calc _ ≤ ∑ _j ∈ Finset.univ \ S, (1 / 4 : ℝ) := by
              apply Finset.sum_le_sum; intro j _; nlinarith [sq_nonneg (p j - 1 / 2)]
          _ ≤ ∑ _j : Fin n, (1 / 4 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by norm_num)
          _ = (n : ℝ) / 4 := by simp; ring
      have hrew : ∑ B : Fin n → Bool, flipWeight p B * (diff B) ^ 2 =
          (∑ B : Fin n → Bool, flipWeight p B * (∑ j ∈ Finset.univ \ S, ((if B j then (1 : ℝ) else 0) - p j)) ^ 2) / (n : ℝ) ^ 2 := by
        simp only [diff, div_pow, ← mul_div_assoc, ← Finset.sum_div]
      rw [hrew, hexp, div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by positivity)]
      nlinarith
    -- Weighted Cauchy-Schwarz: (∑ w |d|)^2 ≤ (∑ w) * (∑ w d^2) = ∑ w d^2 ≤ 1 / (4 n)
    have hcs_sq : (∑ B : Fin n → Bool, flipWeight p B * |diff B|) ^ 2 ≤ 1 / (4 * (n : ℝ)) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
        (fun B => Real.sqrt (flipWeight p B)) (fun B => Real.sqrt (flipWeight p B) * |diff B|)
      have hlhs : ∀ B, Real.sqrt (flipWeight p B) * (Real.sqrt (flipWeight p B) * |diff B|) = flipWeight p B * |diff B| := by
        intro B; rw [← mul_assoc, Real.mul_self_sqrt (flipWeight_nonneg hp B)]
      have hr1 : ∀ B, (Real.sqrt (flipWeight p B)) ^ 2 = flipWeight p B :=
        fun B => Real.sq_sqrt (flipWeight_nonneg hp B)
      have hr2 : ∀ B, (Real.sqrt (flipWeight p B) * |diff B|) ^ 2 = flipWeight p B * (diff B) ^ 2 := by
        intro B; rw [mul_pow, Real.sq_sqrt (flipWeight_nonneg hp B), sq_abs]
      simp_rw [hlhs, hr1, hr2, sum_flipWeight, one_mul] at hcs
      exact hcs.trans hvar
    have hnn : 0 ≤ ∑ B : Fin n → Bool, flipWeight p B * |diff B| :=
      Finset.sum_nonneg fun B _ => mul_nonneg (flipWeight_nonneg hp B) (abs_nonneg _)
    calc ∑ B : Fin n → Bool, flipWeight p B * |diff B|
        = Real.sqrt ((∑ B : Fin n → Bool, flipWeight p B * |diff B|) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (1 / (4 * (n : ℝ))) := Real.sqrt_le_sqrt hcs_sq
      _ = 1 / (2 * Real.sqrt (n : ℝ)) := by
          rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num)]
          have : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [this]
  · -- Part (2): Push forward to Fin 4 → Bool, compare with i.i.d. m_j via 4-factor L1, apply lem_nine_rules_budget!
    intro j hjS
    set m := meanVec Fsign A j
    have hm_le1 : |m| ≤ 1 := abs_meanVec_le_one Fsign (fun x u => by simp only [Fsign]; cases F x u <;> simp [bitSign]) A hA j
    let μ (ℓ : Fin 4) : ℝ := (∑ x ∈ sliceZ ℓ, bitSign (F x j)) / ((sliceZ ℓ).card : ℝ)
    have hμ_close : ∀ ℓ : Fin 4, |μ ℓ - m| ≤ 3 * h0 := by
      intro ℓ
      have h1 := hmom (fun x => bitSign (F x j)) (fun x _ => by cases F x j <;> simp [bitSign])
        (by simpa using hno_corr {j} (by simp) (by simp) (Finset.disjoint_singleton_left.mpr hjS))
      have hcase : sliceZ ℓ = Ap ∨ sliceZ ℓ = Am := by
        simp only [sliceZ, sliceOf]; cases (if ruleSign r ℓ = 1 then z else !z) <;> simp
      rcases hcase with h | h <;> simp only [μ, m, Fsign, meanVec, h]
      · exact h1.1
      · exact h1.2.1
    -- Empirical law on Bool for copy ℓ: p_ℓ(b) = (1 + bitSign b * μ ℓ) / 2
    let pEmp (ℓ : Fin 4) (b : Bool) : ℝ := (1 + bitSign b * μ ℓ) / 2
    let pId (b : Bool) : ℝ := (1 + bitSign b * m) / 2
    have hpEmp_eq : ∀ (ℓ : Fin 4) (b : Bool),
        (((sliceZ ℓ).filter fun x => F x j = b).card : ℝ) / ((sliceZ ℓ).card : ℝ) = pEmp ℓ b := by
      intro ℓ b
      have hsum : ∑ x ∈ sliceZ ℓ, (1 + bitSign b * bitSign (F x j)) / 2 =
          (((sliceZ ℓ).filter fun x => F x j = b).card : ℝ) := by
        have h1 : ∀ x ∈ sliceZ ℓ, (1 + bitSign b * bitSign (F x j)) / 2 = if F x j = b then (1 : ℝ) else 0 := by
          intro x _; cases b <;> cases F x j <;> simp [bitSign] <;> norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_boole]
      rw [← hsum, Finset.sum_div]
      simp_rw [add_div]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hpull : ∑ x ∈ sliceZ ℓ, bitSign b * bitSign (F x j) / 2 / ((sliceZ ℓ).card : ℝ) =
          bitSign b * μ ℓ / 2 := by
        simp_rw [div_div]
        have h1 : ∀ x ∈ sliceZ ℓ, bitSign b * bitSign (F x j) / (2 * ((sliceZ ℓ).card : ℝ)) =
            (bitSign b / (2 * ((sliceZ ℓ).card : ℝ))) * bitSign (F x j) := fun _ _ => by ring
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]; dsimp only [μ]; ring
      rw [hpull]; dsimp only [pEmp]
      have h1 : ((sliceZ ℓ).card : ℝ) * (1 / 2 / ((sliceZ ℓ).card : ℝ)) = 1 / 2 := by
        field_simp [(hsliceZ_pos ℓ).ne']
      rw [h1]; ring
    have hpush : (∑ w ∈ Fintype.piFinset sliceZ, ruleQ r (fun ℓ => F (w ℓ) j)) / (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) =
        ∑ v : Fin 4 → Bool, (∏ ℓ : Fin 4, pEmp ℓ (v ℓ)) * ruleQ r v := by
      have hfib : ∑ w ∈ Fintype.piFinset sliceZ, ruleQ r (fun ℓ => F (w ℓ) j) =
          ∑ v : Fin 4 → Bool,
            ((Fintype.piFinset (fun ℓ : Fin 4 => (sliceZ ℓ).filter fun x => F x j = v ℓ)).card : ℝ) * ruleQ r v := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
          (g := fun (w : Fin 4 → (Fin k → Bool)) (ℓ : Fin 4) => F (w ℓ) j) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro v _
        have hfilt : (Fintype.piFinset sliceZ).filter (fun w => (fun ℓ => F (w ℓ) j) = v) =
            Fintype.piFinset (fun ℓ : Fin 4 => (sliceZ ℓ).filter fun x => F x j = v ℓ) := by
          ext w; simp only [Finset.mem_filter, Fintype.mem_piFinset, funext_iff]
          constructor
          · rintro ⟨h1, h2⟩ ℓ; exact ⟨h1 ℓ, h2 ℓ⟩
          · intro h; exact ⟨fun ℓ => (h ℓ).1, fun ℓ => (h ℓ).2⟩
        rw [hfilt]
        have hc : ∀ w ∈ Fintype.piFinset (fun ℓ : Fin 4 => (sliceZ ℓ).filter fun x => F x j = v ℓ),
            ruleQ r (fun ℓ => F (w ℓ) j) = ruleQ r v := by
          intro w hw; congr 1; ext ℓ; exact (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hw) ℓ)).2
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
      rw [hfib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro v _
      rw [Fintype.card_piFinset, Nat.cast_prod, mul_div_right_comm, ← Finset.prod_div_distrib]
      congr 1; apply Finset.prod_congr rfl; intro ℓ _; exact hpEmp_eq ℓ (v ℓ)
    rw [hpush]
    -- Compare ∑ v, (∏ pEmp) * ruleQ r v with ∑ v, (∏ pId) * ruleQ r v using TV ≤ 4 * (3 h0 / 2) = 6 h0!
    have hpEmp_nn : ∀ ℓ b, 0 ≤ pEmp ℓ b := fun ℓ b => by rw [← hpEmp_eq]; positivity
    have hpEmp_sum : ∀ ℓ, ∑ b : Bool, pEmp ℓ b = 1 := fun ℓ => by simp [Fintype.sum_bool, pEmp, bitSign]; ring
    have hpId_nn : ∀ b, 0 ≤ pId b := fun b => by
      simp only [pId]; cases b <;> simp [bitSign] <;> linarith [(abs_le.mp hm_le1).1, (abs_le.mp hm_le1).2]
    have hpId_sum : ∑ b : Bool, pId b = 1 := by simp [Fintype.sum_bool, pId, bitSign]; ring
    have hL1_coord : ∀ ℓ : Fin 4, ∑ b : Bool, |pEmp ℓ b - pId b| ≤ 3 * h0 := by
      intro ℓ; rw [Fintype.sum_bool]
      have h1 : pEmp ℓ true - pId true = -(μ ℓ - m) / 2 := by simp [pEmp, pId, bitSign]; ring
      have h2 : pEmp ℓ false - pId false = (μ ℓ - m) / 2 := by simp [pEmp, pId, bitSign]; ring
      rw [h1, h2, abs_div, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hμ_close ℓ]
    -- Total variation of 4-fold product: ∑_v |∏ pEmp - ∏ pId| ≤ ∑_ℓ ∑_b |pEmp ℓ b - pId b| ≤ 12 h0,
    -- and since 0 ≤ ruleQ ≤ 1, ∑_v (∏ pEmp - ∏ pId) * ruleQ ≤ (1/2) ∑_v |∏ pEmp - ∏ pId| ≤ 6 h0!
    have hL1_prod : ∑ v : Fin 4 → Bool, |∏ ℓ : Fin 4, pEmp ℓ (v ℓ) - ∏ ℓ : Fin 4, pId (v ℓ)| ≤ 12 * h0 := by
      have hstep : ∀ v : Fin 4 → Bool,
          |∏ ℓ : Fin 4, pEmp ℓ (v ℓ) - ∏ ℓ : Fin 4, pId (v ℓ)| ≤
          |pEmp 0 (v 0) - pId (v 0)| * pEmp 1 (v 1) * pEmp 2 (v 2) * pEmp 3 (v 3) +
          pId (v 0) * |pEmp 1 (v 1) - pId (v 1)| * pEmp 2 (v 2) * pEmp 3 (v 3) +
          pId (v 0) * pId (v 1) * |pEmp 2 (v 2) - pId (v 2)| * pEmp 3 (v 3) +
          pId (v 0) * pId (v 1) * pId (v 2) * |pEmp 3 (v 3) - pId (v 3)| := by
        intro v; rw [Fin.prod_univ_four, Fin.prod_univ_four]
        have htel : pEmp 0 (v 0) * pEmp 1 (v 1) * pEmp 2 (v 2) * pEmp 3 (v 3) -
            pId (v 0) * pId (v 1) * pId (v 2) * pId (v 3) =
            (pEmp 0 (v 0) - pId (v 0)) * pEmp 1 (v 1) * pEmp 2 (v 2) * pEmp 3 (v 3) +
            pId (v 0) * (pEmp 1 (v 1) - pId (v 1)) * pEmp 2 (v 2) * pEmp 3 (v 3) +
            pId (v 0) * pId (v 1) * (pEmp 2 (v 2) - pId (v 2)) * pEmp 3 (v 3) +
            pId (v 0) * pId (v 1) * pId (v 2) * (pEmp 3 (v 3) - pId (v 3)) := by ring
        rw [htel]
        have ht1 := abs_add_le ((pEmp 0 (v 0) - pId (v 0)) * pEmp 1 (v 1) * pEmp 2 (v 2) * pEmp 3 (v 3) +
          pId (v 0) * (pEmp 1 (v 1) - pId (v 1)) * pEmp 2 (v 2) * pEmp 3 (v 3) +
          pId (v 0) * pId (v 1) * (pEmp 2 (v 2) - pId (v 2)) * pEmp 3 (v 3))
          (pId (v 0) * pId (v 1) * pId (v 2) * (pEmp 3 (v 3) - pId (v 3)))
        have ht2 := abs_add_le ((pEmp 0 (v 0) - pId (v 0)) * pEmp 1 (v 1) * pEmp 2 (v 2) * pEmp 3 (v 3) +
          pId (v 0) * (pEmp 1 (v 1) - pId (v 1)) * pEmp 2 (v 2) * pEmp 3 (v 3))
          (pId (v 0) * pId (v 1) * (pEmp 2 (v 2) - pId (v 2)) * pEmp 3 (v 3))
        have ht3 := abs_add_le ((pEmp 0 (v 0) - pId (v 0)) * pEmp 1 (v 1) * pEmp 2 (v 2) * pEmp 3 (v 3))
          (pId (v 0) * (pEmp 1 (v 1) - pId (v 1)) * pEmp 2 (v 2) * pEmp 3 (v 3))
        simp only [abs_mul, abs_of_nonneg (hpEmp_nn _ _), abs_of_nonneg (hpId_nn _)] at ht1 ht2 ht3
        linarith
      have hsum4 : ∀ f0 f1 f2 f3 : Bool → ℝ,
          ∑ v : Fin 4 → Bool, f0 (v 0) * f1 (v 1) * f2 (v 2) * f3 (v 3) =
          (∑ b, f0 b) * (∑ b, f1 b) * (∑ b, f2 b) * (∑ b, f3 b) := by
        intro f0 f1 f2 f3
        have h1 : ∀ v : Fin 4 → Bool, f0 (v 0) * f1 (v 1) * f2 (v 2) * f3 (v 3) =
            ∏ ℓ : Fin 4, (![f0, f1, f2, f3] ℓ) (v ℓ) := fun v => by rw [Fin.prod_univ_four]; rfl
        simp_rw [h1, ← Fintype.prod_sum, Fin.prod_univ_four]; rfl
      calc ∑ v : Fin 4 → Bool, |∏ ℓ : Fin 4, pEmp ℓ (v ℓ) - ∏ ℓ : Fin 4, pId (v ℓ)|
          ≤ ∑ v : Fin 4 → Bool,
              (|pEmp 0 (v 0) - pId (v 0)| * pEmp 1 (v 1) * pEmp 2 (v 2) * pEmp 3 (v 3) +
               pId (v 0) * |pEmp 1 (v 1) - pId (v 1)| * pEmp 2 (v 2) * pEmp 3 (v 3) +
               pId (v 0) * pId (v 1) * |pEmp 2 (v 2) - pId (v 2)| * pEmp 3 (v 3) +
               pId (v 0) * pId (v 1) * pId (v 2) * |pEmp 3 (v 3) - pId (v 3)|) :=
            Finset.sum_le_sum fun v _ => hstep v
        _ = (∑ b, |pEmp 0 b - pId b|) + (∑ b, |pEmp 1 b - pId b|) +
            (∑ b, |pEmp 2 b - pId b|) + (∑ b, |pEmp 3 b - pId b|) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
            rw [hsum4 (fun b => |pEmp 0 b - pId b|) (pEmp 1) (pEmp 2) (pEmp 3),
              hsum4 pId (fun b => |pEmp 1 b - pId b|) (pEmp 2) (pEmp 3),
              hsum4 pId pId (fun b => |pEmp 2 b - pId b|) (pEmp 3),
              hsum4 pId pId pId (fun b => |pEmp 3 b - pId b|)]
            simp only [hpEmp_sum, hpId_sum]; ring
        _ ≤ 12 * h0 := by linarith [hL1_coord 0, hL1_coord 1, hL1_coord 2, hL1_coord 3]
    have hdiff_le : ∑ v : Fin 4 → Bool, (∏ ℓ : Fin 4, pEmp ℓ (v ℓ)) * ruleQ r v -
        ∑ v : Fin 4 → Bool, (∏ ℓ : Fin 4, pId (v ℓ)) * ruleQ r v ≤ 6 * h0 := by
      have hzero_sum : ∑ v : Fin 4 → Bool, (∏ ℓ : Fin 4, pEmp ℓ (v ℓ) - ∏ ℓ : Fin 4, pId (v ℓ)) = 0 := by
        rw [Finset.sum_sub_distrib, ← Fintype.prod_sum, ← Fintype.prod_sum]
        simp only [hpEmp_sum, hpId_sum, Finset.prod_const_one, sub_self]
      have hshift : ∑ v : Fin 4 → Bool, (∏ ℓ : Fin 4, pEmp ℓ (v ℓ)) * ruleQ r v -
          ∑ v : Fin 4 → Bool, (∏ ℓ : Fin 4, pId (v ℓ)) * ruleQ r v =
          ∑ v : Fin 4 → Bool, (∏ ℓ : Fin 4, pEmp ℓ (v ℓ) - ∏ ℓ : Fin 4, pId (v ℓ)) * (ruleQ r v - 1 / 2) := by
        rw [← Finset.sum_sub_distrib]
        have h1 : ∀ v, (∏ ℓ : Fin 4, pEmp ℓ (v ℓ)) * ruleQ r v - (∏ ℓ : Fin 4, pId (v ℓ)) * ruleQ r v =
            (∏ ℓ : Fin 4, pEmp ℓ (v ℓ) - ∏ ℓ : Fin 4, pId (v ℓ)) * (ruleQ r v - 1 / 2) +
            (1 / 2) * (∏ ℓ : Fin 4, pEmp ℓ (v ℓ) - ∏ ℓ : Fin 4, pId (v ℓ)) := fun _ => by ring
        rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_add_distrib, ← Finset.mul_sum, hzero_sum, mul_zero, add_zero]
      rw [hshift]
      calc _ ≤ ∑ v : Fin 4 → Bool, |(∏ ℓ : Fin 4, pEmp ℓ (v ℓ) - ∏ ℓ : Fin 4, pId (v ℓ)) * (ruleQ r v - 1 / 2)| :=
            le_trans (le_abs_self _) (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ v : Fin 4 → Bool, |∏ ℓ : Fin 4, pEmp ℓ (v ℓ) - ∏ ℓ : Fin 4, pId (v ℓ)| * (1 / 2) := by
            apply Finset.sum_le_sum; intro v _; rw [abs_mul]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            rw [abs_le]; constructor <;> linarith [ruleQ_nonneg r v, ruleQ_le_one r v]
        _ = (∑ v : Fin 4 → Bool, |∏ ℓ : Fin 4, pEmp ℓ (v ℓ) - ∏ ℓ : Fin 4, pId (v ℓ)|) * (1 / 2) := by
            rw [← Finset.sum_mul]
        _ ≤ 12 * h0 * (1 / 2) := mul_le_mul_of_nonneg_right hL1_prod (by norm_num)
        _ = 6 * h0 := by ring
    have hbud := lem_nine_rules_budget r hm_le1
    linarith

set_option maxHeartbeats 1200000 in
/-- **Step 3, Case 3a (`d^2 ≤ h0`)**: Expected budget excess per rule `r` and target sign `z`
    using variance-slack via `lem_prior_part1` and centered Walsh expansion. -/
lemma subplotkin_excess_case3a {k n : ℕ} (hn : 1 ≤ n)
    (F : (Fin k → Bool) → (Fin n → Bool))
    (A : Finset (Fin k → Bool)) (hA : A.Nonempty)
    (i : Fin k) (S : Finset (Fin n)) (r : Fin 9) (z : Bool)
    {δ h0 d : ℝ} (hδ : 189 / 800 ≤ δ) (hd_eq : d = min (δ - 189 / 800) (1 / 4))
    (hh0 : 0 < h0) (hh0_le : h0 ≤ 1 / 100) (hn_h0 : 1 / h0 ^ 2 ≤ (n : ℝ))
    (hScard : (S.card : ℝ) ≤ (h0 + d / 4) * (n : ℝ))
    (hZ : |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ h0)
    (hno_corr : ∀ U : Finset (Fin n), 1 ≤ U.card → U.card ≤ 2 → Disjoint U S →
      |(∑ x ∈ A, bitSign (x i) * ∏ j ∈ U, bitSign (F x j)) / (A.card : ℝ)| ≤ h0)
    (hfrob : frobNormSq (covMat (fun x j => bitSign (F x j)) A) ≤
      (n : ℝ) ^ 2 * h0 * (biasEnergy (fun x j => bitSign (F x j)) A + h0))
    (hop : ∀ u : Fin n → ℝ, ∑ j : Fin n, (u j) ^ 2 = 1 →
      ∑ j : Fin n, ∑ l : Fin n, u j * covMat (fun x j => bitSign (F x j)) A j l * u l ≤
        2 * Real.exp 1 * (n : ℝ) * h0) :
    let Ap := A.filter fun x => x i = false
    let Am := A.filter fun x => x i = true
    let sliceOf (b : Bool) : Finset (Fin k → Bool) := if b then Am else Ap
    let sliceZ (ℓ : Fin 4) : Finset (Fin k → Bool) := sliceOf (if ruleSign r ℓ = 1 then z else !z)
    (∑ w ∈ Fintype.piFinset sliceZ,
      ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ)) B *
        max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0) /
      (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) ≤ 50008 * h0 := by
  classical
  intro Ap Am sliceOf sliceZ
  set Fsign : (Fin k → Bool) → (Fin n → ℝ) := fun x j => bitSign (F x j)
  set V := biasEnergy Fsign A
  have hV_nn : 0 ≤ V := biasEnergy_nonneg Fsign A
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcardA : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  obtain ⟨hAp_ne, hAm_ne, hmom⟩ := cond_slice_nonempty_and_moments F A hA i hh0 (by linarith) hZ
  have hslice_ne : ∀ b : Bool, (sliceOf b).Nonempty := fun b => by cases b <;> assumption
  have hslice_pos : ∀ b : Bool, (0 : ℝ) < ((sliceOf b).card : ℝ) := fun b => Nat.cast_pos.mpr (hslice_ne b).card_pos
  have hsliceZ_ne : ∀ ℓ : Fin 4, (sliceZ ℓ).Nonempty := fun ℓ => hslice_ne _
  have hsliceZ_pos : ∀ ℓ : Fin 4, (0 : ℝ) < ((sliceZ ℓ).card : ℝ) := fun ℓ => hslice_pos _
  have hden_pos : 0 < ∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ) := Finset.prod_pos fun ℓ _ => hsliceZ_pos ℓ
  -- Slice mass bound: A.card ≤ 3 * (sliceZ ℓ).card (since |E_A[Z]| ≤ h0 ≤ 1/100)
  have hcard3 : ∀ ℓ : Fin 4, (A.card : ℝ) ≤ 3 * ((sliceZ ℓ).card : ℝ) := by
    have hpart : A = Ap ∪ Am := by ext x; simp only [Ap, Am, Finset.mem_union, Finset.mem_filter]; cases x i <;> simp
    have hdisj : Disjoint Ap Am := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
    have hsum_c : (Ap.card : ℝ) + (Am.card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast (by rw [hpart, Finset.card_union_of_disjoint hdisj] : Ap.card + Am.card = A.card)
    have hdiff_c : |(Ap.card : ℝ) - (Am.card : ℝ)| ≤ h0 * (A.card : ℝ) := by
      have hsumZ : ∑ x ∈ A, bitSign (x i) = (Ap.card : ℝ) - (Am.card : ℝ) := by
        rw [hpart, Finset.sum_union hdisj]
        have hp : ∑ x ∈ Ap, bitSign (x i) = (Ap.card : ℝ) := by
          have h1 : ∀ x ∈ Ap, bitSign (x i) = 1 := fun x hx => by simp [(Finset.mem_filter.mp hx).2, bitSign]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hm : ∑ x ∈ Am, bitSign (x i) = -(Am.card : ℝ) := by
          have h1 : ∀ x ∈ Am, bitSign (x i) = -1 := fun x hx => by simp [(Finset.mem_filter.mp hx).2, bitSign]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hp, hm]; ring
      rw [hsumZ, abs_div, abs_of_pos hcardA, div_le_iff₀ hcardA] at hZ
      exact hZ
    intro ℓ
    have hcase : sliceZ ℓ = Ap ∨ sliceZ ℓ = Am := by
      simp only [sliceZ, sliceOf]
      cases (if ruleSign r ℓ = 1 then z else !z) <;> simp
    have hh0A : h0 * (A.card : ℝ) ≤ (1 / 100) * (A.card : ℝ) := mul_le_mul_of_nonneg_right hh0_le hcardA.le
    rcases hcase with h | h <;> rw [h]
    · linarith [(abs_le.mp hdiff_c).1]
    · linarith [(abs_le.mp hdiff_c).2]
  have hsliceZ_sub : ∀ ℓ : Fin 4, sliceZ ℓ ⊆ A := fun ℓ => by
    simp only [sliceZ, sliceOf]; split_ifs <;> exact Finset.filter_subset _ A
  -- Operator & Frobenius bounds on C_ℓ = covMat Fsign (sliceZ ℓ)
  have hC_op : ∀ (ℓ : Fin 4) (u : Fin n → ℝ),
      ∑ j : Fin n, ∑ l : Fin n, u j * covMat Fsign (sliceZ ℓ) j l * u l ≤
        6 * Real.exp 1 * (n : ℝ) * h0 * ∑ j : Fin n, (u j) ^ 2 := by
    intro ℓ u
    have hloew := (slice_cov_op_and_frob Fsign A (sliceZ ℓ) (hsliceZ_ne ℓ) (hsliceZ_sub ℓ) (hcard3 ℓ)).2.1 u
    by_cases hu0 : ∑ j : Fin n, (u j) ^ 2 = 0
    · have hu_zero : ∀ j, u j = 0 := fun j => by
        have h1 : (u j) ^ 2 ≤ 0 := hu0 ▸ Finset.single_le_sum (fun l _ => sq_nonneg (u l)) (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
      simp [hu_zero]
    · have hu_pos : 0 < ∑ j : Fin n, (u j) ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hu0)
      set norm := Real.sqrt (∑ j : Fin n, (u j) ^ 2)
      have hnorm_pos : 0 < norm := Real.sqrt_pos.mpr hu_pos
      have hunit : ∑ j : Fin n, (u j / norm) ^ 2 = 1 := by
        simp_rw [div_pow, ← Finset.sum_div]
        rw [Real.sq_sqrt hu_pos.le, div_self hu_pos.ne']
      have hop_u := hop (fun j => u j / norm) hunit
      have hscale : ∑ j : Fin n, ∑ l : Fin n, u j * covMat Fsign A j l * u l =
          (∑ j : Fin n, (u j) ^ 2) * ∑ j : Fin n, ∑ l : Fin n, (u j / norm) * covMat Fsign A j l * (u l / norm) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _
        have hnsq : norm ^ 2 = ∑ j : Fin n, (u j) ^ 2 := Real.sq_sqrt hu_pos.le
        field_simp [hnorm_pos.ne']; rw [← hnsq]
      rw [hscale] at hloew
      have h1 := mul_le_mul_of_nonneg_left hop_u hu_pos.le
      linarith
  have hC_frob : ∀ ℓ : Fin 4, frobNormSq (covMat Fsign (sliceZ ℓ)) ≤ 9 * (n : ℝ) ^ 2 * h0 * (V + h0) := by
    intro ℓ
    have h1 := (slice_cov_op_and_frob Fsign A (sliceZ ℓ) (hsliceZ_ne ℓ) (hsliceZ_sub ℓ) (hcard3 ℓ)).2.2
    linarith
  have hC_entry : ∀ (ℓ : Fin 4) (j l : Fin n), |covMat Fsign (sliceZ ℓ) j l| ≤ 1 := by
    intro ℓ j l
    have h1 : ∀ x ∈ sliceZ ℓ, |Fsign x j - meanVec Fsign (sliceZ ℓ) j| ≤ 2 := fun x _ => by
      have hm := abs_meanVec_le_one Fsign (fun a b => by simp only [Fsign]; cases F a b <;> simp [bitSign]) (sliceZ ℓ) (hsliceZ_ne ℓ) j
      have hf : |Fsign x j| = 1 := by simp only [Fsign]; cases F x j <;> simp [bitSign]
      linarith [abs_sub (Fsign x j) (meanVec Fsign (sliceZ ℓ) j)]
    -- Actually Cov(±1, ±1) = E[XY] - E[X]E[Y] ∈ [-1, 1] by Cauchy-Schwarz on Var(X) = 1 - m_X^2 ≤ 1!
    have hvar1 : ∀ u : Fin n, covMat Fsign (sliceZ ℓ) u u ≤ 1 := by
      intro u; unfold covMat
      have hrew : (∑ x ∈ sliceZ ℓ, (Fsign x u - meanVec Fsign (sliceZ ℓ) u) * (Fsign x u - meanVec Fsign (sliceZ ℓ) u)) /
          ((sliceZ ℓ).card : ℝ) = 1 - (meanVec Fsign (sliceZ ℓ) u) ^ 2 := by
        have hsq : ∀ x ∈ sliceZ ℓ, (Fsign x u - meanVec Fsign (sliceZ ℓ) u) * (Fsign x u - meanVec Fsign (sliceZ ℓ) u) =
            1 - 2 * meanVec Fsign (sliceZ ℓ) u * Fsign x u + (meanVec Fsign (sliceZ ℓ) u) ^ 2 := by
          intro x _; have hf2 : (Fsign x u) ^ 2 = 1 := by simp only [Fsign]; cases F x u <;> simp [bitSign]
          linear_combination hf2
        rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul, nsmul_eq_mul, mul_one]
        unfold meanVec; field_simp [(hsliceZ_pos ℓ).ne']; ring
      rw [hrew]; linarith [sq_nonneg (meanVec Fsign (sliceZ ℓ) u)]
    -- Cauchy-Schwarz: |Cov(X, Y)|^2 ≤ Var(X) Var(Y) ≤ 1
    have hcs : (covMat Fsign (sliceZ ℓ) j l) ^ 2 ≤ covMat Fsign (sliceZ ℓ) j j * covMat Fsign (sliceZ ℓ) l l := by
      unfold covMat
      rw [div_pow, div_mul_div_comm, ← sq]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have h := Finset.sum_mul_sq_le_sq_mul_sq (sliceZ ℓ)
        (fun x => Fsign x j - meanVec Fsign (sliceZ ℓ) j)
        (fun x => Fsign x l - meanVec Fsign (sliceZ ℓ) l)
      simpa only [sq] using h
    have hle1 : (covMat Fsign (sliceZ ℓ) j l) ^ 2 ≤ 1 := by
      have hvj : 0 ≤ covMat Fsign (sliceZ ℓ) j j := by
        unfold covMat; exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (hsliceZ_pos ℓ).le
      have hvl : 0 ≤ covMat Fsign (sliceZ ℓ) l l := by
        unfold covMat; exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (hsliceZ_pos ℓ).le
      nlinarith [hvar1 j, hvar1 l]
    rw [← sq_abs] at hle1; nlinarith [sq_nonneg (|covMat Fsign (sliceZ ℓ) j l| - 1), abs_nonneg (covMat Fsign (sliceZ ℓ) j l)]
  -- Coin concentration & coordinate mean bounds
  obtain ⟨hcoin, hmean_q⟩ := subplotkin_coin_and_mean hn F A hA i S r z hh0 hh0_le hZ hno_corr
  -- Define W_frac(w) and W'(w) = W_frac(w) + (1/n) ∑_{j ∈ S} (189/800 - m_j^2 / 25)
  let Wfrac (w : Fin 4 → (Fin k → Bool)) : ℝ :=
    (∑ j ∈ Finset.univ \ S, ruleQ r (fun ℓ => F (w ℓ) j)) / (n : ℝ)
  let W' (w : Fin 4 → (Fin k → Bool)) : ℝ :=
    Wfrac w + (∑ j ∈ S, (189 / 800 - (meanVec Fsign A j) ^ 2 / 25)) / (n : ℝ)
  let E_W' : ℝ := (∑ w ∈ Fintype.piFinset sliceZ, W' w) / (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ))
  have hW_le_W' : ∀ w, Wfrac w ≤ W' w := by
    intro w
    have hsum_nn : 0 ≤ ∑ j ∈ S, (189 / 800 - (meanVec Fsign A j) ^ 2 / 25) :=
      Finset.sum_nonneg fun j _ => by
        have hm := abs_meanVec_le_one Fsign (fun a b => by simp only [Fsign]; cases F a b <;> simp [bitSign]) A hA j
        have hm2 : (meanVec Fsign A j) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hm
        linarith
    simp only [W']; linarith [div_nonneg hsum_nn hn_pos.le]
  have hEW'_le : E_W' ≤ 189 / 800 - V / 25 + 6 * h0 := by
    have hsplit : E_W' =
        (∑ j ∈ Finset.univ \ S, (∑ w ∈ Fintype.piFinset sliceZ, ruleQ r (fun ℓ => F (w ℓ) j)) /
          (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ))) / (n : ℝ) +
        (∑ j ∈ S, (189 / 800 - (meanVec Fsign A j) ^ 2 / 25)) / (n : ℝ) := by
      simp only [E_W', W', Wfrac, Finset.sum_add_distrib, add_div, Finset.sum_const, Fintype.card_piFinset,
        nsmul_eq_mul, Nat.cast_prod, mul_div_cancel_left₀ _ hden_pos.ne']
      congr 1; rw [← Finset.sum_div, Finset.sum_comm, div_div, mul_comm, ← div_div, Finset.sum_div]
    rw [hsplit, ← add_div]
    have hle1 : ∑ j ∈ Finset.univ \ S, (∑ w ∈ Fintype.piFinset sliceZ, ruleQ r (fun ℓ => F (w ℓ) j)) /
        (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) ≤
        ∑ j ∈ Finset.univ \ S, (189 / 800 - (meanVec Fsign A j) ^ 2 / 25 + 6 * h0) :=
      Finset.sum_le_sum fun j hj => hmean_q j (Finset.mem_sdiff.mp hj).2
    have hle2 : ∑ j ∈ S, (189 / 800 - (meanVec Fsign A j) ^ 2 / 25) ≤
        ∑ j ∈ S, (189 / 800 - (meanVec Fsign A j) ^ 2 / 25 + 6 * h0) :=
      Finset.sum_le_sum fun _ _ => by linarith
    have hunion : ∑ j ∈ Finset.univ \ S, (189 / 800 - (meanVec Fsign A j) ^ 2 / 25 + 6 * h0) +
        ∑ j ∈ S, (189 / 800 - (meanVec Fsign A j) ^ 2 / 25 + 6 * h0) =
        ∑ j : Fin n, (189 / 800 - (meanVec Fsign A j) ^ 2 / 25 + 6 * h0) := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ S)]
    have htot : (∑ j : Fin n, (189 / 800 - (meanVec Fsign A j) ^ 2 / 25 + 6 * h0)) / (n : ℝ) =
        189 / 800 - V / 25 + 6 * h0 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, V, biasEnergy]
      field_simp [hn_pos.ne']
    calc _ ≤ (∑ j : Fin n, (189 / 800 - (meanVec Fsign A j) ^ 2 / 25 + 6 * h0)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hn_pos.le
      _ = 189 / 800 - V / 25 + 6 * h0 := htot
  -- Variance of W' via centered Walsh expansion!
  let μj (j : Fin n) (ℓ : Fin 4) : ℝ := meanVec Fsign (sliceZ ℓ) j
  let αj (j : Fin n) (T : Finset (Fin 4)) : ℝ :=
    ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin 4) => T ⊆ U),
      qWalsh r U * ∏ ℓ ∈ U \ T, μj j ℓ
  let YT (T : Finset (Fin 4)) (w : Fin 4 → (Fin k → Bool)) : ℝ :=
    (∑ j ∈ Finset.univ \ S, αj j T * ∏ ℓ ∈ T, (Fsign (w ℓ) j - μj j ℓ)) / (n : ℝ)
  have hW'_decomp : ∀ w : Fin 4 → (Fin k → Bool), W' w - E_W' = ∑ T ∈ Finset.univ.erase ∅, YT T w := by
    -- First show Wfrac w = ∑ T : Finset (Fin 4), YT T w
    have hWf : ∀ w, Wfrac w = ∑ T : Finset (Fin 4), YT T w := by
      intro w; simp only [Wfrac, YT, ← Finset.sum_div]; congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      have hμ1 : ∀ ℓ, |μj j ℓ| ≤ 1 := fun ℓ =>
        abs_meanVec_le_one Fsign (fun a b => by simp only [Fsign]; cases F a b <;> simp [bitSign]) (sliceZ ℓ) (hsliceZ_ne ℓ) j
      have hce := ruleQ_centered_expansion r (μj j) hμ1
      dsimp only at hce
      exact hce.1 (fun ℓ => F (w ℓ) j)
    -- Next show E[YT T] = 0 for every nonempty T!
    have hYT_zero : ∀ T : Finset (Fin 4), T.Nonempty → ∑ w ∈ Fintype.piFinset sliceZ, YT T w = 0 := by
      intro T hTne
      simp only [YT, ← Finset.sum_div]; rw [Finset.sum_comm]
      apply div_eq_zero_iff.mpr; left
      apply Finset.sum_eq_zero; intro j _
      rw [← Finset.mul_sum]
      apply mul_eq_zero_of_right
      have hfac : ∑ w ∈ Fintype.piFinset sliceZ, ∏ ℓ ∈ T, (Fsign (w ℓ) j - μj j ℓ) =
          ∏ ℓ : Fin 4, ∑ x ∈ sliceZ ℓ, (if ℓ ∈ T then Fsign x j - μj j ℓ else 1) := by
        have h1 : ∀ (w : Fin 4 → (Fin k → Bool)),
            ∏ ℓ ∈ T, (Fsign (w ℓ) j - μj j ℓ) = ∏ ℓ : Fin 4, if ℓ ∈ T then Fsign (w ℓ) j - μj j ℓ else 1 := by
          intro w; rw [Finset.prod_ite_mem, Finset.univ_inter]
        simp_rw [h1]; exact sum_piFinset_prod sliceZ (fun ℓ x => if ℓ ∈ T then Fsign x j - μj j ℓ else 1)
      rw [hfac]
      rcases hTne with ⟨ℓ0, hℓ0⟩
      apply Finset.prod_eq_zero (Finset.mem_univ ℓ0)
      rw [Finset.sum_congr rfl (fun x _ => if_pos hℓ0), Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      simp only [μj, meanVec]; rw [mul_div_cancel₀ _ (hsliceZ_pos ℓ0).ne', sub_self]
    have hE_eq : E_W' = YT ∅ (fun _ => fun _ => false) + (∑ j ∈ S, (189 / 800 - (meanVec Fsign A j) ^ 2 / 25)) / (n : ℝ) := by
      simp only [E_W', W', Finset.sum_add_distrib, add_div, Finset.sum_const, Fintype.card_piFinset,
        nsmul_eq_mul, Nat.cast_prod, mul_div_cancel_left₀ _ hden_pos.ne']
      congr 1
      simp_rw [hWf]; rw [Finset.sum_comm]
      rw [Finset.sum_eq_single ∅]
      · have hconst : ∀ w, YT ∅ w = YT ∅ (fun _ => fun _ => false) := fun w => by simp [YT]
        rw [Finset.sum_congr rfl (fun w _ => hconst w), Finset.sum_const, Fintype.card_piFinset,
          nsmul_eq_mul, Nat.cast_prod, mul_div_cancel_left₀ _ hden_pos.ne']
      · intro T _ hne; exact hYT_zero T (Finset.nonempty_iff_ne_empty.mpr hne)
      · intro h; exact absurd (Finset.mem_univ ∅) h
    intro w
    have hconst : YT ∅ w = YT ∅ (fun _ => fun _ => false) := by simp [YT]
    rw [show W' w = Wfrac w + (∑ j ∈ S, (189 / 800 - (meanVec Fsign A j) ^ 2 / 25)) / (n : ℝ) from rfl,
      hWf w, hE_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), hconst]; ring
  -- Pairwise orthogonality of YT T1, YT T2 for T1 ≠ T2
  have hYT_orth : ∀ T1 T2 : Finset (Fin 4), T1 ≠ T2 →
      ∑ w ∈ Fintype.piFinset sliceZ, YT T1 w * YT T2 w = 0 := by
    intro T1 T2 hne
    have hex : ∃ ℓ0 : Fin 4, (ℓ0 ∈ T1 ∧ ℓ0 ∉ T2) ∨ (ℓ0 ∈ T2 ∧ ℓ0 ∉ T1) := by
      by_contra h; push Not at h; apply hne; ext ℓ
      constructor
      · intro h1; exact (h ℓ).1 h1
      · intro h2; exact (h ℓ).2 h2
    simp only [YT, div_mul_div_comm, ← Finset.sum_div]
    apply div_eq_zero_iff.mpr; left
    have hexp : ∀ (w : Fin 4 → (Fin k → Bool)), (∑ j ∈ Finset.univ \ S, αj j T1 * ∏ ℓ ∈ T1, (Fsign (w ℓ) j - μj j ℓ)) *
        (∑ l ∈ Finset.univ \ S, αj l T2 * ∏ ℓ ∈ T2, (Fsign (w ℓ) l - μj l ℓ)) =
        ∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S, αj j T1 * αj l T2 *
          ∏ ℓ : Fin 4, (if ℓ ∈ T1 then Fsign (w ℓ) j - μj j ℓ else 1) *
            (if ℓ ∈ T2 then Fsign (w ℓ) l - μj l ℓ else 1) := by
      intro w; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro j _
    rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro l _
    rw [← Finset.mul_sum,
      sum_piFinset_prod sliceZ (fun ℓ x => (if ℓ ∈ T1 then Fsign x j - μj j ℓ else 1) *
        (if ℓ ∈ T2 then Fsign x l - μj l ℓ else 1))]
    apply mul_eq_zero_of_right
    rcases hex with ⟨ℓ0, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩
    · apply Finset.prod_eq_zero (Finset.mem_univ ℓ0)
      have hc : ∀ x ∈ sliceZ ℓ0, (if ℓ0 ∈ T1 then Fsign x j - μj j ℓ0 else 1) *
          (if ℓ0 ∈ T2 then Fsign x l - μj l ℓ0 else 1) = Fsign x j - μj j ℓ0 := fun x _ => by simp [h1, h2]
      rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      simp only [μj, meanVec]; rw [mul_div_cancel₀ _ (hsliceZ_pos ℓ0).ne', sub_self]
    · apply Finset.prod_eq_zero (Finset.mem_univ ℓ0)
      have hc : ∀ x ∈ sliceZ ℓ0, (if ℓ0 ∈ T1 then Fsign x j - μj j ℓ0 else 1) *
          (if ℓ0 ∈ T2 then Fsign x l - μj l ℓ0 else 1) = Fsign x l - μj l ℓ0 := fun x _ => by simp [h1, h2]
      rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      simp only [μj, meanVec]; rw [mul_div_cancel₀ _ (hsliceZ_pos ℓ0).ne', sub_self]
  -- Exact formula for E[YT T ^ 2]
  have hYT_sq : ∀ T : Finset (Fin 4),
      (∑ w ∈ Fintype.piFinset sliceZ, (YT T w) ^ 2) / (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) =
      (∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S, αj j T * αj l T *
        ∏ ℓ ∈ T, covMat Fsign (sliceZ ℓ) j l) / (n : ℝ) ^ 2 := by
    intro T
    have hexp : ∀ w, (YT T w) ^ 2 = (∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S, αj j T * αj l T *
        ∏ ℓ : Fin 4, if ℓ ∈ T then (Fsign (w ℓ) j - μj j ℓ) * (Fsign (w ℓ) l - μj l ℓ) else 1) / (n : ℝ) ^ 2 := by
      intro w; simp only [YT, div_pow]; congr 1
      rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _
      have hp : ∏ ℓ : Fin 4, (if ℓ ∈ T then (Fsign (w ℓ) j - μj j ℓ) * (Fsign (w ℓ) l - μj l ℓ) else 1) =
          (∏ ℓ ∈ T, (Fsign (w ℓ) j - μj j ℓ)) * (∏ ℓ ∈ T, (Fsign (w ℓ) l - μj l ℓ)) := by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib]
      rw [hp]; ring
    simp_rw [hexp, ← Finset.sum_div]
    rw [div_right_comm]; congr 1
    rw [Finset.sum_comm, Finset.sum_div]; apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm, Finset.sum_div]; apply Finset.sum_congr rfl; intro l _
    rw [← Finset.mul_sum,
      sum_piFinset_prod sliceZ (fun ℓ x => if ℓ ∈ T then (Fsign x j - μj j ℓ) * (Fsign x l - μj l ℓ) else 1),
      mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ T)]
    · apply Finset.prod_congr rfl; intro ℓ hℓ
      rw [Finset.sum_congr rfl (fun x _ => if_pos hℓ)]; rfl
    · intro ℓ _ hℓ
      rw [Finset.sum_congr rfl (fun x _ => if_neg hℓ), Finset.sum_const, nsmul_eq_mul, mul_one,
        div_self (hsliceZ_pos ℓ).ne']
  -- Bound E[YT T ^ 2] for |T| = 1 (≤ 600 h0 (V + h0)) and |T| ≥ 2 (≤ 144 h0 (V + h0))
  have hYT_var_le : ∀ T ∈ Finset.univ.erase (∅ : Finset (Fin 4)),
      (∑ w ∈ Fintype.piFinset sliceZ, (YT T w) ^ 2) / (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) ≤
      if T.card = 1 then 600 * h0 * (V + h0) else 144 * h0 * (V + h0) := by
    intro T hT
    rw [hYT_sq T]
    have hTne : T ≠ ∅ := (Finset.mem_erase.mp hT).1
    have hTpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTne)
    split_ifs with hT1
    · rcases Finset.card_eq_one.mp hT1 with ⟨ℓ0, rfl⟩
      simp only [Finset.prod_singleton]
      let v : Fin n → ℝ := fun j => if j ∈ Finset.univ \ S then αj j {ℓ0} else 0
      have hv_eq : ∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S, αj j {ℓ0} * αj l {ℓ0} * covMat Fsign (sliceZ ℓ0) j l =
          ∑ j : Fin n, ∑ l : Fin n, v j * covMat Fsign (sliceZ ℓ0) j l * v l := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ S))]
        · apply Finset.sum_congr rfl; intro j hj
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ S))]
          · apply Finset.sum_congr rfl; intro l hl; simp only [v, hj, hl, ↓reduceIte]; ring
          · intro l _ hl; simp only [v, hl, ↓reduceIte, mul_zero]
        · intro j _ hj; apply Finset.sum_eq_zero; intro l _; simp only [v, hj, ↓reduceIte, zero_mul]
      rw [hv_eq]
      have hv_norm : ∑ j : Fin n, (v j) ^ 2 ≤ 32 * (n : ℝ) * (V + 9 * h0 ^ 2) := by
        have hpt : ∀ j : Fin n, (v j) ^ 2 ≤ 32 * ((meanVec Fsign A j) ^ 2 + 9 * h0 ^ 2) := by
          intro j; simp only [v]; split_ifs with hj
          · have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
            have hμ1 : ∀ ℓ, |μj j ℓ| ≤ 1 := fun ℓ =>
              abs_meanVec_le_one Fsign (fun a b => by simp only [Fsign]; cases F a b <;> simp [bitSign]) (sliceZ ℓ) (hsliceZ_ne ℓ) j
            have hμM : ∀ ℓ, |μj j ℓ| ≤ |meanVec Fsign A j| + 3 * h0 := by
              intro ℓ
              have h1 := hmom (fun x => bitSign (F x j)) (fun x _ => by cases F x j <;> simp [bitSign])
                (by simpa using hno_corr {j} (by simp) (by simp) (Finset.disjoint_singleton_left.mpr hjS))
              have hcase : sliceZ ℓ = Ap ∨ sliceZ ℓ = Am := by
                simp only [sliceZ, sliceOf]
                cases (if ruleSign r ℓ = 1 then z else !z) <;> simp
              have hcl : |μj j ℓ - meanVec Fsign A j| ≤ 3 * h0 := by
                rcases hcase with h | h <;> simp only [μj, Fsign, meanVec, h]
                · exact h1.1
                · exact h1.2.1
              have htri := abs_add_le (meanVec Fsign A j) (μj j ℓ - meanVec Fsign A j)
              have heq : meanVec Fsign A j + (μj j ℓ - meanVec Fsign A j) = μj j ℓ := by ring
              rw [heq] at htri; linarith
            have hce := ruleQ_centered_expansion r (μj j) hμ1
            dsimp only at hce
            have hα := hce.2.2 (|meanVec Fsign A j| + 3 * h0) (by positivity) hμM ℓ0
            have hsq : (αj j {ℓ0}) ^ 2 ≤ (4 * (|meanVec Fsign A j| + 3 * h0)) ^ 2 := by
              rw [← sq_abs (αj j {ℓ0})]; exact pow_le_pow_left₀ (abs_nonneg _) hα 2
            nlinarith [sq_nonneg (|meanVec Fsign A j| - 3 * h0), sq_abs (meanVec Fsign A j)]
          · rw [zero_pow (by norm_num)]; positivity
        calc ∑ j : Fin n, (v j) ^ 2
            ≤ ∑ j : Fin n, 32 * ((meanVec Fsign A j) ^ 2 + 9 * h0 ^ 2) := Finset.sum_le_sum fun j _ => hpt j
          _ = 32 * ((∑ j : Fin n, (meanVec Fsign A j) ^ 2) + (n : ℝ) * (9 * h0 ^ 2)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
          _ = 32 * (n : ℝ) * (V + 9 * h0 ^ 2) := by
              simp only [V, biasEnergy]; field_simp [hn_pos.ne']
      have hop_v := hC_op ℓ0 v
      have hexp3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h9h : 9 * h0 ^ 2 ≤ h0 := by nlinarith
      rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
      calc ∑ j : Fin n, ∑ l : Fin n, v j * covMat Fsign (sliceZ ℓ0) j l * v l
          ≤ 6 * Real.exp 1 * (n : ℝ) * h0 * ∑ j : Fin n, (v j) ^ 2 := hop_v
        _ ≤ 6 * 3 * (n : ℝ) * h0 * (32 * (n : ℝ) * (V + h0)) := by
            have h1 : 6 * Real.exp 1 * (n : ℝ) * h0 ≤ 6 * 3 * (n : ℝ) * h0 := by
              have : 0 ≤ 6 * (n : ℝ) * h0 := by positivity
              nlinarith
            have h2 : ∑ j : Fin n, (v j) ^ 2 ≤ 32 * (n : ℝ) * (V + h0) := by nlinarith
            exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ ≤ 600 * h0 * (V + h0) * (n : ℝ) ^ 2 := by
            have : 0 ≤ h0 * (V + h0) * (n : ℝ) ^ 2 := by positivity
            nlinarith
    · -- |T| ≥ 2: pick distinct ℓ1, ℓ2 ∈ T, bound |α| ≤ 4 and other |C_ℓ| ≤ 1, then Cauchy-Schwarz!
      have hTge2 : 2 ≤ T.card := by omega
      obtain ⟨ℓ1, hℓ1, ℓ2, hℓ2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
      have hpt : ∀ j l : Fin n, αj j T * αj l T * ∏ ℓ ∈ T, covMat Fsign (sliceZ ℓ) j l ≤
          16 * (|covMat Fsign (sliceZ ℓ1) j l| * |covMat Fsign (sliceZ ℓ2) j l|) := by
        intro j l
        have hμ1 : ∀ u ℓ, |μj u ℓ| ≤ 1 := fun u ℓ =>
          abs_meanVec_le_one Fsign (fun a b => by simp only [Fsign]; cases F a b <;> simp [bitSign]) (sliceZ ℓ) (hsliceZ_ne ℓ) u
        have hcej := ruleQ_centered_expansion r (μj j) (hμ1 j); dsimp only at hcej
        have hcel := ruleQ_centered_expansion r (μj l) (hμ1 l); dsimp only at hcel
        have hαj : |αj j T| ≤ 4 := hcej.2.1 T
        have hαl : |αj l T| ≤ 4 := hcel.2.1 T
        have hprod_le : |∏ ℓ ∈ T, covMat Fsign (sliceZ ℓ) j l| ≤
            |covMat Fsign (sliceZ ℓ1) j l| * |covMat Fsign (sliceZ ℓ2) j l| := by
          rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ hℓ1]
          have hℓ2' : ℓ2 ∈ T.erase ℓ1 := Finset.mem_erase.mpr ⟨h12.symm, hℓ2⟩
          rw [← Finset.mul_prod_erase _ _ hℓ2', ← mul_assoc]
          exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun ℓ _ => hC_entry ℓ j l))
        calc _ ≤ |αj j T * αj l T * ∏ ℓ ∈ T, covMat Fsign (sliceZ ℓ) j l| := le_abs_self _
          _ = |αj j T| * |αj l T| * |∏ ℓ ∈ T, covMat Fsign (sliceZ ℓ) j l| := by rw [abs_mul, abs_mul]
          _ ≤ (4 * 4) * (|covMat Fsign (sliceZ ℓ1) j l| * |covMat Fsign (sliceZ ℓ2) j l|) :=
              mul_le_mul (mul_le_mul hαj hαl (abs_nonneg _) (by norm_num)) hprod_le (abs_nonneg _) (by norm_num)
          _ = 16 * (|covMat Fsign (sliceZ ℓ1) j l| * |covMat Fsign (sliceZ ℓ2) j l|) := by ring
      have hsum_cs : ∑ j : Fin n, ∑ l : Fin n, |covMat Fsign (sliceZ ℓ1) j l| * |covMat Fsign (sliceZ ℓ2) j l| ≤
          9 * (n : ℝ) ^ 2 * h0 * (V + h0) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
          (fun p => |covMat Fsign (sliceZ ℓ1) p.1 p.2|) (fun p => |covMat Fsign (sliceZ ℓ2) p.1 p.2|)
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hcs
        simp_rw [sq_abs] at hcs
        have hf1 := hC_frob ℓ1; have hf2 := hC_frob ℓ2
        have hsq : (∑ j : Fin n, ∑ l : Fin n, |covMat Fsign (sliceZ ℓ1) j l| * |covMat Fsign (sliceZ ℓ2) j l|) ^ 2 ≤
            (9 * (n : ℝ) ^ 2 * h0 * (V + h0)) ^ 2 := by
          unfold frobNormSq at hf1 hf2
          conv_rhs => rw [sq]
          exact hcs.trans (mul_le_mul hf1 hf2 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
        have hnn : 0 ≤ ∑ j : Fin n, ∑ l : Fin n, |covMat Fsign (sliceZ ℓ1) j l| * |covMat Fsign (sliceZ ℓ2) j l| :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
        have hrhs_nn : 0 ≤ 9 * (n : ℝ) ^ 2 * h0 * (V + h0) := by positivity
        nlinarith [sq_nonneg ((∑ j : Fin n, ∑ l : Fin n, |covMat Fsign (sliceZ ℓ1) j l| * |covMat Fsign (sliceZ ℓ2) j l|) -
          9 * (n : ℝ) ^ 2 * h0 * (V + h0))]
      rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
      calc ∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S, αj j T * αj l T * ∏ ℓ ∈ T, covMat Fsign (sliceZ ℓ) j l
          ≤ ∑ j ∈ Finset.univ \ S, ∑ l ∈ Finset.univ \ S, 16 * (|covMat Fsign (sliceZ ℓ1) j l| * |covMat Fsign (sliceZ ℓ2) j l|) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hpt j l
        _ ≤ ∑ j : Fin n, ∑ l : Fin n, 16 * (|covMat Fsign (sliceZ ℓ1) j l| * |covMat Fsign (sliceZ ℓ2) j l|) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
            |> le_trans (Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
                mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (abs_nonneg _))))
        _ = 16 * ∑ j : Fin n, ∑ l : Fin n, |covMat Fsign (sliceZ ℓ1) j l| * |covMat Fsign (sliceZ ℓ2) j l| := by
            simp_rw [← Finset.mul_sum]
        _ ≤ 16 * (9 * (n : ℝ) ^ 2 * h0 * (V + h0)) := mul_le_mul_of_nonneg_left hsum_cs (by norm_num)
        _ = 144 * h0 * (V + h0) * (n : ℝ) ^ 2 := by ring
  -- Total variance Var(W') ≤ 4000 * h0 * (V + h0)
  have hVarW' : (∑ w ∈ Fintype.piFinset sliceZ, (W' w - E_W') ^ 2) / (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) ≤
      4000 * h0 * (V + h0) := by
    simp_rw [hW'_decomp]
    have hsq_sum : ∑ w ∈ Fintype.piFinset sliceZ, (∑ T ∈ Finset.univ.erase (∅ : Finset (Fin 4)), YT T w) ^ 2 =
        ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin 4)), ∑ w ∈ Fintype.piFinset sliceZ, (YT T w) ^ 2 := by
      have hexp : ∀ w, (∑ T ∈ Finset.univ.erase (∅ : Finset (Fin 4)), YT T w) ^ 2 =
          ∑ T1 ∈ Finset.univ.erase (∅ : Finset (Fin 4)), ∑ T2 ∈ Finset.univ.erase (∅ : Finset (Fin 4)), YT T1 w * YT T2 w := by
        intro w; rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro T1 _; rw [Finset.mul_sum]
      simp_rw [hexp]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro T1 hT1
      rw [Finset.sum_comm, Finset.sum_eq_single T1]
      · simp_rw [sq]
      · intro T2 _ hne; exact hYT_orth T1 T2 hne.symm
      · intro h; exact absurd hT1 h
    rw [hsq_sum, Finset.sum_div]
    calc _ ≤ ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin 4)),
            (if T.card = 1 then 600 * h0 * (V + h0) else 144 * h0 * (V + h0)) :=
          Finset.sum_le_sum hYT_var_le
      _ ≤ 4000 * h0 * (V + h0) := by
          have hcard1 : ((Finset.univ.erase (∅ : Finset (Fin 4))).filter fun T => T.card = 1).card = 4 := by decide
          have hcard2 : ((Finset.univ.erase (∅ : Finset (Fin 4))).filter fun T => T.card ≠ 1).card = 11 := by decide
          have hsplit : ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin 4)),
              (if T.card = 1 then 600 * h0 * (V + h0) else 144 * h0 * (V + h0)) =
              (((Finset.univ.erase (∅ : Finset (Fin 4))).filter fun T => T.card = 1).card : ℝ) * (600 * h0 * (V + h0)) +
              (((Finset.univ.erase (∅ : Finset (Fin 4))).filter fun T => T.card ≠ 1).card : ℝ) * (144 * h0 * (V + h0)) := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          rw [hsplit, hcard1, hcard2]; norm_num
          have : 0 ≤ h0 * (V + h0) := by positivity
          linarith
  -- Bound E[max (W' - 189/800) 0] ≤ 50006 * h0
  have hEW'_pos : (∑ w ∈ Fintype.piFinset sliceZ, max (W' w - 189 / 800) 0) /
      (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) ≤ 50006 * h0 := by
    have hpt : ∀ w, max (W' w - 189 / 800) 0 ≤ max ((W' w - E_W') - V / 25) 0 + 6 * h0 := by
      intro w; apply max_le _ (by linarith [le_max_right ((W' w - E_W') - V / 25) 0])
      linarith [le_max_left ((W' w - E_W') - V / 25) 0, hEW'_le]
    have hstep1 : (∑ w ∈ Fintype.piFinset sliceZ, max (W' w - 189 / 800) 0) / (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) ≤
        (∑ w ∈ Fintype.piFinset sliceZ, max ((W' w - E_W') - V / 25) 0) / (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) + 6 * h0 := by
      calc _ ≤ (∑ w ∈ Fintype.piFinset sliceZ, (max ((W' w - E_W') - V / 25) 0 + 6 * h0)) / (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => hpt w) hden_pos.le
        _ = _ := by
            rw [Finset.sum_add_distrib, add_div, Finset.sum_const, Fintype.card_piFinset,
              nsmul_eq_mul, Nat.cast_prod, mul_div_cancel_left₀ _ hden_pos.ne']
    have hstep2 : (∑ w ∈ Fintype.piFinset sliceZ, max ((W' w - E_W') - V / 25) 0) /
        (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) ≤ 50000 * h0 := by
      by_cases hV : V ≤ h0
      · -- V ≤ h0: E[max(ξ - V/25, 0)] ≤ E[|ξ|] ≤ √Var(W') ≤ √(8000 h0^2) ≤ 90 h0 ≤ 50000 h0!
        have hcs := sq_sum_le_card_mul_sum_sq (s := Fintype.piFinset sliceZ) (f := fun w => |W' w - E_W'|)
        rw [Fintype.card_piFinset, Nat.cast_prod] at hcs
        simp_rw [sq_abs] at hcs
        have hsq_le : ((∑ w ∈ Fintype.piFinset sliceZ, |W' w - E_W'|) / (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ))) ^ 2 ≤
            8000 * h0 ^ 2 := by
          rw [div_pow, div_le_iff₀ (sq_pos_of_pos hden_pos)]
          have h1 : ∑ w ∈ Fintype.piFinset sliceZ, (W' w - E_W') ^ 2 ≤
              (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) * (4000 * h0 * (V + h0)) := by
            rwa [div_le_iff₀ hden_pos, mul_comm] at hVarW'
          calc (∑ w ∈ Fintype.piFinset sliceZ, |W' w - E_W'|) ^ 2
              ≤ (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) * ∑ w ∈ Fintype.piFinset sliceZ, (W' w - E_W') ^ 2 := hcs
            _ ≤ (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) * ((∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) * (4000 * h0 * (V + h0))) :=
                mul_le_mul_of_nonneg_left h1 hden_pos.le
            _ ≤ 8000 * h0 ^ 2 * (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) ^ 2 := by
                have hvh : 4000 * h0 * (V + h0) ≤ 8000 * h0 ^ 2 := by nlinarith
                have h2 := mul_le_mul_of_nonneg_left hvh (sq_nonneg (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)))
                linarith
        have hEabs : (∑ w ∈ Fintype.piFinset sliceZ, |W' w - E_W'|) / (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) ≤ 90 * h0 := by
          have hnn : 0 ≤ (∑ w ∈ Fintype.piFinset sliceZ, |W' w - E_W'|) / (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) :=
            div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hden_pos.le
          nlinarith [sq_nonneg ((∑ w ∈ Fintype.piFinset sliceZ, |W' w - E_W'|) / (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) - 90 * h0)]
        have hle_abs : ∑ w ∈ Fintype.piFinset sliceZ, max ((W' w - E_W') - V / 25) 0 ≤
            ∑ w ∈ Fintype.piFinset sliceZ, |W' w - E_W'| := by
          apply Finset.sum_le_sum; intro w _
          exact max_le (by linarith [le_abs_self (W' w - E_W')]) (abs_nonneg _)
        calc _ ≤ (∑ w ∈ Fintype.piFinset sliceZ, |W' w - E_W'|) / (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) :=
              div_le_div_of_nonneg_right hle_abs hden_pos.le
          _ ≤ 90 * h0 := hEabs
          _ ≤ 50000 * h0 := by linarith
      · push Not at hV
        have hVpos : 0 < V := lt_trans hh0 hV
        have hVne : V ≠ 0 := hVpos.ne'
        -- V > h0: max(ξ - V/25, 0) ≤ 25 * ξ^2 / (4 V)
        have hle_sq : ∑ w ∈ Fintype.piFinset sliceZ, max ((W' w - E_W') - V / 25) 0 ≤
            (25 / (4 * V)) * ∑ w ∈ Fintype.piFinset sliceZ, (W' w - E_W') ^ 2 := by
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro w _
          have h := max_sub_le_sq_div_four (W' w - E_W') (V / 25) (by positivity)
          have heq : (W' w - E_W') ^ 2 / (4 * (V / 25)) = 25 / (4 * V) * (W' w - E_W') ^ 2 := by
            field_simp [hVne]
          linarith
        calc _ ≤ ((25 / (4 * V)) * ∑ w ∈ Fintype.piFinset sliceZ, (W' w - E_W') ^ 2) / (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) :=
              div_le_div_of_nonneg_right hle_sq hden_pos.le
          _ = (25 / (4 * V)) * ((∑ w ∈ Fintype.piFinset sliceZ, (W' w - E_W') ^ 2) / (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ))) := by
              rw [mul_div_assoc]
          _ ≤ (25 / (4 * V)) * (4000 * h0 * (V + h0)) := mul_le_mul_of_nonneg_left hVarW' (by positivity)
          _ ≤ (25 / (4 * V)) * (8000 * h0 * V) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
          _ = 50000 * h0 := by field_simp [hVne]; ring
    linarith
  -- Combine with coin concentration (≤ 1/(2√n) ≤ h0/2) and |S|/n + 189/800 - δ ≤ h0!
  have h12n : 1 / (2 * Real.sqrt (n : ℝ)) ≤ h0 / 2 := by
    have hsq : 1 / h0 ≤ Real.sqrt (n : ℝ) := by
      calc 1 / h0 = Real.sqrt ((1 / h0) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = Real.sqrt (1 / h0 ^ 2) := by rw [div_pow, one_pow]
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn_h0
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 1 ≤ h0 * Real.sqrt (n : ℝ) := by rwa [div_le_iff₀ hh0, mul_comm] at hsq
    linarith
  have hd_le : d ≤ δ - 189 / 800 := hd_eq ▸ min_le_left _ _
  have hd_nn : 0 ≤ d := hd_eq ▸ le_min (by linarith) (by norm_num)
  have hS_gap : (S.card : ℝ) / (n : ℝ) + 189 / 800 - δ ≤ h0 := by
    have h1 : (S.card : ℝ) / (n : ℝ) ≤ h0 + d / 4 := (div_le_iff₀ hn_pos).mpr hScard
    linarith
  have hpt_B : ∀ (w : Fin 4 → (Fin k → Bool)) (B : Fin n → Bool),
      max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0 ≤
      |((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) -
        ∑ j ∈ Finset.univ \ S, ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ) j) / (n : ℝ)| +
      max (W' w - 189 / 800) 0 + h0 := by
    intro w B
    have hW_eq : (∑ j ∈ Finset.univ \ S, ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ) j) / (n : ℝ) = Wfrac w := by
      simp only [Wfrac]; congr 1; apply Finset.sum_congr rfl; intro j hj
      unfold ruleFlipProb; rw [if_neg (Finset.mem_sdiff.mp hj).2]
      congr 1; ext ℓ; fin_cases ℓ <;> rfl
    have h0_nn : 0 ≤ |((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) -
        ∑ j ∈ Finset.univ \ S, ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ) j) / (n : ℝ)| +
        max (W' w - 189 / 800) 0 + h0 := by
      have ha := abs_nonneg (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) -
        ∑ j ∈ Finset.univ \ S, ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ) j) / (n : ℝ))
      have hm := le_max_right (W' w - 189 / 800) 0
      linarith
    apply max_le _ h0_nn
    have habs := le_abs_self (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) -
        ∑ j ∈ Finset.univ \ S, ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ) j) / (n : ℝ))
    have hmax := le_max_left (W' w - 189 / 800) 0
    have hleW := hW_le_W' w
    rw [add_div]
    conv_lhs at habs => rw [sub_div, hW_eq]
    linarith
  calc (∑ w ∈ Fintype.piFinset sliceZ, ∑ B : Fin n → Bool,
        flipWeight (ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ)) B *
          max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0) /
        (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ))
      ≤ (∑ w ∈ Fintype.piFinset sliceZ, (1 / (2 * Real.sqrt (n : ℝ)) + max (W' w - 189 / 800) 0 + h0)) /
          (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) := by
        apply div_le_div_of_nonneg_right _ hden_pos.le
        apply Finset.sum_le_sum; intro w _
        calc ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ)) B *
              max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0
            ≤ ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ)) B *
                (|((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) -
                  ∑ j ∈ Finset.univ \ S, ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ) j) / (n : ℝ)| +
                max (W' w - 189 / 800) 0 + h0) := by
              apply Finset.sum_le_sum; intro B _
              exact mul_le_mul_of_nonneg_left (hpt_B w B) (flipWeight_nonneg (ruleFlipProb_bounds F S r _ _) B)
          _ = (∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ)) B *
                |((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) -
                  ∑ j ∈ Finset.univ \ S, ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ) j) / (n : ℝ)|) +
              max (W' w - 189 / 800) 0 + h0 := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_flipWeight, one_mul]
          _ ≤ 1 / (2 * Real.sqrt (n : ℝ)) + max (W' w - 189 / 800) 0 + h0 := by
              linarith [hcoin (w 0) (fun ℓ => w ℓ.succ)]
    _ = 1 / (2 * Real.sqrt (n : ℝ)) +
        (∑ w ∈ Fintype.piFinset sliceZ, max (W' w - 189 / 800) 0) / (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) + h0 := by
        simp_rw [Finset.sum_add_distrib, add_div, Finset.sum_const, Fintype.card_piFinset,
          nsmul_eq_mul, Nat.cast_prod, mul_div_cancel_left₀ _ hden_pos.ne']
    _ ≤ 50008 * h0 := by linarith

set_option maxHeartbeats 1200000 in
/-- **Step 3, Case 3b (`d^2 > h0`)**: Expected budget excess per rule `r` and target sign `z`
    using the 4-step Doob martingale and the sub-Gaussian tail from `lem_prior_part2`. -/
lemma subplotkin_excess_case3b {k n : ℕ} (hn : 1 ≤ n)
    (F : (Fin k → Bool) → (Fin n → Bool))
    (A : Finset (Fin k → Bool)) (hA : A.Nonempty)
    (i : Fin k) (S : Finset (Fin n)) (r : Fin 9) (z : Bool)
    {δ h0 d lam : ℝ} (hδ : 189 / 800 ≤ δ) (hd_eq : d = min (δ - 189 / 800) (1 / 4))
    (hh0 : 0 < h0) (hh0_le : h0 ≤ 1 / 100) (hn_h0 : 1 / h0 ^ 2 ≤ (n : ℝ))
    (hd_gt : h0 < d ^ 2) (hlam_eq : lam = d ^ 2 / (256 * Real.log (2 / h0)))
    (hScard : (S.card : ℝ) ≤ (h0 + d / 4) * (n : ℝ))
    (hZ : |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ h0)
    (hno_corr : ∀ U : Finset (Fin n), 1 ≤ U.card → U.card ≤ 2 → Disjoint U S →
      |(∑ x ∈ A, bitSign (x i) * ∏ j ∈ U, bitSign (F x j)) / (A.card : ℝ)| ≤ h0)
    (htail : ∀ u : Fin n → ℝ, ∑ j : Fin n, (u j) ^ 2 = 1 → ∀ x > 0,
      ((A.filter fun a => |∑ j : Fin n, u j * (bitSign (F a j) - meanVec (fun x j => bitSign (F x j)) A j)| ≥ x).card : ℝ) /
        (A.card : ℝ) ≤ 2 * Real.exp 1 * Real.exp (-(x ^ 2) / ((n : ℝ) * lam))) :
    let Ap := A.filter fun x => x i = false
    let Am := A.filter fun x => x i = true
    let sliceOf (b : Bool) : Finset (Fin k → Bool) := if b then Am else Ap
    let sliceZ (ℓ : Fin 4) : Finset (Fin k → Bool) := sliceOf (if ruleSign r ℓ = 1 then z else !z)
    (∑ w ∈ Fintype.piFinset sliceZ,
      ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ)) B *
        max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0) /
      (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) ≤ 18 * h0 := by
  classical
  intro Ap Am sliceOf sliceZ
  set Fsign : (Fin k → Bool) → (Fin n → ℝ) := fun x j => bitSign (F x j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcardA : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hd_nn : 0 ≤ d := hd_eq ▸ le_min (by linarith) (by norm_num)
  have hd_pos : 0 < d := by
    by_contra h0'; push Not at h0'
    have : d = 0 := le_antisymm h0' hd_nn
    rw [this] at hd_gt; norm_num at hd_gt; linarith
  have hlog_pos : 0 < Real.log (2 / h0) := Real.log_pos (by rw [lt_div_iff₀ hh0]; linarith)
  have hlam_pos : 0 < lam := by rw [hlam_eq]; positivity
  obtain ⟨hAp_ne, hAm_ne, hmom⟩ := cond_slice_nonempty_and_moments F A hA i hh0 (by linarith) hZ
  have hslice_ne : ∀ b : Bool, (sliceOf b).Nonempty := fun b => by cases b <;> assumption
  have hslice_pos : ∀ b : Bool, (0 : ℝ) < ((sliceOf b).card : ℝ) := fun b => Nat.cast_pos.mpr (hslice_ne b).card_pos
  have hsliceZ_ne : ∀ ℓ : Fin 4, (sliceZ ℓ).Nonempty := fun ℓ => hslice_ne _
  have hsliceZ_pos : ∀ ℓ : Fin 4, (0 : ℝ) < ((sliceZ ℓ).card : ℝ) := fun ℓ => hslice_pos _
  have hden_pos : 0 < ∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ) := Finset.prod_pos fun ℓ _ => hsliceZ_pos ℓ
  have hcard3 : ∀ ℓ : Fin 4, (A.card : ℝ) ≤ 3 * ((sliceZ ℓ).card : ℝ) := by
    have hpart : A = Ap ∪ Am := by ext x; simp only [Ap, Am, Finset.mem_union, Finset.mem_filter]; cases x i <;> simp
    have hdisj : Disjoint Ap Am := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
    have hsum_c : (Ap.card : ℝ) + (Am.card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast (by rw [hpart, Finset.card_union_of_disjoint hdisj] : Ap.card + Am.card = A.card)
    have hdiff_c : |(Ap.card : ℝ) - (Am.card : ℝ)| ≤ h0 * (A.card : ℝ) := by
      have hsumZ : ∑ x ∈ A, bitSign (x i) = (Ap.card : ℝ) - (Am.card : ℝ) := by
        rw [hpart, Finset.sum_union hdisj]
        have hp : ∑ x ∈ Ap, bitSign (x i) = (Ap.card : ℝ) := by
          have h1 : ∀ x ∈ Ap, bitSign (x i) = 1 := fun x hx => by simp [(Finset.mem_filter.mp hx).2, bitSign]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hm : ∑ x ∈ Am, bitSign (x i) = -(Am.card : ℝ) := by
          have h1 : ∀ x ∈ Am, bitSign (x i) = -1 := fun x hx => by simp [(Finset.mem_filter.mp hx).2, bitSign]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hp, hm]; ring
      rw [hsumZ, abs_div, abs_of_pos hcardA, div_le_iff₀ hcardA] at hZ
      exact hZ
    intro ℓ
    have hcase : sliceZ ℓ = Ap ∨ sliceZ ℓ = Am := by
      simp only [sliceZ, sliceOf]
      cases (if ruleSign r ℓ = 1 then z else !z) <;> simp
    have hh0A : h0 * (A.card : ℝ) ≤ (1 / 100) * (A.card : ℝ) := mul_le_mul_of_nonneg_right hh0_le hcardA.le
    rcases hcase with h | h <;> rw [h]
    · linarith [(abs_le.mp hdiff_c).1]
    · linarith [(abs_le.mp hdiff_c).2]
  have hsliceZ_sub : ∀ ℓ : Fin 4, sliceZ ℓ ⊆ A := fun ℓ => by
    simp only [sliceZ, sliceOf]; split_ifs <;> exact Finset.filter_subset _ A
  obtain ⟨hcoin, hmean_q⟩ := subplotkin_coin_and_mean hn F A hA i S r z hh0 hh0_le hZ hno_corr
  -- Define 4-step Doob martingale M_t(w) for t = 0, 1, 2, 3, 4!
  let Wfrac (w : Fin 4 → (Fin k → Bool)) : ℝ :=
    (∑ j ∈ Finset.univ \ S, ruleQ r (fun ℓ => F (w ℓ) j)) / (n : ℝ)
  let condAvg (t : ℕ) (w : Fin 4 → (Fin k → Bool)) : ℝ :=
    (∑ v ∈ Fintype.piFinset sliceZ, Wfrac (fun ℓ => if ℓ.val < t then w ℓ else v ℓ)) /
      (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ))
  have hM4 : ∀ w, condAvg 4 w = Wfrac w := by
    intro w; simp only [condAvg]
    have h1 : ∀ (v : Fin 4 → (Fin k → Bool)), (fun ℓ : Fin 4 => if ℓ.val < 4 then w ℓ else v ℓ) = w := fun v => by
      ext ℓ; simp [ℓ.isLt]
    simp_rw [h1, Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul, Nat.cast_prod,
      mul_div_cancel_left₀ _ hden_pos.ne']
  have hM0 : ∀ w, condAvg 0 w ≤ 189 / 800 + 6 * h0 := by
    intro w; simp only [condAvg, Nat.not_lt_zero, ↓reduceIte, Wfrac]
    rw [← Finset.sum_div, Finset.sum_comm, div_right_comm]
    calc _ ≤ (∑ j ∈ Finset.univ \ S, (189 / 800 - (meanVec Fsign A j) ^ 2 / 25 + 6 * h0)) / (n : ℝ) := by
          apply div_le_div_of_nonneg_right _ hn_pos.le
          rw [Finset.sum_div]; exact Finset.sum_le_sum fun j hj => hmean_q j (Finset.mem_sdiff.mp hj).2
      _ ≤ (∑ _j : Fin n, (189 / 800 + 6 * h0)) / (n : ℝ) := by
          apply div_le_div_of_nonneg_right _ hn_pos.le
          exact le_trans (Finset.sum_le_sum fun j _ => by linarith [sq_nonneg (meanVec Fsign A j)])
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity))
      _ = 189 / 800 + 6 * h0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hn_pos.ne']
  -- Step bound for each ℓ : Fin 4: P(condAvg (ℓ+1) w - condAvg ℓ w > d/16 + 3/2 * h0) ≤ h0!
  have hstep_tail : ∀ ℓ : Fin 4,
      (((Fintype.piFinset sliceZ).filter fun w => d / 16 + (3 / 2) * h0 < condAvg (ℓ.val + 1) w - condAvg ℓ.val w).card : ℝ) /
        (∏ m : Fin 4, ((sliceZ m).card : ℝ)) ≤ h0 := by
    intro ℓ
    -- Condition on all coordinates except ℓ: split piFinset sliceZ into (w_other, x_ℓ ∈ sliceZ ℓ)!
    -- Actually, we can bound the fiber over each fixed w_other directly:
    -- for fixed w, let h_j(b) := avg_{v ∈ piFinset sliceZ} ruleQ r (update_ℓ b (if m < ℓ then w m else v m))
    -- Then condAvg (ℓ+1) w - condAvg ℓ w = (1/n) ∑_{j ∉ S} β_j (Fsign (w ℓ) j - μ_{j, ℓ}) where |β_j| ≤ 1/2!
    let h_coord (w : Fin 4 → (Fin k → Bool)) (j : Fin n) (b : Bool) : ℝ :=
      (∑ v ∈ Fintype.piFinset sliceZ,
        ruleQ r (fun m : Fin 4 => if m = ℓ then b else if m.val < ℓ.val then F (w m) j else F (v m) j)) /
      (∏ m : Fin 4, ((sliceZ m).card : ℝ))
    have hh_bds : ∀ w j b, 0 ≤ h_coord w j b ∧ h_coord w j b ≤ 1 := by
      intro w j b; constructor
      · exact div_nonneg (Finset.sum_nonneg fun _ _ => ruleQ_nonneg r _) hden_pos.le
      · rw [div_le_one hden_pos]
        calc ∑ v ∈ Fintype.piFinset sliceZ, _ ≤ ∑ _v ∈ Fintype.piFinset sliceZ, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => ruleQ_le_one r _
          _ = ∏ m : Fin 4, ((sliceZ m).card : ℝ) := by simp [Fintype.card_piFinset, Nat.cast_prod]
    let β_coord (w : Fin 4 → (Fin k → Bool)) (j : Fin n) : ℝ :=
      if j ∈ Finset.univ \ S then (h_coord w j false - h_coord w j true) / 2 else 0
    have hβ_le : ∀ w j, |β_coord w j| ≤ 1 / 2 := by
      intro w j; simp only [β_coord]; split_ifs
      · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2), abs_le]
        have hf := hh_bds w j false; have ht := hh_bds w j true
        constructor <;> linarith
      · norm_num
    -- Key identity: condAvg (ℓ+1) w - condAvg ℓ w = (1/n) ∑ j, β_coord w j * (Fsign (w ℓ) j - meanVec Fsign (sliceZ ℓ) j)!
    have hdiff_eq : ∀ w : Fin 4 → (Fin k → Bool),
        condAvg (ℓ.val + 1) w - condAvg ℓ.val w =
        (∑ j : Fin n, β_coord w j * (Fsign (w ℓ) j - meanVec Fsign (sliceZ ℓ) j)) / (n : ℝ) := by
      intro w
      -- For any j ∉ S, h_coord w j (F (w ℓ) j) - avg_{x ∈ sliceZ ℓ} h_coord w j (F x j) = β_coord w j * (Fsign (w ℓ) j - μ_{j, ℓ})
      have haff : ∀ j ∈ Finset.univ \ S, ∀ b : Bool,
          h_coord w j b = (h_coord w j false + h_coord w j true) / 2 + β_coord w j * bitSign b := by
        intro j hj b; simp only [β_coord, hj, ↓reduceIte]; cases b <;> simp [bitSign] <;> ring
      have hM1 : condAvg (ℓ.val + 1) w = (∑ j ∈ Finset.univ \ S, h_coord w j (F (w ℓ) j)) / (n : ℝ) := by
        simp only [condAvg, Wfrac, h_coord, ← Finset.sum_div]; rw [div_right_comm]; congr 1
        rw [Finset.sum_comm]; congr 1; apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro v _; congr 1; ext m
        by_cases hmeq : m = ℓ
        · subst hmeq; simp
        · have hlt : (m.val < ℓ.val + 1) ↔ (m.val < ℓ.val) := by
            have : m.val ≠ ℓ.val := fun h => hmeq (Fin.ext h)
            omega
          by_cases hlt' : m.val < ℓ.val
          · simp only [hmeq, hlt.mpr hlt', hlt', ↓reduceIte]
          · simp only [hmeq, show ¬ m.val < ℓ.val + 1 by omega, hlt', ↓reduceIte]
      have hM0' : condAvg ℓ.val w =
          (∑ j ∈ Finset.univ \ S, (∑ x ∈ sliceZ ℓ, h_coord w j (F x j)) / ((sliceZ ℓ).card : ℝ)) / (n : ℝ) := by
        simp only [condAvg, Wfrac, h_coord]
        rw [← Finset.sum_div, div_right_comm]; congr 1
        rw [Finset.sum_comm, Finset.sum_div]; apply Finset.sum_congr rfl; intro j _
        -- Averaging h_coord w j (F x j) over x ∈ sliceZ ℓ replaces coordinate ℓ of v by x, leaving the same average over piFinset sliceZ!
        rw [← Finset.sum_div, div_div, mul_comm ((∏ m : Fin 4, ((sliceZ m).card : ℝ)))]
        have hswap : ∑ x ∈ sliceZ ℓ, ∑ v ∈ Fintype.piFinset sliceZ,
            ruleQ r (fun m : Fin 4 => if m = ℓ then F x j else if m.val < ℓ.val then F (w m) j else F (v m) j) =
            ((sliceZ ℓ).card : ℝ) * ∑ v ∈ Fintype.piFinset sliceZ,
            ruleQ r (fun m : Fin 4 => if m.val < ℓ.val then F (w m) j else F (v m) j) := by
          -- Bijection (x, v) ↦ (v ℓ, Function.update v ℓ x) on sliceZ ℓ × piFinset sliceZ!
          rw [Finset.mul_sum]
          have h1 : ∀ v ∈ Fintype.piFinset sliceZ,
              ((sliceZ ℓ).card : ℝ) * ruleQ r (fun m : Fin 4 => if m.val < ℓ.val then F (w m) j else F (v m) j) =
              ∑ _x ∈ sliceZ ℓ, ruleQ r (fun m : Fin 4 => if m.val < ℓ.val then F (w m) j else F (v m) j) := fun _ _ => by
            rw [Finset.sum_const, nsmul_eq_mul]
          rw [Finset.sum_congr rfl h1]
          conv_rhs => rw [Finset.sum_comm]
          rw [← Finset.sum_product', ← Finset.sum_product']
          apply Finset.sum_bij (fun (p : (Fin k → Bool) × (Fin 4 → (Fin k → Bool))) _ => (p.2 ℓ, Function.update p.2 ℓ p.1))
          · rintro ⟨x, v⟩ hp
            simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
            refine ⟨hp.2 ℓ, fun m => ?_⟩
            by_cases hm : m = ℓ
            · subst hm; simpa using hp.1
            · simpa [hm] using hp.2 m
          · rintro ⟨x1, v1⟩ _ ⟨x2, v2⟩ _ heq
            simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨h1, h2⟩
            apply Prod.ext
            · have := congrFun h2 ℓ; simpa using this
            · funext m; by_cases hm : m = ℓ
              · subst hm; exact h1
              · have := congrFun h2 m; simpa [hm] using this
          · rintro ⟨x, v⟩ hp
            simp only [Finset.mem_product, Fintype.mem_piFinset] at hp
            refine ⟨(v ℓ, Function.update v ℓ x), ?_, ?_⟩
            · simp only [Finset.mem_product, Fintype.mem_piFinset]
              refine ⟨hp.2 ℓ, fun m => ?_⟩
              by_cases hm : m = ℓ
              · subst hm; simpa using hp.1
              · simpa [hm] using hp.2 m
            · apply Prod.ext
              · simp
              · funext m; by_cases hm : m = ℓ <;> simp [hm]
          · rintro ⟨x, v⟩ _; congr 1; ext m
            by_cases hm : m = ℓ
            · subst hm; simp
            · simp [hm]
        rw [hswap, mul_div_mul_left _ _ (hsliceZ_pos ℓ).ne']
        congr 1; apply Finset.sum_congr rfl; intro v _; congr 1; ext m; split_ifs <;> rfl
      rw [hM1, hM0', ← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ S))]
      · apply Finset.sum_congr rfl; intro j hj
        rw [haff j hj (F (w ℓ) j)]
        have havg : (∑ x ∈ sliceZ ℓ, h_coord w j (F x j)) / ((sliceZ ℓ).card : ℝ) =
            (h_coord w j false + h_coord w j true) / 2 + β_coord w j * meanVec Fsign (sliceZ ℓ) j := by
          rw [Finset.sum_congr rfl (fun x _ => haff j hj (F x j)), Finset.sum_add_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum, add_div, mul_div_cancel_left₀ _ (hsliceZ_pos ℓ).ne', mul_div_assoc]; rfl
        rw [havg]; simp only [Fsign]; ring
      · intro j _ hj; simp only [β_coord, hj, ↓reduceIte, zero_mul]
    -- Note β_coord w j does NOT depend on w ℓ!
    have hβ_indep : ∀ (w : Fin 4 → (Fin k → Bool)) (x : Fin k → Bool) (j : Fin n),
        β_coord (Function.update w ℓ x) j = β_coord w j := by
      intro w x j; simp only [β_coord, h_coord]; split_ifs with hj
      · have heq_b : ∀ b : Bool,
            (∑ v ∈ Fintype.piFinset sliceZ,
              ruleQ r (fun m : Fin 4 => if m = ℓ then b else if m.val < ℓ.val then F (Function.update w ℓ x m) j else F (v m) j)) /
            (∏ m : Fin 4, ((sliceZ m).card : ℝ)) =
            (∑ v ∈ Fintype.piFinset sliceZ,
              ruleQ r (fun m : Fin 4 => if m = ℓ then b else if m.val < ℓ.val then F (w m) j else F (v m) j)) /
            (∏ m : Fin 4, ((sliceZ m).card : ℝ)) := by
          intro b; congr 1; apply Finset.sum_congr rfl; intro v _; congr 1; ext m
          by_cases hm : m = ℓ <;> simp [hm]
        rw [heq_b false, heq_b true]
      · rfl
    -- For ANY fixed w, the fraction of x ∈ sliceZ ℓ with (1/n) ∑ j, β_coord w j * (Fsign x j - μ_{j, ℓ}) > d/16 + 3/2 * h0 is ≤ h0!
    have hfiber_tail : ∀ w : Fin 4 → (Fin k → Bool),
        (((sliceZ ℓ).filter fun x =>
          d / 16 + (3 / 2) * h0 < (∑ j : Fin n, β_coord w j * (Fsign x j - meanVec Fsign (sliceZ ℓ) j)) / (n : ℝ)).card : ℝ) ≤
        h0 * ((sliceZ ℓ).card : ℝ) := by
      intro w
      -- Replace meanVec Fsign (sliceZ ℓ) j by meanVec Fsign A j: shifts sum by ≤ n * (1/2) * (3 h0) = (3/2) h0 n!
      have hshift : ∀ x : Fin k → Bool,
          (∑ j : Fin n, β_coord w j * (Fsign x j - meanVec Fsign (sliceZ ℓ) j)) / (n : ℝ) ≤
          |∑ j : Fin n, β_coord w j * (Fsign x j - meanVec Fsign A j)| / (n : ℝ) + (3 / 2) * h0 := by
        intro x
        have hdecomp : ∑ j : Fin n, β_coord w j * (Fsign x j - meanVec Fsign (sliceZ ℓ) j) =
            (∑ j : Fin n, β_coord w j * (Fsign x j - meanVec Fsign A j)) +
            (∑ j : Fin n, β_coord w j * (meanVec Fsign A j - meanVec Fsign (sliceZ ℓ) j)) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
        have hrem : ∑ j : Fin n, β_coord w j * (meanVec Fsign A j - meanVec Fsign (sliceZ ℓ) j) ≤ (3 / 2) * h0 * (n : ℝ) := by
          calc _ ≤ ∑ j : Fin n, |β_coord w j * (meanVec Fsign A j - meanVec Fsign (sliceZ ℓ) j)| :=
                le_trans (le_abs_self _) (Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ _j : Fin n, ((3 / 2) * h0) := by
                apply Finset.sum_le_sum; intro j _
                by_cases hj : j ∈ Finset.univ \ S
                · have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
                  have h1 := hmom (fun y => bitSign (F y j)) (fun y _ => by cases F y j <;> simp [bitSign])
                    (by simpa using hno_corr {j} (by simp) (by simp) (Finset.disjoint_singleton_left.mpr hjS))
                  have hcase : sliceZ ℓ = Ap ∨ sliceZ ℓ = Am := by
                    simp only [sliceZ, sliceOf]; cases (if ruleSign r ℓ = 1 then z else !z) <;> simp
                  have hcl : |meanVec Fsign A j - meanVec Fsign (sliceZ ℓ) j| ≤ 3 * h0 := by
                    rw [abs_sub_comm]
                    rcases hcase with h | h <;> simp only [Fsign, meanVec, h]
                    · exact h1.1
                    · exact h1.2.1
                  rw [abs_mul]; linarith [mul_le_mul (hβ_le w j) hcl (abs_nonneg _) (by norm_num)]
                · simp only [β_coord, hj, ↓reduceIte, zero_mul, abs_zero]; positivity
            _ = (3 / 2) * h0 * (n : ℝ) := by simp [mul_comm]
        rw [hdecomp, add_div]
        have h1 := div_le_div_of_nonneg_right (le_abs_self (∑ j : Fin n, β_coord w j * (Fsign x j - meanVec Fsign A j))) hn_pos.le
        have h2 := div_le_div_of_nonneg_right hrem hn_pos.le
        rw [mul_div_cancel_right₀ _ hn_pos.ne'] at h2; linarith
      set normSq := ∑ j : Fin n, (β_coord w j) ^ 2
      have hnorm_le : normSq ≤ (n : ℝ) / 4 := by
        calc normSq ≤ ∑ _j : Fin n, (1 / 4 : ℝ) := by
              apply Finset.sum_le_sum; intro j _
              have h := hβ_le w j; rw [← sq_abs (β_coord w j)]; nlinarith [abs_nonneg (β_coord w j)]
          _ = (n : ℝ) / 4 := by simp; ring
      by_cases hns0 : normSq = 0
      · have hβ0 : ∀ j, β_coord w j = 0 := fun j => by
          have h1 : (β_coord w j) ^ 2 ≤ 0 := hns0 ▸ Finset.single_le_sum (fun l _ => sq_nonneg (β_coord w l)) (Finset.mem_univ j)
          exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
        have hempty : ((sliceZ ℓ).filter fun x =>
            d / 16 + (3 / 2) * h0 < (∑ j : Fin n, β_coord w j * (Fsign x j - meanVec Fsign (sliceZ ℓ) j)) / (n : ℝ)) = ∅ := by
          ext x; simp only [hβ0, zero_mul, Finset.sum_const_zero, zero_div, Finset.mem_filter,
            Finset.notMem_empty, iff_false, not_and, not_lt]; intro _; positivity
        rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
      · have hns_pos : 0 < normSq := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hns0)
        set norm := Real.sqrt normSq
        have hnorm_pos : 0 < norm := Real.sqrt_pos.mpr hns_pos
        have hunit : ∑ j : Fin n, (β_coord w j / norm) ^ 2 = 1 := by
          simp_rw [div_pow, ← Finset.sum_div]
          rw [Real.sq_sqrt hns_pos.le]
          exact div_self hns_pos.ne'
        have hsub : ((sliceZ ℓ).filter fun x =>
            d / 16 + (3 / 2) * h0 < (∑ j : Fin n, β_coord w j * (Fsign x j - meanVec Fsign (sliceZ ℓ) j)) / (n : ℝ)) ⊆
            (A.filter fun x => |∑ j : Fin n, (β_coord w j / norm) * (Fsign x j - meanVec Fsign A j)| ≥ d * (n : ℝ) / (16 * norm)) := by
          intro x hx
          simp only [Finset.mem_filter] at hx ⊢
          refine ⟨hsliceZ_sub ℓ hx.1, ?_⟩
          have h1 := hshift x
          have h2 : d * (n : ℝ) / 16 ≤ |∑ j : Fin n, β_coord w j * (Fsign x j - meanVec Fsign A j)| := by
            have : d / 16 < |∑ j : Fin n, β_coord w j * (Fsign x j - meanVec Fsign A j)| / (n : ℝ) := by linarith
            rw [lt_div_iff₀ hn_pos] at this; linarith
          have hpull : |∑ j : Fin n, (β_coord w j / norm) * (Fsign x j - meanVec Fsign A j)| =
              |∑ j : Fin n, β_coord w j * (Fsign x j - meanVec Fsign A j)| / norm := by
            have : ∑ j : Fin n, (β_coord w j / norm) * (Fsign x j - meanVec Fsign A j) =
                (∑ j : Fin n, β_coord w j * (Fsign x j - meanVec Fsign A j)) / norm := by
              rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring
            rw [this, abs_div, abs_of_pos hnorm_pos]
          rw [hpull, ge_iff_le, show d * (n : ℝ) / (16 * norm) = (d * (n : ℝ) / 16) / norm by ring]
          exact div_le_div_of_nonneg_right h2 hnorm_pos.le
        have htail_u := htail (fun j => β_coord w j / norm) hunit (d * (n : ℝ) / (16 * norm)) (by positivity)
        have hexp_le : Real.exp (-((d * (n : ℝ) / (16 * norm)) ^ 2) / ((n : ℝ) * lam)) ≤ (h0 / 2) ^ 4 := by
          have hexp_arg : -((d * (n : ℝ) / (16 * norm)) ^ 2) / ((n : ℝ) * lam) ≤ -(4 * Real.log (2 / h0)) := by
            have hnsq_eq : norm ^ 2 = normSq := Real.sq_sqrt hns_pos.le
            have h1 : (d * (n : ℝ) / (16 * norm)) ^ 2 / ((n : ℝ) * lam) =
                d ^ 2 * (n : ℝ) / (256 * normSq * lam) := by
              rw [div_pow, mul_pow, mul_pow, hnsq_eq]; field_simp [hn_pos.ne', hns_pos.ne', hlam_pos.ne']; ring
            have h2 : 4 * Real.log (2 / h0) ≤ d ^ 2 * (n : ℝ) / (256 * normSq * lam) := by
              rw [hlam_eq]
              have h3 : d ^ 2 * (n : ℝ) / (256 * normSq * (d ^ 2 / (256 * Real.log (2 / h0)))) =
                  (n : ℝ) / normSq * Real.log (2 / h0) := by
                field_simp [hd_pos.ne', hns_pos.ne', hlog_pos.ne']
              rw [h3]
              have h4 : 4 ≤ (n : ℝ) / normSq := by rw [le_div_iff₀ hns_pos]; linarith
              exact mul_le_mul_of_nonneg_right h4 hlog_pos.le
            linarith [show -((d * (n : ℝ) / (16 * norm)) ^ 2) / ((n : ℝ) * lam) =
              -((d * (n : ℝ) / (16 * norm)) ^ 2 / ((n : ℝ) * lam)) by ring]
          calc Real.exp (-((d * (n : ℝ) / (16 * norm)) ^ 2) / ((n : ℝ) * lam))
              ≤ Real.exp (-(4 * Real.log (2 / h0))) := Real.exp_le_exp.mpr hexp_arg
            _ = (h0 / 2) ^ 4 := by
                have hinv : -(4 * Real.log (2 / h0)) = (4 : ℕ) * Real.log (h0 / 2) := by
                  rw [show (h0 / 2 : ℝ) = (2 / h0)⁻¹ by field_simp, Real.log_inv]; push_cast; ring
                rw [hinv, ← Real.log_pow, Real.exp_log (by positivity)]
        have h6e : 6 * Real.exp 1 * (h0 / 2) ^ 4 ≤ h0 := by
          have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          have hh3 : h0 ^ 3 ≤ 1 / 1000000 := by
            have := pow_le_pow_left₀ hh0.le hh0_le 3; norm_num at this; exact this
          have h4 : (h0 / 2) ^ 4 = h0 * (h0 ^ 3 / 16) := by ring
          have h6e1 : 6 * Real.exp 1 * (h0 ^ 3 / 16) ≤ 1 := by
            have : Real.exp 1 * h0 ^ 3 ≤ 3 * (1 / 1000000) := mul_le_mul he3.le hh3 (by positivity) (by norm_num)
            linarith
          rw [h4]; nlinarith
        have hcard_le : (((sliceZ ℓ).filter fun x =>
            d / 16 + (3 / 2) * h0 < (∑ j : Fin n, β_coord w j * (Fsign x j - meanVec Fsign (sliceZ ℓ) j)) / (n : ℝ)).card : ℝ) ≤
            (A.card : ℝ) * (2 * Real.exp 1 * (h0 / 2) ^ 4) := by
          have h1 : (((sliceZ ℓ).filter fun x =>
              d / 16 + (3 / 2) * h0 < (∑ j : Fin n, β_coord w j * (Fsign x j - meanVec Fsign (sliceZ ℓ) j)) / (n : ℝ)).card : ℝ) ≤
              ((A.filter fun x => |∑ j : Fin n, (β_coord w j / norm) * (Fsign x j - meanVec Fsign A j)| ≥
                d * (n : ℝ) / (16 * norm)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          have h2 : ((A.filter fun x => |∑ j : Fin n, (β_coord w j / norm) * (Fsign x j - meanVec Fsign A j)| ≥
              d * (n : ℝ) / (16 * norm)).card : ℝ) ≤
              (A.card : ℝ) * (2 * Real.exp 1 * Real.exp (-((d * (n : ℝ) / (16 * norm)) ^ 2) / ((n : ℝ) * lam))) := by
            have h := (div_le_iff₀ hcardA).mp htail_u
            linarith
          calc _ ≤ (A.card : ℝ) * (2 * Real.exp 1 * Real.exp (-((d * (n : ℝ) / (16 * norm)) ^ 2) / ((n : ℝ) * lam))) := h1.trans h2
            _ ≤ (A.card : ℝ) * (2 * Real.exp 1 * (h0 / 2) ^ 4) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hcardA.le
        calc _ ≤ (3 * ((sliceZ ℓ).card : ℝ)) * (2 * Real.exp 1 * (h0 / 2) ^ 4) :=
              hcard_le.trans (mul_le_mul_of_nonneg_right (hcard3 ℓ) (by positivity))
          _ = (6 * Real.exp 1 * (h0 / 2) ^ 4) * ((sliceZ ℓ).card : ℝ) := by ring
          _ ≤ h0 * ((sliceZ ℓ).card : ℝ) := mul_le_mul_of_nonneg_right h6e (hsliceZ_pos ℓ).le
    -- Average hfiber_tail over w ∈ piFinset sliceZ (using the update bijection on coordinate ℓ)
    rw [div_le_iff₀ hden_pos]
    have havg_bad : ((sliceZ ℓ).card : ℝ) *
        (((Fintype.piFinset sliceZ).filter fun w =>
          d / 16 + (3 / 2) * h0 < condAvg (ℓ.val + 1) w - condAvg ℓ.val w).card : ℝ) =
        ∑ w ∈ Fintype.piFinset sliceZ,
          (((sliceZ ℓ).filter fun x =>
            d / 16 + (3 / 2) * h0 < (∑ j : Fin n, β_coord w j * (Fsign x j - meanVec Fsign (sliceZ ℓ) j)) / (n : ℝ)).card : ℝ) := by
      simp_rw [← Finset.sum_boole, Finset.mul_sum]
      have h1 : ∀ w ∈ Fintype.piFinset sliceZ,
          ((sliceZ ℓ).card : ℝ) * (if d / 16 + 3 / 2 * h0 < condAvg (ℓ.val + 1) w - condAvg ℓ.val w then (1 : ℝ) else 0) =
          ∑ _x ∈ sliceZ ℓ, (if d / 16 + 3 / 2 * h0 < condAvg (ℓ.val + 1) w - condAvg ℓ.val w then (1 : ℝ) else 0) :=
        fun _ _ => by rw [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_product', ← Finset.sum_product']
      apply Finset.sum_bij (fun (p : (Fin 4 → (Fin k → Bool)) × (Fin k → Bool)) _ => (Function.update p.1 ℓ p.2, p.1 ℓ))
      · rintro ⟨w, x⟩ hp; simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
        refine ⟨fun m => ?_, hp.1 ℓ⟩
        by_cases hm : m = ℓ
        · subst hm; simpa using hp.2
        · simpa [hm] using hp.1 m
      · rintro ⟨w1, x1⟩ _ ⟨w2, x2⟩ _ heq; simp only [Prod.mk.injEq] at heq
        apply Prod.ext
        · funext m; by_cases hm : m = ℓ
          · subst hm; exact heq.2
          · have := congrFun heq.1 m; simpa [hm] using this
        · have := congrFun heq.1 ℓ; simpa using this
      · rintro ⟨w, x⟩ hp; simp only [Finset.mem_product, Fintype.mem_piFinset] at hp
        refine ⟨(Function.update w ℓ x, w ℓ), ?_, ?_⟩
        · simp only [Finset.mem_product, Fintype.mem_piFinset]
          refine ⟨fun m => ?_, hp.1 ℓ⟩
          by_cases hm : m = ℓ
          · subst hm; simpa using hp.2
          · simpa [hm] using hp.1 m
        · apply Prod.ext
          · funext m; by_cases hm : m = ℓ <;> simp [hm]
          · simp
      · rintro ⟨w, x⟩ _
        rw [hdiff_eq w]
        have hβu : ∀ j, β_coord (Function.update w ℓ x) j = β_coord w j := fun j => hβ_indep w x j
        simp_rw [hβu]
    have hsum_le : ∑ w ∈ Fintype.piFinset sliceZ,
        (((sliceZ ℓ).filter fun x =>
          d / 16 + (3 / 2) * h0 < (∑ j : Fin n, β_coord w j * (Fsign x j - meanVec Fsign (sliceZ ℓ) j)) / (n : ℝ)).card : ℝ) ≤
        ((sliceZ ℓ).card : ℝ) * (h0 * ∏ m : Fin 4, ((sliceZ m).card : ℝ)) := by
      calc _ ≤ ∑ _w ∈ Fintype.piFinset sliceZ, (h0 * ((sliceZ ℓ).card : ℝ)) :=
            Finset.sum_le_sum fun w _ => hfiber_tail w
        _ = ((sliceZ ℓ).card : ℝ) * (h0 * ∏ m : Fin 4, ((sliceZ m).card : ℝ)) := by
            rw [Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul, Nat.cast_prod]; ring
    rw [← havg_bad] at hsum_le
    exact le_of_mul_le_mul_left hsum_le (hsliceZ_pos ℓ)
  -- Union bound over ℓ = 0, 1, 2, 3: E[max(Wfrac w - (189/800 + d/4), 0)] ≤ 16 h0!
  have hEW_pos : (∑ w ∈ Fintype.piFinset sliceZ, max (Wfrac w - (189 / 800 + d / 4)) 0) /
      (∏ m : Fin 4, ((sliceZ m).card : ℝ)) ≤ 16 * h0 := by
    have hW_le1 : ∀ w, Wfrac w ≤ 1 := by
      intro w; simp only [Wfrac, div_le_one hn_pos]
      calc ∑ j ∈ Finset.univ \ S, ruleQ r (fun ℓ => F (w ℓ) j)
          ≤ ∑ _j ∈ Finset.univ \ S, (1 : ℝ) := Finset.sum_le_sum fun _ _ => ruleQ_le_one r _
        _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by norm_num)
        _ = (n : ℝ) := by simp
    have hpt : ∀ w, max (Wfrac w - (189 / 800 + d / 4)) 0 ≤
        12 * h0 + ∑ ℓ : Fin 4, if d / 16 + (3 / 2) * h0 < condAvg (ℓ.val + 1) w - condAvg ℓ.val w then (1 : ℝ) else 0 := by
      intro w
      by_cases hbad : ∃ ℓ : Fin 4, d / 16 + (3 / 2) * h0 < condAvg (ℓ.val + 1) w - condAvg ℓ.val w
      · rcases hbad with ⟨ℓ0, hℓ0⟩
        have hge1 : 1 ≤ ∑ ℓ : Fin 4, if d / 16 + (3 / 2) * h0 < condAvg (ℓ.val + 1) w - condAvg ℓ.val w then (1 : ℝ) else 0 := by
          have := Finset.single_le_sum (f := fun ℓ : Fin 4 => if d / 16 + (3 / 2) * h0 < condAvg (ℓ.val + 1) w - condAvg ℓ.val w then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ ℓ0)
          rw [if_pos hℓ0] at this; exact this
        apply max_le (by linarith [hW_le1 w]) (by linarith)
      · push Not at hbad
        have htel : Wfrac w = condAvg 0 w + (condAvg 1 w - condAvg 0 w) + (condAvg 2 w - condAvg 1 w) +
            (condAvg 3 w - condAvg 2 w) + (condAvg 4 w - condAvg 3 w) := by rw [hM4]; ring
        have hW_hi : Wfrac w ≤ 189 / 800 + d / 4 + 12 * h0 := by
          have hb0 := hbad 0; have hb1 := hbad 1; have hb2 := hbad 2; have hb3 := hbad 3
          dsimp at hb0 hb1 hb2 hb3
          linarith [hM0 w, hb0, hb1, hb2, hb3]
        have hsum_nn : 0 ≤ ∑ ℓ : Fin 4, if d / 16 + (3 / 2) * h0 < condAvg (ℓ.val + 1) w - condAvg ℓ.val w then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        apply max_le (by linarith) (by linarith)
    calc _ ≤ (∑ w ∈ Fintype.piFinset sliceZ, (12 * h0 + ∑ ℓ : Fin 4,
              if d / 16 + (3 / 2) * h0 < condAvg (ℓ.val + 1) w - condAvg ℓ.val w then (1 : ℝ) else 0)) /
            (∏ m : Fin 4, ((sliceZ m).card : ℝ)) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => hpt w) hden_pos.le
      _ = 12 * h0 + ∑ ℓ : Fin 4,
            (((Fintype.piFinset sliceZ).filter fun w => d / 16 + (3 / 2) * h0 < condAvg (ℓ.val + 1) w - condAvg ℓ.val w).card : ℝ) /
              (∏ m : Fin 4, ((sliceZ m).card : ℝ)) := by
          rw [Finset.sum_add_distrib, add_div, Finset.sum_const, Fintype.card_piFinset,
            nsmul_eq_mul, Nat.cast_prod, mul_div_cancel_left₀ _ hden_pos.ne']
          congr 1; rw [Finset.sum_comm, Finset.sum_div]
          apply Finset.sum_congr rfl; intro ℓ _; rw [Finset.sum_boole]
      _ ≤ 12 * h0 + ∑ _ℓ : Fin 4, h0 := by gcongr; exact hstep_tail _
      _ = 16 * h0 := by simp; ring
  -- Combine with coin concentration (≤ h0/2) and |S|/n + 189/800 + d/4 - δ ≤ h0!
  have h12n : 1 / (2 * Real.sqrt (n : ℝ)) ≤ h0 / 2 := by
    have hsq : 1 / h0 ≤ Real.sqrt (n : ℝ) := by
      calc 1 / h0 = Real.sqrt ((1 / h0) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = Real.sqrt (1 / h0 ^ 2) := by rw [div_pow, one_pow]
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn_h0
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 1 ≤ h0 * Real.sqrt (n : ℝ) := by rwa [div_le_iff₀ hh0, mul_comm] at hsq
    linarith
  have hd_le : d ≤ δ - 189 / 800 := hd_eq ▸ min_le_left _ _
  have hS_gap : (S.card : ℝ) / (n : ℝ) + (189 / 800 + d / 4) - δ ≤ h0 := by
    have h1 : (S.card : ℝ) / (n : ℝ) ≤ h0 + d / 4 := (div_le_iff₀ hn_pos).mpr hScard
    linarith
  have hpt_B : ∀ (w : Fin 4 → (Fin k → Bool)) (B : Fin n → Bool),
      max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0 ≤
      |((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) -
        ∑ j ∈ Finset.univ \ S, ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ) j) / (n : ℝ)| +
      max (Wfrac w - (189 / 800 + d / 4)) 0 + h0 := by
    intro w B
    have hW_eq : (∑ j ∈ Finset.univ \ S, ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ) j) / (n : ℝ) = Wfrac w := by
      simp only [Wfrac]; congr 1; apply Finset.sum_congr rfl; intro j hj
      unfold ruleFlipProb; rw [if_neg (Finset.mem_sdiff.mp hj).2]
      congr 1; ext ℓ; fin_cases ℓ <;> rfl
    have h0_nn : 0 ≤ |((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) -
        ∑ j ∈ Finset.univ \ S, ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ) j) / (n : ℝ)| +
        max (Wfrac w - (189 / 800 + d / 4)) 0 + h0 := by
      have ha := abs_nonneg (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) -
        ∑ j ∈ Finset.univ \ S, ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ) j) / (n : ℝ))
      have hm := le_max_right (Wfrac w - (189 / 800 + d / 4)) 0
      linarith
    apply max_le _ h0_nn
    have habs := le_abs_self (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) -
        ∑ j ∈ Finset.univ \ S, ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ) j) / (n : ℝ))
    have hmax := le_max_left (Wfrac w - (189 / 800 + d / 4)) 0
    rw [add_div]; conv_lhs at habs => rw [sub_div, hW_eq]
    linarith
  calc _ ≤ (∑ w ∈ Fintype.piFinset sliceZ, (1 / (2 * Real.sqrt (n : ℝ)) + max (Wfrac w - (189 / 800 + d / 4)) 0 + h0)) /
            (∏ m : Fin 4, ((sliceZ m).card : ℝ)) := by
        apply div_le_div_of_nonneg_right _ hden_pos.le
        apply Finset.sum_le_sum; intro w _
        calc ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ)) B *
              max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0
            ≤ ∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ)) B *
                (|((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) -
                  ∑ j ∈ Finset.univ \ S, ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ) j) / (n : ℝ)| +
                max (Wfrac w - (189 / 800 + d / 4)) 0 + h0) := by
              apply Finset.sum_le_sum; intro B _
              exact mul_le_mul_of_nonneg_left (hpt_B w B) (flipWeight_nonneg (ruleFlipProb_bounds F S r _ _) B)
          _ = (∑ B : Fin n → Bool, flipWeight (ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ)) B *
                |((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) -
                  ∑ j ∈ Finset.univ \ S, ruleFlipProb F S r (w 0) (fun ℓ => w ℓ.succ) j) / (n : ℝ)|) +
              max (Wfrac w - (189 / 800 + d / 4)) 0 + h0 := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_flipWeight, one_mul]
          _ ≤ 1 / (2 * Real.sqrt (n : ℝ)) + max (Wfrac w - (189 / 800 + d / 4)) 0 + h0 := by
              linarith [hcoin (w 0) (fun ℓ => w ℓ.succ)]
    _ = 1 / (2 * Real.sqrt (n : ℝ)) +
        (∑ w ∈ Fintype.piFinset sliceZ, max (Wfrac w - (189 / 800 + d / 4)) 0) / (∏ m : Fin 4, ((sliceZ m).card : ℝ)) + h0 := by
        simp_rw [Finset.sum_add_distrib, add_div, Finset.sum_const, Fintype.card_piFinset,
          nsmul_eq_mul, Nat.cast_prod, mul_div_cancel_left₀ _ hden_pos.ne']
    _ ≤ 18 * h0 := by linarith

/-! #### Part 4: Main Theorem 1 (`thm_subplotkin`) and Corollaries -/

set_option maxHeartbeats 1200000 in
/-- **Theorem 1** (Sub-Plotkin Every-Advantage Exponential Bound, Eq. (11)):
    Set `r_0 := 189/800 = 0.23625`. For every binary (possibly nonlinear) code
    `C : (Fin k → Bool) → (Fin n → Bool)` (`k, n ≥ 1`) with an adaptive randomized 3-query
    decoder achieving worst-case correctness at least `1/2 + ε` (`ε ∈ (0, 1/2]`) at corruption
    radius `δ ≥ r_0`, letting `d := min (δ - r_0) (1/4) ≥ 0`,
    `k ≤ C_abs * (ln(4n) / (ε^2 (ε + d)^2) + ln(2/ε) / (ε^2 (ε + d^2)))`
    for an absolute constant `C_abs > 0`. -/
theorem thm_subplotkin :
    ∃ C_abs : ℝ, 0 < C_abs ∧
      ∀ (k n : ℕ) (C : (Fin k → Bool) → (Fin n → Bool)) (D : RandAdaptiveDecoder k n 3)
        (δ ε : ℝ), 1 ≤ k → 1 ≤ n → 0 < ε → ε ≤ 1 / 2 → 189 / 800 ≤ δ →
        AdaptiveLDC C D δ (1 / 2 + ε) →
        let d := min (δ - 189 / 800) (1 / 4)
        (k : ℝ) ≤ C_abs * (Real.log (4 * (n : ℝ)) / (ε ^ 2 * (ε + d) ^ 2) +
          Real.log (2 / ε) / (ε ^ 2 * (ε + d ^ 2))) := by
  classical
  -- Choose an explicit absolute constant C_abs large enough to cover all terms cleanly
  let C_abs : ℝ := (10 : ℝ) ^ 30
  refine ⟨C_abs, by positivity, ?_⟩
  intro k n C D δ ε hk hn hε0 hε2 hδ hLDC d
  have hd_nn : 0 ≤ d := le_min (by linarith) (by norm_num)
  have hd_le4 : d ≤ 1 / 4 := min_le_right _ _
  have hd_leδ : d ≤ δ - 189 / 800 := min_le_left _ _
  have hlog2ε_ge : Real.log 4 ≤ Real.log (2 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
  have hlog4_gt1 : (1 : ℝ) < Real.log 4 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
  have hlog2ε_gt1 : 1 < Real.log (2 / ε) := lt_of_lt_of_le hlog4_gt1 hlog2ε_ge
  have hlog4n_gt1 : 1 < Real.log (4 * (n : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact lt_of_lt_of_le hlog4_gt1 (Real.log_le_log (by norm_num) (by linarith))
  -- Choose h0 := ε / 2000000 ≤ 1/4000000 ≤ 1/100, and g := h0 + d/4
  set h0 : ℝ := ε / 2000000
  have hh0 : 0 < h0 := by positivity
  have hh0_le : h0 ≤ 1 / 100 := by simp only [h0]; linarith
  set g : ℝ := h0 + d / 4
  have hg0 : 0 < g := by positivity
  have hg_lt1 : g < 1 := by simp only [g]; linarith
  -- Small-n case: if n < 1 / h0^2, Lemma 1 (injectivity) gives k ≤ n < 1 / h0^2!
  by_cases hn_small : (n : ℝ) < 1 / h0 ^ 2
  · have hkn : k ≤ n := (lem_injectivity (by linarith) (by linarith) hLDC).2
    have hk_le : (k : ℝ) ≤ 1 / h0 ^ 2 := le_trans (by exact_mod_cast hkn) hn_small.le
    have h1 : 1 / h0 ^ 2 = 4000000000000 / ε ^ 2 := by simp only [h0]; field_simp [hε0.ne']; ring
    have hεd2_le1 : ε + d ^ 2 ≤ 1 := by nlinarith
    have hterm2 : 1 / ε ^ 2 ≤ Real.log (2 / ε) / (ε ^ 2 * (ε + d ^ 2)) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hε0) (mul_pos (sq_pos_of_pos hε0) (by positivity))]
      have hmul : 1 * (ε ^ 2 * (ε + d ^ 2)) ≤ ε ^ 2 * 1 := by nlinarith [sq_pos_of_pos hε0]
      have hmul2 : ε ^ 2 * 1 ≤ ε ^ 2 * Real.log (2 / ε) := mul_le_mul_of_nonneg_left hlog2ε_gt1.le (sq_nonneg ε)
      linarith
    have hterm1_nn : 0 ≤ Real.log (4 * (n : ℝ)) / (ε ^ 2 * (ε + d) ^ 2) := by positivity
    rw [h1] at hk_le
    calc (k : ℝ) ≤ 4000000000000 / ε ^ 2 := hk_le
      _ ≤ C_abs * (1 / ε ^ 2) := by simp only [C_abs]; rw [mul_one_div]; apply div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
      _ ≤ C_abs * (Real.log (4 * (n : ℝ)) / (ε ^ 2 * (ε + d) ^ 2) + Real.log (2 / ε) / (ε ^ 2 * (ε + d ^ 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  · push Not at hn_small
    -- Now n ≥ 1 / h0^2 ≥ 10000!
    -- Select prior A via Lemma 2 (Part 1 if d^2 ≤ h0, Part 2 if d^2 > h0)
    let Csign : (Fin k → Bool) → (Fin n → ℝ) := fun x j => bitSign (C x j)
    have hCsign : ∀ x j, Csign x j = 1 ∨ Csign x j = -1 := fun x j => by
      simp only [Csign]; cases C x j <;> simp [bitSign]
    -- Unified existence of A with divKL A bound and excess bound ≤ 50008 h0 for all (r, z)!
    have hex_A : ∃ A : Finset (Fin k → Bool), A.Nonempty ∧
        divKL A ≤ 10000 * Real.log (2 / h0) / (h0 + d ^ 2) ∧
        (∀ (i : Fin k) (S : Finset (Fin n)), (S.card : ℝ) ≤ g * (n : ℝ) →
          |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ h0 →
          (∀ U : Finset (Fin n), 1 ≤ U.card → U.card ≤ 2 → Disjoint U S →
            |(∑ x ∈ A, bitSign (x i) * ∏ j ∈ U, bitSign (C x j)) / (A.card : ℝ)| ≤ h0) →
          mixExpOver C A i S (fun _ B =>
            max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0) ≤
            50008 * h0) := by
      -- Helper to lift per-(r, z) excess bound to mixExpOver!
      have hlift : ∀ (A : Finset (Fin k → Bool)) (hA : A.Nonempty) (i : Fin k) (S : Finset (Fin n))
          (hZ : |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ h0) (B_bd : ℝ),
          (∀ (r : Fin 9) (z : Bool),
            let Ap := A.filter fun x => x i = false
            let Am := A.filter fun x => x i = true
            let sliceOf (b : Bool) := if b then Am else Ap
            let sliceZ (ℓ : Fin 4) := sliceOf (if ruleSign r ℓ = 1 then z else !z)
            (∑ w ∈ Fintype.piFinset sliceZ,
              ∑ B : Fin n → Bool, flipWeight (ruleFlipProb C S r (w 0) (fun ℓ => w ℓ.succ)) B *
                max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0) /
              (∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ)) ≤ B_bd) →
          mixExpOver C A i S (fun _ B =>
            max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0) ≤ B_bd := by
        intro A hA i S hZ B_bd hper
        have hcardA : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
        obtain ⟨hAp_ne, hAm_ne, _⟩ := cond_slice_nonempty_and_moments C A hA i hh0 (by linarith) hZ
        let Ap := A.filter fun x => x i = false
        let Am := A.filter fun x => x i = true
        have hAp_pos : (0 : ℝ) < (Ap.card : ℝ) := Nat.cast_pos.mpr hAp_ne.card_pos
        have hAm_pos : (0 : ℝ) < (Am.card : ℝ) := Nat.cast_pos.mpr hAm_ne.card_pos
        have hpart : A = Ap ∪ Am := by ext x; simp only [Ap, Am, Finset.mem_union, Finset.mem_filter]; cases x i <;> simp
        have hdisj : Disjoint Ap Am := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
        unfold mixExpOver
        calc ∑ r : Fin 9, ruleWeight r * ruleExpOver C A i S r _
            ≤ ∑ r : Fin 9, ruleWeight r * B_bd := by
              apply Finset.sum_le_sum; intro r _
              apply mul_le_mul_of_nonneg_left _ (ruleWeight_nonneg r)
              unfold ruleExpOver
              have hsum_split :
                  (∑ x ∈ A, (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
                    ∑ B : Fin n → Bool, flipWeight (ruleFlipProb C S r x aux) B *
                      max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0) /
                    (∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ))) / (A.card : ℝ) =
                  (∑ x ∈ Ap, (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
                    ∑ B : Fin n → Bool, flipWeight (ruleFlipProb C S r x aux) B *
                      max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0) /
                    (∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ))) / (A.card : ℝ) +
                  (∑ x ∈ Am, (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
                    ∑ B : Fin n → Bool, flipWeight (ruleFlipProb C S r x aux) B *
                      max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0) /
                    (∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ))) / (A.card : ℝ) := by
                rw [← add_div, ← Finset.sum_union hdisj, ← hpart]
              rw [hsum_split]
              have hslice_sum : ∀ (z : Bool),
                  let sliceOf (b : Bool) := if b then Am else Ap
                  let sliceZ (ℓ : Fin 4) := sliceOf (if ruleSign r ℓ = 1 then z else !z)
                  (∑ x ∈ sliceOf z,
                    (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
                      ∑ B : Fin n → Bool, flipWeight (ruleFlipProb C S r x aux) B *
                        max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0) /
                    (∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ))) / ((sliceOf z).card : ℝ) ≤ B_bd := by
                intro z sliceOf sliceZ
                have haux_eq : ∀ x ∈ sliceOf z, ∀ ℓ : Fin 3, ruleAuxSlice A i r x ℓ = sliceZ ℓ.succ := by
                  intro x hx ℓ
                  have hxi : x i = z := by
                    cases z <;> simp only [sliceOf, Ap, Am, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter] at hx
                    · exact hx.2
                    · exact hx.2
                  ext y; simp only [ruleAuxSlice, sliceZ, sliceOf, Ap, Am, Finset.mem_filter, hxi]
                  by_cases hs : ruleSign r ℓ.succ = 1
                  · simp only [hs, ↓reduceIte]; cases z <;> cases hyi : y i <;> simp [hyi]
                  · simp only [hs, ↓reduceIte]; cases z <;> cases hyi : y i <;> simp [hyi]
                have hs0 : ruleSign r 0 = 1 := by fin_cases r <;> decide
                have hsz0 : sliceZ 0 = sliceOf z := by simp [sliceZ, hs0]
                have hprod_eq : ∏ ℓ : Fin 4, ((sliceZ ℓ).card : ℝ) =
                    ((sliceOf z).card : ℝ) * ∏ ℓ : Fin 3, ((sliceZ ℓ.succ).card : ℝ) := by
                  rw [Fin.prod_univ_succ, hsz0]
                have hcongr : ∀ x ∈ sliceOf z,
                    (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
                      ∑ B : Fin n → Bool, flipWeight (ruleFlipProb C S r x aux) B *
                        max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0) /
                    (∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ)) =
                    (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => sliceZ ℓ.succ),
                      ∑ B : Fin n → Bool, flipWeight (ruleFlipProb C S r x aux) B *
                        max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0) /
                    (∏ ℓ : Fin 3, ((sliceZ ℓ.succ).card : ℝ)) := by
                  intro x hx
                  have hpi : Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ) =
                      Fintype.piFinset (fun ℓ : Fin 3 => sliceZ ℓ.succ) := by
                    ext aux; simp only [Fintype.mem_piFinset]; exact ⟨fun h ℓ => haux_eq x hx ℓ ▸ h ℓ, fun h ℓ => (haux_eq x hx ℓ).symm ▸ h ℓ⟩
                  have hcardp : ∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ) = ∏ ℓ : Fin 3, ((sliceZ ℓ.succ).card : ℝ) :=
                    Finset.prod_congr rfl fun ℓ _ => by rw [haux_eq x hx ℓ]
                  rw [hpi, hcardp]
                rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div, div_div, mul_comm, ← hprod_eq]
                -- Bijection (x, aux) ↦ Fin.cons x aux between sliceZ 0 × piFinset (sliceZ ∘ succ) and piFinset sliceZ!
                have hbij : ∑ x ∈ sliceOf z, ∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => sliceZ ℓ.succ),
                    ∑ B : Fin n → Bool, flipWeight (ruleFlipProb C S r x aux) B *
                      max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0 =
                    ∑ w ∈ Fintype.piFinset sliceZ,
                    ∑ B : Fin n → Bool, flipWeight (ruleFlipProb C S r (w 0) (fun ℓ => w ℓ.succ)) B *
                      max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0 := by
                  rw [← Finset.sum_product']
                  apply Finset.sum_bij (fun (p : (Fin k → Bool) × (Fin 3 → (Fin k → Bool))) _ => Fin.cons p.1 p.2)
                  · rintro ⟨x, aux⟩ hp; simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
                    intro ℓ; refine Fin.cases ?_ ?_ ℓ
                    · simpa [hsz0] using hp.1
                    · intro m; simpa using hp.2 m
                  · rintro ⟨x1, a1⟩ _ ⟨x2, a2⟩ _ heq
                    exact Prod.ext (by simpa using congrFun heq 0) (funext fun m => by simpa using congrFun heq m.succ)
                  · intro w hw; simp only [Fintype.mem_piFinset] at hw
                    refine ⟨(w 0, fun m => w m.succ), ?_, ?_⟩
                    · simp only [Finset.mem_product, Fintype.mem_piFinset]
                      exact ⟨hsz0 ▸ hw 0, fun m => hw m.succ⟩
                    · ext ℓ; refine Fin.cases ?_ ?_ ℓ <;> simp
                  · rintro ⟨x, aux⟩ _; simp
                rw [hbij]; exact hper r z
              have hp := hslice_sum false
              have hm := hslice_sum true
              dsimp only at hp hm
              simp only [Bool.false_eq_true, ↓reduceIte] at hp
              simp only [↓reduceIte] at hm
              rw [div_le_iff₀ hAp_pos] at hp
              rw [div_le_iff₀ hAm_pos] at hm
              have hcard_sum : (Ap.card : ℝ) + (Am.card : ℝ) = (A.card : ℝ) := by
                exact_mod_cast (by rw [hpart, Finset.card_union_of_disjoint hdisj] : Ap.card + Am.card = A.card)
              have hBsum : B_bd * (Ap.card : ℝ) + B_bd * (Am.card : ℝ) = B_bd * (A.card : ℝ) := by
                rw [← mul_add, hcard_sum]
              rw [← add_div, div_le_iff₀ hcardA]; linarith
          _ = B_bd := by rw [← Finset.sum_mul, ruleWeight_sum, one_mul]
      by_cases hd2 : d ^ 2 ≤ h0
      · -- Case 3a: d^2 ≤ h0, use lem_prior_part1 with λ = h0 < 1/4!
        obtain ⟨A, hA_ne, hDA, hfrob, hop, _⟩ := lem_prior_part1 (by omega : 0 < n) Csign hCsign hh0 (by linarith)
        refine ⟨A, hA_ne, ?_, ?_⟩
        · have hlog_le : 1 + Real.log (1 + 1 / h0) ≤ 4 * Real.log (2 / h0) := by
            have h1 : 1 + 1 / h0 ≤ 2 / h0 := by rw [le_div_iff₀ hh0]; field_simp [hh0.ne']; linarith
            have h2 : Real.log (1 + 1 / h0) ≤ Real.log (2 / h0) := Real.log_le_log (by positivity) h1
            have h3 : (1 : ℝ) ≤ Real.log (2 / h0) := by
              have : (4 : ℝ) ≤ 2 / h0 := by rw [le_div_iff₀ hh0]; linarith
              linarith [Real.log_le_log (by norm_num) this]
            linarith
          calc divKL A ≤ (1 + Real.log (1 + 1 / h0)) / h0 := hDA
            _ ≤ 4 * Real.log (2 / h0) / h0 := div_le_div_of_nonneg_right hlog_le hh0.le
            _ ≤ 10000 * Real.log (2 / h0) / (h0 + d ^ 2) := by
                rw [div_le_div_iff₀ hh0 (by positivity)]
                have hlog_nn : 0 ≤ Real.log (2 / h0) := Real.log_nonneg (by rw [one_le_div hh0]; linarith)
                nlinarith
        · intro i S hScard hZ hno_corr
          exact hlift A hA_ne i S hZ (50008 * h0) (fun r z =>
            subplotkin_excess_case3a hn C A hA_ne i S r z hδ rfl hh0 hh0_le hn_small hScard hZ hno_corr hfrob hop)
      · push Not at hd2
        -- Case 3b: d^2 > h0, use lem_prior_part2 with λ = d^2 / (256 ln(2/h0))!
        have hlog_pos : 0 < Real.log (2 / h0) := Real.log_pos (by rw [lt_div_iff₀ hh0]; linarith)
        set lam := d ^ 2 / (256 * Real.log (2 / h0))
        have hlam0 : 0 < lam := by
          have hd2_pos : 0 < d ^ 2 := lt_trans hh0 hd2
          positivity
        obtain ⟨A, hA_ne, hDA, _, _, htail⟩ := lem_prior_part2 (by omega : 0 < n) Csign hCsign hlam0
        refine ⟨A, hA_ne, ?_, ?_⟩
        · calc divKL A ≤ 1 / lam := hDA
            _ = 256 * Real.log (2 / h0) / d ^ 2 := by simp only [lam]; field_simp [hlog_pos.ne']
            _ ≤ 10000 * Real.log (2 / h0) / (h0 + d ^ 2) := by
                have hd2_pos : 0 < d ^ 2 := lt_trans hh0 hd2
                rw [div_le_div_iff₀ hd2_pos (by positivity)]; nlinarith
        · intro i S hScard hZ hno_corr
          have h18 : 18 * h0 ≤ 50008 * h0 := by linarith
          exact le_trans (hlift A hA_ne i S hZ (18 * h0) (fun r z =>
            subplotkin_excess_case3b hn C A hA_ne i S r z hδ rfl hh0 hh0_le hn_small hd2 rfl hScard hZ hno_corr htail)) h18
    rcases hex_A with ⟨A, hA_ne, hDA, hexcess⟩
    -- Step 5: Contradict the failure of Lemma 3 (`lem_t2_cover`) for (A, g, h0)!
    have hcov_bound : (k : ℝ) ≤ 16 * Real.log (4 * (n : ℝ)) / (g ^ 2 * h0 ^ 2) +
        (10 * divKL A + 2 * Real.pi) / h0 ^ 2 := by
      by_contra hgt; push Not at hgt
      have hcov : ∃ (i : Fin k) (S : Finset (Fin n)), (S.card : ℝ) ≤ g * (n : ℝ) ∧
          |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ h0 ∧
          (∀ U : Finset (Fin n), 1 ≤ U.card → U.card ≤ 2 → Disjoint U S →
            |(∑ x ∈ A, bitSign (x i) * ∏ j ∈ U, bitSign (C x j)) / (A.card : ℝ)| ≤ h0) := by
        by_contra hno; push Not at hno
        have hlt := lem_t2_cover hk hn C A hA_ne hg0 hg_lt1 hh0 (by linarith) (fun i hZ S hScard => hno i S hScard hZ)
        linarith
      rcases hcov with ⟨i, S, hScard, hZ, hno_corr⟩
      have hpre := subplotkin_pretrim_bound C D A hA_ne i S hh0 hh0_le hZ hno_corr
      have hexc := hexcess i S hScard hZ hno_corr
      -- Verify |S| < ⌊δ n⌋ and trimming coefficient ≤ 14!
      have hn_ge10k : (10000 : ℝ) ≤ (n : ℝ) := by
        have : (10000 : ℝ) ≤ 1 / h0 ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hh0)]; nlinarith
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hδ_gap : (181 / 800 : ℝ) * (n : ℝ) ≤ δ * (n : ℝ) - (S.card : ℝ) := by
        have h1 : δ - g ≥ 181 / 800 := by simp only [g]; linarith
        nlinarith
      have hfl_gt : (9 / 40 : ℝ) * (n : ℝ) ≤ (Nat.floor (δ * (n : ℝ)) : ℝ) - (S.card : ℝ) := by
        have hfl := Nat.lt_floor_add_one (δ * (n : ℝ))
        linarith
      have hSlt : S.card < Nat.floor (δ * (n : ℝ)) := by
        have hpos : (0 : ℝ) < (Nat.floor (δ * (n : ℝ)) : ℝ) - (S.card : ℝ) := by linarith
        exact_mod_cast (show (S.card : ℝ) < (Nat.floor (δ * (n : ℝ)) : ℝ) by linarith)
      -- Pointwise trimming inequality on unanCorruptWord C S x B:
      -- (1/2 + ε) - D.successProb i (unanCorruptWord C S x B) (x i) ≤ 14 * (max ((K_B + |S|)/n - δ) 0 + 1/n)!
      have htrim_pt : ∀ (x : Fin k → Bool) (B : Fin n → Bool),
          1 / 2 + ε - D.successProb i (unanCorruptWord C S x B) (x i) ≤
          14 * (max (((∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) + (S.card : ℝ)) / (n : ℝ) - δ) 0 +
            1 / (n : ℝ)) := by
        intro x B
        have hK_eq : ((Finset.univ \ S).filter fun j => unanCorruptWord C S x B j ≠ C x j).card =
            ((Finset.univ \ S).filter fun j => B j = true).card := by
          congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hjS, hne⟩; refine ⟨hjS, ?_⟩
            unfold unanCorruptWord at hne; rw [if_neg hjS] at hne
            cases hB : B j
            · rw [hB, Bool.xor_false] at hne; exact absurd rfl hne
            · rfl
          · rintro ⟨hjS, hB⟩; refine ⟨hjS, ?_⟩
            unfold unanCorruptWord; rw [if_neg hjS, hB]; cases C x j <;> decide
        have hK_sum : (∑ j ∈ Finset.univ \ S, if B j then (1 : ℝ) else 0) =
            (((Finset.univ \ S).filter fun j => B j = true).card : ℝ) := by rw [Finset.sum_boole]
        have htr := trim_success_lower C D hLDC i x (unanCorruptWord C S x B) S hSlt
        dsimp only at htr
        rw [hK_eq] at htr
        set K := ((Finset.univ \ S).filter fun j => B j = true).card
        rw [hK_sum]
        by_cases hK0 : (K + S.card : ℝ) ≤ (Nat.floor (δ * (n : ℝ)) : ℝ)
        · have hmax0 : max ((K + S.card : ℝ) - (Nat.floor (δ * (n : ℝ)) : ℝ)) 0 = 0 := max_eq_right (by linarith)
          rw [hmax0, mul_zero, zero_div] at htr
          have hrhs_nn : 0 ≤ 14 * (max (((K : ℝ) + (S.card : ℝ)) / (n : ℝ) - δ) 0 + 1 / (n : ℝ)) := by
            apply mul_nonneg (by norm_num); linarith [le_max_right (((K : ℝ) + (S.card : ℝ)) / (n : ℝ) - δ) 0,
              div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hn_pos.le]
          linarith
        · push Not at hK0
          have hK_ge : (9 / 40 : ℝ) * (n : ℝ) ≤ (K : ℝ) := by linarith
          have hmaxK : max (K : ℝ) 1 = (K : ℝ) := max_eq_left (by linarith)
          have hnum : (K + S.card : ℝ) - (Nat.floor (δ * (n : ℝ)) : ℝ) ≤
              (n : ℝ) * (max (((K : ℝ) + (S.card : ℝ)) / (n : ℝ) - δ) 0 + 1 / (n : ℝ)) := by
            have hfl := Nat.lt_floor_add_one (δ * (n : ℝ))
            have hm := le_max_left (((K : ℝ) + (S.card : ℝ)) / (n : ℝ) - δ) 0
            have h1 : (n : ℝ) * ((((K : ℝ) + (S.card : ℝ)) / (n : ℝ) - δ) + 1 / (n : ℝ)) =
                (K : ℝ) + (S.card : ℝ) - δ * (n : ℝ) + 1 := by field_simp [hn_pos.ne']
            have h2 := mul_le_mul_of_nonneg_left (show (((K : ℝ) + (S.card : ℝ)) / (n : ℝ) - δ) + 1 / (n : ℝ) ≤
              max (((K : ℝ) + (S.card : ℝ)) / (n : ℝ) - δ) 0 + 1 / (n : ℝ) by linarith) hn_pos.le
            linarith
          have hmax_num : max ((K + S.card : ℝ) - (Nat.floor (δ * (n : ℝ)) : ℝ)) 0 =
              (K + S.card : ℝ) - (Nat.floor (δ * (n : ℝ)) : ℝ) := max_eq_left (by linarith)
          rw [hmaxK, hmax_num] at htr
          have hstep : 3 * ((K + S.card : ℝ) - (Nat.floor (δ * (n : ℝ)) : ℝ)) / (K : ℝ) ≤
              14 * (max (((K : ℝ) + (S.card : ℝ)) / (n : ℝ) - δ) 0 + 1 / (n : ℝ)) := by
            rw [div_le_iff₀ (by linarith)]
            have h3n : 3 * (n : ℝ) ≤ 14 * (K : ℝ) := by linarith
            have hrhs_nn : 0 ≤ max (((K : ℝ) + (S.card : ℝ)) / (n : ℝ) - δ) 0 + 1 / (n : ℝ) := by
              linarith [le_max_right (((K : ℝ) + (S.card : ℝ)) / (n : ℝ) - δ) 0,
                div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hn_pos.le]
            calc 3 * ((K + S.card : ℝ) - (Nat.floor (δ * (n : ℝ)) : ℝ))
                ≤ 3 * ((n : ℝ) * (max (((K : ℝ) + (S.card : ℝ)) / (n : ℝ) - δ) 0 + 1 / (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left hnum (by norm_num)
              _ = (3 * (n : ℝ)) * (max (((K : ℝ) + (S.card : ℝ)) / (n : ℝ) - δ) 0 + 1 / (n : ℝ)) := by ring
              _ ≤ (14 * (K : ℝ)) * (max (((K : ℝ) + (S.card : ℝ)) / (n : ℝ) - δ) 0 + 1 / (n : ℝ)) :=
                  mul_le_mul_of_nonneg_right h3n hrhs_nn
              _ = 14 * (max (((K : ℝ) + (S.card : ℝ)) / (n : ℝ) - δ) 0 + 1 / (n : ℝ)) * (K : ℝ) := by ring
          linarith
      -- Take mixExpOver of htrim_pt!
      have hmix_mono : ∀ g1 g2 : (Fin k → Bool) → (Fin n → Bool) → ℝ,
          (∀ x B, g1 x B ≤ g2 x B) → mixExpOver C A i S g1 ≤ mixExpOver C A i S g2 := by
        intro g1 g2 hle; unfold mixExpOver ruleExpOver
        apply Finset.sum_le_sum; intro r _
        apply mul_le_mul_of_nonneg_left _ (ruleWeight_nonneg r)
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg A.card)
        apply Finset.sum_le_sum; intro x _
        apply div_le_div_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
        apply Finset.sum_le_sum; intro aux _
        apply Finset.sum_le_sum; intro B _
        exact mul_le_mul_of_nonneg_left (hle x B) (flipWeight_nonneg (ruleFlipProb_bounds C S r x aux) B)
      have hmix_const : ∀ c : ℝ, mixExpOver C A i S (fun _ _ => c) = c := by
        intro c
        obtain ⟨hAp_ne, hAm_ne, _⟩ := cond_slice_nonempty_and_moments C A hA_ne i hh0 (by linarith) hZ
        have hcardA : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
        unfold mixExpOver ruleExpOver
        have h1 : ∀ r : Fin 9,
            (∑ x ∈ A, (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
              ∑ B : Fin n → Bool, flipWeight (ruleFlipProb C S r x aux) B * c) /
              ∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ)) / (A.card : ℝ) = c := by
          intro r
          have hin : ∀ x ∈ A,
              (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
                ∑ B : Fin n → Bool, flipWeight (ruleFlipProb C S r x aux) B * c) /
                ∏ ℓ : Fin 3, ((ruleAuxSlice A i r x ℓ).card : ℝ) = c := by
            intro x _
            have hB1 : ∀ aux : Fin 3 → (Fin k → Bool),
                ∑ B : Fin n → Bool, flipWeight (ruleFlipProb C S r x aux) B * c = c := fun aux => by
              rw [← Finset.sum_mul, sum_flipWeight, one_mul]
            simp_rw [hB1]
            rw [Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul, Nat.cast_prod]
            apply mul_div_cancel_left₀; apply Finset.prod_ne_zero_iff.mpr; intro ℓ _
            have hne : (ruleAuxSlice A i r x ℓ).Nonempty := by
              have : ruleAuxSlice A i r x ℓ = (A.filter fun y => y i = false) ∨
                  ruleAuxSlice A i r x ℓ = (A.filter fun y => y i = true) := by
                unfold ruleAuxSlice; split_ifs <;> cases hxi : x i
                · left; ext y; simp [hxi]
                · right; ext y; simp [hxi]
                · right; ext y; simp [hxi]
                · left; ext y; simp [hxi]
              rcases this with h | h <;> rw [h] <;> assumption
            exact (Nat.cast_pos.mpr hne.card_pos).ne'
          rw [Finset.sum_congr rfl hin, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcardA.ne']
        simp_rw [h1, ← Finset.sum_mul, ruleWeight_sum, one_mul]
      have hmix_sub : ∀ g1 g2 : (Fin k → Bool) → (Fin n → Bool) → ℝ,
          mixExpOver C A i S (fun x B => g1 x B - g2 x B) = mixExpOver C A i S g1 - mixExpOver C A i S g2 := by
        intro g1 g2; unfold mixExpOver ruleExpOver
        simp only [mul_sub, Finset.sum_sub_distrib, sub_div]
      have hmix_add : ∀ g1 g2 : (Fin k → Bool) → (Fin n → Bool) → ℝ,
          mixExpOver C A i S (fun x B => g1 x B + g2 x B) = mixExpOver C A i S g1 + mixExpOver C A i S g2 := by
        intro g1 g2; unfold mixExpOver ruleExpOver
        simp only [mul_add, Finset.sum_add_distrib, add_div]
      have hmix_smul : ∀ (c : ℝ) (g : (Fin k → Bool) → (Fin n → Bool) → ℝ),
          mixExpOver C A i S (fun x B => c * g x B) = c * mixExpOver C A i S g := by
        intro c g; unfold mixExpOver ruleExpOver
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
        have h1 : ∀ x, (∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
            ∑ B : Fin n → Bool, flipWeight (ruleFlipProb C S r x aux) B * (c * g x B)) =
            c * ∑ aux ∈ Fintype.piFinset (fun ℓ : Fin 3 => ruleAuxSlice A i r x ℓ),
            ∑ B : Fin n → Bool, flipWeight (ruleFlipProb C S r x aux) B * g x B := by
          intro x; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro aux _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B _; ring
        simp_rw [h1, mul_div_assoc, ← Finset.mul_sum, mul_div_assoc]; ring
      have havg := hmix_mono _ _ htrim_pt
      rw [hmix_sub, hmix_const, hmix_smul, hmix_add, hmix_const] at havg
      have h1n_le : 1 / (n : ℝ) ≤ h0 := by
        have h1 : 1 / (n : ℝ) ≤ h0 ^ 2 := by
          rw [div_le_iff₀ hn_pos]; rw [div_le_iff₀ (sq_pos_of_pos hh0)] at hn_small; linarith
        nlinarith
      -- Contradiction: 1/2 + ε - (1/2 + 452 h0) ≤ 14 * (50008 h0 + h0) = 700126 h0 < ε (since h0 = ε / 2000000)!
      have hcontra : ε ≤ 700578 * h0 := by linarith
      simp only [h0] at hcontra; linarith
    -- Step 6: Substitute g = h0 + d/4, h0 = ε/2000000, divKL A ≤ 10000 ln(2/h0)/(h0 + d^2) into hcov_bound!
    have hg_ge : (ε + d) / 2000000 ≤ g := by simp only [g, h0]; linarith
    have hterm1 : 16 * Real.log (4 * (n : ℝ)) / (g ^ 2 * h0 ^ 2) ≤
        (C_abs / 2) * (Real.log (4 * (n : ℝ)) / (ε ^ 2 * (ε + d) ^ 2)) := by
      have hden : (ε / 2000000) ^ 2 * ((ε + d) / 2000000) ^ 2 ≤ g ^ 2 * h0 ^ 2 := by
        have h1 : ((ε + d) / 2000000) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (by positivity) hg_ge 2
        have h2 : (ε / 2000000) ^ 2 = h0 ^ 2 := rfl
        rw [h2, mul_comm]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg h0)
      calc 16 * Real.log (4 * (n : ℝ)) / (g ^ 2 * h0 ^ 2)
          ≤ 16 * Real.log (4 * (n : ℝ)) / ((ε / 2000000) ^ 2 * ((ε + d) / 2000000) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 16 * 2000000 ^ 4 * (Real.log (4 * (n : ℝ)) / (ε ^ 2 * (ε + d) ^ 2)) := by
            have hεd_ne : ε + d ≠ 0 := by positivity
            field_simp [hε0.ne', hεd_ne]
        _ ≤ (C_abs / 2) * (Real.log (4 * (n : ℝ)) / (ε ^ 2 * (ε + d) ^ 2)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); simp only [C_abs]; norm_num
    have hlog_ratio : Real.log (2 / h0) ≤ 25 * Real.log (2 / ε) := by
      have heq : 2 / h0 = 2000000 * (2 / ε) := by simp only [h0]; field_simp [hε0.ne']
      rw [heq, Real.log_mul (by norm_num) (by positivity)]
      have hlog2m : Real.log 2000000 ≤ 24 := by
        have h1 : (2000000 : ℝ) ≤ (2 : ℝ) ^ 24 := by norm_num
        have h2 := Real.log_le_log (by norm_num) h1
        rw [Real.log_pow] at h2; push_cast at h2; linarith [Real.log_two_lt_d9]
      linarith
    have hterm2 : (10 * divKL A + 2 * Real.pi) / h0 ^ 2 ≤
        (C_abs / 2) * (Real.log (2 / ε) / (ε ^ 2 * (ε + d ^ 2))) := by
      have hhd : (ε + d ^ 2) / 2000000 ≤ h0 + d ^ 2 := by simp only [h0]; linarith [sq_nonneg d]
      have hDA' : divKL A ≤ 10000 * 25 * 2000000 * Real.log (2 / ε) / (ε + d ^ 2) := by
        calc divKL A ≤ 10000 * Real.log (2 / h0) / (h0 + d ^ 2) := hDA
          _ ≤ 10000 * (25 * Real.log (2 / ε)) / ((ε + d ^ 2) / 2000000) := by
              apply div_le_div₀ (by positivity) (by linarith) (by positivity) hhd
          _ = 10000 * 25 * 2000000 * Real.log (2 / ε) / (ε + d ^ 2) := by
              have hεd2_ne : ε + d ^ 2 ≠ 0 := by positivity
              field_simp [hεd2_ne]
      have h2pi : 2 * Real.pi ≤ 10 * Real.log (2 / ε) / (ε + d ^ 2) := by
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hεd2_le1 : ε + d ^ 2 ≤ 1 := by nlinarith
        rw [le_div_iff₀ (by positivity)]
        have : 2 * Real.pi * (ε + d ^ 2) ≤ 2 * Real.pi * 1 := mul_le_mul_of_nonneg_left hεd2_le1 (by positivity)
        linarith
      have hnum : 10 * divKL A + 2 * Real.pi ≤ (10 * 10000 * 25 * 2000000 + 10) * (Real.log (2 / ε) / (ε + d ^ 2)) := by
        linarith [show 10 * (10000 * 25 * 2000000 * Real.log (2 / ε) / (ε + d ^ 2)) =
          10 * 10000 * 25 * 2000000 * (Real.log (2 / ε) / (ε + d ^ 2)) by ring,
          show 10 * Real.log (2 / ε) / (ε + d ^ 2) = 10 * (Real.log (2 / ε) / (ε + d ^ 2)) by ring]
      calc (10 * divKL A + 2 * Real.pi) / h0 ^ 2
          ≤ ((10 * 10000 * 25 * 2000000 + 10) * (Real.log (2 / ε) / (ε + d ^ 2))) / (ε / 2000000) ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg h0)
        _ = (10 * 10000 * 25 * 2000000 + 10) * 2000000 ^ 2 * (Real.log (2 / ε) / (ε ^ 2 * (ε + d ^ 2))) := by
            have hεd2_ne : ε + d ^ 2 ≠ 0 := by positivity
            field_simp [hε0.ne', hεd2_ne]
        _ ≤ (C_abs / 2) * (Real.log (2 / ε) / (ε ^ 2 * (ε + d ^ 2))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); simp only [C_abs]; norm_num
    linarith

/-- **Theorem 1, Corollary 1**: For every fixed `δ > 189/800` and `ε ∈ (0, 1/2]`,
    there exist `c > 0` (depending only on `δ`) and `k0 : ℕ` (depending on `δ, ε`) such that
    every binary adaptive 3-LDC `(C, D)` with radius `δ` and correctness `1/2 + ε` satisfies
    `Real.log (2 * n) / Real.log 2 ≥ c * ε^2 * k` for all `k ≥ k0`. -/
theorem thm_subplotkin_cor_fixed_delta {δ : ℝ} (hδ : 189 / 800 < δ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        ∃ k0 : ℕ, ∀ (k n : ℕ) (C : (Fin k → Bool) → (Fin n → Bool)) (D : RandAdaptiveDecoder k n 3),
          k0 ≤ k → 1 ≤ n → AdaptiveLDC C D δ (1 / 2 + ε) →
          c * ε ^ 2 * (k : ℝ) ≤ Real.log (2 * (n : ℝ)) / Real.log 2 := by
  obtain ⟨C_abs, hC, hthm⟩ := thm_subplotkin
  set d := min (δ - 189 / 800) (1 / 4)
  have hd_pos : 0 < d := lt_min (by linarith) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := d ^ 2 / (4 * C_abs * Real.log 2)
  refine ⟨c, by positivity, ?_⟩
  intro ε hε0 hε2
  set B : ℝ := 2 * C_abs * Real.log (2 / ε) / (ε ^ 2 * d ^ 2)
  set k0 : ℕ := max 1 (Nat.ceil B + 1)
  refine ⟨k0, ?_⟩
  intro k n C D hk0 hn hLDC
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk0
  have hbound := hthm k n C D δ ε hk1 hn hε0 hε2 hδ.le hLDC
  dsimp only at hbound
  have hB_le : B ≤ (k : ℝ) := by
    have h1 : (Nat.ceil B : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hk0)
    exact (Nat.le_ceil B).trans h1
  have hterm2 : C_abs * (Real.log (2 / ε) / (ε ^ 2 * (ε + d ^ 2))) ≤ (k : ℝ) / 2 := by
    have hlog_nn : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
    have h1 : Real.log (2 / ε) / (ε ^ 2 * (ε + d ^ 2)) ≤ Real.log (2 / ε) / (ε ^ 2 * d ^ 2) :=
      div_le_div_of_nonneg_left hlog_nn (by positivity) (by nlinarith [sq_pos_of_pos hε0])
    have h2 : C_abs * (Real.log (2 / ε) / (ε ^ 2 * d ^ 2)) = B / 2 := by simp only [B]; ring
    linarith [mul_le_mul_of_nonneg_left h1 hC.le]
  have hterm1 : (k : ℝ) / 2 ≤ C_abs * (Real.log (4 * (n : ℝ)) / (ε ^ 2 * d ^ 2)) := by
    have hlog_nn : 0 ≤ Real.log (4 * (n : ℝ)) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact Real.log_nonneg (by linarith)
    have h1 : Real.log (4 * (n : ℝ)) / (ε ^ 2 * (ε + d) ^ 2) ≤ Real.log (4 * (n : ℝ)) / (ε ^ 2 * d ^ 2) :=
      div_le_div_of_nonneg_left hlog_nn (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd_pos.le (by linarith) 2) (sq_nonneg ε))
    linarith [mul_le_mul_of_nonneg_left h1 hC.le]
  have h4n_le : Real.log (4 * (n : ℝ)) ≤ 2 * Real.log (2 * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : 4 * (n : ℝ) ≤ (2 * (n : ℝ)) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    calc Real.log (4 * (n : ℝ)) ≤ Real.log ((2 * (n : ℝ)) ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log (2 * (n : ℝ)) := by rw [Real.log_pow]; push_cast; ring
  have hstep : (k : ℝ) / 2 ≤ C_abs * (2 * Real.log (2 * (n : ℝ)) / (ε ^ 2 * d ^ 2)) :=
    hterm1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4n_le (by positivity)) hC.le)
  rw [le_div_iff₀ hlog2]
  have hrew : c * ε ^ 2 * (k : ℝ) * Real.log 2 = d ^ 2 * ε ^ 2 * (k : ℝ) / (4 * C_abs) := by
    simp only [c]; field_simp [hC.ne', hlog2.ne']
  rw [hrew, div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hstep (by positivity : 0 ≤ ε ^ 2 * d ^ 2)
  have hcancel : C_abs * (2 * Real.log (2 * (n : ℝ)) / (ε ^ 2 * d ^ 2)) * (ε ^ 2 * d ^ 2) =
      2 * C_abs * Real.log (2 * (n : ℝ)) := by
    have hne : ε ^ 2 * d ^ 2 ≠ 0 := by positivity
    field_simp [hne]
  rw [hcancel] at hmul; linarith

/-- **Theorem 1, Corollary 2 (Endpoint `δ = 189/800`)**: Even at `δ = 189/800`, every fixed
    advantage `ε ∈ (0, 1/2]` forces exponential blocklength `n ≥ 2 ^ (c * k)` for all `k ≥ k0`. -/
theorem thm_subplotkin_cor_endpoint {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ (c : ℝ) (k0 : ℕ), 0 < c ∧
      ∀ (k n : ℕ) (C : (Fin k → Bool) → (Fin n → Bool)) (D : RandAdaptiveDecoder k n 3),
        k0 ≤ k → 1 ≤ n → AdaptiveLDC C D (189 / 800) (1 / 2 + ε) →
        (2 : ℝ) ^ (c * (k : ℝ)) ≤ (n : ℝ) := by
  obtain ⟨C_abs, hC, hthm⟩ := thm_subplotkin
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C1 : ℝ := C_abs / ε ^ 4
  set C2 : ℝ := C_abs * Real.log (2 / ε) / ε ^ 3
  have hC1 : 0 < C1 := by positivity
  set c : ℝ := 1 / (4 * C1 * Real.log 2)
  set k0 : ℕ := max 1 (Nat.ceil (2 * C2 + 4 * C1 * Real.log 4) + 1)
  refine ⟨c, k0, by positivity, ?_⟩
  intro k n C D hk0 hn hLDC
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk0
  have hbound := hthm k n C D (189 / 800) ε hk1 hn hε0 hε2 (le_refl _) hLDC
  have hd0 : min ((189 / 800 : ℝ) - 189 / 800) (1 / 4) = 0 := by norm_num
  dsimp only at hbound; rw [hd0] at hbound
  have hbound' : (k : ℝ) ≤ C1 * Real.log (4 * (n : ℝ)) + C2 := by
    have h1 : C_abs * (Real.log (4 * (n : ℝ)) / (ε ^ 2 * (ε + 0) ^ 2) +
        Real.log (2 / ε) / (ε ^ 2 * (ε + 0 ^ 2))) = C1 * Real.log (4 * (n : ℝ)) + C2 := by
      simp only [C1, C2]; field_simp [hε0.ne']; ring
    linarith
  have hk_large : 2 * C2 + 4 * C1 * Real.log 4 ≤ (k : ℝ) := by
    have h1 : (Nat.ceil (2 * C2 + 4 * C1 * Real.log 4) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hk0)
    exact (Nat.le_ceil _).trans h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.log_mul (by norm_num) hn_pos.ne'] at hbound'
  have hlog_n : (k : ℝ) / (4 * C1) ≤ Real.log (n : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    nlinarith
  have hexp : Real.exp ((k : ℝ) / (4 * C1)) ≤ (n : ℝ) := by
    calc Real.exp ((k : ℝ) / (4 * C1)) ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr hlog_n
      _ = (n : ℝ) := Real.exp_log hn_pos
  have h2pow : (2 : ℝ) ^ (c * (k : ℝ)) = Real.exp ((k : ℝ) / (4 * C1)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; simp only [c]; field_simp [hC1.ne', hlog2.ne']
  rw [h2pow]; exact hexp

end InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds
