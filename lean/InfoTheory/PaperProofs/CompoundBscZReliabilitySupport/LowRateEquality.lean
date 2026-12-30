import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.Defs
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.ScalarEstimates
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.ZChannelOpt
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.BiasedComparison
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.FixedCompDual
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.UniversalCoding
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.ListConverse
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.KrawtchoukBound
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.RevealConverse
import Mathlib.Analysis.Convex.Continuous

/-!
# Section V: Low-Rate Equality, Prefix–Suffix Interpolation, and Main Theorems

Proves:
1. List-decoding change-of-measure lower bound on constant-weight subcodes (`constWeight_list_err_sum`).
2. Prefix–suffix splitting inequality on `Z_b` (`zChannel_prefix_suffix_splitting`) and straight-line
   upper bound `E_Z_plus b R ≤ aParam b - R` for `rRate b < R < tZ b`.
3. Plotkin–Jensen upper bound `F_plus R (zParam b) ≤ dParam b / 2 - R` and strict low-rate gap
   `S_bound b p R - E_plus b p R > 0.12 * dParam b - R > 0` on `(0, rRate b]`.
4. All main theorems of `main.tex`:
   - `theorem1_high_rate_compound_reliability` (Theorem 1)
   - `theorem2_low_rate_isolated_contact` (Theorem 2)
   - `maximal_error_cleaner_family_extension` (Maximal-error extension over cleaner family)
   - `section1_example_16_25` (Section I worked example at `b = 16/25, p_* = 1/5`)
-/

noncomputable section

namespace InfoTheory.PaperProofs.CompoundBscZReliability

open Real Finset Filter Topology

/-! ### 1. List-Decoding Change-of-Measure Lower Bound -/

private lemma fin2_cases_l (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma chanProb_nonneg_l {n : ℕ} {W : Fin 2 → Fin 2 → ℝ}
    (hW0 : ∀ i y, 0 ≤ W i y) (x y : Fin n → Fin 2) :
    0 ≤ chanProb n W x y :=
  Finset.prod_nonneg fun j _ => hW0 (x j) (y j)

private lemma chanProb_sum_one_l {n : ℕ} {W : Fin 2 → Fin 2 → ℝ}
    (hW1 : ∀ i, ∑ y : Fin 2, W i y = 1) (x : Fin n → Fin 2) :
    ∑ y : Fin n → Fin 2, chanProb n W x y = 1 := by
  unfold chanProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun j _ => hW1 (x j)

private lemma chanProb_expect_sum_l {n : ℕ} {V : Fin 2 → Fin 2 → ℝ}
    (hV1 : ∀ i, ∑ b : Fin 2, V i b = 1) (x : Fin n → Fin 2)
    (g : Fin n → Fin 2 → ℝ) :
    ∑ y : Fin n → Fin 2, chanProb n V x y * (∑ i : Fin n, g i (y i)) =
      ∑ i : Fin n, ∑ b : Fin 2, V (x i) b * g i b := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpart : ∑ y : Fin n → Fin 2, chanProb n V x y * g i (y i) =
      ∑ b : Fin 2, ∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin 2 => y i = b),
        chanProb n V x y * g i (y i) := by
    rw [← Finset.sum_biUnion]
    · have huniv : Finset.univ.biUnion (fun b : Fin 2 => Finset.univ.filter (fun y : Fin n → Fin 2 => y i = b)) =
          Finset.univ := by ext y; simp
      rw [huniv]
    · intro b1 _ b2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]; intro y _ h1 h2; exact hne (h1.symm.trans h2)
  rw [hpart]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hfib : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin 2 => y i = b), chanProb n V x y * g i (y i) =
      (V (x i) b * g i b) * ∑ y' : {j : Fin n // j ≠ i} → Fin 2, ∏ j : {j : Fin n // j ≠ i}, V (x j.1) (y' j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun y _ => fun j : {j : Fin n // j ≠ i} => y j.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y1 hy1 y2 hy2 heq
      funext j
      by_cases hj : j = i
      · subst hj; exact (Finset.mem_filter.mp hy1).2.trans (Finset.mem_filter.mp hy2).2.symm
      · exact congrFun heq ⟨j, hj⟩
    · intro y' _
      refine ⟨fun j => if h : j = i then b else y' ⟨j, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      funext ⟨j, hj⟩; simp [hj]
    · intro y hy
      have hyi : y i = b := (Finset.mem_filter.mp hy).2
      unfold chanProb
      rw [← Finset.mul_prod_erase Finset.univ (fun j => V (x j) (y j)) (Finset.mem_univ i), hyi]
      have hprod_eq : ∏ j ∈ Finset.univ.erase i, V (x j) (y j) =
          ∏ j : {j : Fin n // j ≠ i}, V (x j.1) (y j.1) :=
        Finset.prod_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (fun j => by simp)
          (fun j => V (x j) (y j))
      rw [hprod_eq]; ring
  rw [hfib, ← Fintype.prod_sum]
  have h1 : ∏ j : {j : Fin n // j ≠ i}, ∑ c : Fin 2, V (x j.1) c = 1 :=
    Finset.prod_eq_one fun j _ => hV1 (x j.1)
  rw [h1, mul_one]

private lemma chanProb_expect_sq_centered_l {n : ℕ} {V : Fin 2 → Fin 2 → ℝ}
    (hV1 : ∀ i, ∑ b : Fin 2, V i b = 1) (x : Fin n → Fin 2)
    (f : Fin n → Fin 2 → ℝ) (hzero : ∀ i : Fin n, ∑ b : Fin 2, V (x i) b * f i b = 0) :
    ∑ y : Fin n → Fin 2, chanProb n V x y * (∑ i : Fin n, f i (y i)) ^ 2 =
      ∑ i : Fin n, ∑ b : Fin 2, V (x i) b * (f i b) ^ 2 := by
  have hsq : ∀ y : Fin n → Fin 2,
      (∑ i : Fin n, f i (y i)) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, f i (y i) * f j (y j) := by
    intro y; rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have hcross : ∀ j : Fin n,
      ∑ y : Fin n → Fin 2, chanProb n V x y * (f i (y i) * f j (y j)) =
      if j = i then ∑ b : Fin 2, V (x i) b * (f i b) ^ 2 else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji; rw [if_pos rfl]
      have h1 := chanProb_expect_sum_l hV1 x (fun k b => if k = j then (f j b) ^ 2 else 0)
      have hlhs : ∑ y : Fin n → Fin 2, chanProb n V x y * (f j (y j) * f j (y j)) =
          ∑ y : Fin n → Fin 2, chanProb n V x y * ∑ k : Fin n, (if k = j then (f j (y k)) ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun y _ => ?_; simp [sq]
      rw [hlhs, h1]
      trans ∑ k : Fin n, if k = j then ∑ b : Fin 2, V (x j) b * (f j b) ^ 2 else 0
      · refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hk
        · subst hk; rfl
        · simp
      · simp
    · rw [if_neg hji]
      -- Factor out coordinates i and j
      have hprod : ∑ y : Fin n → Fin 2, chanProb n V x y * (f i (y i) * f j (y j)) =
          ∏ k : Fin n, ∑ b : Fin 2, V (x k) b * (if k = i then f i b else 1) * (if k = j then f j b else 1) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        unfold chanProb
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        have hi_p : ∏ k : Fin n, (if k = i then f i (y k) else 1) = f i (y i) := by simp
        have hj_p : ∏ k : Fin n, (if k = j then f j (y k) else 1) = f j (y j) := by simp
        rw [hi_p, hj_p, mul_assoc]
      rw [hprod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [ite_true, show i ≠ j from Ne.symm hji, ite_false, mul_one]
      exact hzero i
  simp_rw [hcross]; simp

private lemma chanProb_chebyshev_l {n : ℕ} {V : Fin 2 → Fin 2 → ℝ}
    (hV0 : ∀ i b, 0 ≤ V i b) (hV1 : ∀ i, ∑ b : Fin 2, V i b = 1)
    (x : Fin n → Fin 2) (g : Fin n → Fin 2 → ℝ) {t : ℝ} (ht : 0 < t) :
    let μ := ∑ i : Fin n, ∑ b : Fin 2, V (x i) b * g i b
    ∑ y : Fin n → Fin 2, (if t < |∑ i : Fin n, g i (y i) - μ| then chanProb n V x y else 0) ≤
      (∑ i : Fin n, ∑ b : Fin 2, V (x i) b * (g i b) ^ 2) / t ^ 2 := by
  intro μ
  let m : Fin n → ℝ := fun i => ∑ b : Fin 2, V (x i) b * g i b
  let f : Fin n → Fin 2 → ℝ := fun i b => g i b - m i
  have hzero : ∀ i : Fin n, ∑ b : Fin 2, V (x i) b * f i b = 0 := by
    intro i; dsimp only [f]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hV1 (x i), one_mul]
    dsimp only [m]; ring
  have hvar_le : ∀ i : Fin n, ∑ b : Fin 2, V (x i) b * (f i b) ^ 2 ≤
      ∑ b : Fin 2, V (x i) b * (g i b) ^ 2 := by
    intro i
    have hexp : ∑ b : Fin 2, V (x i) b * (f i b) ^ 2 =
        (∑ b : Fin 2, V (x i) b * (g i b) ^ 2) - (m i) ^ 2 := by
      dsimp only [f]
      have h1 : ∀ b : Fin 2, V (x i) b * (g i b - m i) ^ 2 =
          V (x i) b * (g i b) ^ 2 - 2 * m i * (V (x i) b * g i b) + (m i) ^ 2 * V (x i) b := fun b => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hV1 (x i), mul_one]; dsimp only [m]; ring
    linarith [sq_nonneg (m i)]
  have hdiff : ∀ y : Fin n → Fin 2, ∑ i : Fin n, g i (y i) - μ = ∑ i : Fin n, f i (y i) := by
    intro y; dsimp only [f, μ, m]; rw [Finset.sum_sub_distrib]
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  calc (∑ y : Fin n → Fin 2, if t < |∑ i : Fin n, g i (y i) - μ| then chanProb n V x y else 0) * t ^ 2
      = ∑ y : Fin n → Fin 2, if t < |∑ i : Fin n, g i (y i) - μ| then chanProb n V x y * t ^ 2 else 0 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    _ ≤ ∑ y : Fin n → Fin 2, chanProb n V x y * (∑ i : Fin n, f i (y i)) ^ 2 := by
        apply Finset.sum_le_sum; intro y _
        have hnn := chanProb_nonneg_l hV0 x y
        split_ifs with hgt
        · rw [hdiff y] at hgt
          have hsq : t ^ 2 ≤ (∑ i : Fin n, f i (y i)) ^ 2 := by
            rw [← sq_abs (∑ i : Fin n, f i (y i))]
            exact pow_le_pow_left₀ ht.le hgt.le 2
          exact mul_le_mul_of_nonneg_left hsq hnn
        · exact mul_nonneg hnn (sq_nonneg _)
    _ = ∑ i : Fin n, ∑ b : Fin 2, V (x i) b * (f i b) ^ 2 :=
        chanProb_expect_sq_centered_l hV1 x f hzero
    _ ≤ ∑ i : Fin n, ∑ b : Fin 2, V (x i) b * (g i b) ^ 2 :=
        Finset.sum_le_sum fun i _ => hvar_le i

/-- List-decoding version of `constWeight_subcode_err_sum`: for any list decoder `decList`
    of list size `≤ L`, constant-weight subcode `S` of weight `k`, and auxiliary channel `V`
    supported on `W`, the sum of list errors over `S` satisfies the change-of-measure lower bound. -/
lemma constWeight_list_err_sum {n M k L : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    {W V : Fin 2 → Fin 2 → ℝ}
    (hW0 : ∀ i y, 0 ≤ W i y) (hV : SupportedOn V W)
    (enc : Fin M → (Fin n → Fin 2))
    (decList : (Fin n → Fin 2) → Finset (Fin M))
    (hL : ∀ y, (decList y).card ≤ L)
    (S : Finset (Fin M))
    (hwt : ∀ m ∈ S, hammingWeight (enc m) = k)
    {η : ℝ} (hη : 0 < η) :
    let w := (k : ℝ) / (n : ℝ)
    let Q := outDist w V
    let v1 := ∑ i : Fin 2, inputProb w i *
      ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / Q y)) ^ 2
    let v2 := ∑ i : Fin 2, inputProb w i *
      ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / W i y)) ^ 2
    ((S.card : ℝ) * (1 - (v1 + v2) / ((n : ℝ) * η ^ 2)) -
      (L : ℝ) * Real.exp ((n : ℝ) * (I_P w V + η))) *
      Real.exp (-(n : ℝ) * (D_P w V W + η)) ≤
      ∑ m ∈ S, ∑ y : Fin n → Fin 2, if m ∉ decList y then chanProb n W (enc m) y else 0 := by
  intro w Q v1 v2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw0 : 0 ≤ w := div_nonneg (Nat.cast_nonneg k) hn_pos.le
  have hw1 : w ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)
  have hQ0 : ∀ y, 0 ≤ Q y := outDist_nonneg hw0 hw1 hV.1
  have hQ1 : ∑ y : Fin 2, Q y = 1 := outDist_sum_one hV.2.1
  let g1 : Fin 2 → Fin 2 → ℝ := fun i y => if V i y = 0 then 0 else Real.log (V i y / Q y)
  let g2 : Fin 2 → Fin 2 → ℝ := fun i y => if V i y = 0 then 0 else Real.log (V i y / W i y)
  have hwt_sum : ∀ (x : Fin n → Fin 2) (φ : Fin 2 → ℝ), hammingWeight x = k →
      ∑ j : Fin n, φ (x j) = (n : ℝ) * ∑ i : Fin 2, inputProb w i * φ i := by
    intro x φ hwx
    have hsplit : ∑ j : Fin n, φ (x j) =
        ((Finset.univ.filter (fun j : Fin n => x j = 0)).card : ℝ) * φ 0 +
        ((Finset.univ.filter (fun j : Fin n => x j = 1)).card : ℝ) * φ 1 := by
      have h1 : ∀ j : Fin n, φ (x j) = (if x j = 0 then φ 0 else 0) + (if x j = 1 then φ 1 else 0) := by
        intro j; rcases fin2_cases_l (x j) with h | h <;> simp [h]
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc1 : (Finset.univ.filter (fun j : Fin n => x j = 1)).card = k := hwx
    have hc0 : (Finset.univ.filter (fun j : Fin n => x j = 0)).card = n - k := by
      have hcomp : Finset.univ.filter (fun j : Fin n => x j = 0) =
          Finset.univ.filter (fun j : Fin n => ¬ x j = 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases fin2_cases_l (x j) with h | h <;> simp [h]
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun j => x j = 1)
      rw [Finset.card_univ, Fintype.card_fin, hc1, ← hcomp] at hadd; omega
    rw [hsplit, hc1, hc0, Fin.sum_univ_two, Nat.cast_sub hk]
    simp only [inputProb, Fin.isValue, ↓reduceIte, one_ne_zero]
    dsimp only [w]; field_simp [hn_pos.ne']
  let T : Fin M → Finset (Fin n → Fin 2) := fun m =>
    Finset.univ.filter fun y =>
      0 < chanProb n V (enc m) y ∧
      ∑ j : Fin n, g1 (enc m j) (y j) ≤ (n : ℝ) * (I_P w V + η) ∧
      ∑ j : Fin n, g2 (enc m j) (y j) ≤ (n : ℝ) * (D_P w V W + η)
  -- Step 1: V^n(T m | enc m) ≥ 1 - (v1 + v2) / (n η^2)
  have hT_mass : ∀ m ∈ S, 1 - (v1 + v2) / ((n : ℝ) * η ^ 2) ≤ ∑ y ∈ T m, chanProb n V (enc m) y := by
    intro m hm
    set x := enc m
    have hwx : hammingWeight x = k := hwt m hm
    have hμ1 : ∑ j : Fin n, ∑ b : Fin 2, V (x j) b * g1 (x j) b = (n : ℝ) * I_P w V := by
      rw [hwt_sum x (fun i => ∑ b : Fin 2, V i b * g1 i b) hwx]
      congr 1; unfold I_P klDiv
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : inputProb w i = 0
      · rw [if_pos hi, hi, zero_mul]
      · rw [if_neg hi]; congr 1; refine Finset.sum_congr rfl fun b _ => by dsimp only [g1, Q]; split_ifs <;> simp
    have hμ2 : ∑ j : Fin n, ∑ b : Fin 2, V (x j) b * g2 (x j) b = (n : ℝ) * D_P w V W := by
      rw [hwt_sum x (fun i => ∑ b : Fin 2, V i b * g2 i b) hwx]
      congr 1; unfold D_P klDiv
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : inputProb w i = 0
      · rw [if_pos hi, hi, zero_mul]
      · rw [if_neg hi]; congr 1; refine Finset.sum_congr rfl fun b _ => by dsimp only [g2]; split_ifs <;> simp
    have hv1_eq : ∑ j : Fin n, ∑ b : Fin 2, V (x j) b * (g1 (x j) b) ^ 2 = (n : ℝ) * v1 := by
      rw [hwt_sum x (fun i => ∑ b : Fin 2, V i b * (g1 i b) ^ 2) hwx]
      congr 1; dsimp only [v1]
      refine Finset.sum_congr rfl fun i _ => by congr 1; refine Finset.sum_congr rfl fun b _ => by dsimp only [g1]; split_ifs <;> simp
    have hv2_eq : ∑ j : Fin n, ∑ b : Fin 2, V (x j) b * (g2 (x j) b) ^ 2 = (n : ℝ) * v2 := by
      rw [hwt_sum x (fun i => ∑ b : Fin 2, V i b * (g2 i b) ^ 2) hwx]
      congr 1; dsimp only [v2]
      refine Finset.sum_congr rfl fun i _ => by congr 1; refine Finset.sum_congr rfl fun b _ => by dsimp only [g2]; split_ifs <;> simp
    have hch1 := chanProb_chebyshev_l hV.1 hV.2.1 x (fun j b => g1 (x j) b) (mul_pos hn_pos hη)
    dsimp only at hch1; rw [hμ1, hv1_eq] at hch1
    have hch2 := chanProb_chebyshev_l hV.1 hV.2.1 x (fun j b => g2 (x j) b) (mul_pos hn_pos hη)
    dsimp only at hch2; rw [hμ2, hv2_eq] at hch2
    have hsimp1 : (n : ℝ) * v1 / ((n : ℝ) * η) ^ 2 = v1 / ((n : ℝ) * η ^ 2) := by field_simp [hn_pos.ne', hη.ne']
    have hsimp2 : (n : ℝ) * v2 / ((n : ℝ) * η) ^ 2 = v2 / ((n : ℝ) * η ^ 2) := by field_simp [hn_pos.ne', hη.ne']
    rw [hsimp1] at hch1; rw [hsimp2] at hch2
    have hcomp_le : ∑ y ∈ (T m)ᶜ, chanProb n V x y ≤
        (∑ y : Fin n → Fin 2, if (n : ℝ) * η < |∑ j : Fin n, g1 (x j) (y j) - (n : ℝ) * I_P w V| then chanProb n V x y else 0) +
        (∑ y : Fin n → Fin 2, if (n : ℝ) * η < |∑ j : Fin n, g2 (x j) (y j) - (n : ℝ) * D_P w V W| then chanProb n V x y else 0) := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∑ y ∈ (T m)ᶜ, chanProb n V x y = ∑ y : Fin n → Fin 2, if y ∈ (T m)ᶜ then chanProb n V x y else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1]
      refine Finset.sum_le_sum fun y _ => ?_
      have hnn := chanProb_nonneg_l hV.1 x y
      by_cases hy : y ∈ (T m)ᶜ
      · rw [if_pos hy]
        have hnot : ¬ (0 < chanProb n V x y ∧ ∑ j : Fin n, g1 (x j) (y j) ≤ (n : ℝ) * (I_P w V + η) ∧
            ∑ j : Fin n, g2 (x j) (y j) ≤ (n : ℝ) * (D_P w V W + η)) := by
          intro h; exact (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
        rcases eq_or_lt_of_le hnn with h0 | hpos
        · rw [← h0]; split_ifs <;> linarith
        · by_cases h1le : ∑ j : Fin n, g1 (x j) (y j) ≤ (n : ℝ) * (I_P w V + η)
          · have h2gt : (n : ℝ) * (D_P w V W + η) < ∑ j : Fin n, g2 (x j) (y j) := by
              by_contra h2le; push_neg at h2le; exact hnot ⟨hpos, h1le, h2le⟩
            have habs : (n : ℝ) * η < |∑ j : Fin n, g2 (x j) (y j) - (n : ℝ) * D_P w V W| :=
              lt_of_lt_of_le (by linarith) (le_abs_self _)
            rw [if_pos habs]; split_ifs <;> linarith
          · push_neg at h1le
            have habs : (n : ℝ) * η < |∑ j : Fin n, g1 (x j) (y j) - (n : ℝ) * I_P w V| :=
              lt_of_lt_of_le (by linarith) (le_abs_self _)
            rw [if_pos habs]; split_ifs <;> linarith
      · rw [if_neg hy]; split_ifs <;> linarith
    have htot := Finset.sum_add_sum_compl (T m) (fun y => chanProb n V x y)
    rw [chanProb_sum_one_l hV.2.1 x] at htot
    have hdiv_add : v1 / ((n : ℝ) * η ^ 2) + v2 / ((n : ℝ) * η ^ 2) = (v1 + v2) / ((n : ℝ) * η ^ 2) := by ring
    linarith
  -- Step 2: Pointwise likelihood bounds on T m
  have hQ_ge : ∀ m ∈ S, ∀ y ∈ T m,
      chanProb n V (enc m) y * Real.exp (-(n : ℝ) * (I_P w V + η)) ≤ ∏ j : Fin n, Q (y j) := by
    intro m hm y hy
    obtain ⟨hpos, hle1, _⟩ := (Finset.mem_filter.mp hy).2
    have hVpos : ∀ j : Fin n, 0 < V (enc m j) (y j) := fun j =>
      lt_of_le_of_ne (hV.1 _ _) fun h => hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ j) h.symm)
    have hQpos : ∀ j : Fin n, 0 < Q (y j) := by
      intro j
      have hwx := hwt m hm
      have hPi_pos : 0 < inputProb w (enc m j) := by
        unfold inputProb
        split_ifs with h0
        · have hlt : hammingWeight (enc m) < n := by
            unfold hammingWeight
            have hsub : Finset.univ.filter (fun l : Fin n => enc m l = 1) ⊂ Finset.univ := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_univ _, fun heq => ?_⟩
              have hjmem : j ∈ Finset.univ.filter (fun l : Fin n => enc m l = 1) := by rw [heq]; exact Finset.mem_univ j
              have h1 := (Finset.mem_filter.mp hjmem).2; rw [h0] at h1; exact zero_ne_one h1
            simpa using Finset.card_lt_card hsub
          have hwn : w < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : k < n))
          linarith
        · have h1 : enc m j = 1 := by rcases fin2_cases_l (enc m j) with h | h <;> simp_all
          have hpos_k : 0 < k := by rw [← hwx]; exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩⟩
          exact div_pos (Nat.cast_pos.mpr hpos_k) hn_pos
      dsimp only [Q, outDist]
      have hnn : ∀ i : Fin 2, 0 ≤ inputProb w i * V i (y j) := fun i =>
        mul_nonneg (by unfold inputProb; split_ifs <;> linarith) (hV.1 i (y j))
      linarith [Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ (enc m j)), mul_pos hPi_pos (hVpos j)]
    have hlog_eq : ∑ j : Fin n, g1 (enc m j) (y j) =
        Real.log (chanProb n V (enc m) y / ∏ j : Fin n, Q (y j)) := by
      unfold chanProb
      rw [← Finset.prod_div_distrib, Real.log_prod fun j _ => (div_pos (hVpos j) (hQpos j)).ne']
      exact Finset.sum_congr rfl fun j _ => by dsimp only [g1]; rw [if_neg (hVpos j).ne']
    have hQprod_pos : 0 < ∏ j : Fin n, Q (y j) := Finset.prod_pos fun j _ => hQpos j
    rw [hlog_eq] at hle1
    have hexp := Real.exp_le_exp.mpr hle1
    rw [Real.exp_log (div_pos hpos hQprod_pos), div_le_iff₀ hQprod_pos] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(n : ℝ) * (I_P w V + η))).le
    rw [mul_right_comm, ← Real.exp_add, show (n : ℝ) * (I_P w V + η) + -(n : ℝ) * (I_P w V + η) = 0 by ring,
      Real.exp_zero, one_mul] at hmul
    exact hmul
  have hW_ge : ∀ m ∈ S, ∀ y ∈ T m,
      chanProb n V (enc m) y * Real.exp (-(n : ℝ) * (D_P w V W + η)) ≤ chanProb n W (enc m) y := by
    intro m _ y hy
    obtain ⟨hpos, _, hle2⟩ := (Finset.mem_filter.mp hy).2
    have hVpos : ∀ j : Fin n, 0 < V (enc m j) (y j) := fun j =>
      lt_of_le_of_ne (hV.1 _ _) fun h => hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ j) h.symm)
    have hWpos : ∀ j : Fin n, 0 < W (enc m j) (y j) := fun j =>
      lt_of_le_of_ne (hW0 _ _) (fun h => (hVpos j).ne' (hV.2.2 _ _ h.symm))
    have hlog_eq : ∑ j : Fin n, g2 (enc m j) (y j) =
        Real.log (chanProb n V (enc m) y / chanProb n W (enc m) y) := by
      unfold chanProb
      rw [← Finset.prod_div_distrib, Real.log_prod fun j _ => (div_pos (hVpos j) (hWpos j)).ne']
      exact Finset.sum_congr rfl fun j _ => by dsimp only [g2]; rw [if_neg (hVpos j).ne']
    have hWprod_pos : 0 < chanProb n W (enc m) y := Finset.prod_pos fun j _ => hWpos j
    rw [hlog_eq] at hle2
    have hexp := Real.exp_le_exp.mpr hle2
    rw [Real.exp_log (div_pos hpos hWprod_pos), div_le_iff₀ hWprod_pos] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(n : ℝ) * (D_P w V W + η))).le
    rw [mul_right_comm, ← Real.exp_add, show (n : ℝ) * (D_P w V W + η) + -(n : ℝ) * (D_P w V W + η) = 0 by ring,
      Real.exp_zero, one_mul] at hmul
    exact hmul
  -- Step 3: List packing bound: ∑_{m ∈ S} ∑_{y ∈ T m} 1[m ∈ decList y] V^n(y|enc m) ≤ L * exp(n (I_P + η))
  have hpack : ∑ m ∈ S, ∑ y ∈ T m, (if m ∈ decList y then chanProb n V (enc m) y else 0) ≤
      (L : ℝ) * Real.exp ((n : ℝ) * (I_P w V + η)) := by
    have h1 : ∑ m ∈ S, ∑ y ∈ T m, (if m ∈ decList y then chanProb n V (enc m) y * Real.exp (-(n : ℝ) * (I_P w V + η)) else 0) ≤ (L : ℝ) := by
      calc ∑ m ∈ S, ∑ y ∈ T m, (if m ∈ decList y then chanProb n V (enc m) y * Real.exp (-(n : ℝ) * (I_P w V + η)) else 0)
          ≤ ∑ m ∈ S, ∑ y ∈ T m, (if m ∈ decList y then ∏ j : Fin n, Q (y j) else 0) :=
            Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun y hy => by
              split_ifs
              · exact hQ_ge m hm y hy
              · exact le_refl 0
        _ ≤ ∑ m ∈ S, ∑ y : Fin n → Fin 2, (if m ∈ decList y then ∏ j : Fin n, Q (y j) else 0) :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_univ_sum_of_nonneg fun y => by
              split_ifs
              · exact Finset.prod_nonneg fun j _ => hQ0 (y j)
              · exact le_refl 0
        _ = ∑ y : Fin n → Fin 2, (∏ j : Fin n, Q (y j)) * ∑ m ∈ S, (if m ∈ decList y then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
        _ ≤ ∑ y : Fin n → Fin 2, (∏ j : Fin n, Q (y j)) * (L : ℝ) := by
            refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => hQ0 (y j))
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcard : (S.filter (fun m => m ∈ decList y)).card ≤ L :=
              le_trans (Finset.card_le_card fun m hm => (Finset.mem_filter.mp hm).2) (hL y)
            exact_mod_cast hcard
        _ = (L : ℝ) * ∑ y : Fin n → Fin 2, ∏ j : Fin n, Q (y j) := by rw [← Finset.sum_mul, mul_comm]
        _ = (L : ℝ) := by rw [← Fintype.prod_sum, Finset.prod_eq_one fun _ _ => hQ1, mul_one]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((n : ℝ) * (I_P w V + η))).le
    have hlhs : (∑ m ∈ S, ∑ y ∈ T m, (if m ∈ decList y then chanProb n V (enc m) y * Real.exp (-(n : ℝ) * (I_P w V + η)) else 0)) *
          Real.exp ((n : ℝ) * (I_P w V + η)) =
        ∑ m ∈ S, ∑ y ∈ T m, (if m ∈ decList y then chanProb n V (enc m) y else 0) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · rw [mul_assoc, ← Real.exp_add, show -(n : ℝ) * (I_P w V + η) + (n : ℝ) * (I_P w V + η) = 0 by ring,
          Real.exp_zero, mul_one]
      · simp
    linarith
  -- Step 4: Combine via change of measure to W^n
  have herr_V : (S.card : ℝ) * (1 - (v1 + v2) / ((n : ℝ) * η ^ 2)) - (L : ℝ) * Real.exp ((n : ℝ) * (I_P w V + η)) ≤
      ∑ m ∈ S, ∑ y ∈ T m, (if m ∉ decList y then chanProb n V (enc m) y else 0) := by
    have hsplit : ∑ m ∈ S, ∑ y ∈ T m, chanProb n V (enc m) y =
        (∑ m ∈ S, ∑ y ∈ T m, if m ∈ decList y then chanProb n V (enc m) y else 0) +
        (∑ m ∈ S, ∑ y ∈ T m, if m ∉ decList y then chanProb n V (enc m) y else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by by_cases h : m ∈ decList y <;> simp [h]
    have hsumT : (S.card : ℝ) * (1 - (v1 + v2) / ((n : ℝ) * η ^ 2)) ≤ ∑ m ∈ S, ∑ y ∈ T m, chanProb n V (enc m) y := by
      calc (S.card : ℝ) * (1 - (v1 + v2) / ((n : ℝ) * η ^ 2)) = ∑ _m ∈ S, (1 - (v1 + v2) / ((n : ℝ) * η ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hT_mass
    linarith
  calc ((S.card : ℝ) * (1 - (v1 + v2) / ((n : ℝ) * η ^ 2)) - (L : ℝ) * Real.exp ((n : ℝ) * (I_P w V + η))) *
        Real.exp (-(n : ℝ) * (D_P w V W + η))
      ≤ (∑ m ∈ S, ∑ y ∈ T m, (if m ∉ decList y then chanProb n V (enc m) y else 0)) *
        Real.exp (-(n : ℝ) * (D_P w V W + η)) :=
        mul_le_mul_of_nonneg_right herr_V (Real.exp_pos _).le
    _ = ∑ m ∈ S, ∑ y ∈ T m, (if m ∉ decList y then chanProb n V (enc m) y * Real.exp (-(n : ℝ) * (D_P w V W + η)) else 0) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    _ ≤ ∑ m ∈ S, ∑ y ∈ T m, (if m ∉ decList y then chanProb n W (enc m) y else 0) :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun y hy => by
          by_cases hmem : m ∈ decList y
          · simp [hmem]
          · simp only [hmem, not_false_eq_true, ↓reduceIte]; exact hW_ge m hm y hy
    _ ≤ ∑ m ∈ S, ∑ y : Fin n → Fin 2, (if m ∉ decList y then chanProb n W (enc m) y else 0) :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_univ_sum_of_nonneg fun y => by
          by_cases hmem : m ∈ decList y
          · simp [hmem]
          · simp only [hmem, not_false_eq_true, ↓reduceIte]; exact chanProb_nonneg_l hW0 (enc m) y

/-! ### 2. Prefix–Suffix Splitting on `Z_b` and Straight-Line Upper Bound on `(r, t_Z)` -/

/-- Prefix–suffix splitting inequality on `Z_b` (Shannon–Gallager–Berlekamp 1967):
    given `C : DetCode n M` and `1 ≤ m < n`, `k = n - m`, and rate `r > 0`,
    there exists a prefix list decoder `decList : (Fin k → Fin 2) → Finset (Fin M)`
    of list size `≤ M_n m r - 1` such that
    `P_Zn b m r * (M⁻¹ ∑ u, ∑ y₁, 1[u ∉ decList y₁] Z_b^k(y₁ | pref u)) ≤ avgErr (zChannel b) C`. -/
lemma zChannel_prefix_suffix_splitting {n m M : ℕ} [NeZero M] (hm : 1 ≤ m) (hmn : m < n)
    {b r : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hr0 : 0 < r)
    (C : DetCode n M) :
    let k := n - m
    let pref : (Fin n → Fin 2) → (Fin k → Fin 2) := fun x j => x ⟨j.val, by omega⟩
    ∃ decList : (Fin k → Fin 2) → Finset (Fin M),
      (∀ y₁, (decList y₁).card ≤ M_n m r - 1) ∧
      P_Zn b m r * ((M : ℝ)⁻¹ * ∑ u : Fin M, ∑ y₁ : Fin k → Fin 2,
        if u ∉ decList y₁ then chanProb k (zChannel b) (pref (C.enc u)) y₁ else 0) ≤
        avgErr (zChannel b) C := by
  intro k pref
  let suf : (Fin n → Fin 2) → (Fin m → Fin 2) := fun x j => x ⟨k + j.val, by omega⟩
  let join : (Fin k → Fin 2) → (Fin m → Fin 2) → (Fin n → Fin 2) := fun y₁ y₂ j =>
    if h : j.val < k then y₁ ⟨j.val, h⟩ else y₂ ⟨j.val - k, by omega⟩
  have hjoin_bij : ∀ (f : (Fin n → Fin 2) → ℝ),
      ∑ y : Fin n → Fin 2, f y = ∑ y₁ : Fin k → Fin 2, ∑ y₂ : Fin m → Fin 2, f (join y₁ y₂) := by
    intro f
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun y _ => (pref y, suf y)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro y a y' b heq
      funext j
      by_cases hj : j.val < k
      · exact congrFun (Prod.mk.inj heq).1 ⟨j.val, hj⟩
      · have h2 := congrFun (Prod.mk.inj heq).2 ⟨j.val - k, by omega⟩
        dsimp only [suf] at h2
        have hj_eq : (⟨k + (j.val - k), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
        rwa [hj_eq] at h2
    · intro ⟨y₁, y₂⟩ _
      refine ⟨join y₁ y₂, Finset.mem_univ _, Prod.ext ?_ ?_⟩
      · funext j; dsimp only [pref, join]; rw [dif_pos j.isLt]
      · funext j; dsimp only [suf, join]; rw [dif_neg (by omega : ¬ k + j.val < k)]
        congr 1; exact Fin.ext (by dsimp only; omega)
    · intro y _
      congr 1; funext j; dsimp only [join, pref, suf]
      split_ifs with hj
      · rfl
      · congr 1; exact Fin.ext (by dsimp only; omega)
  have hchan_split : ∀ (x : Fin n → Fin 2) (y₁ : Fin k → Fin 2) (y₂ : Fin m → Fin 2),
      chanProb n (zChannel b) x (join y₁ y₂) =
      chanProb k (zChannel b) (pref x) y₁ * chanProb m (zChannel b) (suf x) y₂ := by
    intro x y₁ y₂
    unfold chanProb
    have hsplit : (Finset.univ : Finset (Fin n)) =
        (Finset.univ.filter (fun j : Fin n => j.val < k)) ∪ (Finset.univ.filter (fun j : Fin n => ¬ j.val < k)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; exact em _
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => j.val < k))
        (Finset.univ.filter (fun j : Fin n => ¬ j.val < k)) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2 h1
    conv_lhs => rw [hsplit]
    rw [Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
        (fun a _ b' _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩) ?_
      intro j hj; dsimp only [join, pref]; rw [dif_pos (Finset.mem_filter.mp hj).2]
    · refine Finset.prod_bij (fun j hj => ⟨j.val - k, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b' hb h => by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          have hv : a.val - k = b'.val - k := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨k + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by show k + j.val - k = j.val; omega)⟩) ?_
      intro j hj; have hnk := (Finset.mem_filter.mp hj).2
      dsimp only [join, suf]; rw [dif_neg hnk]
      have hj_eq : (⟨k + (j.val - k), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
      rw [hj_eq]
  -- Conditional suffix error given prefix y₁
  let sufErr : Fin M → (Fin k → Fin 2) → ℝ := fun u y₁ =>
    ∑ y₂ : Fin m → Fin 2, if C.dec (join y₁ y₂) ≠ u then chanProb m (zChannel b) (suf (C.enc u)) y₂ else 0
  let decList : (Fin k → Fin 2) → Finset (Fin M) := fun y₁ =>
    Finset.univ.filter (fun u : Fin M => sufErr u y₁ < P_Zn b m r)
  refine ⟨decList, ?_, ?_⟩
  · -- Prove (decList y₁).card ≤ M_n m r - 1
    intro y₁
    by_contra hgt; push_neg at hgt
    have hMpos : 1 ≤ M_n m r := Nat.pos_of_ne_zero (NeZero.ne _)
    have hge : M_n m r ≤ (decList y₁).card := by omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hge
    let emb := T.orderEmbOfFin hT_card
    classical
    let C_suf : DetCode m (M_n m r) :=
      { enc := fun i => suf (C.enc (emb i))
        dec := fun y₂ =>
          if h : ∃ i : Fin (M_n m r), emb i = C.dec (join y₁ y₂) then h.choose
          else ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩ }
    have hcond_lt : ∀ i : Fin (M_n m r), condErr (zChannel b) C_suf i < P_Zn b m r := by
      intro i
      have hi_mem : emb i ∈ decList y₁ := hT_sub (T.orderEmbOfFin_mem hT_card i)
      have hi_lt : sufErr (emb i) y₁ < P_Zn b m r := (Finset.mem_filter.mp hi_mem).2
      refine lt_of_le_of_lt ?_ hi_lt
      unfold condErr
      dsimp only [sufErr]
      refine Finset.sum_le_sum fun y₂ _ => ?_
      split_ifs with h1 h2
      · exact le_refl _
      · exfalso; apply h1
        have hdec : C.dec (join y₁ y₂) = emb i := by tauto
        dsimp only [C_suf]
        have hex : ∃ j : Fin (M_n m r), emb j = C.dec (join y₁ y₂) := ⟨i, hdec.symm⟩
        rw [dif_pos hex]
        exact emb.injective (hex.choose_spec.trans hdec)
      · exact chanProb_nonneg_l (fun i' y' => by unfold zChannel; split_ifs <;> linarith) _ _
      · exact le_refl 0
    have havg_lt : avgErr (zChannel b) C_suf < P_Zn b m r := by
      unfold avgErr
      have hM_R_pos : (0 : ℝ) < M_n m r := Nat.cast_pos.mpr hMpos
      have hne : (Finset.univ : Finset (Fin (M_n m r))).Nonempty := ⟨⟨0, hMpos⟩, Finset.mem_univ _⟩
      have hsum_lt : ∑ i : Fin (M_n m r), condErr (zChannel b) C_suf i < ∑ _i : Fin (M_n m r), P_Zn b m r :=
        Finset.sum_lt_sum_of_nonempty hne fun i _ => hcond_lt i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
      have hmul := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hM_R_pos)
      rwa [inv_mul_cancel_left₀ hM_R_pos.ne'] at hmul
    have hP_le : P_Zn b m r ≤ avgErr (zChannel b) C_suf := by
      unfold P_Zn
      refine csInf_le ⟨0, ?_⟩ ⟨C_suf, rfl⟩
      rintro _ ⟨C', rfl⟩
      unfold avgErr
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
      split_ifs
      · exact chanProb_nonneg_l (fun i' y' => by unfold zChannel; split_ifs <;> linarith) _ _
      · exact le_refl 0
    linarith
  · -- Product lower bound on avgErr (zChannel b) C
    unfold avgErr
    rw [mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (inv_nonneg.mpr (Nat.cast_nonneg M))
    unfold condErr
    rw [hjoin_bij]
    have hpull : ∀ y₁ : Fin k → Fin 2,
        ∑ y₂ : Fin m → Fin 2, (if C.dec (join y₁ y₂) ≠ u then chanProb n (zChannel b) (C.enc u) (join y₁ y₂) else 0) =
        chanProb k (zChannel b) (pref (C.enc u)) y₁ * sufErr u y₁ := by
      intro y₁; dsimp only [sufErr]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [hchan_split]; split_ifs <;> ring
    simp_rw [hpull]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y₁ _ => ?_
    have hZnn : 0 ≤ chanProb k (zChannel b) (pref (C.enc u)) y₁ :=
      chanProb_nonneg_l (fun i' y' => by unfold zChannel; split_ifs <;> linarith) _ _
    by_cases hmem : u ∈ decList y₁
    · simp only [hmem, not_true_eq_false, ↓reduceIte, mul_zero]
      exact mul_nonneg hZnn (Finset.sum_nonneg fun y₂ _ => by
        split_ifs
        · exact chanProb_nonneg_l (fun i' y' => by unfold zChannel; split_ifs <;> linarith) _ _
        · exact le_refl 0)
    · simp only [hmem, not_false_eq_true, ↓reduceIte]
      have hge : P_Zn b m r ≤ sufErr u y₁ := by
        by_contra hlt; push_neg at hlt
        exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hge hZnn

/-- Tangent upper bound for the concave function `A_func b` at `ρ = 1`:
    `A_func b ρ ≤ aParam b + tZ b * (ρ - 1)` for all `ρ ≥ 0`. -/
private lemma A_func_le_tangent_one {b ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hρ : 0 ≤ ρ) :
    A_func b ρ ≤ aParam b + tZ b * (ρ - 1) := by
  have hconc := (A_func_concaveOn_Ici hb0 hb1).neg
  have hA1 : A_func b 1 = aParam b := A_func_one hb0 hb1
  have hd1 := A_func_hasDerivAt_one hb0 hb1
  rcases lt_trichotomy ρ 1 with hlt | rfl | hgt
  · have hlim : Tendsto (fun t => (A_func b t - A_func b 1) / (t - 1)) (𝓝[<] 1) (𝓝 (tZ b)) := by
      have h := hd1.tendsto_slope.mono_left (nhdsWithin_mono 1 fun t (ht : t ∈ Set.Iio 1) => ne_of_lt ht)
      exact h.congr fun t => by simp [slope_def_field]
    have hle_lim : tZ b ≤ (A_func b 1 - A_func b ρ) / (1 - ρ) := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
      have hsec := hconc.secant_mono (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr hρ)
        (Set.mem_Ici.mpr (by linarith [ht.1])) (ne_of_lt hlt) (ne_of_lt ht.2) ht.1.le
      simp only [Pi.neg_apply] at hsec
      have hrew1 : (A_func b t - A_func b 1) / (t - 1) = -((-A_func b t - -A_func b 1) / (t - 1)) := by ring
      have hrew2 : (A_func b 1 - A_func b ρ) / (1 - ρ) = -((-A_func b ρ - -A_func b 1) / (ρ - 1)) := by
        field_simp [(by linarith : ρ - 1 ≠ 0), (by linarith : 1 - ρ ≠ 0)]; ring
      linarith
    rw [le_div_iff₀ (by linarith : 0 < 1 - ρ), hA1] at hle_lim
    linarith
  · rw [hA1]; ring_nf; exact le_refl _
  · have hlim : Tendsto (fun t => (A_func b t - A_func b 1) / (t - 1)) (𝓝[>] 1) (𝓝 (tZ b)) := by
      have h := hd1.tendsto_slope.mono_left (nhdsWithin_mono 1 fun t (ht : t ∈ Set.Ioi 1) => ne_of_gt ht)
      exact h.congr fun t => by simp [slope_def_field]
    have hle_lim : (A_func b ρ - A_func b 1) / (ρ - 1) ≤ tZ b := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hgt] with t ht
      have hsec := hconc.secant_mono (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (by linarith [ht.1]))
        (Set.mem_Ici.mpr hρ) (ne_of_gt ht.1) (ne_of_gt hgt) ht.2.le
      simp only [Pi.neg_apply] at hsec
      have hrew1 : (A_func b t - A_func b 1) / (t - 1) = -((-A_func b t - -A_func b 1) / (t - 1)) := by ring
      have hrew2 : (A_func b ρ - A_func b 1) / (ρ - 1) = -((-A_func b ρ - -A_func b 1) / (ρ - 1)) := by ring
      linarith
    rw [div_le_iff₀ (by linarith : 0 < ρ - 1), hA1] at hle_lim
    linarith

private lemma G_zChannel_le_A_func_nonneg {b w ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hρ : 0 ≤ ρ) :
    G_func w ρ (zChannel b) ≤ A_func b ρ := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · rw [A_func_zero hb0 hb1]
    unfold G_func
    have hZ0 : ∀ i y, 0 ≤ zChannel b i y := fun i y => by fin_cases i <;> fin_cases y <;> simp [zChannel] <;> linarith
    have hZ1 : ∀ i, ∑ y : Fin 2, zChannel b i y = 1 := fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [zChannel]
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨zChannel b, ⟨hZ0, hZ1, fun _ _ h => h⟩, rfl⟩) ?_
    · rintro _ ⟨V, hsupp, rfl⟩
      have hD : 0 ≤ D_P w V (zChannel b) := D_P_nonneg hw0 hw1 hZ0 hZ1 hsupp
      linarith
    · have hD0 : D_P w (zChannel b) (zChannel b) = 0 := by
        unfold D_P klDiv
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hi
        · rfl
        · rw [mul_eq_zero]; right; refine Finset.sum_eq_zero fun y _ => ?_
          split_ifs with hy
          · rfl
          · rw [div_self hy, Real.log_one, mul_zero]
      linarith
  · exact G_zChannel_le_A_func hb0 hb1 hw0 hw1 hρ_pos

/-- At `R = tZ b`, the single-state sphere-packing bound `E_sp (tZ b) w (zChannel b)` is at most
    `aParam b - tZ b` for every `w ∈ [0, 1]`. -/
private lemma E_sp_zChannel_at_tZ_le {b w : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    E_sp (tZ b) w (zChannel b) ≤ aParam b - tZ b := by
  have hZ_valid : (∀ i y, 0 ≤ zChannel b i y) ∧ (∀ i, ∑ y : Fin 2, zChannel b i y = 1) ∧
      zChannel b 0 0 ≠ 0 ∧ zChannel b 1 0 ≠ 0 :=
    ⟨fun i y => by fin_cases i <;> fin_cases y <;> simp [zChannel] <;> linarith,
     fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [zChannel],
     by simp [zChannel], by simp [zChannel]; exact hb0.ne'⟩
  rw [E_sp_eq_sup_G (tZ_pos hb0 hb1) hw0 hw1 hZ_valid.1 hZ_valid.2.1 hZ_valid.2.2.1 hZ_valid.2.2.2]
  refine csSup_le ⟨G_func w 0 (zChannel b) - 0 * tZ b, 0, le_refl 0, rfl⟩ ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  have hG_le : G_func w ρ (zChannel b) ≤ A_func b ρ := G_zChannel_le_A_func_nonneg hb0 hb1 hw0 hw1 hρ
  have hA_le := A_func_le_tangent_one hb0 hb1 hρ
  linarith

/-- Continuity of `w ↦ I_P w V` and `w ↦ D_P w V W` on `[0, 1]`. -/
private lemma I_P_D_P_continuousOn_w {V W : Fin 2 → Fin 2 → ℝ}
    (hV0 : ∀ i y, 0 ≤ V i y) (hV1 : ∀ i, ∑ y : Fin 2, V i y = 1) :
    ContinuousOn (fun w => I_P w V) (Set.Icc 0 1) ∧
    ContinuousOn (fun w => D_P w V W) (Set.Icc 0 1) := by
  constructor
  · have heq : ∀ w ∈ Set.Icc (0 : ℝ) 1,
        I_P w V = h ((1 - w) * V 0 1 + w * V 1 1) - (1 - w) * h (V 0 1) - w * h (V 1 1) := by
      intro w hw
      have hV00 : V 0 0 = 1 - V 0 1 := by have := hV1 0; rw [Fin.sum_univ_two] at this; linarith
      have hV10 : V 1 0 = 1 - V 1 1 := by have := hV1 1; rw [Fin.sum_univ_two] at this; linarith
      have hq1 : outDist w V 1 = (1 - w) * V 0 1 + w * V 1 1 := by
        unfold outDist; rw [Fin.sum_univ_two]; simp [inputProb]
      have hq0 : outDist w V 0 = 1 - outDist w V 1 := by
        have := outDist_sum_one hV1 (w := w); rw [Fin.sum_univ_two] at this; linarith
      have hkl_h : ∀ (p q : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
          (q = 0 → p = 0) → (1 - q = 0 → 1 - p = 0) →
          (if 1 - p = 0 then 0 else (1 - p) * Real.log ((1 - p) / (1 - q))) +
          (if p = 0 then 0 else p * Real.log (p / q)) =
          -(if 1 - p = 0 then 0 else (1 - p) * Real.log (1 - q)) -
          (if p = 0 then 0 else p * Real.log q) - h p := by
        intro p q hp0 hp1 hq0' hq1' hs0 hs1
        have h1 : (if 1 - p = 0 then 0 else (1 - p) * Real.log ((1 - p) / (1 - q))) =
            (if 1 - p = 0 then 0 else (1 - p) * Real.log (1 - p)) -
            (if 1 - p = 0 then 0 else (1 - p) * Real.log (1 - q)) := by
          split_ifs with h0
          · ring
          · have hne : 1 - q ≠ 0 := fun h => h0 (hs1 h)
            rw [Real.log_div h0 hne]; ring
        have h2 : (if p = 0 then 0 else p * Real.log (p / q)) =
            (if p = 0 then 0 else p * Real.log p) -
            (if p = 0 then 0 else p * Real.log q) := by
          split_ifs with h0
          · ring
          · have hne : q ≠ 0 := fun h => h0 (hs0 h)
            rw [Real.log_div h0 hne]; ring
        rw [h1, h2, h_eq]
        have he1 : (if p = 0 then 0 else p * Real.log p) = p * Real.log p := by
          split_ifs with h0
          · rw [h0, zero_mul]
          · rfl
        have he2 : (if 1 - p = 0 then 0 else (1 - p) * Real.log (1 - p)) = (1 - p) * Real.log (1 - p) := by
          split_ifs with h0
          · rw [h0, zero_mul]
          · rfl
        rw [he1, he2]; ring
      unfold I_P klDiv
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [inputProb, Fin.isValue, ↓reduceIte, one_ne_zero]
      have h0le1 : V 0 1 ≤ 1 := by linarith [hV0 0 0, hV00]
      have h1le1 : V 1 1 ≤ 1 := by linarith [hV0 1 0, hV10]
      have hq_nn := outDist_nonneg hw.1 hw.2 hV0 1
      have hq_le1 : outDist w V 1 ≤ 1 := by linarith [outDist_nonneg hw.1 hw.2 hV0 0, hq0]
      by_cases hw_z : w = 0
      · subst hw_z; simp [hq1, hV00, hq0, h_eq]
      · by_cases hw_o : w = 1
        · subst hw_o; simp [hq1, hV10, hq0, h_eq]
        · have h1w_pos : 0 < 1 - w := lt_of_le_of_ne (by linarith [hw.2]) (sub_ne_zero.mpr (Ne.symm hw_o)).symm
          have hw_pos : 0 < w := lt_of_le_of_ne hw.1 (Ne.symm hw_z)
          rw [if_neg h1w_pos.ne', if_neg hw_pos.ne', hV00, hV10, hq0]
          have hs00 : outDist w V 1 = 0 → V 0 1 = 0 := fun hq => by rw [hq1] at hq; nlinarith [hV0 0 1, hV0 1 1]
          have hs01 : 1 - outDist w V 1 = 0 → 1 - V 0 1 = 0 := fun hq => by rw [hq1] at hq; nlinarith [h0le1, h1le1]
          have hs10 : outDist w V 1 = 0 → V 1 1 = 0 := fun hq => by rw [hq1] at hq; nlinarith [hV0 0 1, hV0 1 1]
          have hs11 : 1 - outDist w V 1 = 0 → 1 - V 1 1 = 0 := fun hq => by rw [hq1] at hq; nlinarith [h0le1, h1le1]
          rw [hkl_h (V 0 1) (outDist w V 1) (hV0 0 1) h0le1 hq_nn hq_le1 hs00 hs01,
              hkl_h (V 1 1) (outDist w V 1) (hV0 1 1) h1le1 hq_nn hq_le1 hs10 hs11]
          have hlog0 : ∀ (p q : ℝ), (if p = 0 then 0 else p * Real.log q) = p * Real.log q := by
            intro p q
            split_ifs with h0
            · rw [h0, zero_mul]
            · rfl
          simp_rw [hlog0]
          rw [h_eq ((1 - w) * V 0 1 + w * V 1 1), hq1]; ring
    have hcont : Continuous (fun w : ℝ => h ((1 - w) * V 0 1 + w * V 1 1) - (1 - w) * h (V 0 1) - w * h (V 1 1)) := by
      have hh : Continuous h := by
        have : h = fun p => Real.negMulLog p + Real.negMulLog (1 - p) := by
          ext p; rw [h_eq, Real.negMulLog_def]; dsimp only; ring
        rw [this]
        exact Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
      exact ((hh.comp (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))).sub ((continuous_const.sub continuous_id).mul continuous_const)).sub
        (continuous_id.mul continuous_const)
    exact hcont.continuousOn.congr heq
  · have hcont : Continuous (fun w : ℝ => (1 - w) * klDiv (V 0) (W 0) + w * klDiv (V 1) (W 1)) :=
      ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
    refine hcont.continuousOn.congr fun w _ => ?_
    unfold D_P; rw [Fin.sum_univ_two]
    simp only [inputProb, Fin.isValue, ↓reduceIte, one_ne_zero]
    split_ifs with h1 h2 <;> simp_all

set_option maxHeartbeats 800000 in
/-- Straight-line upper bound on `(r, t_Z)` via prefix–suffix splitting on `Z_b`:
    for `49/81 ≤ b < 1` and `rRate b < R < tZ b`, `E_Z_plus b R ≤ aParam b - R`. -/
lemma E_Z_plus_le_aParam_sub_of_linear_seg {b R : ℝ} (hb_lo : 49 / 81 ≤ b) (hb1 : b < 1)
    (hR_gt : rRate b < R) (hR_lt : R < tZ b) :
    E_Z_plus b R ≤ aParam b - R := by
  have hb0 : 0 < b := by linarith
  have hr0 : 0 < rRate b := rRate_pos hb0 hb1
  have hR0 : 0 < R := lt_trans hr0 hR_gt
  have hZ_valid : (∀ i y, 0 ≤ zChannel b i y) ∧ (∀ i, ∑ y : Fin 2, zChannel b i y = 1) ∧
      zChannel b 0 0 ≠ 0 ∧ zChannel b 1 0 ≠ 0 :=
    ⟨fun i y => by fin_cases i <;> fin_cases y <;> simp [zChannel] <;> linarith,
     fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [zChannel],
     by simp [zChannel], by simp [zChannel]; exact hb0.ne'⟩
  -- At rate r = rRate b, Lemma 1 + Lemma 2 give E_Z_plus b (rRate b) ≤ aParam b - rRate b
  have hEZ_r : E_Z_plus b (rRate b) ≤ aParam b - rRate b :=
    le_trans (lemma1_reverse_pair_bound hb_lo hb1 hr0 (le_refl _)).2 (lemma2_krawtchouk_bound hb_lo hb1)
  -- Prove E_Z_plus b R ≤ aParam b - R + 3 * ε for every ε > 0
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set lam_split : ℝ := (tZ b - R) / (tZ b - rRate b)
  have hlam0 : 0 < lam_split := div_pos (by linarith) (by linarith)
  have hlam1 : lam_split < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  -- Define m_n = ⌊n * lam_split⌋, k_n = n - m_n
  let mSeq : ℕ → ℕ := fun n => Nat.floor ((n : ℝ) * lam_split)
  let kSeq : ℕ → ℕ := fun n => n - mSeq n
  have hm_lim : Tendsto (fun n : ℕ => (mSeq n : ℝ) / (n : ℝ)) atTop (𝓝 lam_split) := by
    have hlo : Tendsto (fun n : ℕ => lam_split - (n : ℝ)⁻¹) atTop (𝓝 lam_split) := by
      simpa using (tendsto_const_nhds (x := lam_split)).sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [le_div_iff₀ hn_pos]; field_simp [hn_pos.ne']
      linarith [Nat.sub_one_lt_floor ((n : ℝ) * lam_split)]
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [div_le_iff₀ hn_pos]; linarith [Nat.floor_le (mul_nonneg hn_pos.le hlam0.le)]
  have hk_lim : Tendsto (fun n : ℕ => (kSeq n : ℝ) / (n : ℝ)) atTop (𝓝 (1 - lam_split)) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hm_lim).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmn : mSeq n ≤ n := by
      have : (mSeq n : ℝ) ≤ (n : ℝ) := le_trans (Nat.floor_le (mul_nonneg hn_pos.le hlam0.le)) (by nlinarith)
      exact_mod_cast this
    dsimp only [kSeq]; rw [Nat.cast_sub hmn]; field_simp [hn_pos.ne']
  have hm_top : Tendsto mSeq atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B; refine ⟨Nat.ceil (((B : ℝ) + 1) / lam_split) + 1, fun n hn => ?_⟩
    have h1 : ((B : ℝ) + 1) / lam_split ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h2 : (B : ℝ) + 1 ≤ (n : ℝ) * lam_split := (div_le_iff₀ hlam0).mp h1
    have h3 : (B : ℝ) < (mSeq n : ℝ) := by linarith [Nat.sub_one_lt_floor ((n : ℝ) * lam_split)]
    exact_mod_cast h3.le
  have hk_top : Tendsto kSeq atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B; refine ⟨Nat.ceil (((B : ℝ) + 1) / (1 - lam_split)) + 1, fun n hn => ?_⟩
    have h1 : ((B : ℝ) + 1) / (1 - lam_split) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h2 : (B : ℝ) + 1 ≤ (n : ℝ) * (1 - lam_split) := (div_le_iff₀ (by linarith)).mp h1
    have h3 : (mSeq n : ℝ) ≤ (n : ℝ) * lam_split := Nat.floor_le (by positivity)
    have hmn : mSeq n ≤ n := by
      have : (mSeq n : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast this
    have h4 : (B : ℝ) ≤ (kSeq n : ℝ) := by dsimp only [kSeq]; rw [Nat.cast_sub hmn]; linarith
    exact_mod_cast h4
  -- Take any L < E_Z_plus b R, show L ≤ aParam b - R + ε
  refine le_of_forall_lt_imp_le_of_dense fun L hL => ?_
  have hbdd_PZn_ge : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (P_Zn b n R)) := by
    refine ⟨0, ?_⟩
    simp only [Filter.eventually_map]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hP_pos : 0 < P_Zn b n R :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))) (pow_pos hb0 n))
        (P_Zn_lb hn hb0 hb1 hR0)
    have hP1 : P_Zn b n R ≤ 1 := by
      unfold P_Zn
      let hC0 : DetCode n (M_n n R) := ⟨fun _ _ => 0, fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨hC0, rfl⟩) ?_
      · rintro _ ⟨C', rfl⟩; unfold avgErr
        refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
        split_ifs
        · exact chanProb_nonneg_l hZ_valid.1 _ _
        · exact le_refl 0
      unfold avgErr
      have hMpos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
      calc (M_n n R : ℝ)⁻¹ * ∑ m : Fin (M_n n R), condErr (zChannel b) hC0 m
          ≤ (M_n n R : ℝ)⁻¹ * ∑ _m : Fin (M_n n R), (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (inv_nonneg.mpr hMpos.le)
            unfold condErr
            calc _ ≤ ∑ y : Fin n → Fin 2, chanProb n (zChannel b) (fun _ => 0) y :=
                  Finset.sum_le_sum fun _ _ => by
                    split_ifs
                    · exact le_refl _
                    · exact chanProb_nonneg_l hZ_valid.1 _ _
              _ = 1 := chanProb_sum_one_l hZ_valid.2.1 _
        _ = 1 := by simp [inv_mul_cancel₀ hMpos.ne']
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr (Nat.cast_nonneg n)))
      (Real.log_nonpos hP_pos.le hP1)
  have hfreq : ∃ᶠ n : ℕ in atTop, L < -(1 / (n : ℝ)) * Real.log (P_Zn b n R) :=
    Filter.frequently_lt_of_lt_limsup hbdd_PZn_ge.isCoboundedUnder_le hL
  -- Extract strictly increasing subsequence φ : ℕ → ℕ along which L < -(1/n) log P_Zn b n R, mSeq ≥ 1, kSeq ≥ 1
  have hev_mk : ∀ᶠ n : ℕ in atTop, 1 ≤ mSeq n ∧ mSeq n < n := by
    filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop 1), hk_top.eventually (Filter.eventually_ge_atTop 1)] with n hm1 hk1
    dsimp only [kSeq] at hk1; exact ⟨hm1, by omega⟩
  have hfreq2 : ∃ᶠ n : ℕ in atTop, L < -(1 / (n : ℝ)) * Real.log (P_Zn b n R) ∧ 1 ≤ mSeq n ∧ mSeq n < n :=
    hfreq.and_eventually hev_mk
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq2
  have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  -- For each idx, pick near-optimal code C_idx, split it, and pick largest prefix weight class w_idx ∈ [0, 1]
  have hex_code : ∀ idx : ℕ, ∃ (k_w : ℕ) (S : Finset (Fin (M_n (φ idx) R)))
      (encP : Fin (M_n (φ idx) R) → (Fin (kSeq (φ idx)) → Fin 2))
      (decList : (Fin (kSeq (φ idx)) → Fin 2) → Finset (Fin (M_n (φ idx) R))),
      k_w ≤ kSeq (φ idx) ∧
      M_n (φ idx) R ≤ (kSeq (φ idx) + 1) * S.card ∧
      (∀ u ∈ S, hammingWeight (encP u) = k_w) ∧
      (∀ y₁, (decList y₁).card ≤ M_n (mSeq (φ idx)) (rRate b) - 1) ∧
      P_Zn b (mSeq (φ idx)) (rRate b) * ((M_n (φ idx) R : ℝ)⁻¹ * ∑ u ∈ S, ∑ y₁ : Fin (kSeq (φ idx)) → Fin 2,
        if u ∉ decList y₁ then chanProb (kSeq (φ idx)) (zChannel b) (encP u) y₁ else 0) ≤
        2 * P_Zn b (φ idx) R := by
    intro idx
    set n := φ idx
    have ⟨_, hm1, hmn⟩ := hφ_prop idx
    have hn1 : 1 ≤ n := by omega
    have hPpos : 0 < P_Zn b n R :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))) (pow_pos hb0 n))
        (P_Zn_lb hn1 hb0 hb1 hR0)
    let hC0 : DetCode n (M_n n R) := ⟨fun _ _ => 0, fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
    obtain ⟨_, ⟨C, rfl⟩, hC_lt⟩ := exists_lt_of_csInf_lt
      (s := {e : ℝ | ∃ C : DetCode n (M_n n R), e = avgErr (zChannel b) C})
      ⟨avgErr (zChannel b) hC0, hC0, rfl⟩ (by linarith : P_Zn b n R < 2 * P_Zn b n R)
    obtain ⟨decList, hL_le, hsplit⟩ := zChannel_prefix_suffix_splitting hm1 hmn hb0 hb1 hr0 C
    let encP : Fin (M_n n R) → (Fin (kSeq n) → Fin 2) := fun u j => C.enc u ⟨j.val, by dsimp only [kSeq]; omega⟩
    -- Pick largest weight class of encP
    have hpart : ∑ kw ∈ Finset.range (kSeq n + 1),
        (Finset.univ.filter (fun u : Fin (M_n n R) => hammingWeight (encP u) = kw)).card = M_n n R := by
      rw [← Finset.card_biUnion]
      · have : (Finset.range (kSeq n + 1)).biUnion
            (fun kw => Finset.univ.filter (fun u : Fin (M_n n R) => hammingWeight (encP u) = kw)) = Finset.univ := by
          ext u; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨hammingWeight (encP u), Nat.lt_succ_of_le (by
            unfold hammingWeight; exact le_trans (Finset.card_filter_le _ _) (by simp)), rfl⟩
        rw [this, Finset.card_fin]
      · intro k1 _ k2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_filter]
        intro u _ h1 h2; exact hne (h1.symm.trans h2)
    obtain ⟨k_w, hkw_mem, hkw_max⟩ := Finset.exists_max_image (Finset.range (kSeq n + 1))
      (fun kw => (Finset.univ.filter (fun u : Fin (M_n n R) => hammingWeight (encP u) = kw)).card)
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    set S := Finset.univ.filter (fun u : Fin (M_n n R) => hammingWeight (encP u) = k_w)
    refine ⟨k_w, S, encP, decList, Nat.lt_succ_iff.mp (Finset.mem_range.mp hkw_mem), ?_, ?_, hL_le, ?_⟩
    · calc M_n n R = ∑ kw ∈ Finset.range (kSeq n + 1),
              (Finset.univ.filter (fun u : Fin (M_n n R) => hammingWeight (encP u) = kw)).card := hpart.symm
        _ ≤ ∑ _kw ∈ Finset.range (kSeq n + 1), S.card := Finset.sum_le_sum fun kw hkw => hkw_max kw hkw
        _ = (kSeq n + 1) * S.card := by simp
    · intro u hu; exact (Finset.mem_filter.mp hu).2
    · refine le_trans ?_ (le_trans hsplit hC_lt.le)
      have hPm_nn : 0 ≤ P_Zn b (mSeq n) (rRate b) :=
        le_trans (by positivity) (P_Zn_lb hm1 hb0 hb1 hr0)
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))) hPm_nn
      refine Finset.sum_le_univ_sum_of_nonneg fun u => Finset.sum_nonneg fun y₁ _ => ?_
      split_ifs
      · exact le_refl 0
      · exact chanProb_nonneg_l hZ_valid.1 _ _
  choose k_w S encP decList hkw_le hS_card hwt_S hL_le hsplit_S using hex_code
  -- By compactness of [0, 1], extract subsequence ψ of idx along which w_idx = k_w idx / kSeq (φ idx) → wStar ∈ [0, 1]
  let wSeq : ℕ → ℝ := fun idx => (k_w idx : ℝ) / (kSeq (φ idx) : ℝ)
  have hwSeq_mem : ∀ idx : ℕ, wSeq idx ∈ Set.Icc (0 : ℝ) 1 := fun idx => by
    have ⟨_, _, hmn⟩ := hφ_prop idx
    have hk_pos : (0 : ℝ) < kSeq (φ idx) := Nat.cast_pos.mpr (by dsimp only [kSeq]; omega)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hk_pos.le, (div_le_one hk_pos).mpr (Nat.cast_le.mpr (hkw_le idx))⟩
  obtain ⟨wStar, hwStar_mem, ψ, hψ_mono, hw_tendsto⟩ :=
    isCompact_Icc.tendsto_subseq hwSeq_mem
  have hψ_top : Tendsto ψ atTop atTop := hψ_mono.tendsto_atTop
  have hφψ_top : Tendsto (φ ∘ ψ) atTop atTop := hφ_top.comp hψ_top
  -- Pick V supported on Z_b with I_P wStar V < tZ b and D_P wStar V (zChannel b) < aParam b - tZ b + ε / 2
  have hEsp_cont : ContinuousOn (fun t => E_sp t wStar (zChannel b)) (Set.Ioi 0) := by
    have hconv := (E_sp_convex_antitone hwStar_mem.1 hwStar_mem.2 hZ_valid.1 hZ_valid.2.1 hZ_valid.2.2.1 hZ_valid.2.2.2).1
    have := hconv.continuousOn_interior
    rwa [interior_Ici] at this
  have hEsp_tZ : E_sp (tZ b) wStar (zChannel b) ≤ aParam b - tZ b :=
    E_sp_zChannel_at_tZ_le hb0 hb1 hwStar_mem.1 hwStar_mem.2
  have hcont_at : ContinuousAt (fun t => E_sp t wStar (zChannel b)) (tZ b) :=
    hEsp_cont.continuousAt (Ioi_mem_nhds (tZ_pos hb0 hb1))
  obtain ⟨δ_r, hδ_r0, hδ_r_lt, hEsp_δ⟩ : ∃ δ_r : ℝ, 0 < δ_r ∧ δ_r < tZ b ∧
      E_sp (tZ b - δ_r) wStar (zChannel b) < aParam b - tZ b + ε / 4 := by
    have hnhds := hcont_at.tendsto.eventually (Iio_mem_nhds (by linarith : E_sp (tZ b) wStar (zChannel b) < aParam b - tZ b + ε / 4))
    obtain ⟨δ, hδ0, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    set δ_r := min (δ / 2) (tZ b / 2)
    have hδr_pos : 0 < δ_r := lt_min (by linarith) (by linarith [tZ_pos hb0 hb1])
    refine ⟨δ_r, hδr_pos, lt_of_le_of_lt (min_le_right _ _) (by linarith [tZ_pos hb0 hb1]), ?_⟩
    apply hball
    rw [Real.dist_eq, show tZ b - δ_r - tZ b = -δ_r by ring, abs_neg, abs_of_pos hδr_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hne_V : {val : ℝ | ∃ V, SupportedOn V (zChannel b) ∧ I_P wStar V ≤ tZ b - δ_r ∧ val = D_P wStar V (zChannel b)}.Nonempty :=
    ⟨D_P wStar constZeroChan (zChannel b), constZeroChan, constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2,
      by rw [I_P_constZeroChan]; linarith, rfl⟩
  obtain ⟨_, ⟨V, hV_supp, hI_V, rfl⟩, hD_V⟩ := exists_lt_of_csInf_lt hne_V hEsp_δ
  -- Set η = min (δ_r / 4) (ε / 4) > 0
  set η : ℝ := min (δ_r / 4) (ε / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  -- Continuity of I_P w V and D_P w V Z_b along wSeq ∘ ψ → wStar
  have hI_lim : Tendsto (fun j => I_P (wSeq (ψ j)) V) atTop (𝓝 (I_P wStar V)) :=
    ((I_P_D_P_continuousOn_w (W := zChannel b) hV_supp.1 hV_supp.2.1).1 wStar hwStar_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_tendsto
        (Filter.Eventually.of_forall fun j => hwSeq_mem (ψ j)))
  have hD_lim : Tendsto (fun j => D_P (wSeq (ψ j)) V (zChannel b)) atTop (𝓝 (D_P wStar V (zChannel b))) :=
    ((I_P_D_P_continuousOn_w hV_supp.1 hV_supp.2.1).2 wStar hwStar_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_tendsto
        (Filter.Eventually.of_forall fun j => hwSeq_mem (ψ j)))
  -- Uniform variance bound on v1 + v2 (both are continuous in w ∈ [0, 1], bounded by a constant C_v)
  -- Actually v1, v2 ≤ ∑_i ∑_y ... ≤ C_v: let's bound directly via a simple constant!
  have hv_bdd : ∃ C_v : ℝ, 0 ≤ C_v ∧ ∀ j : ℕ,
      let w := wSeq (ψ j)
      let Q := outDist w V
      (∑ i : Fin 2, inputProb w i * ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / Q y)) ^ 2) +
      (∑ i : Fin 2, inputProb w i * ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / zChannel b i y)) ^ 2) ≤ C_v := by
    -- Wait: log(V i y / Q y) = log(V i y) - log(Q y). If w → 0 or w → 1, could Q y → 0?
    -- NO! For any w ∈ [0, 1] and i with inputProb w i > 0, Q y ≥ inputProb w i * V i y, so V i y / Q y ≤ (inputProb w i)⁻¹!
    -- Even simpler: (p * (log(V i y / Q y))^2) is bounded! Wait: p * (log p)^2 is bounded on [0, 1] by 4 / e^2 ≤ 1!
    -- Check: |log(V i y / Q y)| ≤ |log(V i y)| + |log(Q y)|, and Q y ≥ inputProb w i * V i y!
    -- Actually for ANY x ∈ (0, 1], x * (log x)^2 ≤ 1 (since √x * (-log x) = 2 * √x * (-log √x) ≤ 2 / e < 1)!
    -- So inputProb w i * (log(inputProb w i))^2 ≤ 1!
    -- Let's bound inputProb w i * V i y * (log(V i y / Q y))^2 directly:
    -- Since Q y ≤ 1 and Q y ≥ inputProb w i * V i y:
    -- log(V i y) ≤ log(V i y / Q y) ≤ -log(inputProb w i)!
    -- So (log(V i y / Q y))^2 ≤ (log(V i y))^2 + (log(inputProb w i))^2!
    -- Multiply by inputProb w i * V i y ≤ 1: first term ≤ (log(V i y))^2, second term ≤ inputProb w i * (log(inputProb w i))^2 ≤ 4!
    let M1 : ℝ := ∑ i : Fin 2, ∑ y : Fin 2, if V i y = 0 then 0 else (Real.log (V i y)) ^ 2 + 4
    let M2 : ℝ := ∑ i : Fin 2, ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / zChannel b i y)) ^ 2
    refine ⟨M1 + M2, ?_, fun j => ?_⟩
    · refine add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => by split_ifs <;> positivity)
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => by
      split_ifs
      · exact le_refl 0
      · exact mul_nonneg (hV_supp.1 i y) (sq_nonneg _))
    · intro w Q
      have hw := hwSeq_mem (ψ j)
      have hPi_nn : ∀ i : Fin 2, 0 ≤ inputProb w i := fun i => by unfold inputProb; split_ifs <;> linarith [hw.1, hw.2]
      have hPi_le1 : ∀ i : Fin 2, inputProb w i ≤ 1 := fun i => by unfold inputProb; split_ifs <;> linarith [hw.1, hw.2]
      have hQ_le1 : ∀ y : Fin 2, Q y ≤ 1 := fun y => by
        have h1 := outDist_sum_one hV_supp.2.1 (w := w)
        have h0 := outDist_nonneg hw.1 hw.2 hV_supp.1
        rw [Fin.sum_univ_two] at h1; rcases fin2_cases_l y with rfl | rfl <;> linarith [h0 0, h0 1]
      have hxlog2 : ∀ x : ℝ, 0 < x → x ≤ 1 → x * (Real.log x) ^ 2 ≤ 4 := by
        intro x hx0 hx1
        have h1 : Real.sqrt x * (-Real.log x) ≤ 2 := by
          have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hx0))
          rw [Real.log_inv, Real.log_sqrt hx0.le] at hlog
          have h2 : -(1 / 2) * Real.log x ≤ (Real.sqrt x)⁻¹ := by linarith
          have hmul := mul_le_mul_of_nonneg_left h2 (Real.sqrt_pos.mpr hx0).le
          rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hx0).ne'] at hmul
          linarith
        have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg x) (neg_nonneg.mpr (Real.log_nonpos hx0.le hx1))) h1 2
        rw [mul_pow, Real.sq_sqrt hx0.le, neg_sq] at hsq; norm_num at hsq; exact hsq
      refine add_le_add ?_ ?_
      · refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        split_ifs with hV0
        · rw [mul_zero]
        · have hVpos : 0 < V i y := lt_of_le_of_ne (hV_supp.1 i y) (Ne.symm hV0)
          have hVle1 : V i y ≤ 1 := by
            have := hV_supp.2.1 i; rw [Fin.sum_univ_two] at this
            rcases fin2_cases_l y with rfl | rfl <;> linarith [hV_supp.1 i 0, hV_supp.1 i 1]
          rcases eq_or_lt_of_le (hPi_nn i) with hPi0 | hPi_pos
          · rw [← hPi0, zero_mul]; positivity
          · have hQ_ge : inputProb w i * V i y ≤ Q y := by
              dsimp only [Q, outDist]
              exact Finset.single_le_sum (fun i' _ => mul_nonneg (hPi_nn i') (hV_supp.1 i' y)) (Finset.mem_univ i)
            have hQ_pos : 0 < Q y := lt_of_lt_of_le (mul_pos hPi_pos hVpos) hQ_ge
            have hlo : Real.log (V i y) ≤ Real.log (V i y / Q y) := by
              rw [Real.log_div hVpos.ne' hQ_pos.ne']
              linarith [Real.log_nonpos hQ_pos.le (hQ_le1 y)]
            have hhi : Real.log (V i y / Q y) ≤ -Real.log (inputProb w i) := by
              rw [Real.log_div hVpos.ne' hQ_pos.ne']
              have hlogQ := Real.log_le_log (mul_pos hPi_pos hVpos) hQ_ge
              rw [Real.log_mul hPi_pos.ne' hVpos.ne'] at hlogQ; linarith
            have hsq_le : (Real.log (V i y / Q y)) ^ 2 ≤ (Real.log (V i y)) ^ 2 + (Real.log (inputProb w i)) ^ 2 := by
              have h1 : Real.log (V i y) ≤ 0 := Real.log_nonpos hVpos.le hVle1
              have h2 : 0 ≤ -Real.log (inputProb w i) := neg_nonneg.mpr (Real.log_nonpos hPi_pos.le (hPi_le1 i))
              by_cases hsign : 0 ≤ Real.log (V i y / Q y)
              · nlinarith [sq_nonneg (Real.log (V i y))]
              · nlinarith [sq_nonneg (Real.log (inputProb w i))]
            have hprod_le : inputProb w i * (V i y * (Real.log (V i y / Q y)) ^ 2) ≤
                (Real.log (V i y)) ^ 2 + inputProb w i * (Real.log (inputProb w i)) ^ 2 := by
              have h1 := mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hPi_pos.le hVpos.le)
              have h2 : inputProb w i * V i y ≤ 1 := by nlinarith [hPi_le1 i, hVle1]
              have ht1 : inputProb w i * V i y * (Real.log (V i y)) ^ 2 ≤ (Real.log (V i y)) ^ 2 := by
                nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.log (V i y)))]
              have ht2 : inputProb w i * V i y * (Real.log (inputProb w i)) ^ 2 ≤
                  inputProb w i * (Real.log (inputProb w i)) ^ 2 := by
                have hle : inputProb w i * V i y ≤ inputProb w i := by nlinarith [hVle1, hPi_pos]
                exact mul_le_mul_of_nonneg_right hle (sq_nonneg (Real.log (inputProb w i)))
              linarith
            linarith [hxlog2 (inputProb w i) hPi_pos (hPi_le1 i)]
      · refine Finset.sum_le_sum fun i _ => ?_
        have hnn : 0 ≤ ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / zChannel b i y)) ^ 2 :=
          Finset.sum_nonneg fun y _ => by
            split_ifs
            · exact le_refl 0
            · exact mul_nonneg (hV_supp.1 i y) (sq_nonneg _)
        calc inputProb w i * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hPi_le1 i) hnn
          _ = _ := one_mul _
  obtain ⟨C_v, hCv_nn, hCv_le⟩ := hv_bdd
  -- Asymptotics along j ↦ φ (ψ j):
  -- 1. P_Zn b (mSeq (φ (ψ j))) (rRate b) ≥ exp(-mSeq * (aParam b - rRate b + ε / 4)) eventually
  have hev_suf : ∀ᶠ j : ℕ in atTop,
      Real.exp (-(mSeq (φ (ψ j)) : ℝ) * (aParam b - rRate b + ε / 4)) ≤ P_Zn b (mSeq (φ (ψ j))) (rRate b) := by
    have hlt : E_Z_plus b (rRate b) < aParam b - rRate b + ε / 4 := by linarith
    have hev_m : ∀ᶠ m : ℕ in atTop, -(1 / (m : ℝ)) * Real.log (P_Zn b m (rRate b)) < aParam b - rRate b + ε / 4 :=
      Filter.eventually_lt_of_limsup_lt hlt (by
        refine ⟨-Real.log b + rRate b + Real.log 2, ?_⟩
        simp only [Filter.eventually_map]
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hMpos : (0 : ℝ) < M_n m (rRate b) := Nat.cast_pos.mpr (by have := M_n_ge_two hm hr0; omega)
        have hMn_le : (M_n m (rRate b) : ℝ) ≤ 2 * Real.exp ((m : ℝ) * rRate b) := by
          unfold M_n
          have he1 : (1 : ℝ) ≤ Real.exp ((m : ℝ) * rRate b) := Real.one_le_exp (by positivity)
          linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp ((m : ℝ) * rRate b))]
        have hlb : (2 * Real.exp ((m : ℝ) * rRate b))⁻¹ * b ^ m ≤ P_Zn b m (rRate b) :=
          le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hMpos hMn_le) (pow_nonneg hb0.le m))
            (P_Zn_lb hm hb0 hb1 hr0)
        have hlog := Real.log_le_log (by positivity) hlb
        rw [Real.log_mul (by positivity) (pow_pos hb0 m).ne', Real.log_inv,
          Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at hlog
        have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hm_pos.le))
        have hrew : -(1 / (m : ℝ)) * (-(Real.log 2 + (m : ℝ) * rRate b) + (m : ℝ) * Real.log b) =
            -Real.log b + rRate b + Real.log 2 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
        have hdiv : Real.log 2 / (m : ℝ) ≤ Real.log 2 := div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast hm)
        linarith)
    filter_upwards [(hm_top.comp hφψ_top).eventually (hev_m.and (Filter.eventually_ge_atTop 1))] with j ⟨hlt_j, hm1⟩
    have hm_pos : (0 : ℝ) < mSeq (φ (ψ j)) := Nat.cast_pos.mpr hm1
    have hPpos : 0 < P_Zn b (mSeq (φ (ψ j))) (rRate b) :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))) (pow_pos hb0 _))
        (P_Zn_lb hm1 hb0 hb1 hr0)
    have hmul := mul_le_mul_of_nonpos_left hlt_j.le (neg_nonpos.mpr hm_pos.le)
    have hrew : -(mSeq (φ (ψ j)) : ℝ) * (-(1 / (mSeq (φ (ψ j)) : ℝ)) * Real.log (P_Zn b (mSeq (φ (ψ j))) (rRate b))) =
        Real.log (P_Zn b (mSeq (φ (ψ j))) (rRate b)) := by field_simp [hm_pos.ne']
    dsimp only [Function.comp_def] at hmul
    rw [hrew] at hmul
    rw [← Real.exp_log hPpos]
    exact Real.exp_le_exp.mpr hmul
  -- 2. Prefix rate condition: eventually (S (ψ j)).card ≥ 4 * (M_n m r - 1) * exp(k * (I_P w V + η))
  --    and C_v / (k * η^2) ≤ 1/2 and D_P w V Z_b ≤ aParam b - tZ b + ε / 4
  have hev_pref : ∀ᶠ j : ℕ in atTop,
      1 ≤ kSeq (φ (ψ j)) ∧
      C_v / ((kSeq (φ (ψ j)) : ℝ) * η ^ 2) ≤ 1 / 2 ∧
      ((M_n (mSeq (φ (ψ j))) (rRate b) - 1 : ℕ) : ℝ) *
        Real.exp ((kSeq (φ (ψ j)) : ℝ) * (I_P (wSeq (ψ j)) V + η)) ≤
        (1 / 4) * ((S (ψ j)).card : ℝ) ∧
      D_P (wSeq (ψ j)) V (zChannel b) ≤ aParam b - tZ b + ε / 4 := by
    have hev_k1 := (hk_top.comp hφψ_top).eventually (Filter.eventually_ge_atTop 1)
    have hev_var : ∀ᶠ j : ℕ in atTop, C_v / ((kSeq (φ (ψ j)) : ℝ) * η ^ 2) ≤ 1 / 2 := by
      have hlim : Tendsto (fun k : ℕ => C_v / ((k : ℝ) * η ^ 2)) atTop (𝓝 0) := by
        have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C_v / η ^ 2)
        rw [mul_zero] at h
        exact h.congr fun k => by dsimp only [Function.comp_def]; ring
      exact ((hlim.comp (hk_top.comp hφψ_top)).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
    have hev_D : ∀ᶠ j : ℕ in atTop, D_P (wSeq (ψ j)) V (zChannel b) ≤ aParam b - tZ b + ε / 4 :=
      (hD_lim.eventually (Iio_mem_nhds hD_V)).mono fun _ h => h.le
    have hev_I : ∀ᶠ j : ℕ in atTop, I_P (wSeq (ψ j)) V + η ≤ tZ b - δ_r / 2 := by
      have hlt : I_P wStar V + η < tZ b - δ_r / 2 := by
        have : η ≤ δ_r / 4 := min_le_left _ _
        linarith
      exact ((hI_lim.add tendsto_const_nhds).eventually (Iio_mem_nhds hlt)).mono fun _ h => h.le
    have hev_ratio : ∀ᶠ j : ℕ in atTop,
        8 * ((kSeq (φ (ψ j)) : ℝ) + 1) *
          Real.exp ((mSeq (φ (ψ j)) : ℝ) * rRate b + (kSeq (φ (ψ j)) : ℝ) * (tZ b - δ_r / 2) - (φ (ψ j) : ℝ) * R) ≤ 1 := by
      -- Exponent divided by n → λ * r + (1 - λ) * (t_Z - δ_r/2) - R = -(1 - λ) * δ_r / 2 < 0!
      have hrate_lim : Tendsto (fun n : ℕ =>
          ((mSeq n : ℝ) * rRate b + (kSeq n : ℝ) * (tZ b - δ_r / 2) - (n : ℝ) * R) / (n : ℝ))
          atTop (𝓝 (-((1 - lam_split) * (δ_r / 2)))) := by
        have hcomb := ((hm_lim.mul_const (rRate b)).add (hk_lim.mul_const (tZ b - δ_r / 2))).sub (tendsto_const_nhds (x := R))
        have hval : lam_split * rRate b + (1 - lam_split) * (tZ b - δ_r / 2) - R = -((1 - lam_split) * (δ_r / 2)) := by
          have hR_eq : lam_split * rRate b + (1 - lam_split) * tZ b = R := by
            dsimp only [lam_split]; field_simp [(by linarith : tZ b - rRate b ≠ 0)]; ring
          linarith
        rw [hval] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        field_simp [(Nat.cast_pos.mpr hn).ne']
      set γ := (1 - lam_split) * (δ_r / 4)
      have hγ_pos : 0 < γ := mul_pos (by linarith) (by linarith)
      have hev_exp_neg : ∀ᶠ n : ℕ in atTop,
          ((mSeq n : ℝ) * rRate b + (kSeq n : ℝ) * (tZ b - δ_r / 2) - (n : ℝ) * R) / (n : ℝ) < -γ :=
        hrate_lim.eventually (Iio_mem_nhds (by dsimp only [γ]; nlinarith [hlam1, hδ_r0]))
      have hev_poly : ∀ᶠ n : ℕ in atTop, 8 * ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * γ) ≤ 1 := by
        have h1 : Tendsto (fun x : ℝ => 8 * (x + 1) * Real.exp (-x * γ)) atTop (𝓝 0) := by
          have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          have h0 : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
          have hc1 := (hpow.comp (Tendsto.atTop_mul_const hγ_pos tendsto_id)).const_mul (8 / γ)
          have hc0 := (h0.comp (Tendsto.atTop_mul_const hγ_pos tendsto_id)).const_mul 8
          rw [mul_zero] at hc1 hc0
          have hsum := hc1.add hc0; rw [add_zero] at hsum
          refine hsum.congr fun x => ?_; dsimp only [Function.comp_def, id_eq]
          rw [pow_one, show -(x * γ) = -x * γ by ring]; field_simp [hγ_pos.ne']
        exact ((h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (Iio_mem_nhds one_pos)).mono fun _ h => h.le
      filter_upwards [hφψ_top.eventually (hev_exp_neg.and (hev_poly.and (Filter.eventually_ge_atTop 1)))] with j ⟨hexp, hpoly, hn1⟩
      have hn_pos : (0 : ℝ) < φ (ψ j) := Nat.cast_pos.mpr hn1
      have hkn_le : (kSeq (φ (ψ j)) : ℝ) ≤ (φ (ψ j) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      have harg : (mSeq (φ (ψ j)) : ℝ) * rRate b + (kSeq (φ (ψ j)) : ℝ) * (tZ b - δ_r / 2) - (φ (ψ j) : ℝ) * R ≤
          -(φ (ψ j) : ℝ) * γ := by
        dsimp only [Function.comp_def] at hexp
        rw [div_lt_iff₀ hn_pos] at hexp; linarith
      calc 8 * ((kSeq (φ (ψ j)) : ℝ) + 1) * Real.exp ((mSeq (φ (ψ j)) : ℝ) * rRate b +
            (kSeq (φ (ψ j)) : ℝ) * (tZ b - δ_r / 2) - (φ (ψ j) : ℝ) * R)
          ≤ 8 * ((φ (ψ j) : ℝ) + 1) * Real.exp (-(φ (ψ j) : ℝ) * γ) :=
            mul_le_mul (by linarith) (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (by positivity)
        _ ≤ 1 := hpoly
    filter_upwards [hev_k1, hev_var, hev_D, hev_I, hev_ratio] with j hk1 hvar hD hI hrat
    refine ⟨hk1, hvar, ?_, hD⟩
    set n := φ (ψ j)
    have hL_ub : ((M_n (mSeq n) (rRate b) - 1 : ℕ) : ℝ) ≤ 2 * Real.exp ((mSeq n : ℝ) * rRate b) := by
      have h1 : ((M_n (mSeq n) (rRate b) - 1 : ℕ) : ℝ) ≤ (M_n (mSeq n) (rRate b) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      have h2 : (M_n (mSeq n) (rRate b) : ℝ) ≤ 2 * Real.exp ((mSeq n : ℝ) * rRate b) := by
        unfold M_n
        have he1 : (1 : ℝ) ≤ Real.exp ((mSeq n : ℝ) * rRate b) := Real.one_le_exp (by positivity)
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp ((mSeq n : ℝ) * rRate b))]
      linarith
    have hS_lb : (M_n n R : ℝ) / ((kSeq n : ℝ) + 1) ≤ ((S (ψ j)).card : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hcast : (M_n n R : ℝ) ≤ ((kSeq n : ℝ) + 1) * ((S (ψ j)).card : ℝ) := by exact_mod_cast hS_card (ψ j)
      linarith
    have hM_lb : Real.exp ((n : ℝ) * R) ≤ (M_n n R : ℝ) := Nat.le_ceil _
    calc ((M_n (mSeq n) (rRate b) - 1 : ℕ) : ℝ) * Real.exp ((kSeq n : ℝ) * (I_P (wSeq (ψ j)) V + η))
        ≤ 2 * Real.exp ((mSeq n : ℝ) * rRate b) * Real.exp ((kSeq n : ℝ) * (tZ b - δ_r / 2)) :=
          mul_le_mul hL_ub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg _))) (Real.exp_pos _).le (by positivity)
      _ = (8 * ((kSeq n : ℝ) + 1) * Real.exp ((mSeq n : ℝ) * rRate b + (kSeq n : ℝ) * (tZ b - δ_r / 2) - (n : ℝ) * R)) *
            ((1 / 4) * (Real.exp ((n : ℝ) * R) / ((kSeq n : ℝ) + 1))) := by
          have hk1_ne : (kSeq n : ℝ) + 1 ≠ 0 := by positivity
          have hexp : Real.exp ((mSeq n : ℝ) * rRate b + (kSeq n : ℝ) * (tZ b - δ_r / 2) - (n : ℝ) * R) *
              Real.exp ((n : ℝ) * R) = Real.exp ((mSeq n : ℝ) * rRate b + (kSeq n : ℝ) * (tZ b - δ_r / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [mul_assoc, ← Real.exp_add, ← hexp]; field_simp [hk1_ne]; ring
      _ ≤ 1 * ((1 / 4) * ((M_n n R : ℝ) / ((kSeq n : ℝ) + 1))) :=
          mul_le_mul hrat (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hM_lb (by positivity)) (by norm_num))
            (by positivity) (by norm_num)
      _ ≤ (1 / 4) * ((S (ψ j)).card : ℝ) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hS_lb (by norm_num)
  -- 3. Combine everything along j → ∞ to get L ≤ aParam b - R + ε!
  have hev_final : ∀ᶠ j : ℕ in atTop,
      L < (mSeq (φ (ψ j)) : ℝ) / (φ (ψ j) : ℝ) * (aParam b - rRate b + ε / 4) +
          (kSeq (φ (ψ j)) : ℝ) / (φ (ψ j) : ℝ) * (aParam b - tZ b + ε / 4 + η) +
          Real.log (8 * ((kSeq (φ (ψ j)) : ℝ) + 1)) / (φ (ψ j) : ℝ) := by
    filter_upwards [hev_suf, hev_pref] with j hsuf ⟨hk1, hvar, hpack_ratio, hD_le⟩
    set n := φ (ψ j)
    have ⟨hLn, hm1, hmn⟩ := hφ_prop (ψ j)
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlist := constWeight_list_err_sum hk1 (hkw_le (ψ j)) hZ_valid.1 hV_supp
      (encP (ψ j)) (decList (ψ j)) (hL_le (ψ j)) (S (ψ j)) (hwt_S (ψ j)) hη_pos
    dsimp only at hlist
    let vsum : ℝ :=
      (∑ i : Fin 2, inputProb (wSeq (ψ j)) i * ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / outDist (wSeq (ψ j)) V y)) ^ 2) +
      (∑ i : Fin 2, inputProb (wSeq (ψ j)) i * ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / zChannel b i y)) ^ 2)
    have hvar_j : vsum ≤ C_v := hCv_le j
    have hcoeff_ge : (1 / 4) * ((S (ψ j)).card : ℝ) ≤
        ((S (ψ j)).card : ℝ) * (1 - vsum / ((kSeq n : ℝ) * η ^ 2)) -
        ((M_n (mSeq n) (rRate b) - 1 : ℕ) : ℝ) * Real.exp ((kSeq n : ℝ) * (I_P (wSeq (ψ j)) V + η)) := by
      have hdiv_le : vsum / ((kSeq n : ℝ) * η ^ 2) ≤ 1 / 2 :=
        le_trans (div_le_div_of_nonneg_right hvar_j (by positivity)) hvar
      have h1 : (1 / 2) * ((S (ψ j)).card : ℝ) ≤ ((S (ψ j)).card : ℝ) * (1 - vsum / ((kSeq n : ℝ) * η ^ 2)) := by
        nlinarith [(Nat.cast_nonneg (S (ψ j)).card : (0 : ℝ) ≤ _)]
      linarith
    have hS_div_M : (4 * ((kSeq n : ℝ) + 1))⁻¹ ≤ (M_n n R : ℝ)⁻¹ * ((1 / 4) * ((S (ψ j)).card : ℝ)) := by
      have hM_pos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
      have hcast : (M_n n R : ℝ) ≤ ((kSeq n : ℝ) + 1) * ((S (ψ j)).card : ℝ) := by exact_mod_cast hS_card (ψ j)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h1 : (M_n n R : ℝ)⁻¹ * ((1 / 4) * ((S (ψ j)).card : ℝ)) * (4 * ((kSeq n : ℝ) + 1)) =
          ((kSeq n : ℝ) + 1) * ((S (ψ j)).card : ℝ) / (M_n n R : ℝ) := by field_simp [hM_pos.ne']
      rw [h1, one_le_div hM_pos]; exact hcast
    have hexp_D_ge : Real.exp (-(kSeq n : ℝ) * (aParam b - tZ b + ε / 4 + η)) ≤
        Real.exp (-(kSeq n : ℝ) * (D_P (wSeq (ψ j)) V (zChannel b) + η)) :=
      Real.exp_le_exp.mpr (by nlinarith [(Nat.cast_nonneg (kSeq n) : (0 : ℝ) ≤ _)])
    have hPZn_lb_j : (8 * ((kSeq n : ℝ) + 1))⁻¹ *
        Real.exp (-(mSeq n : ℝ) * (aParam b - rRate b + ε / 4) - (kSeq n : ℝ) * (aParam b - tZ b + ε / 4 + η)) ≤
        P_Zn b n R := by
      have h1 : (4 * ((kSeq n : ℝ) + 1))⁻¹ * Real.exp (-(kSeq n : ℝ) * (aParam b - tZ b + ε / 4 + η)) ≤
          (M_n n R : ℝ)⁻¹ * ∑ u ∈ S (ψ j), ∑ y₁ : Fin (kSeq n) → Fin 2,
            if u ∉ decList (ψ j) y₁ then chanProb (kSeq n) (zChannel b) (encP (ψ j) u) y₁ else 0 := by
        calc (4 * ((kSeq n : ℝ) + 1))⁻¹ * Real.exp (-(kSeq n : ℝ) * (aParam b - tZ b + ε / 4 + η))
            ≤ ((M_n n R : ℝ)⁻¹ * ((1 / 4) * ((S (ψ j)).card : ℝ))) *
                Real.exp (-(kSeq n : ℝ) * (D_P (wSeq (ψ j)) V (zChannel b) + η)) :=
              mul_le_mul hS_div_M hexp_D_ge (Real.exp_pos _).le (by positivity)
          _ ≤ (M_n n R : ℝ)⁻¹ * _ := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hcoeff_ge (Real.exp_pos _).le) hlist)
                (inv_nonneg.mpr (Nat.cast_nonneg _))
      have h2 := mul_le_mul hsuf h1 (by positivity) (le_trans (Real.exp_pos _).le hsuf)
      have h3 := le_trans h2 (hsplit_S (ψ j))
      have hrew : Real.exp (-(mSeq n : ℝ) * (aParam b - rRate b + ε / 4)) *
            ((4 * ((kSeq n : ℝ) + 1))⁻¹ * Real.exp (-(kSeq n : ℝ) * (aParam b - tZ b + ε / 4 + η))) =
          2 * ((8 * ((kSeq n : ℝ) + 1))⁻¹ *
            Real.exp (-(mSeq n : ℝ) * (aParam b - rRate b + ε / 4) - (kSeq n : ℝ) * (aParam b - tZ b + ε / 4 + η))) := by
        rw [mul_left_comm, ← Real.exp_add, sub_eq_add_neg]; ring_nf
        have hk1_ne : (kSeq n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1_ne]; ring
      linarith
    have hlog := Real.log_le_log (by positivity) hPZn_lb_j
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hn_pos.le))
    have hrew : -(1 / (n : ℝ)) * (-Real.log (8 * ((kSeq n : ℝ) + 1)) +
          (-(mSeq n : ℝ) * (aParam b - rRate b + ε / 4) - (kSeq n : ℝ) * (aParam b - tZ b + ε / 4 + η))) =
        (mSeq n : ℝ) / (n : ℝ) * (aParam b - rRate b + ε / 4) +
        (kSeq n : ℝ) / (n : ℝ) * (aParam b - tZ b + ε / 4 + η) +
        Real.log (8 * ((kSeq n : ℝ) + 1)) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    linarith
  -- Take limit as j → ∞
  have hrhs_lim : Tendsto (fun j : ℕ =>
      (mSeq (φ (ψ j)) : ℝ) / (φ (ψ j) : ℝ) * (aParam b - rRate b + ε / 4) +
      (kSeq (φ (ψ j)) : ℝ) / (φ (ψ j) : ℝ) * (aParam b - tZ b + ε / 4 + η) +
      Real.log (8 * ((kSeq (φ (ψ j)) : ℝ) + 1)) / (φ (ψ j) : ℝ))
      atTop (𝓝 (lam_split * (aParam b - rRate b + ε / 4) + (1 - lam_split) * (aParam b - tZ b + ε / 4 + η) + 0)) := by
    have hlog_k : Tendsto (fun j : ℕ => Real.log (8 * ((kSeq (φ (ψ j)) : ℝ) + 1)) / (φ (ψ j) : ℝ)) atTop (𝓝 0) := by
      have hlog_o : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hhi : Tendsto (fun n : ℕ => Real.log (8 * ((n : ℝ) + 1)) / (n : ℝ)) atTop (𝓝 0) := by
        have hcomp := hlog_o.comp (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop (by norm_num : (0 : ℝ) < 8))
        have hrat1 : Tendsto (fun n : ℕ => 8 * ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 8) := by
          have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).const_mul 8
          simp only [add_zero, mul_one] at h1
          refine h1.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          dsimp only [Function.comp_def]; field_simp [(Nat.cast_pos.mpr hn).ne']
        have hp := hcomp.mul hrat1; rw [zero_mul] at hp
        refine hp.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        dsimp only [Function.comp_def]; field_simp [(by positivity : 8 * ((n : ℝ) + 1) ≠ 0)]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hhi.comp hφψ_top) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with j _
        exact div_nonneg (Real.log_nonneg (by linarith [(Nat.cast_nonneg (kSeq (φ (ψ j))) : (0 : ℝ) ≤ _)])) (Nat.cast_nonneg _)
      · filter_upwards [hφψ_top.eventually (Filter.eventually_ge_atTop 1)] with j hn1
        dsimp only [Function.comp_def]
        refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (Nat.cast_nonneg _)
        have hle : (kSeq (φ (ψ j)) : ℝ) ≤ (φ (ψ j) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        linarith
    exact (((hm_lim.comp hφψ_top).mul_const _).add ((hk_lim.comp hφψ_top).mul_const _)).add hlog_k
  have hL_le := ge_of_tendsto hrhs_lim (hev_final.mono fun _ h => h.le)
  have hR_eq : lam_split * rRate b + (1 - lam_split) * tZ b = R := by
    dsimp only [lam_split]; field_simp [(by linarith : tZ b - rRate b ≠ 0)]; ring
  have hη_le : η ≤ ε / 4 := min_le_right _ _
  nlinarith

/-! ### 3. Plotkin–Jensen Upper Bound on `F_plus` and Low-Rate Strict Gap -/

/-- Plotkin–Jensen upper bound on `F_plus` (Section V, eq. (10)):
    `F_plus R (zParam b) ≤ dParam b / 2 - R` for all `0 < b < 1`, `R > 0`. -/
lemma F_plus_le_half_d_sub_R {b R : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hR0 : 0 < R) :
    F_plus R (zParam b) ≤ dParam b / 2 - R := by
  have hz0 : 0 < zParam b := zParam_pos hb0
  have hz1 : zParam b < 1 := zParam_lt_one hb1
  have hd_eq : -Real.log (zParam b) = dParam b := rfl
  let ub : ℕ → ℝ := fun n =>
    -(1 / (n : ℝ)) * Real.log ((((M_n n R : ℝ) - 1) / 2) *
      (zParam b) ^ ((n : ℝ) * (M_n n R : ℝ) / (2 * ((M_n n R : ℝ) - 1))))
  have hub_lim : Tendsto ub atTop (𝓝 (dParam b / 2 - R)) := by
    have hM_top : Tendsto (fun n : ℕ => (M_n n R : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun n => Nat.le_ceil (Real.exp ((n : ℝ) * R))) ?_
      exact Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hR0)
    have hrat_M : Tendsto (fun n : ℕ => (M_n n R : ℝ) / (2 * ((M_n n R : ℝ) - 1))) atTop (𝓝 (1 / 2)) := by
      have h1 : Tendsto (fun x : ℝ => (2 * (1 - x⁻¹))⁻¹) atTop (𝓝 (1 / 2)) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).const_mul 2
        simp only [sub_zero, mul_one] at h
        simpa [one_div] using h.inv₀ (by norm_num)
      refine (h1.comp hM_top).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hM2 : (2 : ℝ) ≤ (M_n n R : ℝ) := by exact_mod_cast M_n_ge_two hn hR0
      dsimp only [Function.comp_def]; field_simp [(by linarith : (M_n n R : ℝ) ≠ 0), (by linarith : (M_n n R : ℝ) - 1 ≠ 0)]
    have hlogM_lim : Tendsto (fun n : ℕ => Real.log (((M_n n R : ℝ) - 1) / 2) / (n : ℝ)) atTop (𝓝 R) := by
      have hlo : Tendsto (fun n : ℕ => R - Real.log 4 / (n : ℝ)) atTop (𝓝 R) := by
        have h := (tendsto_const_nhds (x := R)).sub ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (Real.log 4))
        simp only [mul_zero, sub_zero] at h
        exact h.congr fun n => by dsimp only [Function.comp_def]; ring
      have hhi : Tendsto (fun n : ℕ => R) atTop (𝓝 R) := tendsto_const_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hM2 : (2 : ℝ) ≤ (M_n n R : ℝ) := by exact_mod_cast M_n_ge_two hn hR0
        have hM_ge : Real.exp ((n : ℝ) * R) / 4 ≤ ((M_n n R : ℝ) - 1) / 2 := by
          have h1 : (M_n n R : ℝ) / 2 ≤ (M_n n R : ℝ) - 1 := by linarith
          have hceil : Real.exp ((n : ℝ) * R) ≤ (M_n n R : ℝ) := Nat.le_ceil _
          linarith
        have hlog := Real.log_le_log (by positivity) hM_ge
        rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog
        rw [le_div_iff₀ hn_pos]; field_simp [hn_pos.ne']; linarith
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hM2 : (2 : ℝ) ≤ (M_n n R : ℝ) := by exact_mod_cast M_n_ge_two hn hR0
        have hM_le : ((M_n n R : ℝ) - 1) / 2 ≤ Real.exp ((n : ℝ) * R) := by
          have h1 : (M_n n R : ℝ) < Real.exp ((n : ℝ) * R) + 1 := Nat.ceil_lt_add_one (by positivity)
          linarith [Real.exp_pos ((n : ℝ) * R)]
        have hlog := Real.log_le_log (by linarith) hM_le
        rw [Real.log_exp] at hlog
        rw [div_le_iff₀ hn_pos]; linarith
    have hcomb := (hrat_M.mul_const (dParam b)).sub hlogM_lim
    rw [show (1 / 2 : ℝ) * dParam b - R = dParam b / 2 - R by ring] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hM2 : (2 : ℝ) ≤ (M_n n R : ℝ) := by exact_mod_cast M_n_ge_two hn hR0
    dsimp only [ub]
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hz0 _).ne', Real.log_rpow hz0]
    have hlogz : Real.log (zParam b) = -dParam b := by linarith [hd_eq]
    rw [hlogz]; field_simp [hn_pos.ne']; ring
  unfold F_plus
  rw [← hub_lim.limsup_eq]
  refine Filter.limsup_le_limsup ?_ ?_ hub_lim.isBoundedUnder_le
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hM2 : 2 ≤ M_n n R := M_n_ge_two hn hR0
    have hM2R : (2 : ℝ) ≤ (M_n n R : ℝ) := by exact_mod_cast hM2
    have hlb : (((M_n n R : ℝ) - 1) / 2) *
        (zParam b) ^ ((n : ℝ) * (M_n n R : ℝ) / (2 * ((M_n n R : ℝ) - 1))) ≤ F_min n (M_n n R) (zParam b) := by
      unfold F_min
      refine le_csInf ⟨F_z (zParam b) (fun _ _ => 0), _, rfl⟩ ?_
      rintro _ ⟨C, rfl⟩
      exact plotkin_jensen_F_z hM2 hz0 hz1 C
    have hlog := Real.log_le_log (mul_pos (by linarith) (Real.rpow_pos_of_pos hz0 _)) hlb
    exact mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hn_pos.le))
  · refine IsBoundedUnder.isCoboundedUnder_le ⟨-(R + Real.log 2), ?_⟩
    simp only [Filter.eventually_map]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hM2 : 2 ≤ M_n n R := M_n_ge_two hn hR0
    have hMpos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (by omega)
    have hF_pos : 0 < F_min n (M_n n R) (zParam b) := by
      unfold F_min
      have hM2R : (2 : ℝ) ≤ (M_n n R : ℝ) := by exact_mod_cast hM2
      have hM_half : 0 < ((M_n n R : ℝ) - 1) / 2 := by linarith
      refine lt_of_lt_of_le (mul_pos hM_half (Real.rpow_pos_of_pos hz0 ((n : ℝ) * (M_n n R : ℝ) / (2 * ((M_n n R : ℝ) - 1)))))
        (le_csInf ⟨F_z (zParam b) (fun _ _ => 0), _, rfl⟩ ?_)
      rintro _ ⟨C, rfl⟩; exact plotkin_jensen_F_z hM2 hz0 hz1 C
    have hF_le_M : F_min n (M_n n R) (zParam b) ≤ (M_n n R : ℝ) := by
      unfold F_min
      refine le_trans (csInf_le ⟨0, by rintro _ ⟨C, rfl⟩; unfold F_z; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hz0.le _)⟩
        ⟨fun _ _ => 0, rfl⟩) ?_
      unfold F_z
      have hsum : ∑ i : Fin (M_n n R), ∑ j ∈ Finset.univ.filter (fun j : Fin (M_n n R) => i < j),
          (zParam b) ^ (hammingDist (fun _ : Fin n => (0 : Fin 2)) (fun _ => 0)) ≤ (M_n n R : ℝ) * (M_n n R : ℝ) := by
        calc _ ≤ ∑ _i : Fin (M_n n R), ∑ _j : Fin (M_n n R), (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => le_trans (Finset.sum_le_sum fun _ _ => pow_le_one₀ hz0.le hz1.le)
                (Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le_one)
          _ = (M_n n R : ℝ) * (M_n n R : ℝ) := by simp
      calc (M_n n R : ℝ)⁻¹ * _ ≤ (M_n n R : ℝ)⁻¹ * ((M_n n R : ℝ) * (M_n n R : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hMpos.le)
        _ = (M_n n R : ℝ) := by field_simp [hMpos.ne']
    have hMn_le : (M_n n R : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
      unfold M_n
      have he1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R) := Real.one_le_exp (by positivity)
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp ((n : ℝ) * R))]
    have hlog := Real.log_le_log hF_pos (le_trans hF_le_M hMn_le)
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hn_pos.le))
    have hrew : -(1 / (n : ℝ)) * (Real.log 2 + (n : ℝ) * R) = -(R + Real.log 2 / (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    have hdiv : Real.log 2 / (n : ℝ) ≤ Real.log 2 := div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast hn)
    linarith

set_option maxHeartbeats 600000 in
/-- Single-state Z-channel sphere-packing converse for `R ≥ tZ b`:
    `E_Z_plus b R ≤ E_rc b p R` for all `0 < b < 1`, `0 < p ≤ pStar b`, `tZ b ≤ R`. -/
lemma E_Z_plus_le_E_rc_of_ge_tZ {b p R : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp_le : p ≤ pStar b) (hRtZ : tZ b ≤ R) :
    E_Z_plus b R ≤ E_rc b p R := by
  have hR0 : 0 < R := lt_of_lt_of_le (tZ_pos hb0 hb1) hRtZ
  have hZ_valid : (∀ i y, 0 ≤ zChannel b i y) ∧ (∀ i, ∑ y : Fin 2, zChannel b i y = 1) ∧
      zChannel b 0 0 ≠ 0 ∧ zChannel b 1 0 ≠ 0 :=
    ⟨fun i y => by fin_cases i <;> fin_cases y <;> simp [zChannel] <;> linarith,
     fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [zChannel],
     by simp [zChannel], by simp [zChannel]; exact hb0.ne'⟩
  -- For every w ∈ [0, 1], E_sp R w (zChannel b) ≤ E_rc b p R
  have hEsp_le_Erc : ∀ w ∈ Set.Icc (0 : ℝ) 1, E_sp R w (zChannel b) ≤ E_rc b p R := by
    intro w hw
    rw [E_rc_eq_max_A hb0 hb1 hp0 hp_le hR0,
      E_sp_eq_sup_G hR0 hw.1 hw.2 hZ_valid.1 hZ_valid.2.1 hZ_valid.2.2.1 hZ_valid.2.2.2]
    refine csSup_le ⟨G_func w 0 (zChannel b) - 0 * R, 0, le_refl 0, rfl⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    have hG_le : G_func w ρ (zChannel b) ≤ A_func b ρ := G_zChannel_le_A_func_nonneg hb0 hb1 hw.1 hw.2 hρ
    have hbdd : BddAbove {v : ℝ | ∃ ρ' ∈ Set.Icc (0 : ℝ) 1, v = A_func b ρ' - ρ' * R} := by
      refine ⟨aParam b + 1, ?_⟩
      rintro _ ⟨ρ', hρ', rfl⟩
      have hA_le := A_func_le_tangent_one hb0 hb1 hρ'.1
      nlinarith [hρ'.1, hρ'.2, tZ_pos hb0 hb1]
    by_cases hρ1 : ρ ≤ 1
    · exact le_trans (by linarith) (le_csSup hbdd ⟨ρ, ⟨hρ, hρ1⟩, rfl⟩)
    · push_neg at hρ1
      have hA_le := A_func_le_tangent_one hb0 hb1 hρ
      have hA1 := A_func_one hb0 hb1
      have hle1 : A_func b ρ - ρ * R ≤ A_func b 1 - 1 * R := by nlinarith
      exact le_trans (by linarith) (le_csSup hbdd ⟨1, ⟨zero_le_one, le_refl 1⟩, rfl⟩)
  -- Now run the constant-weight list-1 converse on Z_b
  refine le_of_forall_pos_le_add fun ε hε => le_of_forall_lt_imp_le_of_dense fun L hL => ?_
  have hbdd_PZn_ge : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (P_Zn b n R)) := by
    refine ⟨0, ?_⟩
    simp only [Filter.eventually_map]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hP_pos : 0 < P_Zn b n R :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))) (pow_pos hb0 n))
        (P_Zn_lb hn hb0 hb1 hR0)
    have hP1 : P_Zn b n R ≤ 1 := by
      unfold P_Zn
      let hC0 : DetCode n (M_n n R) := ⟨fun _ _ => 0, fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨hC0, rfl⟩) ?_
      · rintro _ ⟨C', rfl⟩; unfold avgErr
        refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
        split_ifs
        · exact chanProb_nonneg_l hZ_valid.1 _ _
        · exact le_refl 0
      unfold avgErr
      have hMpos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
      calc (M_n n R : ℝ)⁻¹ * ∑ m : Fin (M_n n R), condErr (zChannel b) hC0 m
          ≤ (M_n n R : ℝ)⁻¹ * ∑ _m : Fin (M_n n R), (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (inv_nonneg.mpr hMpos.le)
            unfold condErr
            calc _ ≤ ∑ y : Fin n → Fin 2, chanProb n (zChannel b) (fun _ => 0) y :=
                  Finset.sum_le_sum fun _ _ => by
                    split_ifs
                    · exact le_refl _
                    · exact chanProb_nonneg_l hZ_valid.1 _ _
              _ = 1 := chanProb_sum_one_l hZ_valid.2.1 _
        _ = 1 := by simp [inv_mul_cancel₀ hMpos.ne']
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr (Nat.cast_nonneg n)))
      (Real.log_nonpos hP_pos.le hP1)
  have hfreq : ∃ᶠ n : ℕ in atTop, L < -(1 / (n : ℝ)) * Real.log (P_Zn b n R) ∧ 1 ≤ n :=
    (Filter.frequently_lt_of_lt_limsup hbdd_PZn_ge.isCoboundedUnder_le hL).and_eventually (Filter.eventually_ge_atTop 1)
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  have hex_code : ∀ idx : ℕ, ∃ (k_w : ℕ) (S : Finset (Fin (M_n (φ idx) R))) (C : DetCode (φ idx) (M_n (φ idx) R)),
      k_w ≤ φ idx ∧ M_n (φ idx) R ≤ (φ idx + 1) * S.card ∧
      (∀ u ∈ S, hammingWeight (C.enc u) = k_w) ∧
      (M_n (φ idx) R : ℝ)⁻¹ * ∑ u ∈ S, condErr (zChannel b) C u ≤ 2 * P_Zn b (φ idx) R := by
    intro idx
    set n := φ idx
    have hn1 : 1 ≤ n := (hφ_prop idx).2
    have hPpos : 0 < P_Zn b n R :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))) (pow_pos hb0 n))
        (P_Zn_lb hn1 hb0 hb1 hR0)
    let hC0 : DetCode n (M_n n R) := ⟨fun _ _ => 0, fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
    obtain ⟨_, ⟨C, rfl⟩, hC_lt⟩ := exists_lt_of_csInf_lt
      (s := {e : ℝ | ∃ C : DetCode n (M_n n R), e = avgErr (zChannel b) C})
      ⟨avgErr (zChannel b) hC0, hC0, rfl⟩ (by linarith : P_Zn b n R < 2 * P_Zn b n R)
    have hpart : ∑ kw ∈ Finset.range (n + 1),
        (Finset.univ.filter (fun u : Fin (M_n n R) => hammingWeight (C.enc u) = kw)).card = M_n n R := by
      rw [← Finset.card_biUnion]
      · have : (Finset.range (n + 1)).biUnion
            (fun kw => Finset.univ.filter (fun u : Fin (M_n n R) => hammingWeight (C.enc u) = kw)) = Finset.univ := by
          ext u; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨hammingWeight (C.enc u), Nat.lt_succ_of_le (by
            unfold hammingWeight; exact le_trans (Finset.card_filter_le _ _) (by simp)), rfl⟩
        rw [this, Finset.card_fin]
      · intro k1 _ k2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_filter]
        intro u _ h1 h2; exact hne (h1.symm.trans h2)
    obtain ⟨k_w, hkw_mem, hkw_max⟩ := Finset.exists_max_image (Finset.range (n + 1))
      (fun kw => (Finset.univ.filter (fun u : Fin (M_n n R) => hammingWeight (C.enc u) = kw)).card)
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    set S := Finset.univ.filter (fun u : Fin (M_n n R) => hammingWeight (C.enc u) = k_w)
    refine ⟨k_w, S, C, Nat.lt_succ_iff.mp (Finset.mem_range.mp hkw_mem), ?_, fun u hu => (Finset.mem_filter.mp hu).2, ?_⟩
    · calc M_n n R = ∑ kw ∈ Finset.range (n + 1),
              (Finset.univ.filter (fun u : Fin (M_n n R) => hammingWeight (C.enc u) = kw)).card := hpart.symm
        _ ≤ ∑ _kw ∈ Finset.range (n + 1), S.card := Finset.sum_le_sum fun kw hkw => hkw_max kw hkw
        _ = (n + 1) * S.card := by simp
    · refine le_trans ?_ hC_lt.le
      unfold avgErr
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun u => ?_) (inv_nonneg.mpr (Nat.cast_nonneg _))
      unfold condErr
      exact Finset.sum_nonneg fun y _ => by
        split_ifs
        · exact chanProb_nonneg_l hZ_valid.1 _ _
        · exact le_refl 0
  choose k_w S C hkw_le hS_card hwt_S herr_S using hex_code
  let wSeq : ℕ → ℝ := fun idx => (k_w idx : ℝ) / (φ idx : ℝ)
  have hwSeq_mem : ∀ idx : ℕ, wSeq idx ∈ Set.Icc (0 : ℝ) 1 := fun idx =>
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
     (div_le_one (Nat.cast_pos.mpr (hφ_prop idx).2)).mpr (Nat.cast_le.mpr (hkw_le idx))⟩
  obtain ⟨wStar, hwStar_mem, ψ, hψ_mono, hw_tendsto⟩ := isCompact_Icc.tendsto_subseq hwSeq_mem
  have hφψ_top : Tendsto (φ ∘ ψ) atTop atTop := hφ_top.comp hψ_mono.tendsto_atTop
  have hEsp_cont : ContinuousOn (fun t => E_sp t wStar (zChannel b)) (Set.Ioi 0) := by
    have hconv := (E_sp_convex_antitone hwStar_mem.1 hwStar_mem.2 hZ_valid.1 hZ_valid.2.1 hZ_valid.2.2.1 hZ_valid.2.2.2).1
    have := hconv.continuousOn_interior; rwa [interior_Ici] at this
  have hcont_at : ContinuousAt (fun t => E_sp t wStar (zChannel b)) R :=
    hEsp_cont.continuousAt (Ioi_mem_nhds hR0)
  have hEsp_R := hEsp_le_Erc wStar hwStar_mem
  obtain ⟨δ_r, hδ_r0, hδ_rR, hEsp_δ⟩ : ∃ δ_r : ℝ, 0 < δ_r ∧ δ_r < R ∧
      E_sp (R - δ_r) wStar (zChannel b) < E_rc b p R + ε / 4 := by
    have hnhds := hcont_at.tendsto.eventually (Iio_mem_nhds (by linarith : E_sp R wStar (zChannel b) < E_rc b p R + ε / 4))
    obtain ⟨δ, hδ0, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    set δ_r := min (δ / 2) (R / 2)
    have hδr_pos : 0 < δ_r := lt_min (by linarith) (by linarith)
    refine ⟨δ_r, hδr_pos, lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
    apply hball
    rw [Real.dist_eq, show R - δ_r - R = -δ_r by ring, abs_neg, abs_of_pos hδr_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hne_V : {val : ℝ | ∃ V, SupportedOn V (zChannel b) ∧ I_P wStar V ≤ R - δ_r ∧ val = D_P wStar V (zChannel b)}.Nonempty :=
    ⟨D_P wStar constZeroChan (zChannel b), constZeroChan, constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2,
      by rw [I_P_constZeroChan]; linarith, rfl⟩
  obtain ⟨_, ⟨V, hV_supp, hI_V, rfl⟩, hD_V⟩ := exists_lt_of_csInf_lt hne_V hEsp_δ
  set η : ℝ := min (δ_r / 4) (ε / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hI_lim : Tendsto (fun j => I_P (wSeq (ψ j)) V) atTop (𝓝 (I_P wStar V)) :=
    ((I_P_D_P_continuousOn_w (W := zChannel b) hV_supp.1 hV_supp.2.1).1 wStar hwStar_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_tendsto
        (Filter.Eventually.of_forall fun j => hwSeq_mem (ψ j)))
  have hD_lim : Tendsto (fun j => D_P (wSeq (ψ j)) V (zChannel b)) atTop (𝓝 (D_P wStar V (zChannel b))) :=
    ((I_P_D_P_continuousOn_w hV_supp.1 hV_supp.2.1).2 wStar hwStar_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_tendsto
        (Filter.Eventually.of_forall fun j => hwSeq_mem (ψ j)))
  let M1 : ℝ := ∑ i : Fin 2, ∑ y : Fin 2, if V i y = 0 then 0 else (Real.log (V i y)) ^ 2 + 4
  let M2 : ℝ := ∑ i : Fin 2, ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / zChannel b i y)) ^ 2
  set C_v := M1 + M2
  have hCv_nn : 0 ≤ C_v := add_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => by split_ifs <;> positivity)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => by
      split_ifs
      · exact le_refl 0
      · exact mul_nonneg (hV_supp.1 i y) (sq_nonneg _))
  have hCv_le : ∀ j : ℕ,
      let w := wSeq (ψ j)
      let Q := outDist w V
      (∑ i : Fin 2, inputProb w i * ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / Q y)) ^ 2) +
      (∑ i : Fin 2, inputProb w i * ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / zChannel b i y)) ^ 2) ≤ C_v := by
    intro j w Q
    have hw := hwSeq_mem (ψ j)
    have hPi_nn : ∀ i : Fin 2, 0 ≤ inputProb w i := fun i => by unfold inputProb; split_ifs <;> linarith [hw.1, hw.2]
    have hPi_le1 : ∀ i : Fin 2, inputProb w i ≤ 1 := fun i => by unfold inputProb; split_ifs <;> linarith [hw.1, hw.2]
    have hQ_le1 : ∀ y : Fin 2, Q y ≤ 1 := fun y => by
      have h1 := outDist_sum_one hV_supp.2.1 (w := w)
      have h0 := outDist_nonneg hw.1 hw.2 hV_supp.1
      rw [Fin.sum_univ_two] at h1; rcases fin2_cases_l y with rfl | rfl <;> linarith [h0 0, h0 1]
    have hxlog2 : ∀ x : ℝ, 0 < x → x ≤ 1 → x * (Real.log x) ^ 2 ≤ 4 := by
      intro x hx0 hx1
      have h1 : Real.sqrt x * (-Real.log x) ≤ 2 := by
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hx0))
        rw [Real.log_inv, Real.log_sqrt hx0.le] at hlog
        have hmul := mul_le_mul_of_nonneg_left (by linarith : -(1 / 2) * Real.log x ≤ (Real.sqrt x)⁻¹) (Real.sqrt_pos.mpr hx0).le
        rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hx0).ne'] at hmul; linarith
      have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg x) (neg_nonneg.mpr (Real.log_nonpos hx0.le hx1))) h1 2
      rw [mul_pow, Real.sq_sqrt hx0.le, neg_sq] at hsq; norm_num at hsq; exact hsq
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun i _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with hV0
      · rw [mul_zero]
      · have hVpos : 0 < V i y := lt_of_le_of_ne (hV_supp.1 i y) (Ne.symm hV0)
        have hVle1 : V i y ≤ 1 := by
          have := hV_supp.2.1 i; rw [Fin.sum_univ_two] at this
          rcases fin2_cases_l y with rfl | rfl <;> linarith [hV_supp.1 i 0, hV_supp.1 i 1]
        rcases eq_or_lt_of_le (hPi_nn i) with hPi0 | hPi_pos
        · rw [← hPi0, zero_mul]; positivity
        · have hQ_ge : inputProb w i * V i y ≤ Q y := by
            dsimp only [Q, outDist]; exact Finset.single_le_sum (fun i' _ => mul_nonneg (hPi_nn i') (hV_supp.1 i' y)) (Finset.mem_univ i)
          have hQ_pos : 0 < Q y := lt_of_lt_of_le (mul_pos hPi_pos hVpos) hQ_ge
          have hlo : Real.log (V i y) ≤ Real.log (V i y / Q y) := by
            rw [Real.log_div hVpos.ne' hQ_pos.ne']; linarith [Real.log_nonpos hQ_pos.le (hQ_le1 y)]
          have hhi : Real.log (V i y / Q y) ≤ -Real.log (inputProb w i) := by
            rw [Real.log_div hVpos.ne' hQ_pos.ne']
            have hlogQ := Real.log_le_log (mul_pos hPi_pos hVpos) hQ_ge
            rw [Real.log_mul hPi_pos.ne' hVpos.ne'] at hlogQ; linarith
          have hsq_le : (Real.log (V i y / Q y)) ^ 2 ≤ (Real.log (V i y)) ^ 2 + (Real.log (inputProb w i)) ^ 2 := by
            have h1 : Real.log (V i y) ≤ 0 := Real.log_nonpos hVpos.le hVle1
            have h2 : 0 ≤ -Real.log (inputProb w i) := neg_nonneg.mpr (Real.log_nonpos hPi_pos.le (hPi_le1 i))
            by_cases hsign : 0 ≤ Real.log (V i y / Q y) <;> nlinarith [sq_nonneg (Real.log (V i y)), sq_nonneg (Real.log (inputProb w i))]
          have h2 : inputProb w i * V i y ≤ 1 := by nlinarith [hPi_le1 i, hVle1]
          have hprod_le : inputProb w i * (V i y * (Real.log (V i y / Q y)) ^ 2) ≤
              (Real.log (V i y)) ^ 2 + inputProb w i * (Real.log (inputProb w i)) ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hPi_pos.le hVpos.le)
            have ht1 : inputProb w i * V i y * (Real.log (V i y)) ^ 2 ≤ (Real.log (V i y)) ^ 2 := by
              nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.log (V i y)))]
            have ht2 : inputProb w i * V i y * (Real.log (inputProb w i)) ^ 2 ≤
                inputProb w i * (Real.log (inputProb w i)) ^ 2 := by
              have hle : inputProb w i * V i y ≤ inputProb w i := by nlinarith [hVle1, hPi_pos]
              exact mul_le_mul_of_nonneg_right hle (sq_nonneg (Real.log (inputProb w i)))
            linarith
          linarith [hxlog2 (inputProb w i) hPi_pos (hPi_le1 i)]
    · refine Finset.sum_le_sum fun i _ => ?_
      have hnn : 0 ≤ ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / zChannel b i y)) ^ 2 :=
        Finset.sum_nonneg fun y _ => by
          split_ifs
          · exact le_refl 0
          · exact mul_nonneg (hV_supp.1 i y) (sq_nonneg _)
      calc inputProb w i * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hPi_le1 i) hnn
        _ = _ := one_mul _
  -- Apply constWeight_list_err_sum with L = 1 (decList y = {C.dec y})
  have hev_j : ∀ᶠ j : ℕ in atTop,
      L < E_rc b p R + ε / 4 + η + Real.log (8 * ((φ (ψ j) : ℝ) + 1)) / (φ (ψ j) : ℝ) := by
    have hev_var : ∀ᶠ j : ℕ in atTop, C_v / ((φ (ψ j) : ℝ) * η ^ 2) ≤ 1 / 2 := by
      have hlim : Tendsto (fun n : ℕ => C_v / ((n : ℝ) * η ^ 2)) atTop (𝓝 0) := by
        have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C_v / η ^ 2)
        rw [mul_zero] at h; exact h.congr fun n => by dsimp only [Function.comp_def]; ring
      exact ((hlim.comp hφψ_top).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
    have hev_D : ∀ᶠ j : ℕ in atTop, D_P (wSeq (ψ j)) V (zChannel b) ≤ E_rc b p R + ε / 4 :=
      (hD_lim.eventually (Iio_mem_nhds hD_V)).mono fun _ h => h.le
    have hev_I : ∀ᶠ j : ℕ in atTop, I_P (wSeq (ψ j)) V + η ≤ R - δ_r / 2 := by
      have hlt : I_P wStar V + η < R - δ_r / 2 := by linarith [min_le_left (δ_r / 4) (ε / 4)]
      exact ((hI_lim.add tendsto_const_nhds).eventually (Iio_mem_nhds hlt)).mono fun _ h => h.le
    have hev_poly : ∀ᶠ n : ℕ in atTop, 4 * ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * (δ_r / 2)) ≤ 1 := by
      have h1 : Tendsto (fun x : ℝ => 4 * (x + 1) * Real.exp (-x * (δ_r / 2))) atTop (𝓝 0) := by
        have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h0 : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        have hd2 : 0 < δ_r / 2 := by linarith
        have hc1 := (hpow.comp (Tendsto.atTop_mul_const hd2 tendsto_id)).const_mul (4 / (δ_r / 2))
        have hc0 := (h0.comp (Tendsto.atTop_mul_const hd2 tendsto_id)).const_mul 4
        rw [mul_zero] at hc1 hc0
        have hsum := hc1.add hc0; rw [add_zero] at hsum
        refine hsum.congr fun x => ?_; dsimp only [Function.comp_def, id_eq]
        rw [pow_one, show -(x * (δ_r / 2)) = -x * (δ_r / 2) by ring]; field_simp [hd2.ne']
      exact ((h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (Iio_mem_nhds one_pos)).mono fun _ h => h.le
    filter_upwards [hev_var, hev_D, hev_I, hφψ_top.eventually hev_poly] with j hvar hD hI hpoly
    set n := φ (ψ j)
    have ⟨hLn, hn1⟩ := hφ_prop (ψ j)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlist := constWeight_list_err_sum (L := 1) hn1 (hkw_le (ψ j)) hZ_valid.1 hV_supp
      (C (ψ j)).enc (fun y => {(C (ψ j)).dec y}) (fun y => by simp) (S (ψ j)) (hwt_S (ψ j)) hη_pos
    dsimp only at hlist
    have hpack : Real.exp ((n : ℝ) * (I_P (wSeq (ψ j)) V + η)) ≤ (1 / 4) * ((S (ψ j)).card : ℝ) := by
      have hS_lb : (M_n n R : ℝ) / ((n : ℝ) + 1) ≤ ((S (ψ j)).card : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hcast : (M_n n R : ℝ) ≤ ((n : ℝ) + 1) * ((S (ψ j)).card : ℝ) := by exact_mod_cast hS_card (ψ j)
        linarith
      calc Real.exp ((n : ℝ) * (I_P (wSeq (ψ j)) V + η))
          ≤ Real.exp ((n : ℝ) * (R - δ_r / 2)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hI hn_pos.le)
        _ = (4 * ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * (δ_r / 2))) * ((1 / 4) * (Real.exp ((n : ℝ) * R) / ((n : ℝ) + 1))) := by
            have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
            have hexp : Real.exp (-(n : ℝ) * (δ_r / 2)) * Real.exp ((n : ℝ) * R) = Real.exp ((n : ℝ) * (R - δ_r / 2)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [← hexp]; field_simp [hn1_ne]
        _ ≤ 1 * ((1 / 4) * ((M_n n R : ℝ) / ((n : ℝ) + 1))) :=
            mul_le_mul hpoly (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity)) (by norm_num))
              (by positivity) (by norm_num)
        _ ≤ (1 / 4) * ((S (ψ j)).card : ℝ) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hS_lb (by norm_num)
    let vsum : ℝ :=
      (∑ i : Fin 2, inputProb (wSeq (ψ j)) i * ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / outDist (wSeq (ψ j)) V y)) ^ 2) +
      (∑ i : Fin 2, inputProb (wSeq (ψ j)) i * ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / zChannel b i y)) ^ 2)
    have hcoeff_ge : (1 / 4) * ((S (ψ j)).card : ℝ) ≤
        ((S (ψ j)).card : ℝ) * (1 - vsum / ((n : ℝ) * η ^ 2)) - (1 : ℕ) * Real.exp ((n : ℝ) * (I_P (wSeq (ψ j)) V + η)) := by
      have hdiv_le : vsum / ((n : ℝ) * η ^ 2) ≤ 1 / 2 :=
        le_trans (div_le_div_of_nonneg_right (hCv_le j) (by positivity)) hvar
      rw [Nat.cast_one, one_mul]
      nlinarith [(Nat.cast_nonneg (S (ψ j)).card : (0 : ℝ) ≤ _)]
    have hsum_eq : ∑ u ∈ S (ψ j), ∑ y : Fin n → Fin 2,
          (if u ∉ ({(C (ψ j)).dec y} : Finset _) then chanProb n (zChannel b) ((C (ψ j)).enc u) y else 0) =
        ∑ u ∈ S (ψ j), condErr (zChannel b) (C (ψ j)) u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold condErr; refine Finset.sum_congr rfl fun y _ => by
        by_cases h : (C (ψ j)).dec y = u
        · simp [h]
        · simp [h, Ne.symm h]; rfl
    rw [hsum_eq] at hlist
    have hS_div_M : (4 * ((n : ℝ) + 1))⁻¹ ≤ (M_n n R : ℝ)⁻¹ * ((1 / 4) * ((S (ψ j)).card : ℝ)) := by
      have hM_pos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
      have hcast : (M_n n R : ℝ) ≤ ((n : ℝ) + 1) * ((S (ψ j)).card : ℝ) := by exact_mod_cast hS_card (ψ j)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h1 : (M_n n R : ℝ)⁻¹ * ((1 / 4) * ((S (ψ j)).card : ℝ)) * (4 * ((n : ℝ) + 1)) =
          ((n : ℝ) + 1) * ((S (ψ j)).card : ℝ) / (M_n n R : ℝ) := by field_simp [hM_pos.ne']
      rw [h1, one_le_div hM_pos]; exact hcast
    have hPZn_lb : (8 * ((n : ℝ) + 1))⁻¹ * Real.exp (-(n : ℝ) * (E_rc b p R + ε / 4 + η)) ≤ P_Zn b n R := by
      have hexp_ge : Real.exp (-(n : ℝ) * (E_rc b p R + ε / 4 + η)) ≤ Real.exp (-(n : ℝ) * (D_P (wSeq (ψ j)) V (zChannel b) + η)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h1 : (4 * ((n : ℝ) + 1))⁻¹ * Real.exp (-(n : ℝ) * (E_rc b p R + ε / 4 + η)) ≤ 2 * P_Zn b n R := by
        calc (4 * ((n : ℝ) + 1))⁻¹ * Real.exp (-(n : ℝ) * (E_rc b p R + ε / 4 + η))
            ≤ ((M_n n R : ℝ)⁻¹ * ((1 / 4) * ((S (ψ j)).card : ℝ))) * Real.exp (-(n : ℝ) * (D_P (wSeq (ψ j)) V (zChannel b) + η)) :=
              mul_le_mul hS_div_M hexp_ge (Real.exp_pos _).le (by positivity)
          _ ≤ (M_n n R : ℝ)⁻¹ * ∑ u ∈ S (ψ j), condErr (zChannel b) (C (ψ j)) u := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hcoeff_ge (Real.exp_pos _).le) hlist)
                (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ ≤ 2 * P_Zn b n R := herr_S (ψ j)
      have hrew : (4 * ((n : ℝ) + 1))⁻¹ = 2 * (8 * ((n : ℝ) + 1))⁻¹ := by
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [this]; ring
      rw [hrew, mul_assoc] at h1; linarith
    have hlog := Real.log_le_log (by positivity) hPZn_lb
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hn_pos.le))
    have hrew : -(1 / (n : ℝ)) * (-Real.log (8 * ((n : ℝ) + 1)) + -(n : ℝ) * (E_rc b p R + ε / 4 + η)) =
        E_rc b p R + ε / 4 + η + Real.log (8 * ((n : ℝ) + 1)) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
    linarith
  have hlog_lim : Tendsto (fun j : ℕ => Real.log (8 * ((φ (ψ j) : ℝ) + 1)) / (φ (ψ j) : ℝ)) atTop (𝓝 0) := by
    have hlog_o : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hhi : Tendsto (fun n : ℕ => Real.log (8 * ((n : ℝ) + 1)) / (n : ℝ)) atTop (𝓝 0) := by
      have hcomp := hlog_o.comp (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop (by norm_num : (0 : ℝ) < 8))
      have hrat1 : Tendsto (fun n : ℕ => 8 * ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 8) := by
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).const_mul 8
        simp only [add_zero, mul_one] at h1
        refine h1.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        dsimp only [Function.comp_def]; field_simp [(Nat.cast_pos.mpr hn).ne']
      have hp := hcomp.mul hrat1; rw [zero_mul] at hp
      refine hp.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      dsimp only [Function.comp_def]; field_simp [(by positivity : 8 * ((n : ℝ) + 1) ≠ 0)]
    exact hhi.comp hφψ_top
  have hlim_rhs := (tendsto_const_nhds (x := E_rc b p R + ε / 4 + η)).add hlog_lim
  rw [add_zero] at hlim_rhs
  have hL_le := ge_of_tendsto hlim_rhs (hev_j.mono fun _ h => h.le)
  linarith [min_le_right (δ_r / 4) (ε / 4)]

/-! ### 4. Main Theorems of `main.tex` -/

/-- **Theorem 1 (Section II):** Under `0 < b < 1`, `0 < p ≤ pStar b`:
    1. `A_func b` is strictly concave on `(0, ∞)` (`A_func_strictConcaveOn_Ioi`).
    2. For `0 < ρ < 1` and `w ∈ [1/(2√2), 1/2]`, `E0 w ρ (bscChannel p) > E0 w ρ (zChannel b)`.
    3. For `0 < ρ ≤ 1`, the maximizer `wOpt b ρ` of `A_func b ρ` lies in `[1/(2√2), 1/2]`.
    4. Compound capacity is `C_Z b`: for `0 < R < C_Z b`, `E_rc b p R > 0` (positive exponent),
       and for `R > C_Z b`, `P_Zn b n R → 1` and `P_n b p n R → 1`.
    5. For all `0 < R < C_Z b`:
       `E_rc b p R = sSup {A_func b ρ - ρ * R | ρ ∈ [0, 1]} ≤ E_minus b p R ≤ E_plus b p R ≤ S_bound b p R`,
       with equality throughout for `tZ b ≤ R < C_Z b` (and also `= E_Z_minus b R = E_Z_plus b R`). -/
theorem theorem1_high_rate_compound_reliability {b p : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp_le : p ≤ pStar b) :
    StrictConcaveOn ℝ (Set.Ioi 0) (A_func b) ∧
    (∀ ρ w : ℝ, 0 < ρ → ρ < 1 → 1 / (2 * Real.sqrt 2) ≤ w → w ≤ 1 / 2 →
      E0 w ρ (zChannel b) < E0 w ρ (bscChannel p)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      1 / (2 * Real.sqrt 2) ≤ w_Z b ρ ∧ w_Z b ρ ≤ 1 / 2 ∧ E0 (w_Z b ρ) ρ (zChannel b) = A_func b ρ) ∧
    (∀ R : ℝ, C_Z b < R →
      Tendsto (fun n => P_Zn b n R) atTop (𝓝 1) ∧ Tendsto (fun n => P_n b p n R) atTop (𝓝 1)) ∧
    (∀ R : ℝ, 0 < R → R < C_Z b →
      0 < E_rc b p R ∧
      E_rc b p R = sSup {v : ℝ | ∃ ρ ∈ Set.Icc (0 : ℝ) 1, v = A_func b ρ - ρ * R} ∧
      E_rc b p R ≤ E_minus b p R ∧
      E_minus b p R ≤ E_plus b p R ∧
      E_plus b p R ≤ S_bound b p R ∧
      (tZ b ≤ R →
        E_rc b p R = E_minus b p R ∧
        E_minus b p R = E_plus b p R ∧
        E_plus b p R = S_bound b p R ∧
        E_minus b p R = E_Z_minus b R ∧
        E_plus b p R = E_Z_plus b R)) := by
  refine ⟨A_func_strictConcaveOn hb0 hb1,
    fun ρ w hρ0 hρ1 hw0 hw1 => E0_bsc_gt_zChannel hb0 hb1 hp0 hp_le hw0 hw1 hρ0 hρ1,
    fun ρ hρ0 hρ1 => ⟨(w_Z_mem_interval hb0 hb1 hρ0 hρ1).1, (w_Z_mem_interval hb0 hb1 hρ0 hρ1).2,
      by rw [E0_zChannel_at_w_Z hb0 hb1 hρ0, ← A_func_eq_A_closed hb0 hb1 hρ0]⟩,
    fun R hR => capacity_converse_above_CZ hb0 hb1 hp0 (le_of_lt (lt_of_le_of_lt hp_le (pStar_lt_half hb1))) hR,
    fun R hR0 hR_lt => ?_⟩
  have hErc_eq := E_rc_eq_max_A hb0 hb1 hp0 hp_le hR0
  have hErc_le := E_rc_le_E_minus hb0 hb1 hp0 hp_le hR0
  have hE_le_Eplus : E_minus b p R ≤ E_plus b p R := by
    unfold E_minus E_plus
    have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (P_n b p n R)) := by
      refine ⟨-Real.log b + R + Real.log 2, ?_⟩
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
      have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hn_pos.le))
      have hrew : -(1 / (n : ℝ)) * (-(Real.log 2 + (n : ℝ) * R) + (n : ℝ) * Real.log b) =
          -Real.log b + R + Real.log 2 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
      have hdiv : Real.log 2 / (n : ℝ) ≤ Real.log 2 := div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast hn)
      linarith
    have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (P_n b p n R)) := by
      refine ⟨0, ?_⟩
      simp only [Filter.eventually_map]
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hP_pos := P_n_pos (p := p) hn hb0 hb1 hR0
      have hP1 : P_n b p n R ≤ 1 := by
        have hp1 : p < 1 / 2 := lt_of_le_of_lt hp_le (pStar_lt_half hb1)
        let hC0 : DetCode n (M_n n R) := ⟨fun _ _ => 0, fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
        have hle := P_n_le_cleanerFamilyMaxErr hb0.le hb1 hp0.le hp1.le hC0
        refine le_trans hle ?_
        unfold cleanerFamilyMaxErr
        refine max_le ?_ ?_
        · refine csSup_le ⟨maxErr (zChannel b) hC0, b, ⟨hb0.le, le_refl _⟩, rfl⟩ ?_
          rintro _ ⟨c, hc, rfl⟩; unfold maxErr; refine csSup_le (Set.range_nonempty _) ?_
          rintro _ ⟨m, rfl⟩; unfold condErr
          calc _ ≤ ∑ y : Fin n → Fin 2, chanProb n (zChannel c) (hC0.enc m) y :=
                Finset.sum_le_sum fun _ _ => by
                  split_ifs
                  · exact le_refl _
                  · exact chanProb_nonneg_l (fun i y => by unfold zChannel; split_ifs <;> linarith [hc.1, hc.2]) _ _
            _ = 1 := chanProb_sum_one_l (fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [zChannel]) _
        · refine csSup_le ⟨maxErr (bscChannel p) hC0, p, ⟨hp0.le, le_refl _⟩, rfl⟩ ?_
          rintro _ ⟨v, hv, rfl⟩; unfold maxErr; refine csSup_le (Set.range_nonempty _) ?_
          rintro _ ⟨m, rfl⟩; unfold condErr
          calc _ ≤ ∑ y : Fin n → Fin 2, chanProb n (bscChannel v) (hC0.enc m) y :=
                Finset.sum_le_sum fun _ _ => by
                  split_ifs
                  · exact le_refl _
                  · exact chanProb_nonneg_l (fun i y => by unfold bscChannel; split_ifs <;> linarith [hv.1, hv.2]) _ _
            _ = 1 := chanProb_sum_one_l (fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [bscChannel]) _
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr (Nat.cast_nonneg n)))
        (Real.log_nonpos hP_pos.le hP1)
    exact Filter.liminf_le_limsup hbdd_le hbdd_ge
  have hEplus_le_S := E_plus_le_S_bound hb0 hb1 hp0 hp_le hR0
  have hErc_pos : 0 < E_rc b p R := by
    rw [hErc_eq]
    have hd0 := A_func_hasDerivWithinAt_zero hb0 hb1
    have hA0 := A_func_zero hb0 hb1
    have hlim : Tendsto (fun ρ => A_func b ρ / ρ) (𝓝[>] 0) (𝓝 (C_Z b)) := by
      have h := (hasDerivWithinAt_iff_tendsto_slope.mp hd0).mono_left
        (nhdsWithin_mono 0 fun ρ (hρ : ρ ∈ Set.Ioi 0) => ⟨hρ.le, ne_of_gt hρ⟩)
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      simp [slope_def_field, hA0]
    have hev := hlim.eventually (Ioi_mem_nhds hR_lt)
    obtain ⟨ρ, hρ_pos, hρ_le1, hgt⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ R < A_func b ρ / ρ := by
      have hmem := Filter.inter_mem hev (Ioo_mem_nhdsGT zero_lt_one)
      obtain ⟨ρ, hgt, h0, h1⟩ := Filter.nonempty_of_mem hmem
      exact ⟨ρ, h0, h1.le, hgt⟩
    have hval_pos : 0 < A_func b ρ - ρ * R := by rw [lt_div_iff₀ hρ_pos] at hgt; linarith
    have hbdd : BddAbove {v : ℝ | ∃ ρ' ∈ Set.Icc (0 : ℝ) 1, v = A_func b ρ' - ρ' * R} := by
      refine ⟨aParam b + 1, ?_⟩
      rintro _ ⟨ρ', hρ', rfl⟩
      have hA_le := A_func_le_tangent_one hb0 hb1 hρ'.1
      nlinarith [hρ'.1, hρ'.2, tZ_pos hb0 hb1]
    exact lt_of_lt_of_le hval_pos (le_csSup hbdd ⟨ρ, ⟨hρ_pos.le, hρ_le1⟩, rfl⟩)
  refine ⟨hErc_pos, hErc_eq, hErc_le, hE_le_Eplus, hEplus_le_S, fun hRtZ => ?_⟩
  have hS_le := S_bound_le_E_rc_of_ge_tZ hb0 hb1 hp0 hp_le hRtZ
  have hchain := pairwise_energy_chain hb0 hb1 hp0 hp_le hR0
  have hEZ_plus_le := E_Z_plus_le_E_rc_of_ge_tZ hb0 hb1 hp0 hp_le hRtZ
  have hEZ_le_EZplus : E_Z_minus b R ≤ E_Z_plus b R := by
    unfold E_Z_minus E_Z_plus
    have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (P_Zn b n R)) := by
      refine ⟨-Real.log b + R + Real.log 2, ?_⟩
      simp only [Filter.eventually_map]
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hMpos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (by have := M_n_ge_two hn hR0; omega)
      have hMn_le : (M_n n R : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
        unfold M_n
        have he1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R) := Real.one_le_exp (by positivity)
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp ((n : ℝ) * R))]
      have hlb : (2 * Real.exp ((n : ℝ) * R))⁻¹ * b ^ n ≤ P_Zn b n R :=
        le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hMpos hMn_le) (pow_nonneg hb0.le n))
          (P_Zn_lb hn hb0 hb1 hR0)
      have hlog := Real.log_le_log (by positivity) hlb
      rw [Real.log_mul (by positivity) (pow_pos hb0 n).ne', Real.log_inv,
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at hlog
      have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hn_pos.le))
      have hrew : -(1 / (n : ℝ)) * (-(Real.log 2 + (n : ℝ) * R) + (n : ℝ) * Real.log b) =
          -Real.log b + R + Real.log 2 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
      have hdiv : Real.log 2 / (n : ℝ) ≤ Real.log 2 := div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast hn)
      linarith
    have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (P_Zn b n R)) := by
      refine ⟨0, ?_⟩
      simp only [Filter.eventually_map]
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hP_pos : 0 < P_Zn b n R :=
        lt_of_lt_of_le (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))) (pow_pos hb0 n))
          (P_Zn_lb hn hb0 hb1 hR0)
      have hP1 : P_Zn b n R ≤ 1 := by
        unfold P_Zn
        let hC0 : DetCode n (M_n n R) := ⟨fun _ _ => 0, fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
        refine le_trans (csInf_le ⟨0, ?_⟩ ⟨hC0, rfl⟩) ?_
        · rintro _ ⟨C', rfl⟩; unfold avgErr
          refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
          split_ifs
          · exact chanProb_nonneg_l (fun i y => by unfold zChannel; split_ifs <;> linarith) _ _
          · exact le_refl 0
        unfold avgErr
        have hMpos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
        calc (M_n n R : ℝ)⁻¹ * ∑ m : Fin (M_n n R), condErr (zChannel b) hC0 m
            ≤ (M_n n R : ℝ)⁻¹ * ∑ _m : Fin (M_n n R), (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (inv_nonneg.mpr hMpos.le)
              unfold condErr
              calc _ ≤ ∑ y : Fin n → Fin 2, chanProb n (zChannel b) (fun _ => 0) y :=
                    Finset.sum_le_sum fun _ _ => by
                      split_ifs
                      · exact le_refl _
                      · exact chanProb_nonneg_l (fun i y => by unfold zChannel; split_ifs <;> linarith) _ _
                _ = 1 := chanProb_sum_one_l (fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [zChannel]) _
          _ = 1 := by simp [inv_mul_cancel₀ hMpos.ne']
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr (Nat.cast_nonneg n)))
        (Real.log_nonpos hP_pos.le hP1)
    exact Filter.liminf_le_limsup hbdd_le hbdd_ge
  refine ⟨by linarith, by linarith, by linarith, by linarith [hchain.2.1], by linarith [hchain.2.2.2]⟩

/-- **Theorem 2 (Section II):** Under `49/81 ≤ b < 1`, `0 < p ≤ pStar b`:
    1. Threshold ordering: `0 < rRate b < tB b < tZ b < C_Z b`.
    2. Full sub-capacity identity: for every `R ∈ (0, C_Z b)`:
       - `E_minus b p R = E_Z_minus b R` and `E_plus b p R = E_Z_plus b R`,
       - On `(0, rRate b]`, `E_minus b p R = F_minus R (zParam b)` and `E_plus b p R = F_plus R (zParam b) ≤ dParam b / 2 - R`,
       - On `[rRate b, tZ b]`, `E_minus b p R = E_plus b p R = aParam b - R`,
       - On `[tZ b, C_Z b)`, `E_minus b p R = E_plus b p R = E_rc b p R = S_bound b p R`.
    3. Exact sphere-packing equality set on `(0, C_Z b)`:
       - When `p = pStar b`: `E_plus b p R = S_bound b p R ↔ R = tB b ∨ tZ b ≤ R` (and same for `E_minus`),
       - When `p < pStar b`: `E_plus b p R = S_bound b p R ↔ tZ b ≤ R` (and same for `E_minus`).
    4. Strict low-rate gap: for `0 < R ≤ rRate b`, `0 < 0.12 * dParam b - R` and
       `0.12 * dParam b - R < S_bound b p R - E_plus b p R`. -/
theorem theorem2_low_rate_isolated_contact {b p : ℝ} (hb_lo : 49 / 81 ≤ b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp_le : p ≤ pStar b) :
    (0 < rRate b ∧ rRate b < tB b ∧ tB b < tZ b ∧ tZ b < C_Z b) ∧
    (∀ R : ℝ, 0 < R → R < C_Z b →
      E_minus b p R = E_Z_minus b R ∧ E_plus b p R = E_Z_plus b R) ∧
    (∀ R : ℝ, 0 < R → R ≤ rRate b →
      E_minus b p R = F_minus R (zParam b) ∧
      E_plus b p R = F_plus R (zParam b) ∧
      F_plus R (zParam b) ≤ dParam b / 2 - R ∧
      0 < 0.12 * dParam b - R ∧
      0.12 * dParam b - R < S_bound b p R - E_plus b p R) ∧
    (∀ R : ℝ, rRate b ≤ R → R ≤ tZ b →
      E_minus b p R = aParam b - R ∧ E_plus b p R = aParam b - R) ∧
    (∀ R : ℝ, 0 < R → R < C_Z b →
      (p = pStar b → (E_plus b p R = S_bound b p R ↔ R = tB b ∨ tZ b ≤ R) ∧
                     (E_minus b p R = S_bound b p R ↔ R = tB b ∨ tZ b ≤ R)) ∧
      (p < pStar b → (E_plus b p R = S_bound b p R ↔ tZ b ≤ R) ∧
                     (E_minus b p R = S_bound b p R ↔ tZ b ≤ R))) := by
  have hb0 : 0 < b := by linarith
  have hord_1 := rRate_lt_half_x_le_tB_lt_tZ hb_lo hb1
  have hr0 : 0 < rRate b := rRate_pos hb0 hb1
  have htZ_lt_CZ : tZ b < C_Z b := tZ_lt_CZ hb0 hb1
  have hthm1 := theorem1_high_rate_compound_reliability hb0 hb1 hp0 hp_le
  -- Helper: order-1 achievability gives aParam b - R ≤ E_minus b p R
  have haR_le_E : ∀ R : ℝ, 0 < R → aParam b - R ≤ E_minus b p R := fun R hR0 => by
    have hach := (achievability_A_sub_rho_R hb0 hb1 hp0 hp_le hR0 zero_lt_one (le_refl 1)).1
    rw [A_func_one hb0 hb1, one_mul] at hach; exact hach
  -- Helper: on [rRate b, tZ b], E_minus = E_plus = E_Z_minus = E_Z_plus = aParam b - R
  have hlin_seg : ∀ R : ℝ, rRate b ≤ R → R ≤ tZ b →
      E_minus b p R = aParam b - R ∧ E_plus b p R = aParam b - R ∧
      E_Z_minus b R = aParam b - R ∧ E_Z_plus b R = aParam b - R := by
    intro R hR_lo hR_hi
    have hR0 : 0 < R := lt_of_lt_of_le hr0 hR_lo
    have hR_lt_CZ : R < C_Z b := lt_of_le_of_lt hR_hi htZ_lt_CZ
    have h1 := haR_le_E R hR0
    have h2 := (hthm1.2.2.2.2 R hR0 hR_lt_CZ).2.2.2.1
    have hch := pairwise_energy_chain hb0 hb1 hp0 hp_le hR0
    have hEZ_plus_le : E_Z_plus b R ≤ aParam b - R := by
      rcases eq_or_lt_of_le hR_lo with rfl | hR_gt
      · exact le_trans (lemma1_reverse_pair_bound hb_lo hb1 hr0 (le_refl _)).2 (lemma2_krawtchouk_bound hb_lo hb1)
      · rcases eq_or_lt_of_le hR_hi with rfl | hR_lt
        · have hle := E_Z_plus_le_E_rc_of_ge_tZ hb0 hb1 hp0 hp_le (le_refl (tZ b))
          have hErc_tZ : E_rc b p (tZ b) ≤ aParam b - tZ b := by
            rw [E_rc_eq_max_A hb0 hb1 hp0 hp_le (tZ_pos hb0 hb1)]
            refine csSup_le ⟨A_func b 1 - 1 * tZ b, 1, ⟨zero_le_one, le_refl 1⟩, rfl⟩ ?_
            rintro _ ⟨ρ, hρ, rfl⟩
            linarith [A_func_le_tangent_one hb0 hb1 hρ.1]
          linarith
        · exact E_Z_plus_le_aParam_sub_of_linear_seg hb_lo hb1 hR_gt hR_lt
    have hEZ_le : E_Z_minus b R ≤ E_Z_plus b R := by
      unfold E_Z_minus E_Z_plus
      refine Filter.liminf_le_limsup ?_ ?_
      · refine ⟨-Real.log b + R + Real.log 2, ?_⟩
        simp only [Filter.eventually_map]
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hMpos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (by have := M_n_ge_two hn hR0; omega)
        have hMn_le : (M_n n R : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
          unfold M_n; have he1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * R) := Real.one_le_exp (by positivity)
          linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp ((n : ℝ) * R))]
        have hlb : (2 * Real.exp ((n : ℝ) * R))⁻¹ * b ^ n ≤ P_Zn b n R :=
          le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hMpos hMn_le) (pow_nonneg hb0.le n)) (P_Zn_lb hn hb0 hb1 hR0)
        have hlog := Real.log_le_log (by positivity) hlb
        rw [Real.log_mul (by positivity) (pow_pos hb0 n).ne', Real.log_inv,
          Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at hlog
        have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hn_pos.le))
        have hrew : -(1 / (n : ℝ)) * (-(Real.log 2 + (n : ℝ) * R) + (n : ℝ) * Real.log b) =
            -Real.log b + R + Real.log 2 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
        have hdiv : Real.log 2 / (n : ℝ) ≤ Real.log 2 := div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast hn)
        linarith
      · refine ⟨0, ?_⟩
        simp only [Filter.eventually_map]
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hP_pos : 0 < P_Zn b n R :=
          lt_of_lt_of_le (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))) (pow_pos hb0 n))
            (P_Zn_lb hn hb0 hb1 hR0)
        have hP1 : P_Zn b n R ≤ 1 := by
          unfold P_Zn
          let hC0 : DetCode n (M_n n R) := ⟨fun _ _ => 0, fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
          refine le_trans (csInf_le ⟨0, ?_⟩ ⟨hC0, rfl⟩) ?_
          · rintro _ ⟨C', rfl⟩; unfold avgErr
            refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
            split_ifs
            · exact chanProb_nonneg_l (fun i y => by unfold zChannel; split_ifs <;> linarith) _ _
            · exact le_refl 0
          unfold avgErr
          have hMpos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
          calc (M_n n R : ℝ)⁻¹ * ∑ m : Fin (M_n n R), condErr (zChannel b) hC0 m
              ≤ (M_n n R : ℝ)⁻¹ * ∑ _m : Fin (M_n n R), (1 : ℝ) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (inv_nonneg.mpr hMpos.le)
                unfold condErr
                calc _ ≤ ∑ y : Fin n → Fin 2, chanProb n (zChannel b) (fun _ => 0) y :=
                      Finset.sum_le_sum fun _ _ => by
                        split_ifs
                        · exact le_refl _
                        · exact chanProb_nonneg_l (fun i y => by unfold zChannel; split_ifs <;> linarith) _ _
                  _ = 1 := chanProb_sum_one_l (fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [zChannel]) _
            _ = 1 := by simp [inv_mul_cancel₀ hMpos.ne']
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr (Nat.cast_nonneg n)))
          (Real.log_nonpos hP_pos.le hP1)
    exact ⟨by linarith [hch.2.1, hch.2.2.2], by linarith [hch.2.1, hch.2.2.2],
      by linarith [hch.2.1, hch.2.2.2], by linarith [hch.2.1, hch.2.2.2]⟩
  -- Helper: on (0, rRate b], E_± = E_{Z,±} = F_± ≤ d/2 - R and strict gap > 0.12 d - R > 0
  have hlow_seg : ∀ R : ℝ, 0 < R → R ≤ rRate b →
      E_minus b p R = E_Z_minus b R ∧ E_plus b p R = E_Z_plus b R ∧
      E_minus b p R = F_minus R (zParam b) ∧ E_plus b p R = F_plus R (zParam b) ∧
      F_plus R (zParam b) ≤ dParam b / 2 - R ∧
      0 < 0.12 * dParam b - R ∧
      0.12 * dParam b - R < S_bound b p R - E_plus b p R := by
    intro R hR0 hR_le
    have hch := pairwise_energy_chain hb0 hb1 hp0 hp_le hR0
    have hrev := lemma1_reverse_pair_bound hb_lo hb1 hR0 hR_le
    have hFp_le := F_plus_le_half_d_sub_R hb0 hb1 hR0
    have hS_lo := S_bound_order_two_low_rate hb_lo hb1 hp0 hp_le hR0
    have hr_lt : rRate b < 0.207 * xParam b := rRate_lt_0207_x hb_lo hb1
    have hd_ge : 2 * xParam b ≤ dParam b := (dParam_bounds hb_lo hb1).1
    have hx0 := xParam_pos hb0 hb1
    have hEp_eq : E_plus b p R = F_plus R (zParam b) := by linarith [hch.2.2.1, hch.2.2.2, hrev.2]
    refine ⟨by linarith [hch.1, hch.2.1, hrev.1], by linarith [hch.2.2.1, hch.2.2.2, hrev.2],
      by linarith [hch.1, hch.2.1, hrev.1], hEp_eq, hFp_le, by nlinarith, by linarith⟩
  refine ⟨⟨hr0, by linarith [hord_1.1, hord_1.2.1], hord_1.2.2, htZ_lt_CZ⟩, ?_, ?_, ?_, ?_⟩
  · -- E_± = E_{Z,±} on (0, C_Z b)
    intro R hR0 hR_lt
    by_cases h1 : R ≤ rRate b
    · exact ⟨(hlow_seg R hR0 h1).1, (hlow_seg R hR0 h1).2.1⟩
    · by_cases h2 : R ≤ tZ b
      · have h := hlin_seg R (le_of_not_ge h1) h2
        exact ⟨by linarith, by linarith⟩
      · have h := (hthm1.2.2.2.2 R hR0 hR_lt).2.2.2.2.2 (le_of_not_ge h2)
        exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  · -- Low-rate characterization on (0, rRate b]
    intro R hR0 hR_le
    have h := hlow_seg R hR0 hR_le
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  · -- Straight-line segment on [rRate b, tZ b]
    intro R hR_lo hR_hi
    have h := hlin_seg R hR_lo hR_hi
    exact ⟨h.1, h.2.1⟩
  · -- Exact sphere-packing equality set on (0, C_Z b)
    intro R hR0 hR_lt
    have hEm_le_Ep := (hthm1.2.2.2.2 R hR0 hR_lt).2.2.2.1
    have hEp_le_S := (hthm1.2.2.2.2 R hR0 hR_lt).2.2.2.2.1
    constructor
    · -- Case p = pStar b
      intro hp_eq
      have hiff_plus : E_plus b p R = S_bound b p R ↔ R = tB b ∨ tZ b ≤ R := by
        constructor
        · intro heq
          by_contra hnot
          push_neg at hnot
          rcases hnot with ⟨hne_tB, hlt_tZ⟩
          by_cases hlow : R ≤ rRate b
          · have hgap := hlow_seg R hR0 hlow; linarith
          · have hlin := hlin_seg R (le_of_not_ge hlow) hlt_tZ.le
            have hstrict := (S_bound_contact_on_linear_seg hb0 hb1 hp0 hp_le hR0 hlt_tZ).2 (Or.inr hne_tB)
            linarith
        · rintro (rfl | hge_tZ)
          · have hlin := hlin_seg (tB b) (by linarith [hord_1.1, hord_1.2.1]) hord_1.2.2.le
            have hcon := (S_bound_contact_on_linear_seg hb0 hb1 hp0 hp_le (by linarith [hr0, hord_1.1, hord_1.2.1]) hord_1.2.2).1 hp_eq rfl
            linarith
          · exact (hthm1.2.2.2.2 R hR0 hR_lt).2.2.2.2.2 hge_tZ |>.2.2.1
      refine ⟨hiff_plus, ?_⟩
      constructor
      · intro heq; exact hiff_plus.mp (by linarith)
      · rintro (rfl | hge_tZ)
        · have hlin := hlin_seg (tB b) (by linarith [hord_1.1, hord_1.2.1]) hord_1.2.2.le
          have hcon := (S_bound_contact_on_linear_seg hb0 hb1 hp0 hp_le (by linarith [hr0, hord_1.1, hord_1.2.1]) hord_1.2.2).1 hp_eq rfl
          linarith
        · have h := (hthm1.2.2.2.2 R hR0 hR_lt).2.2.2.2.2 hge_tZ; linarith
    · -- Case p < pStar b
      intro hp_lt
      have hiff_plus : E_plus b p R = S_bound b p R ↔ tZ b ≤ R := by
        constructor
        · intro heq
          by_contra hlt_tZ; push_neg at hlt_tZ
          by_cases hlow : R ≤ rRate b
          · have hgap := hlow_seg R hR0 hlow; linarith
          · have hlin := hlin_seg R (le_of_not_ge hlow) hlt_tZ.le
            have hstrict := (S_bound_contact_on_linear_seg hb0 hb1 hp0 hp_le hR0 hlt_tZ).2 (Or.inl hp_lt)
            linarith
        · intro hge_tZ; exact (hthm1.2.2.2.2 R hR0 hR_lt).2.2.2.2.2 hge_tZ |>.2.2.1
      refine ⟨hiff_plus, ?_⟩
      constructor
      · intro heq; exact hiff_plus.mp (by linarith)
      · intro hge_tZ; have h := (hthm1.2.2.2.2 R hR0 hR_lt).2.2.2.2.2 hge_tZ; linarith

/-- **Maximal-Error Extension over the Cleaner Family (Section II & Section IV.C):**
    Under `0 < b < 1`, `0 < p ≤ pStar b`, `0 < R`:
    1. Every random-coding exponent `A_func b ρ - ρ * R` (`0 < ρ ≤ 1`, including `aParam b - R` at `ρ = 1`)
       is achieved for `cleanerFamilyMaxErr b p` (simultaneous maximal message error over
       `{Z_c : 0 ≤ c ≤ b} ∪ {B_v : 0 ≤ v ≤ p}`) by a sequence of deterministic constant-weight
       minimum-Hamming-distance codes `minDistCode (enc n)`.
    2. For any constant-weight code `enc` of size `2 * M`, expurgating the worst half yields a
       constant-weight subcode of size `M` with `cleanerFamilyMaxErr b p (minDistCode (enc ∘ ι)) ≤ 8 * F_z (zParam b) enc`. -/
theorem maximal_error_cleaner_family_extension {b p R : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp_le : p ≤ pStar b) (hR0 : 0 < R) :
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∃ (kSeq : ℕ → ℕ) (enc : ∀ n : ℕ, Fin (M_n n R) → (Fin n → Fin 2)),
        (∀ n m, hammingWeight (enc n m) = kSeq n) ∧
        A_func b ρ - ρ * R ≤
          Filter.liminf (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (cleanerFamilyMaxErr b p (minDistCode (enc n)))) atTop) ∧
    (∀ (n M : ℕ) [NeZero M] (k : ℕ) (enc : Fin (2 * M) → (Fin n → Fin 2)),
      (∀ m, hammingWeight (enc m) = k) →
      ∃ ι : Fin M → Fin (2 * M), StrictMono ι ∧
        (∀ m, hammingWeight ((enc ∘ ι) m) = k) ∧
        cleanerFamilyMaxErr b p (minDistCode (enc ∘ ι)) ≤ 8 * F_z (zParam b) enc) := by
  have hp1 : p < 1 / 2 := lt_of_le_of_lt hp_le (pStar_lt_half hb1)
  constructor
  · intro ρ hρ0 hρ1
    -- Direct from `achievability_A_sub_rho_R`!
    obtain ⟨_, kSeq, enc, hwt, hlim⟩ := achievability_A_sub_rho_R hb0 hb1 hp0 hp_le hR0 hρ0 hρ1
    refine ⟨kSeq, enc, hwt, ?_⟩
    simpa only [one_div] using hlim
  · -- Part 2: expurgation + pairwise energy bound
    intro n M _ k enc hwt
    obtain ⟨ι, hmono, hclean⟩ := expurgate_minDistCode hb0.le hb1 hp0.le hp1.le enc
    have : NeZero (2 * M) := ⟨by have := NeZero.ne M; omega⟩
    obtain ⟨hZ, hB⟩ := avgErr_le_two_F_z hb0 hb1 hp0 hp_le enc hwt
    exact ⟨ι, hmono, fun m => hwt (ι m), by linarith⟩

/-- **Section I Worked Example (`b = 16/25`, `p_* = 1/5`):**
    Verifies all exact parameter values and the disconnected sphere-packing equality set
    `{t_B} ∪ [t_Z, C_Z)` at `(b, p) = (16/25, 1/5)` and its erasure for `0 < p < 1/5`. -/
theorem section1_example_16_25 :
    (49 / 81 : ℝ) < 16 / 25 ∧
    pStar (16 / 25) = 1 / 5 ∧
    zParam (16 / 25) = 4 / 5 ∧
    xParam (16 / 25) = 1 / 9 ∧
    qParam (16 / 25) = 4 / 9 ∧
    tB (16 / 25) = Real.log 2 - h (1 / 3) ∧
    tZ (16 / 25) = Real.log 2 - (9 / 10) * h (4 / 9) ∧
    (0 < rRate (16 / 25) ∧ rRate (16 / 25) < tB (16 / 25) ∧ tB (16 / 25) < tZ (16 / 25) ∧ tZ (16 / 25) < C_Z (16 / 25)) ∧
    (∀ R : ℝ, 0 < R → R < C_Z (16 / 25) →
      (E_plus (16 / 25) (1 / 5) R = S_bound (16 / 25) (1 / 5) R ↔ R = tB (16 / 25) ∨ tZ (16 / 25) ≤ R)) ∧
    (∀ p : ℝ, 0 < p → p < 1 / 5 → ∀ R : ℝ, 0 < R → R < C_Z (16 / 25) →
      (E_plus (16 / 25) p R = S_bound (16 / 25) p R ↔ tZ (16 / 25) ≤ R)) := by
  have hc := example_16_25_constants
  have hthm2_eq := theorem2_low_rate_isolated_contact (b := 16 / 25) (p := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hc.2.1])
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2,
    hthm2_eq.1, fun R hR0 hR_lt => (hthm2_eq.2.2.2.2 R hR0 hR_lt).1 hc.2.1.symm |>.1,
    fun p hp0 hp_lt R hR0 hR_lt => ?_⟩
  have hthm2_lt := theorem2_low_rate_isolated_contact (b := 16 / 25) (p := p)
    (by norm_num) (by norm_num) hp0 (by rw [hc.2.1]; exact hp_lt.le)
  exact (hthm2_lt.2.2.2.2 R hR0 hR_lt).2 (by rw [hc.2.1]; exact hp_lt) |>.1

end InfoTheory.PaperProofs.CompoundBscZReliability
