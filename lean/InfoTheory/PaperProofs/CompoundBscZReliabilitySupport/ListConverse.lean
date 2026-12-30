import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.UniversalCoding
import Mathlib.Topology.Compactness.Compact

/-!
# Section IV.B: Constant-Weight List-Decoding Converse and Strong Capacity Converse

Formalizes Section IV.B of `main.tex`:
- Finite-sum product-channel mean and variance identities for additive log-likelihood ratios
- Chebyshev typicality and list-decoding packing bound on constant-weight subcodes (for any `L ≥ 1`)
- Continuity of `I_P(w, V)` and `D_P(w, V, W)` in `(w, V)`
- Compound sphere-packing converse: `E_plus b p R ≤ S_bound b p R` for `0 < R < C_Z b`
- Capacity converse above `C_Z b`: `Tendsto (fun n => P_Zn b n R) atTop (𝓝 1)` and
  `Tendsto (fun n => P_n b p n R) atTop (𝓝 1)` for `R > C_Z b`
-/

noncomputable section

namespace InfoTheory.PaperProofs.CompoundBscZReliability

open Real Finset Filter Topology

private lemma fin2_cases' (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-! ### Finite-Sum Mean and Variance on Product Channels -/

private lemma chanProb_sum_one {n : ℕ} {V : Fin 2 → Fin 2 → ℝ}
    (hV1 : ∀ i, ∑ y : Fin 2, V i y = 1) (x : Fin n → Fin 2) :
    ∑ y : Fin n → Fin 2, chanProb n V x y = 1 := by
  unfold chanProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => hV1 (x i)

private lemma chanProb_nonneg {n : ℕ} {V : Fin 2 → Fin 2 → ℝ}
    (hV0 : ∀ i y, 0 ≤ V i y) (x y : Fin n → Fin 2) :
    0 ≤ chanProb n V x y :=
  Finset.prod_nonneg fun i _ => hV0 (x i) (y i)

/-- Expected value of an additive functional `∑_i g i (y i)` under `chanProb n V x`. -/
private lemma chanProb_expect_sum {n : ℕ} {V : Fin 2 → Fin 2 → ℝ}
    (hV1 : ∀ i, ∑ y : Fin 2, V i y = 1) (x : Fin n → Fin 2) (g : Fin n → Fin 2 → ℝ) :
    ∑ y : Fin n → Fin 2, chanProb n V x y * (∑ i : Fin n, g i (y i)) =
      ∑ i : Fin n, ∑ b : Fin 2, V (x i) b * g i b := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- Split y : Fin n → Fin 2 into (y i, y on {j ≠ i})
  let Rest := {j : Fin n // j ≠ i} → Fin 2
  let eqv : (Fin n → Fin 2) ≃ Fin 2 × Rest :=
    { toFun := fun y => (y i, fun j => y j.1)
      invFun := fun ⟨b, r⟩ j => if h : j = i then b else r ⟨j, h⟩
      left_inv := fun y => by ext j; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
      right_inv := fun ⟨b, r⟩ => by
        ext1
        · simp
        · ext ⟨j, hj⟩; simp [hj] }
  rw [Fintype.sum_equiv eqv _ (fun p =>
      (V (x i) p.1 * ∏ j : {j : Fin n // j ≠ i}, V (x j.1) (p.2 j)) * g i p.1)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hrew : ∀ r : Rest,
        (V (x i) b * ∏ j : {j : Fin n // j ≠ i}, V (x j.1) (r j)) * g i b =
        (V (x i) b * g i b) * ∏ j : {j : Fin n // j ≠ i}, V (x j.1) (r j) := fun r => by ring
    simp_rw [hrew, ← Finset.mul_sum]
    have hrest : ∑ r : Rest, ∏ j : {j : Fin n // j ≠ i}, V (x j.1) (r j) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun j _ => hV1 (x j.1)
    rw [hrest, mul_one]
  · intro y
    dsimp only [eqv, Equiv.coe_fn_mk]
    congr 1
    unfold chanProb
    rw [← Finset.mul_prod_erase Finset.univ (fun j => V (x j) (y j)) (Finset.mem_univ i)]
    congr 1
    exact Finset.prod_subtype (Finset.univ.erase i) (fun j => by simp) (fun j => V (x j) (y j))

/-- Second moment of a centered additive functional `∑_i f i (y i)` (with zero mean per coordinate)
    equals the sum of coordinate second moments. -/
private lemma chanProb_expect_sq_centered {n : ℕ} {V : Fin 2 → Fin 2 → ℝ}
    (hV1 : ∀ i, ∑ y : Fin 2, V i y = 1) (x : Fin n → Fin 2) (f : Fin n → Fin 2 → ℝ)
    (hzero : ∀ i : Fin n, ∑ b : Fin 2, V (x i) b * f i b = 0) :
    ∑ y : Fin n → Fin 2, chanProb n V x y * (∑ i : Fin n, f i (y i)) ^ 2 =
      ∑ i : Fin n, ∑ b : Fin 2, V (x i) b * (f i b) ^ 2 := by
  have hsq : ∀ y : Fin n → Fin 2,
      (∑ i : Fin n, f i (y i)) ^ 2 =
      ∑ i : Fin n, (f i (y i)) ^ 2 +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), f i (y i) * f j (y j) := by
    intro y
    rw [sq, Finset.sum_mul]
    have h1 : ∀ i : Fin n, f i (y i) * ∑ j : Fin n, f j (y j) =
        (f i (y i)) ^ 2 + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), f i (y i) * f j (y j) := by
      intro i
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
      congr 1
      refine Finset.sum_congr (by ext j; simp [Finset.mem_erase]) fun _ _ => rfl
    simp_rw [h1, Finset.sum_add_distrib]
  simp_rw [hsq, mul_add, Finset.sum_add_distrib]
  rw [chanProb_expect_sum hV1 x (fun i b => (f i b) ^ 2)]
  suffices hcross : ∑ y : Fin n → Fin 2, chanProb n V x y *
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), f i (y i) * f j (y j) = 0 by
    linarith
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : j ≠ i := (Finset.mem_filter.mp hj).2
  -- Split y into (y i, y on {k ≠ i}) and factor out ∑ b, V (x i) b * f i b = 0
  let Rest := {k : Fin n // k ≠ i} → Fin 2
  let eqv : (Fin n → Fin 2) ≃ Fin 2 × Rest :=
    { toFun := fun y => (y i, fun k => y k.1)
      invFun := fun ⟨b, r⟩ k => if h : k = i then b else r ⟨k, h⟩
      left_inv := fun y => by ext k; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
      right_inv := fun ⟨b, r⟩ => by
        ext1
        · simp
        · ext ⟨k, hk⟩; simp [hk] }
  rw [Fintype.sum_equiv eqv _ (fun p =>
      (V (x i) p.1 * f i p.1) *
        ((∏ k : {k : Fin n // k ≠ i}, V (x k.1) (p.2 k)) * f j (p.2 ⟨j, hij⟩)))]
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, hzero i, zero_mul]
  · intro y
    dsimp only [eqv, Equiv.coe_fn_mk]
    have hprod : chanProb n V x y = V (x i) (y i) * ∏ k : {k : Fin n // k ≠ i}, V (x k.1) (y k.1) := by
      unfold chanProb
      rw [← Finset.mul_prod_erase Finset.univ (fun k => V (x k) (y k)) (Finset.mem_univ i)]
      congr 1
      exact Finset.prod_subtype (Finset.univ.erase i) (fun k => by simp) (fun k => V (x k) (y k))
    rw [hprod]; ring

/-- Chebyshev bound for an additive functional `S(y) = ∑_i g i (y i)` under `chanProb n V x`:
    `P(|S(y) - μ| > t) ≤ (∑_i E[(g i)^2]) / t^2`. -/
private lemma chanProb_chebyshev {n : ℕ} {V : Fin 2 → Fin 2 → ℝ}
    (hV0 : ∀ i y, 0 ≤ V i y) (hV1 : ∀ i, ∑ y : Fin 2, V i y = 1)
    (x : Fin n → Fin 2) (g : Fin n → Fin 2 → ℝ) {t : ℝ} (ht : 0 < t) :
    let μ := ∑ i : Fin n, ∑ b : Fin 2, V (x i) b * g i b
    ∑ y : Fin n → Fin 2,
      (if t < |∑ i : Fin n, g i (y i) - μ| then chanProb n V x y else 0) ≤
      (∑ i : Fin n, ∑ b : Fin 2, V (x i) b * (g i b) ^ 2) / t ^ 2 := by
  intro μ
  let m : Fin n → ℝ := fun i => ∑ b : Fin 2, V (x i) b * g i b
  let f : Fin n → Fin 2 → ℝ := fun i b => g i b - m i
  have hzero : ∀ i : Fin n, ∑ b : Fin 2, V (x i) b * f i b = 0 := by
    intro i
    dsimp only [f, m]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hV1 (x i), one_mul]
    ring
  have hvar_le : ∀ i : Fin n, ∑ b : Fin 2, V (x i) b * (f i b) ^ 2 ≤
      ∑ b : Fin 2, V (x i) b * (g i b) ^ 2 := by
    intro i
    have hexp : ∑ b : Fin 2, V (x i) b * (f i b) ^ 2 =
        (∑ b : Fin 2, V (x i) b * (g i b) ^ 2) - (m i) ^ 2 := by
      dsimp only [f]
      have h1 : ∀ b : Fin 2, V (x i) b * (g i b - m i) ^ 2 =
          V (x i) b * (g i b) ^ 2 - 2 * m i * (V (x i) b * g i b) + (m i) ^ 2 * V (x i) b := fun b => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hV1 (x i), mul_one]
      dsimp only [m]; ring
    linarith [sq_nonneg (m i)]
  have hdiff : ∀ y : Fin n → Fin 2, ∑ i : Fin n, g i (y i) - μ = ∑ i : Fin n, f i (y i) := by
    intro y
    dsimp only [f, μ, m]
    rw [Finset.sum_sub_distrib]
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  calc (∑ y : Fin n → Fin 2, if t < |∑ i : Fin n, g i (y i) - μ| then chanProb n V x y else 0) * t ^ 2
      = ∑ y : Fin n → Fin 2, if t < |∑ i : Fin n, g i (y i) - μ| then chanProb n V x y * t ^ 2 else 0 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    _ ≤ ∑ y : Fin n → Fin 2, chanProb n V x y * (∑ i : Fin n, f i (y i)) ^ 2 := by
        apply Finset.sum_le_sum; intro y _
        have hnn := chanProb_nonneg hV0 x y
        split_ifs with hgt
        · rw [hdiff y] at hgt
          have hsq : t ^ 2 ≤ (∑ i : Fin n, f i (y i)) ^ 2 := by
            rw [← sq_abs (∑ i : Fin n, f i (y i))]
            exact pow_le_pow_left₀ ht.le hgt.le 2
          exact mul_le_mul_of_nonneg_left hsq hnn
        · exact mul_nonneg hnn (sq_nonneg _)
    _ = ∑ i : Fin n, ∑ b : Fin 2, V (x i) b * (f i b) ^ 2 :=
        chanProb_expect_sq_centered hV1 x f hzero
    _ ≤ ∑ i : Fin n, ∑ b : Fin 2, V (x i) b * (g i b) ^ 2 :=
        Finset.sum_le_sum fun i _ => hvar_le i

/-! ### Constant-Weight Change-of-Measure List-Decoding Converse -/

/-- For any constant-weight subcode `S ⊆ Fin M` of weight `k` (so empirical input weight `w = k / n`),
    any channel `W` and auxiliary channel `V` supported on `W`, and any `η > 0`,
    the sum of conditional errors over `S` satisfies the non-asymptotic change-of-measure lower bound. -/
lemma constWeight_subcode_err_sum {n M k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    {W V : Fin 2 → Fin 2 → ℝ}
    (hW0 : ∀ i y, 0 ≤ W i y) (hV : SupportedOn V W)
    (C : DetCode n M) (S : Finset (Fin M)) (hS_ne : S.Nonempty)
    (hwt : ∀ m ∈ S, hammingWeight (C.enc m) = k)
    {η : ℝ} (hη : 0 < η) :
    let w := (k : ℝ) / (n : ℝ)
    let Q := outDist w V
    let v1 := ∑ i : Fin 2, inputProb w i *
      ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / Q y)) ^ 2
    let v2 := ∑ i : Fin 2, inputProb w i *
      ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / W i y)) ^ 2
    ((S.card : ℝ) * (1 - (v1 + v2) / ((n : ℝ) * η ^ 2)) -
      Real.exp ((n : ℝ) * (I_P w V + η))) *
      Real.exp (-(n : ℝ) * (D_P w V W + η)) ≤ ∑ m ∈ S, condErr W C m := by
  intro w Q v1 v2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw0 : 0 ≤ w := div_nonneg (Nat.cast_nonneg k) hn_pos.le
  have hw1 : w ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)
  have hQ0 : ∀ y, 0 ≤ Q y := outDist_nonneg hw0 hw1 hV.1
  have hQ1 : ∑ y : Fin 2, Q y = 1 := outDist_sum_one hV.2.1
  -- Log-likelihood coordinate functions g₁(i, y) = log(V i y / Q y) and g₂(i, y) = log(V i y / W i y)
  let g1 : Fin 2 → Fin 2 → ℝ := fun i y => if V i y = 0 then 0 else Real.log (V i y / Q y)
  let g2 : Fin 2 → Fin 2 → ℝ := fun i y => if V i y = 0 then 0 else Real.log (V i y / W i y)
  -- Helper: for any x with weight k, sum over coordinates equals n * (inputProb-weighted sum)
  have hwt_sum : ∀ (x : Fin n → Fin 2) (h : Fin 2 → ℝ), hammingWeight x = k →
      ∑ j : Fin n, h (x j) = (n : ℝ) * ∑ i : Fin 2, inputProb w i * h i := by
    intro x h hwx
    have hpart : Finset.univ = (Finset.univ.filter (fun j : Fin n => x j = 1)) ∪
        (Finset.univ.filter (fun j : Fin n => x j ≠ 1)) := by ext j; simp [em]
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => x j = 1))
        (Finset.univ.filter (fun j : Fin n => x j ≠ 1)) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2 h1
    rw [hpart, Finset.sum_union hdisj]
    have hs1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => x j = 1), h (x j) = (k : ℝ) * h 1 := by
      rw [← hwx]; unfold hammingWeight
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
    have hs0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => x j ≠ 1), h (x j) = ((n - k : ℕ) : ℝ) * h 0 := by
      have hcard : (Finset.univ.filter (fun j : Fin n => x j ≠ 1)).card = n - k := by
        have hs := Finset.card_union_of_disjoint hdisj
        rw [← hpart, Finset.card_univ, Fintype.card_fin] at hs
        unfold hammingWeight at hwx; omega
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : x j ≠ 1 := (Finset.mem_filter.mp hj).2
      have hx0 : x j = 0 := by
        rcases fin2_cases' (x j) with hxj | hxj
        · exact hxj
        · exact absurd hxj hne
      rw [hx0]
    rw [hs1, hs0, Fin.sum_univ_two]
    simp only [inputProb, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [Nat.cast_sub hk]
    dsimp only [w]
    field_simp [hn_pos.ne']; ring
  -- For any m ∈ S, define typical set T_m
  let T : Fin M → Finset (Fin n → Fin 2) := fun m =>
    Finset.univ.filter fun y =>
      0 < chanProb n V (C.enc m) y ∧
      ∑ j : Fin n, g1 (C.enc m j) (y j) ≤ (n : ℝ) * (I_P w V + η) ∧
      ∑ j : Fin n, g2 (C.enc m j) (y j) ≤ (n : ℝ) * (D_P w V W + η)
  -- Step 1: For each m ∈ S, V^n(T m | enc m) ≥ 1 - (v1 + v2) / (n η^2)
  have htyp : ∀ m ∈ S,
      1 - (v1 + v2) / ((n : ℝ) * η ^ 2) ≤ ∑ y ∈ T m, chanProb n V (C.enc m) y := by
    intro m hm
    set x := C.enc m
    have hwx : hammingWeight x = k := hwt m hm
    have hμ1 : ∑ j : Fin n, ∑ b : Fin 2, V (x j) b * g1 (x j) b = (n : ℝ) * I_P w V := by
      rw [hwt_sum x (fun i => ∑ b : Fin 2, V i b * g1 i b) hwx]
      congr 1; unfold I_P klDiv
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : inputProb w i = 0
      · simp [hi]
      · rw [if_neg hi]; congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases h0 : V i b = 0
        · simp [g1, h0]
        · simp [g1, Q, h0]
    have hμ2 : ∑ j : Fin n, ∑ b : Fin 2, V (x j) b * g2 (x j) b = (n : ℝ) * D_P w V W := by
      rw [hwt_sum x (fun i => ∑ b : Fin 2, V i b * g2 i b) hwx]
      congr 1; unfold D_P klDiv
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : inputProb w i = 0
      · simp [hi]
      · rw [if_neg hi]; congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [g2]; split_ifs <;> simp
    have hv1_eq : ∑ j : Fin n, ∑ b : Fin 2, V (x j) b * (g1 (x j) b) ^ 2 = (n : ℝ) * v1 := by
      rw [hwt_sum x (fun i => ∑ b : Fin 2, V i b * (g1 i b) ^ 2) hwx]
      congr 1; dsimp only [v1]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [g1]; split_ifs <;> simp
    have hv2_eq : ∑ j : Fin n, ∑ b : Fin 2, V (x j) b * (g2 (x j) b) ^ 2 = (n : ℝ) * v2 := by
      rw [hwt_sum x (fun i => ∑ b : Fin 2, V i b * (g2 i b) ^ 2) hwx]
      congr 1; dsimp only [v2]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [g2]; split_ifs <;> simp
    have hch1 := chanProb_chebyshev hV.1 hV.2.1 x (fun j b => g1 (x j) b) (mul_pos hn_pos hη)
    have hch2 := chanProb_chebyshev hV.1 hV.2.1 x (fun j b => g2 (x j) b) (mul_pos hn_pos hη)
    rw [hμ1, hv1_eq] at hch1
    rw [hμ2, hv2_eq] at hch2
    have hsimp1 : (n : ℝ) * v1 / ((n : ℝ) * η) ^ 2 = v1 / ((n : ℝ) * η ^ 2) := by
      field_simp [hn_pos.ne', hη.ne']
    have hsimp2 : (n : ℝ) * v2 / ((n : ℝ) * η) ^ 2 = v2 / ((n : ℝ) * η ^ 2) := by
      field_simp [hn_pos.ne', hη.ne']
    rw [hsimp1] at hch1; rw [hsimp2] at hch2
    -- Complement of T m has probability ≤ bad1 + bad2
    have hcomp : ∑ y ∈ (T m)ᶜ, chanProb n V x y ≤
        (∑ y : Fin n → Fin 2, if (n : ℝ) * η < |∑ j : Fin n, g1 (x j) (y j) - (n : ℝ) * I_P w V| then chanProb n V x y else 0) +
        (∑ y : Fin n → Fin 2, if (n : ℝ) * η < |∑ j : Fin n, g2 (x j) (y j) - (n : ℝ) * D_P w V W| then chanProb n V x y else 0) := by
      rw [← Finset.sum_add_distrib]
      have hrew : ∑ y ∈ (T m)ᶜ, chanProb n V x y =
          ∑ y : Fin n → Fin 2, if y ∈ (T m)ᶜ then chanProb n V x y else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hrew]
      apply Finset.sum_le_sum; intro y _
      have hnn := chanProb_nonneg hV.1 x y
      by_cases hy : y ∈ (T m)ᶜ
      · rw [if_pos hy]
        rcases eq_or_lt_of_le hnn with h0 | hpos
        · rw [← h0]; split_ifs <;> linarith
        · simp only [T, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hy
          rcases hy with hnp | h1 | h2
          · exact absurd hpos hnp
          · have hgt1 : (n : ℝ) * η < |∑ j : Fin n, g1 (x j) (y j) - (n : ℝ) * I_P w V| := by
              have : (n : ℝ) * η < ∑ j : Fin n, g1 (x j) (y j) - (n : ℝ) * I_P w V := by linarith
              exact lt_of_lt_of_le this (le_abs_self _)
            rw [if_pos hgt1]; split_ifs <;> linarith
          · have hgt2 : (n : ℝ) * η < |∑ j : Fin n, g2 (x j) (y j) - (n : ℝ) * D_P w V W| := by
              have : (n : ℝ) * η < ∑ j : Fin n, g2 (x j) (y j) - (n : ℝ) * D_P w V W := by linarith
              exact lt_of_lt_of_le this (le_abs_self _)
            rw [if_pos hgt2]; split_ifs <;> linarith
      · rw [if_neg hy]; split_ifs <;> linarith
    have htot := Finset.sum_add_sum_compl (T m) (fun y => chanProb n V x y)
    rw [chanProb_sum_one hV.2.1 x] at htot
    have hdiv_add : v1 / ((n : ℝ) * η ^ 2) + v2 / ((n : ℝ) * η ^ 2) = (v1 + v2) / ((n : ℝ) * η ^ 2) := by ring
    linarith
  -- Step 2: Pointwise likelihood bounds on T m
  have hQ_ge : ∀ m ∈ S, ∀ y ∈ T m,
      chanProb n V (C.enc m) y * Real.exp (-(n : ℝ) * (I_P w V + η)) ≤ ∏ j : Fin n, Q (y j) := by
    intro m hm y hy
    obtain ⟨hpos, hle1, _⟩ := (Finset.mem_filter.mp hy).2
    have hVpos : ∀ j : Fin n, 0 < V (C.enc m j) (y j) := by
      intro j
      have hne : V (C.enc m j) (y j) ≠ 0 := fun h =>
        hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ j) h)
      exact lt_of_le_of_ne (hV.1 _ _) (Ne.symm hne)
    have hQpos : ∀ j : Fin n, 0 < Q (y j) := by
      intro j
      have hwx := hwt m hm
      have hPi_pos : 0 < inputProb w (C.enc m j) := by
        unfold inputProb
        split_ifs with h0
        · -- C.enc m j = 0, so hammingWeight (C.enc m) < n, hence w < 1
          have hlt : hammingWeight (C.enc m) < n := by
            unfold hammingWeight
            have hsub : Finset.univ.filter (fun l : Fin n => C.enc m l = 1) ⊂ Finset.univ := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_univ _, fun heq => ?_⟩
              have hjmem : j ∈ Finset.univ.filter (fun l : Fin n => C.enc m l = 1) := by
                rw [heq]; exact Finset.mem_univ j
              have h1 := (Finset.mem_filter.mp hjmem).2
              rw [h0] at h1; exact zero_ne_one h1
            have := Finset.card_lt_card hsub
            simpa using this
          have hwn : w < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : k < n))
          linarith
        · -- C.enc m j = 1, so hammingWeight (C.enc m) ≥ 1, hence w > 0
          have h1 : C.enc m j = 1 := by rcases fin2_cases' (C.enc m j) with hxj | hxj <;> simp_all
          have hpos_k : 0 < k := by
            rw [← hwx]; unfold hammingWeight
            exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩⟩
          exact div_pos (Nat.cast_pos.mpr hpos_k) hn_pos
      dsimp only [Q, outDist]
      have hnn : ∀ i : Fin 2, 0 ≤ inputProb w i * V i (y j) := fun i =>
        mul_nonneg (by unfold inputProb; split_ifs <;> linarith) (hV.1 i (y j))
      have hge := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ (C.enc m j))
      linarith [mul_pos hPi_pos (hVpos j)]
    have hlog_eq : ∑ j : Fin n, g1 (C.enc m j) (y j) =
        Real.log (chanProb n V (C.enc m) y / ∏ j : Fin n, Q (y j)) := by
      unfold chanProb
      rw [← Finset.prod_div_distrib, Real.log_prod fun j _ => (div_pos (hVpos j) (hQpos j)).ne']
      refine Finset.sum_congr rfl fun j _ => by dsimp only [g1]; rw [if_neg (hVpos j).ne']
    have hQprod_pos : 0 < ∏ j : Fin n, Q (y j) := Finset.prod_pos fun j _ => hQpos j
    rw [hlog_eq] at hle1
    have hexp := Real.exp_le_exp.mpr hle1
    rw [Real.exp_log (div_pos hpos hQprod_pos)] at hexp
    rw [div_le_iff₀ hQprod_pos] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(n : ℝ) * (I_P w V + η))).le
    rw [mul_right_comm, ← Real.exp_add, show (n : ℝ) * (I_P w V + η) + -(n : ℝ) * (I_P w V + η) = 0 by ring,
      Real.exp_zero, one_mul] at hmul
    exact hmul
  have hW_ge : ∀ m ∈ S, ∀ y ∈ T m,
      chanProb n V (C.enc m) y * Real.exp (-(n : ℝ) * (D_P w V W + η)) ≤ chanProb n W (C.enc m) y := by
    intro m _ y hy
    obtain ⟨hpos, _, hle2⟩ := (Finset.mem_filter.mp hy).2
    have hVpos : ∀ j : Fin n, 0 < V (C.enc m j) (y j) := by
      intro j
      have hne : V (C.enc m j) (y j) ≠ 0 := fun h =>
        hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ j) h)
      exact lt_of_le_of_ne (hV.1 _ _) (Ne.symm hne)
    have hWpos : ∀ j : Fin n, 0 < W (C.enc m j) (y j) := fun j =>
      lt_of_le_of_ne (hW0 _ _) (fun h => (hVpos j).ne' (hV.2.2 _ _ h.symm))
    have hlog_eq : ∑ j : Fin n, g2 (C.enc m j) (y j) =
        Real.log (chanProb n V (C.enc m) y / chanProb n W (C.enc m) y) := by
      unfold chanProb
      rw [← Finset.prod_div_distrib, Real.log_prod fun j _ => (div_pos (hVpos j) (hWpos j)).ne']
      refine Finset.sum_congr rfl fun j _ => by dsimp only [g2]; rw [if_neg (hVpos j).ne']
    have hWprod_pos : 0 < chanProb n W (C.enc m) y := Finset.prod_pos fun j _ => hWpos j
    rw [hlog_eq] at hle2
    have hexp := Real.exp_le_exp.mpr hle2
    rw [Real.exp_log (div_pos hpos hWprod_pos)] at hexp
    rw [div_le_iff₀ hWprod_pos] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(n : ℝ) * (D_P w V W + η))).le
    rw [mul_right_comm, ← Real.exp_add, show (n : ℝ) * (D_P w V W + η) + -(n : ℝ) * (D_P w V W + η) = 0 by ring,
      Real.exp_zero, one_mul] at hmul
    exact hmul
  -- Step 3: Packing bound on correct decisions within T m
  have hpack : ∑ m ∈ S, ∑ y ∈ T m, (if C.dec y = m then chanProb n V (C.enc m) y else 0) ≤
      Real.exp ((n : ℝ) * (I_P w V + η)) := by
    have h1 : ∑ m ∈ S, ∑ y ∈ T m, (if C.dec y = m then chanProb n V (C.enc m) y * Real.exp (-(n : ℝ) * (I_P w V + η)) else 0) ≤ 1 := by
      calc ∑ m ∈ S, ∑ y ∈ T m, (if C.dec y = m then chanProb n V (C.enc m) y * Real.exp (-(n : ℝ) * (I_P w V + η)) else 0)
          ≤ ∑ m ∈ S, ∑ y ∈ T m, (if C.dec y = m then ∏ j : Fin n, Q (y j) else 0) :=
            Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun y hy => by
              split_ifs
              · exact hQ_ge m hm y hy
              · exact le_refl 0
        _ ≤ ∑ m ∈ S, ∑ y : Fin n → Fin 2, (if C.dec y = m then ∏ j : Fin n, Q (y j) else 0) :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_univ_sum_of_nonneg fun y => by
              split_ifs
              · exact Finset.prod_nonneg fun j _ => hQ0 (y j)
              · exact le_refl 0
        _ = ∑ y : Fin n → Fin 2, ∑ m ∈ S, (if C.dec y = m then ∏ j : Fin n, Q (y j) else 0) :=
            Finset.sum_comm
        _ ≤ ∑ y : Fin n → Fin 2, ∏ j : Fin n, Q (y j) := by
            apply Finset.sum_le_sum; intro y _
            by_cases hdec : C.dec y ∈ S
            · rw [Finset.sum_ite_eq S (C.dec y) (fun _ => ∏ j : Fin n, Q (y j)), if_pos hdec]
            · rw [Finset.sum_ite_eq S (C.dec y) (fun _ => ∏ j : Fin n, Q (y j)), if_neg hdec]
              exact Finset.prod_nonneg fun j _ => hQ0 (y j)
        _ = 1 := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => hQ1
    have hfac : ∑ m ∈ S, ∑ y ∈ T m, (if C.dec y = m then chanProb n V (C.enc m) y * Real.exp (-(n : ℝ) * (I_P w V + η)) else 0) =
        (∑ m ∈ S, ∑ y ∈ T m, if C.dec y = m then chanProb n V (C.enc m) y else 0) * Real.exp (-(n : ℝ) * (I_P w V + η)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hfac] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((n : ℝ) * (I_P w V + η))).le
    rw [mul_assoc, ← Real.exp_add, show -(n : ℝ) * (I_P w V + η) + (n : ℝ) * (I_P w V + η) = 0 by ring,
      Real.exp_zero, mul_one, one_mul] at hmul
    exact hmul
  -- Step 4: Lower bound ∑_{m ∈ S} condErr W C m
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
  have hM_pos : (0 : ℝ) < M := by
    have : S.card ≤ M := by
      calc S.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
        _ = M := by simp
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (Finset.card_pos.mpr hS_ne) this)
  have hsum_err :
      (S.card : ℝ) * (1 - (v1 + v2) / ((n : ℝ) * η ^ 2) - Real.exp ((n : ℝ) * (I_P w V + η)) / (S.card : ℝ)) *
        Real.exp (-(n : ℝ) * (D_P w V W + η)) ≤
      ∑ m ∈ S, condErr W C m := by
    have herr_V : (S.card : ℝ) * (1 - (v1 + v2) / ((n : ℝ) * η ^ 2)) - Real.exp ((n : ℝ) * (I_P w V + η)) ≤
        ∑ m ∈ S, ∑ y ∈ T m, (if C.dec y ≠ m then chanProb n V (C.enc m) y else 0) := by
      have hsplit : ∀ m ∈ S, ∑ y ∈ T m, chanProb n V (C.enc m) y =
          (∑ y ∈ T m, if C.dec y = m then chanProb n V (C.enc m) y else 0) +
          (∑ y ∈ T m, if C.dec y ≠ m then chanProb n V (C.enc m) y else 0) := by
        intro m _
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by by_cases h : C.dec y = m <;> simp [h]
      have htot_S : (S.card : ℝ) * (1 - (v1 + v2) / ((n : ℝ) * η ^ 2)) ≤
          ∑ m ∈ S, ∑ y ∈ T m, chanProb n V (C.enc m) y := by
        calc (S.card : ℝ) * (1 - (v1 + v2) / ((n : ℝ) * η ^ 2))
            = ∑ _m ∈ S, (1 - (v1 + v2) / ((n : ℝ) * η ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ m ∈ S, ∑ y ∈ T m, chanProb n V (C.enc m) y := Finset.sum_le_sum fun m hm => htyp m hm
      have hsum_split : ∑ m ∈ S, ∑ y ∈ T m, chanProb n V (C.enc m) y =
          (∑ m ∈ S, ∑ y ∈ T m, if C.dec y = m then chanProb n V (C.enc m) y else 0) +
          (∑ m ∈ S, ∑ y ∈ T m, if C.dec y ≠ m then chanProb n V (C.enc m) y else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m hm => hsplit m hm
      linarith
    have hmul_W : (∑ m ∈ S, ∑ y ∈ T m, (if C.dec y ≠ m then chanProb n V (C.enc m) y else 0)) *
        Real.exp (-(n : ℝ) * (D_P w V W + η)) ≤ ∑ m ∈ S, condErr W C m := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.sum_mul]
      unfold condErr
      calc ∑ y ∈ T m, (if C.dec y ≠ m then chanProb n V (C.enc m) y else 0) * Real.exp (-(n : ℝ) * (D_P w V W + η))
          ≤ ∑ y ∈ T m, (if C.dec y ≠ m then chanProb n W (C.enc m) y else 0) :=
            Finset.sum_le_sum fun y hy => by
              split_ifs
              · exact hW_ge m hm y hy
              · simp
        _ ≤ ∑ y : Fin n → Fin 2, (if C.dec y ≠ m then chanProb n W (C.enc m) y else 0) :=
            Finset.sum_le_univ_sum_of_nonneg fun y => by
              split_ifs
              · exact chanProb_nonneg hW0 _ _
              · exact le_refl 0
    have hlhs_eq : (S.card : ℝ) * (1 - (v1 + v2) / ((n : ℝ) * η ^ 2) -
          Real.exp ((n : ℝ) * (I_P w V + η)) / (S.card : ℝ)) =
        (S.card : ℝ) * (1 - (v1 + v2) / ((n : ℝ) * η ^ 2)) - Real.exp ((n : ℝ) * (I_P w V + η)) := by
      field_simp [hS_pos.ne']
    rw [hlhs_eq]
    exact le_trans (mul_le_mul_of_nonneg_right herr_V (Real.exp_pos _).le) hmul_W
  have hlhs_eq : (S.card : ℝ) * (1 - (v1 + v2) / ((n : ℝ) * η ^ 2) -
        Real.exp ((n : ℝ) * (I_P w V + η)) / (S.card : ℝ)) =
      (S.card : ℝ) * (1 - (v1 + v2) / ((n : ℝ) * η ^ 2)) - Real.exp ((n : ℝ) * (I_P w V + η)) := by
    field_simp [hS_pos.ne']
  rw [hlhs_eq] at hsum_err
  exact hsum_err

/-! ### Strong Capacity Converse Above `C_Z(b)` -/

set_option maxHeartbeats 400000 in
/-- For `R > C_Z b`, the Z-channel error probability `P_Zn b n R` (and hence `P_n b p n R`)
    converges to `1` as `n → ∞`. -/
theorem capacity_converse_above_CZ {b p R : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hR : C_Z b < R) :
    Tendsto (fun n : ℕ => P_Zn b n R) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => P_n b p n R) atTop (𝓝 1) := by
  have hR0 : 0 < R := lt_trans (by
    have := (tZ_lt_aParam_and_aParam_lt_CZ hb0 hb1).2
    have := (tZ_lt_aParam_and_aParam_lt_CZ hb0 hb1).1
    linarith [tZ_pos hb0 hb1]) hR
  set η := (R - C_Z b) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  have hZ0 : ∀ i y, 0 ≤ zChannel b i y := fun i y => by fin_cases i <;> fin_cases y <;> simp [zChannel] <;> linarith
  have hZ1 : ∀ i, ∑ y : Fin 2, zChannel b i y = 1 := fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [zChannel]
  have hZsupp : SupportedOn (zChannel b) (zChannel b) := ⟨hZ0, hZ1, fun _ _ h => h⟩
  -- For any n ≥ 1 and any code C : DetCode n (M_n n R), bound 1 - avgErr (zChannel b) C
  set B_b := max |Real.log b| |Real.log (1 / b)|
  have hcode_lb : ∀ (n : ℕ), 1 ≤ n → ∀ C : DetCode n (M_n n R),
      1 - (B_b ^ 2 + (Real.log (n : ℝ)) ^ 2) / ((n : ℝ) * η ^ 2) -
        ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * η) ≤ avgErr (zChannel b) C := by
    intro n hn C
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hM := M_n_ge_two hn hR0
    have hM_pos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (by omega)
    have hM_ge : Real.exp ((n : ℝ) * R) ≤ (M_n n R : ℝ) := Nat.le_ceil _
    -- Partition Fin (M_n n R) into weight classes S_k (k ∈ range (n + 1))
    let Sk : ℕ → Finset (Fin (M_n n R)) := fun k =>
      Finset.univ.filter (fun m => hammingWeight (C.enc m) = k)
    have hwt_le : ∀ m : Fin (M_n n R), hammingWeight (C.enc m) ≤ n := fun m => by
      unfold hammingWeight
      calc (Finset.univ.filter (fun j : Fin n => C.enc m j = 1)).card ≤ Finset.univ.card := Finset.card_filter_le _ _
        _ = n := by simp
    -- Bound each weight class k using constWeight_change_of_measure with V = zChannel b
    have hclass : ∀ k ∈ Finset.range (n + 1),
        (Sk k).card * (1 - (B_b ^ 2 + (Real.log (n : ℝ)) ^ 2) / ((n : ℝ) * η ^ 2)) -
          Real.exp ((n : ℝ) * (C_Z b + η)) ≤ ∑ m ∈ Sk k, condErr (zChannel b) C m := by
      intro k hk
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hne : (Sk k).Nonempty
      · set w := (k : ℝ) / (n : ℝ)
        have hw0 : 0 ≤ w := div_nonneg (Nat.cast_nonneg k) hn_pos.le
        have hw1 : w ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk_le)
        -- D_P w (zChannel b) (zChannel b) = 0, v2 = 0, I_P w (zChannel b) ≤ C_Z b, v1 ≤ B_b^2 + (log n)^2
        have hDP0 : D_P w (zChannel b) (zChannel b) = 0 := by
          unfold D_P klDiv
          refine Finset.sum_eq_zero fun i _ => ?_
          split_ifs with hi
          · rfl
          · rw [mul_eq_zero]; right
            refine Finset.sum_eq_zero fun y _ => ?_
            split_ifs with hy
            · rfl
            · rw [div_self hy, Real.log_one, mul_zero]
        have hIP_le : I_P w (zChannel b) ≤ C_Z b := by
          -- I_P w (zChannel b) = I_Z b w ≤ C_Z b
          have hI_eq : I_P w (zChannel b) = I_Z b w := by
            unfold I_P I_Z klDiv outDist
            rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
              Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [inputProb, zChannel, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_zero,
              add_zero, zero_add]
            -- Check boundary cases w = 0, w = 1, and interior 0 < w < 1
            rcases eq_or_lt_of_le hw0 with hwz | hw_pos
            · rw [← hwz]; simp [h]
            · rcases eq_or_lt_of_le hw1 with hwo | hw_lt1
              · rw [hwo]; simp [h]
              · rw [if_neg (by linarith : 1 - w ≠ 0), if_neg hw_pos.ne',
                  if_neg hb0.ne', if_neg (by linarith : 1 - b ≠ 0)]
                have h1wb : 0 < 1 - w + w * b := by nlinarith
                have hwb : 0 < w * (1 - b) := mul_pos hw_pos (by linarith)
                have h1mb : 0 < 1 - b := by linarith
                have hlog1 : Real.log (1 / (1 - w + w * b)) = -Real.log (1 - w + w * b) := by
                  rw [one_div, Real.log_inv]
                rw [h_eq, h_eq, hlog1,
                  Real.log_div hb0.ne' h1wb.ne',
                  Real.log_div h1mb.ne' hwb.ne', Real.log_mul hw_pos.ne' h1mb.ne']
                have hrew1 : 1 - (1 - b) * w = 1 - w + w * b := by ring
                rw [hrew1, Real.log_mul h1mb.ne' hw_pos.ne']; ring
          rw [hI_eq]
          unfold C_Z
          refine le_csSup ?_ ⟨w, ⟨hw0, hw1⟩, rfl⟩
          refine ⟨Real.log 2, ?_⟩
          rintro _ ⟨u, hu, rfl⟩
          unfold I_Z
          have h1 : Real.binEntropy ((1 - b) * u) ≤ Real.log 2 :=
            Real.binEntropy_le_log_two (p := (1 - b) * u)
          have h2 : 0 ≤ Real.binEntropy b := Real.binEntropy_nonneg hb0.le hb1.le
          have h3 : 0 ≤ u * Real.binEntropy b := mul_nonneg hu.1 h2
          unfold h; linarith
        have hv1_le : ∑ i : Fin 2, inputProb w i *
            ∑ y : Fin 2, (if zChannel b i y = 0 then 0 else
              zChannel b i y * (Real.log (zChannel b i y / outDist w (zChannel b) y)) ^ 2) ≤
            B_b ^ 2 + (Real.log (n : ℝ)) ^ 2 := by
          rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [inputProb, zChannel, Fin.isValue, ↓reduceIte, one_ne_zero, if_neg one_ne_zero,
            if_neg hb0.ne', if_neg (show 1 - b ≠ 0 by linarith), one_mul]
          -- Q(0) = 1 - w + w b ∈ [b, 1], Q(1) = w (1 - b)
          have hQ0_eq : outDist w (zChannel b) 0 = 1 - w + w * b := by
            unfold outDist; rw [Fin.sum_univ_two]; simp [inputProb, zChannel]
          have hQ1_eq : outDist w (zChannel b) 1 = w * (1 - b) := by
            unfold outDist; rw [Fin.sum_univ_two]; simp [inputProb, zChannel]
          rw [hQ0_eq, hQ1_eq]
          have hQ0_lo : b ≤ 1 - w + w * b := by nlinarith
          have hQ0_hi : 1 - w + w * b ≤ 1 := by nlinarith
          have hQ0_pos : 0 < 1 - w + w * b := lt_of_lt_of_le hb0 hQ0_lo
          have hlog00 : |Real.log (1 / (1 - w + w * b))| ≤ B_b := by
            have hnn : 0 ≤ Real.log (1 / (1 - w + w * b)) :=
              Real.log_nonneg ((one_le_div hQ0_pos).mpr hQ0_hi)
            rw [abs_of_nonneg hnn]
            have hle : Real.log (1 / (1 - w + w * b)) ≤ Real.log (1 / b) :=
              Real.log_le_log (div_pos one_pos hQ0_pos) (div_le_div_of_nonneg_left zero_le_one hb0 hQ0_lo)
            exact le_trans hle (le_trans (le_abs_self _) (le_max_right _ _))
          have hlog10 : |Real.log (b / (1 - w + w * b))| ≤ B_b := by
            have hnp : Real.log (b / (1 - w + w * b)) ≤ 0 :=
              Real.log_nonpos (div_pos hb0 hQ0_pos).le ((div_le_one hQ0_pos).mpr hQ0_lo)
            rw [abs_of_nonpos hnp]
            have hge : Real.log b ≤ Real.log (b / (1 - w + w * b)) :=
              Real.log_le_log hb0 (le_div_iff₀ hQ0_pos |>.mpr (by nlinarith))
            have h1 : -Real.log (b / (1 - w + w * b)) ≤ -Real.log b := by linarith
            exact le_trans h1 (le_trans (neg_le_abs _) (le_max_left _ _))
          have hsq00 : (Real.log (1 / (1 - w + w * b))) ^ 2 ≤ B_b ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlog00 2
          have hsq10 : (Real.log (b / (1 - w + w * b))) ^ 2 ≤ B_b ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlog10 2
          have hsq11 : w * ((1 - b) * (Real.log ((1 - b) / (w * (1 - b)))) ^ 2) ≤ (Real.log (n : ℝ)) ^ 2 := by
            rcases eq_or_lt_of_le hw0 with hwz | hw_pos
            · rw [← hwz, zero_mul]; exact sq_nonneg _
            · have hk1 : 1 ≤ k := by
                by_contra h0; push_neg at h0
                have hk0 : k = 0 := by omega
                dsimp only [w] at hw_pos; rw [hk0, Nat.cast_zero, zero_div] at hw_pos; linarith
              have hdiv : (1 - b) / (w * (1 - b)) = w⁻¹ := by
                field_simp [hw_pos.ne', (show 1 - b ≠ 0 by linarith)]
              rw [hdiv]
              have hinv_le : w⁻¹ ≤ (n : ℝ) := by
                dsimp only [w]; rw [inv_div]; exact div_le_self hn_pos.le (by exact_mod_cast hk1)
              have hinv_ge : 1 ≤ w⁻¹ := one_le_inv₀ hw_pos |>.mpr hw1
              have hlog_le : Real.log (w⁻¹) ≤ Real.log (n : ℝ) := Real.log_le_log (inv_pos.mpr hw_pos) hinv_le
              have hlog_nn : 0 ≤ Real.log (w⁻¹) := Real.log_nonneg hinv_ge
              have hsq_le : (Real.log (w⁻¹)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
                pow_le_pow_left₀ hlog_nn hlog_le 2
              have hw1b : w * (1 - b) ≤ 1 := by nlinarith
              nlinarith [sq_nonneg (Real.log (n : ℝ))]
          nlinarith [sq_nonneg B_b]
        -- Apply constWeight_subcode_err_sum with V = zChannel b (note D_P = 0 and v2 = 0, and we drop the D_P factor via W = V)
        -- Even cleaner: for V = W = zChannel b, g2 = 0 so we don't even need the exp(-n η) factor!
        -- Wait: constWeight_subcode_err_sum has exp(-n (0 + η)), which is < 1! For capacity converse we need factor 1, not exp(-n η)!
        -- Let's apply the exact 1-line packing + Chebyshev bound directly with V = W = zChannel b (no change of measure needed!):
        have hv2_zero : ∑ i : Fin 2, inputProb w i *
            ∑ y : Fin 2, (if zChannel b i y = 0 then 0 else zChannel b i y * (Real.log (zChannel b i y / zChannel b i y)) ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [mul_eq_zero]; right
          refine Finset.sum_eq_zero fun y _ => ?_
          split_ifs with h0
          · rfl
          · rw [div_self h0, Real.log_one, zero_pow (by norm_num), mul_zero]
        -- Direct Chebyshev + packing on Sk k for W = zChannel b (gives exact factor 1!)
        let Q := outDist w (zChannel b)
        have hQ0 : ∀ y, 0 ≤ Q y := outDist_nonneg hw0 hw1 hZ0
        have hQ1 : ∑ y : Fin 2, Q y = 1 := outDist_sum_one hZ1
        let g1 : Fin 2 → Fin 2 → ℝ := fun i y => if zChannel b i y = 0 then 0 else Real.log (zChannel b i y / Q y)
        let T : Fin (M_n n R) → Finset (Fin n → Fin 2) := fun m =>
          Finset.univ.filter fun y =>
            0 < chanProb n (zChannel b) (C.enc m) y ∧
            ∑ j : Fin n, g1 (C.enc m j) (y j) ≤ (n : ℝ) * (I_P w (zChannel b) + η)
        have hwt_sum : ∀ (x : Fin n → Fin 2) (f : Fin 2 → ℝ), hammingWeight x = k →
            ∑ j : Fin n, f (x j) = (n : ℝ) * ∑ i : Fin 2, inputProb w i * f i := by
          intro x f hwx
          have hpart : Finset.univ = (Finset.univ.filter (fun j : Fin n => x j = 1)) ∪
              (Finset.univ.filter (fun j : Fin n => x j ≠ 1)) := by ext j; simp [em]
          have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => x j = 1))
              (Finset.univ.filter (fun j : Fin n => x j ≠ 1)) := by
            rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2 h1
          rw [hpart, Finset.sum_union hdisj]
          have hs1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => x j = 1), f (x j) = (k : ℝ) * f 1 := by
            rw [← hwx]; unfold hammingWeight; rw [← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
          have hs0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => x j ≠ 1), f (x j) = ((n - k : ℕ) : ℝ) * f 0 := by
            have hcard : (Finset.univ.filter (fun j : Fin n => x j ≠ 1)).card = n - k := by
              have hs := Finset.card_union_of_disjoint hdisj
              rw [← hpart, Finset.card_univ, Fintype.card_fin] at hs; unfold hammingWeight at hwx; omega
            rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : x j ≠ 1 := (Finset.mem_filter.mp hj).2
            have hx0 : x j = 0 := by
              rcases fin2_cases' (x j) with hxj | hxj
              · exact hxj
              · exact absurd hxj hne
            rw [hx0]
          rw [hs1, hs0, Fin.sum_univ_two]
          simp only [inputProb, Fin.isValue, ↓reduceIte, one_ne_zero]
          rw [Nat.cast_sub hk_le]; dsimp only [w]; field_simp [hn_pos.ne']; ring
        have htyp : ∀ m ∈ Sk k,
            1 - (B_b ^ 2 + (Real.log (n : ℝ)) ^ 2) / ((n : ℝ) * η ^ 2) ≤
            ∑ y ∈ T m, chanProb n (zChannel b) (C.enc m) y := by
          intro m hm
          have hwx : hammingWeight (C.enc m) = k := (Finset.mem_filter.mp hm).2
          have hμ1 : ∑ j : Fin n, ∑ y1 : Fin 2, zChannel b (C.enc m j) y1 * g1 (C.enc m j) y1 =
              (n : ℝ) * I_P w (zChannel b) := by
            rw [hwt_sum _ (fun i => ∑ y1 : Fin 2, zChannel b i y1 * g1 i y1) hwx]
            congr 1; unfold I_P klDiv
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : inputProb w i = 0
            · simp [hi]
            · rw [if_neg hi]; congr 1; refine Finset.sum_congr rfl fun y1 _ => by
                by_cases h0 : zChannel b i y1 = 0 <;> simp [g1, Q, h0]
          have hv1_eq : ∑ j : Fin n, ∑ y1 : Fin 2, zChannel b (C.enc m j) y1 * (g1 (C.enc m j) y1) ^ 2 ≤
              (n : ℝ) * (B_b ^ 2 + (Real.log (n : ℝ)) ^ 2) := by
            rw [hwt_sum _ (fun i => ∑ y1 : Fin 2, zChannel b i y1 * (g1 i y1) ^ 2) hwx]
            refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
            refine le_trans (le_of_eq ?_) hv1_le
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; refine Finset.sum_congr rfl fun y1 _ => by
              by_cases h0 : zChannel b i y1 = 0 <;> simp [g1, Q, h0]
          have hch := chanProb_chebyshev hZ0 hZ1 (C.enc m) (fun j y1 => g1 (C.enc m j) y1) (mul_pos hn_pos hη)
          rw [hμ1] at hch
          have hch' : ∑ y : Fin n → Fin 2, (if (n : ℝ) * η < |∑ j : Fin n, g1 (C.enc m j) (y j) - (n : ℝ) * I_P w (zChannel b)| then
              chanProb n (zChannel b) (C.enc m) y else 0) ≤ (B_b ^ 2 + (Real.log (n : ℝ)) ^ 2) / ((n : ℝ) * η ^ 2) := by
            refine le_trans hch ?_
            have h1 := div_le_div_of_nonneg_right hv1_eq (sq_nonneg ((n : ℝ) * η))
            have hsimp : (n : ℝ) * (B_b ^ 2 + (Real.log (n : ℝ)) ^ 2) / ((n : ℝ) * η) ^ 2 =
                (B_b ^ 2 + (Real.log (n : ℝ)) ^ 2) / ((n : ℝ) * η ^ 2) := by field_simp [hn_pos.ne', hη.ne']
            linarith
          have hcomp : ∑ y ∈ (T m)ᶜ, chanProb n (zChannel b) (C.enc m) y ≤
              ∑ y : Fin n → Fin 2, (if (n : ℝ) * η < |∑ j : Fin n, g1 (C.enc m j) (y j) - (n : ℝ) * I_P w (zChannel b)| then
                chanProb n (zChannel b) (C.enc m) y else 0) := by
            have hrew : ∑ y ∈ (T m)ᶜ, chanProb n (zChannel b) (C.enc m) y =
                ∑ y : Fin n → Fin 2, if y ∈ (T m)ᶜ then chanProb n (zChannel b) (C.enc m) y else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
            rw [hrew]; apply Finset.sum_le_sum; intro y _
            have hnn := chanProb_nonneg hZ0 (C.enc m) y
            by_cases hy : y ∈ (T m)ᶜ
            · rw [if_pos hy]
              rcases eq_or_lt_of_le hnn with h0 | hpos
              · rw [← h0]; split_ifs <;> linarith
              · simp only [T, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hy
                rcases hy with hnp | h1
                · exact absurd hpos hnp
                · rw [if_pos (lt_of_lt_of_le (by linarith) (le_abs_self _))]
            · rw [if_neg hy]; split_ifs <;> linarith
          have htot := Finset.sum_add_sum_compl (T m) (fun y => chanProb n (zChannel b) (C.enc m) y)
          rw [chanProb_sum_one hZ1 (C.enc m)] at htot
          linarith
        have hpack : ∑ m ∈ Sk k, ∑ y ∈ T m, (if C.dec y = m then chanProb n (zChannel b) (C.enc m) y else 0) ≤
            Real.exp ((n : ℝ) * (C_Z b + η)) := by
          have hQ_ge : ∀ m ∈ Sk k, ∀ y ∈ T m,
              chanProb n (zChannel b) (C.enc m) y * Real.exp (-(n : ℝ) * (I_P w (zChannel b) + η)) ≤ ∏ j : Fin n, Q (y j) := by
            intro m hm y hy
            obtain ⟨hpos, hle1⟩ := (Finset.mem_filter.mp hy).2
            have hVpos : ∀ j : Fin n, 0 < zChannel b (C.enc m j) (y j) := fun j =>
              lt_of_le_of_ne (hZ0 _ _) (Ne.symm fun h => hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ j) h))
            have hQpos : ∀ j : Fin n, 0 < Q (y j) := by
              intro j
              have hwx : hammingWeight (C.enc m) = k := (Finset.mem_filter.mp hm).2
              have hPi_pos : 0 < inputProb w (C.enc m j) := by
                unfold inputProb; split_ifs with h0
                · have hlt : hammingWeight (C.enc m) < n := by
                    unfold hammingWeight
                    have hsub : Finset.univ.filter (fun l : Fin n => C.enc m l = 1) ⊂ Finset.univ := by
                      rw [Finset.ssubset_iff_subset_ne]
                      refine ⟨Finset.subset_univ _, fun heq => ?_⟩
                      have hjmem : j ∈ Finset.univ.filter (fun l : Fin n => C.enc m l = 1) := by rw [heq]; exact Finset.mem_univ j
                      have h1 := (Finset.mem_filter.mp hjmem).2; rw [h0] at h1; exact zero_ne_one h1
                    simpa using Finset.card_lt_card hsub
                  have hwn : w < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : k < n))
                  linarith
                · have h1 : C.enc m j = 1 := by
                    rcases fin2_cases' (C.enc m j) with hxj | hxj
                    · exact absurd hxj h0
                    · exact hxj
                  have hpos_k : 0 < k := by
                    rw [← hwx]; unfold hammingWeight
                    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩⟩
                  exact div_pos (Nat.cast_pos.mpr hpos_k) hn_pos
              dsimp only [Q, outDist]
              have hnn : ∀ i : Fin 2, 0 ≤ inputProb w i * zChannel b i (y j) := fun i =>
                mul_nonneg (by unfold inputProb; split_ifs <;> linarith) (hZ0 i (y j))
              linarith [Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ (C.enc m j)), mul_pos hPi_pos (hVpos j)]
            have hlog_eq : ∑ j : Fin n, g1 (C.enc m j) (y j) =
                Real.log (chanProb n (zChannel b) (C.enc m) y / ∏ j : Fin n, Q (y j)) := by
              unfold chanProb
              rw [← Finset.prod_div_distrib, Real.log_prod fun j _ => (div_pos (hVpos j) (hQpos j)).ne']
              refine Finset.sum_congr rfl fun j _ => by dsimp only [g1]; rw [if_neg (hVpos j).ne']
            have hQprod_pos : 0 < ∏ j : Fin n, Q (y j) := Finset.prod_pos fun j _ => hQpos j
            rw [hlog_eq] at hle1
            have hexp := Real.exp_le_exp.mpr hle1
            rw [Real.exp_log (div_pos hpos hQprod_pos), div_le_iff₀ hQprod_pos] at hexp
            have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(n : ℝ) * (I_P w (zChannel b) + η))).le
            rw [mul_right_comm, ← Real.exp_add, show (n : ℝ) * (I_P w (zChannel b) + η) + -(n : ℝ) * (I_P w (zChannel b) + η) = 0 by ring,
              Real.exp_zero, one_mul] at hmul
            exact hmul
          have h1 : (∑ m ∈ Sk k, ∑ y ∈ T m, if C.dec y = m then chanProb n (zChannel b) (C.enc m) y else 0) *
              Real.exp (-(n : ℝ) * (I_P w (zChannel b) + η)) ≤ 1 := by
            calc (∑ m ∈ Sk k, ∑ y ∈ T m, if C.dec y = m then chanProb n (zChannel b) (C.enc m) y else 0) *
                    Real.exp (-(n : ℝ) * (I_P w (zChannel b) + η))
                = ∑ m ∈ Sk k, ∑ y ∈ T m, if C.dec y = m then
                    chanProb n (zChannel b) (C.enc m) y * Real.exp (-(n : ℝ) * (I_P w (zChannel b) + η)) else 0 := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => ?_
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
              _ ≤ ∑ m ∈ Sk k, ∑ y ∈ T m, if C.dec y = m then ∏ j : Fin n, Q (y j) else 0 :=
                  Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun y hy => by
                    split_ifs
                    · exact hQ_ge m hm y hy
                    · exact le_refl 0
              _ ≤ ∑ m ∈ Sk k, ∑ y : Fin n → Fin 2, if C.dec y = m then ∏ j : Fin n, Q (y j) else 0 :=
                  Finset.sum_le_sum fun m _ => Finset.sum_le_univ_sum_of_nonneg fun y => by
                    split_ifs
                    · exact Finset.prod_nonneg fun j _ => hQ0 (y j)
                    · exact le_refl 0
              _ = ∑ y : Fin n → Fin 2, ∑ m ∈ Sk k, if C.dec y = m then ∏ j : Fin n, Q (y j) else 0 := Finset.sum_comm
              _ ≤ ∑ y : Fin n → Fin 2, ∏ j : Fin n, Q (y j) := by
                  apply Finset.sum_le_sum; intro y _
                  by_cases hdec : C.dec y ∈ Sk k
                  · rw [Finset.sum_ite_eq (Sk k) (C.dec y) (fun _ => ∏ j : Fin n, Q (y j)), if_pos hdec]
                  · rw [Finset.sum_ite_eq (Sk k) (C.dec y) (fun _ => ∏ j : Fin n, Q (y j)), if_neg hdec]
                    exact Finset.prod_nonneg fun j _ => hQ0 (y j)
              _ = 1 := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => hQ1
          have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((n : ℝ) * (I_P w (zChannel b) + η))).le
          rw [mul_assoc, ← Real.exp_add, show -(n : ℝ) * (I_P w (zChannel b) + η) + (n : ℝ) * (I_P w (zChannel b) + η) = 0 by ring,
            Real.exp_zero, mul_one, one_mul] at hmul
          exact le_trans hmul (Real.exp_le_exp.mpr (by nlinarith))
        -- Combine htyp and hpack
        have htot_S : ((Sk k).card : ℝ) * (1 - (B_b ^ 2 + (Real.log (n : ℝ)) ^ 2) / ((n : ℝ) * η ^ 2)) ≤
            ∑ m ∈ Sk k, ∑ y ∈ T m, chanProb n (zChannel b) (C.enc m) y := by
          calc ((Sk k).card : ℝ) * (1 - (B_b ^ 2 + (Real.log (n : ℝ)) ^ 2) / ((n : ℝ) * η ^ 2))
              = ∑ _m ∈ Sk k, (1 - (B_b ^ 2 + (Real.log (n : ℝ)) ^ 2) / ((n : ℝ) * η ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ m ∈ Sk k, ∑ y ∈ T m, chanProb n (zChannel b) (C.enc m) y := Finset.sum_le_sum fun m hm => htyp m hm
        have hsum_split : ∑ m ∈ Sk k, ∑ y ∈ T m, chanProb n (zChannel b) (C.enc m) y =
            (∑ m ∈ Sk k, ∑ y ∈ T m, if C.dec y = m then chanProb n (zChannel b) (C.enc m) y else 0) +
            (∑ m ∈ Sk k, ∑ y ∈ T m, if C.dec y ≠ m then chanProb n (zChannel b) (C.enc m) y else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by by_cases h : C.dec y = m <;> simp [h]
        have herr_le : ∑ m ∈ Sk k, ∑ y ∈ T m, (if C.dec y ≠ m then chanProb n (zChannel b) (C.enc m) y else 0) ≤
            ∑ m ∈ Sk k, condErr (zChannel b) C m :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_univ_sum_of_nonneg fun y => by
            split_ifs
            · exact chanProb_nonneg hZ0 _ _
            · exact le_refl 0
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty, Nat.cast_zero, zero_mul, zero_sub, Finset.sum_empty]
        linarith [Real.exp_pos ((n : ℝ) * (C_Z b + η))]
    -- Sum hclass over k ∈ range (n + 1) and divide by M_n n R
    have hsum_all := Finset.sum_le_sum fun k hk => hclass k hk
    have hcard_sum : ∑ k ∈ Finset.range (n + 1), ((Sk k).card : ℝ) = (M_n n R : ℝ) := by
      have hnat : ∑ k ∈ Finset.range (n + 1), (Sk k).card = M_n n R := by
        rw [← Finset.card_biUnion]
        · have huniv : Finset.biUnion (Finset.range (n + 1)) Sk = Finset.univ := by
            ext m; simp [Sk, hwt_le m]
          rw [huniv, Finset.card_univ, Fintype.card_fin]
        · intro k₁ _ k₂ _ hne; dsimp only [Function.onFun, Sk]; rw [Finset.disjoint_filter]; intro m _ h1 h2; exact hne (h1.symm.trans h2)
      exact_mod_cast hnat
    have herr_sum : ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Sk k, condErr (zChannel b) C m =
        ∑ m : Fin (M_n n R), condErr (zChannel b) C m :=
      Finset.sum_fiberwise_of_maps_to (g := fun m => hammingWeight (C.enc m))
        (t := Finset.range (n + 1)) (fun m _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hwt_le m)))
        (fun m => condErr (zChannel b) C m)
    rw [herr_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hcard_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_all
    have hdiv := mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.mpr hM_pos.le)
    unfold avgErr
    have hexp_ratio : (M_n n R : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * Real.exp ((n : ℝ) * (C_Z b + η))) ≤
        ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * η) := by
      have h1 : (M_n n R : ℝ)⁻¹ ≤ Real.exp (-(n : ℝ) * R) := by
        rw [neg_mul, Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) hM_ge
      calc (M_n n R : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * Real.exp ((n : ℝ) * (C_Z b + η)))
          ≤ Real.exp (-(n : ℝ) * R) * (((n : ℝ) + 1) * Real.exp ((n : ℝ) * (C_Z b + η))) := by
            push_cast; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((n : ℝ) + 1) * (Real.exp (-(n : ℝ) * R) * Real.exp ((n : ℝ) * (C_Z b + η))) := by ring
        _ = ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * η) := by
            rw [← Real.exp_add]; congr 2; dsimp only [η]; ring
    have hlhs : (M_n n R : ℝ)⁻¹ * ((M_n n R : ℝ) * (1 - (B_b ^ 2 + (Real.log (n : ℝ)) ^ 2) / ((n : ℝ) * η ^ 2)) -
          ((n + 1 : ℕ) : ℝ) * Real.exp ((n : ℝ) * (C_Z b + η))) =
        1 - (B_b ^ 2 + (Real.log (n : ℝ)) ^ 2) / ((n : ℝ) * η ^ 2) -
          (M_n n R : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * Real.exp ((n : ℝ) * (C_Z b + η))) := by
      field_simp [hM_pos.ne']
    linarith
  -- Now squeeze P_Zn b n R and P_n b p n R between the lower bound (→ 1) and 1!
  have hlim_lb : Tendsto (fun n : ℕ =>
      1 - (B_b ^ 2 + (Real.log (n : ℝ)) ^ 2) / ((n : ℝ) * η ^ 2) -
        ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * η)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => B_b ^ 2 / ((n : ℝ) * η ^ 2)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hmul := hinv.const_mul (B_b ^ 2 / η ^ 2)
      rw [mul_zero] at hmul
      refine hmul.congr fun n => by ring
    have h2 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * η ^ 2)) atTop (𝓝 0) := by
      have hlog : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      have hcomp := (hlog.comp tendsto_natCast_atTop_atTop).div_const (η ^ 2)
      rw [zero_div] at hcomp
      refine hcomp.congr fun n => by dsimp only [Function.comp_def]; ring
    have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * η)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
        have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        simpa using h
      have hcomp := hexp.comp (Tendsto.atTop_mul_const hη (tendsto_natCast_atTop_atTop (R := ℝ)))
      have hscale := hcomp.div_const η
      rw [zero_div] at hscale
      have h0 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) * η)) atTop (𝓝 0) := by
        have hneg : Tendsto (fun n : ℕ => -(n : ℝ) * η) atTop atBot := by
          have : Tendsto (fun n : ℕ => (-η) * (n : ℝ)) atTop atBot :=
            Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
          refine this.congr fun n => by ring
        exact Real.tendsto_exp_atBot.comp hneg
      have hsum := hscale.add h0
      rw [add_zero] at hsum
      refine hsum.congr fun n => ?_
      dsimp only [Function.comp_def]
      rw [show -((n : ℝ) * η) = -(n : ℝ) * η by ring]
      field_simp [hη.ne']
    have hcomb := (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.add h2) |>.sub h3
    simp only [add_zero, sub_zero] at hcomb
    refine hcomb.congr fun n => by ring
  have hPZn_le_one : ∀ n : ℕ, 1 ≤ n → P_Zn b n R ≤ 1 := by
    intro n hn
    have hM := M_n_ge_two hn hR0
    let hC0 : DetCode n (M_n n R) := ⟨fun _ _ => 0, fun _ => ⟨0, by omega⟩⟩
    have hbdd : BddBelow {e : ℝ | ∃ C : DetCode n (M_n n R), e = avgErr (zChannel b) C} :=
      ⟨0, by rintro _ ⟨C, rfl⟩; exact (avgErr_zChannel_pos hM hb0 hb1 C).le⟩
    refine le_trans (csInf_le hbdd ⟨hC0, rfl⟩) ?_
    unfold avgErr
    have hM_pos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (by omega)
    calc (M_n n R : ℝ)⁻¹ * ∑ m : Fin (M_n n R), condErr (zChannel b) hC0 m
        ≤ (M_n n R : ℝ)⁻¹ * ∑ _m : Fin (M_n n R), (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (inv_nonneg.mpr hM_pos.le)
          unfold condErr
          calc ∑ y : Fin n → Fin 2, (if hC0.dec y ≠ m then chanProb n (zChannel b) (hC0.enc m) y else 0)
              ≤ ∑ y : Fin n → Fin 2, chanProb n (zChannel b) (hC0.enc m) y :=
                Finset.sum_le_sum fun y _ => by
                  split_ifs
                  · exact le_refl _
                  · exact chanProb_nonneg hZ0 _ _
            _ = 1 := chanProb_sum_one hZ1 _
      _ = 1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hM_pos.ne']
  have hPn_le_one : ∀ n : ℕ, 1 ≤ n → P_n b p n R ≤ 1 := by
    intro n hn
    have hM := M_n_ge_two hn hR0
    let hC0 : DetCode n (M_n n R) := ⟨fun _ _ => 0, fun _ => ⟨0, by omega⟩⟩
    have hbdd : BddBelow {e : ℝ | ∃ C : DetCode n (M_n n R),
        e = max (avgErr (zChannel b) C) (avgErr (bscChannel p) C)} :=
      ⟨0, by rintro _ ⟨C, rfl⟩; exact le_max_of_le_left (avgErr_zChannel_pos hM hb0 hb1 C).le⟩
    refine le_trans (csInf_le hbdd ⟨hC0, rfl⟩) (max_le ?_ ?_)
    · unfold avgErr
      have hM_pos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (by omega)
      calc (M_n n R : ℝ)⁻¹ * ∑ m : Fin (M_n n R), condErr (zChannel b) hC0 m
          ≤ (M_n n R : ℝ)⁻¹ * ∑ _m : Fin (M_n n R), (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (inv_nonneg.mpr hM_pos.le)
            unfold condErr
            calc ∑ y : Fin n → Fin 2, (if hC0.dec y ≠ m then chanProb n (zChannel b) (hC0.enc m) y else 0)
                ≤ ∑ y : Fin n → Fin 2, chanProb n (zChannel b) (hC0.enc m) y :=
                  Finset.sum_le_sum fun y _ => by
                    split_ifs
                    · exact le_refl _
                    · exact chanProb_nonneg hZ0 _ _
              _ = 1 := chanProb_sum_one hZ1 _
        _ = 1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hM_pos.ne']
    · unfold avgErr
      have hM_pos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (by omega)
      have hB0 : ∀ i y, 0 ≤ bscChannel p i y := fun i y => by fin_cases i <;> fin_cases y <;> simp [bscChannel] <;> linarith
      have hB1 : ∀ i, ∑ y : Fin 2, bscChannel p i y = 1 := fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [bscChannel]
      calc (M_n n R : ℝ)⁻¹ * ∑ m : Fin (M_n n R), condErr (bscChannel p) hC0 m
          ≤ (M_n n R : ℝ)⁻¹ * ∑ _m : Fin (M_n n R), (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (inv_nonneg.mpr hM_pos.le)
            unfold condErr
            calc ∑ y : Fin n → Fin 2, (if hC0.dec y ≠ m then chanProb n (bscChannel p) (hC0.enc m) y else 0)
                ≤ ∑ y : Fin n → Fin 2, chanProb n (bscChannel p) (hC0.enc m) y :=
                  Finset.sum_le_sum fun y _ => by
                    split_ifs
                    · exact le_refl _
                    · exact chanProb_nonneg hB0 _ _
              _ = 1 := chanProb_sum_one hB1 _
        _ = 1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hM_pos.ne']
  have hPZn_ge : ∀ n : ℕ, 1 ≤ n →
      1 - (B_b ^ 2 + (Real.log (n : ℝ)) ^ 2) / ((n : ℝ) * η ^ 2) -
        ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * η) ≤ P_Zn b n R := by
    intro n hn
    have hM := M_n_ge_two hn hR0
    unfold P_Zn
    refine le_csInf ⟨avgErr (zChannel b) ⟨fun _ _ => 0, fun _ => ⟨0, by omega⟩⟩,
      ⟨fun _ _ => 0, fun _ => ⟨0, by omega⟩⟩, rfl⟩ ?_
    rintro _ ⟨C, rfl⟩
    exact hcode_lb n hn C
  have hZ_lim : Tendsto (fun n : ℕ => P_Zn b n R) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lb tendsto_const_nhds
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact hPZn_ge n hn)
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact hPZn_le_one n hn)
  refine ⟨hZ_lim, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hZ_lim tendsto_const_nhds
    (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact P_Zn_le_P_n hn hb0 hb1 hR0)
    (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact hPn_le_one n hn)

/-! ### Compound Sphere-Packing Converse `E_+(b, p, R) ≤ S(b, p, R)` -/

/-- `I_P w V` equals `h (outDist w V 1) - (1 - w) h (V 0 1) - w h (V 1 1)`, hence is continuous in `w`. -/
private lemma I_P_eq_binEntropy_diff {w : ℝ} {V : Fin 2 → Fin 2 → ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hV0 : ∀ i y, 0 ≤ V i y) (hV1 : ∀ i, ∑ y : Fin 2, V i y = 1) :
    I_P w V = h (outDist w V 1) - (1 - w) * h (V 0 1) - w * h (V 1 1) := by
  have hrow0 : V 0 0 = 1 - V 0 1 := by
    have := hV1 0; rw [Fin.sum_univ_two] at this; linarith
  have hrow1 : V 1 0 = 1 - V 1 1 := by
    have := hV1 1; rw [Fin.sum_univ_two] at this; linarith
  have hQ0 : outDist w V 0 = 1 - outDist w V 1 := by
    have := outDist_sum_one (w := w) hV1; rw [Fin.sum_univ_two] at this; linarith
  have hQ_nn : ∀ y, 0 ≤ outDist w V y := outDist_nonneg hw0 hw1 hV0
  -- Helper: klDiv P Q = -h (P 1) - (if P 0 = 0 then 0 else P 0 * log (Q 0)) - (if P 1 = 0 then 0 else P 1 * log (Q 1))
  have hkl_split : ∀ (P Q : Fin 2 → ℝ),
      (∀ y, 0 ≤ P y) → (P 0 + P 1 = 1) → (∀ y, 0 ≤ Q y) → (∀ y, Q y = 0 → P y = 0) →
      klDiv P Q = -h (P 1) - (P 0 * Real.log (Q 0) + P 1 * Real.log (Q 1)) := by
    intro P Q hP0 hPsum hQ0' hsupp
    unfold klDiv
    rw [h_eq, Fin.sum_univ_two, show 1 - P 1 = P 0 by linarith]
    have ht : ∀ y : Fin 2,
        (if P y = 0 then 0 else P y * Real.log (P y / Q y)) =
        P y * Real.log (P y) - P y * Real.log (Q y) := by
      intro y
      by_cases hPy : P y = 0
      · simp [hPy]
      · rw [if_neg hPy]
        have hPy_pos : 0 < P y := lt_of_le_of_ne (hP0 y) (Ne.symm hPy)
        have hQy_pos : 0 < Q y := lt_of_le_of_ne (hQ0' y) (fun h0 => hPy (hsupp y h0.symm))
        rw [Real.log_div hPy_pos.ne' hQy_pos.ne']; ring
    rw [ht 0, ht 1]; ring
  unfold I_P
  rw [Fin.sum_univ_two]
  simp only [inputProb, Fin.isValue, ↓reduceIte, one_ne_zero]
  have h0 : (if 1 - w = 0 then 0 else (1 - w) * klDiv (V 0) (outDist w V)) =
      (1 - w) * (-h (V 0 1) - (V 0 0 * Real.log (outDist w V 0) + V 0 1 * Real.log (outDist w V 1))) := by
    by_cases h1w : 1 - w = 0
    · simp [h1w]
    · rw [if_neg h1w]; congr 1
      refine hkl_split (V 0) (outDist w V) (hV0 0) (by simpa [Fin.sum_univ_two] using hV1 0) hQ_nn ?_
      intro y hQy
      have hnn : ∀ j : Fin 2, 0 ≤ inputProb w j * V j y := fun j =>
        mul_nonneg (by unfold inputProb; split_ifs <;> linarith) (hV0 j y)
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hQy 0 (Finset.mem_univ 0)
      simp only [inputProb, Fin.isValue, ↓reduceIte] at hz
      exact (mul_eq_zero.mp hz).resolve_left h1w
  have h1 : (if w = 0 then 0 else w * klDiv (V 1) (outDist w V)) =
      w * (-h (V 1 1) - (V 1 0 * Real.log (outDist w V 0) + V 1 1 * Real.log (outDist w V 1))) := by
    by_cases hwz : w = 0
    · simp [hwz]
    · rw [if_neg hwz]; congr 1
      refine hkl_split (V 1) (outDist w V) (hV0 1) (by simpa [Fin.sum_univ_two] using hV1 1) hQ_nn ?_
      intro y hQy
      have hnn : ∀ j : Fin 2, 0 ≤ inputProb w j * V j y := fun j =>
        mul_nonneg (by unfold inputProb; split_ifs <;> linarith) (hV0 j y)
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hQy 1 (Finset.mem_univ 1)
      simp only [inputProb, Fin.isValue, one_ne_zero, ↓reduceIte] at hz
      exact (mul_eq_zero.mp hz).resolve_left hwz
  rw [h0, h1]
  have hQ0_exp : (1 - w) * V 0 0 + w * V 1 0 = outDist w V 0 := by
    unfold outDist; rw [Fin.sum_univ_two]; simp [inputProb]
  have hQ1_exp : (1 - w) * V 0 1 + w * V 1 1 = outDist w V 1 := by
    unfold outDist; rw [Fin.sum_univ_two]; simp [inputProb]
  have hhQ : h (outDist w V 1) = -(outDist w V 0 * Real.log (outDist w V 0) +
      outDist w V 1 * Real.log (outDist w V 1)) := by
    rw [h_eq, ← hQ0]; ring
  rw [hhQ, ← hQ0_exp, ← hQ1_exp]; ring

private lemma I_P_continuousOn_w {V : Fin 2 → Fin 2 → ℝ}
    (hV0 : ∀ i y, 0 ≤ V i y) (hV1 : ∀ i, ∑ y : Fin 2, V i y = 1) :
    ContinuousOn (fun w => I_P w V) (Set.Icc 0 1) := by
  have hcont_h : Continuous h := by
    have hrew : h = fun p : ℝ => Real.negMulLog p + Real.negMulLog (1 - p) := by
      ext p; rw [h_eq, Real.negMulLog_def]; dsimp only; ring
    rw [hrew]
    exact Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
  have hcont_rhs : Continuous (fun w : ℝ => h (outDist w V 1) - (1 - w) * h (V 0 1) - w * h (V 1 1)) := by
    have hout : Continuous (fun w : ℝ => outDist w V 1) := by
      have hrew : (fun w : ℝ => outDist w V 1) = fun w => (1 - w) * V 0 1 + w * V 1 1 := by
        ext w; unfold outDist; rw [Fin.sum_univ_two]; simp [inputProb]
      rw [hrew]; fun_prop
    have hh : Continuous (fun w : ℝ => h (outDist w V 1)) :=
      hcont_h.comp hout
    exact (hh.sub ((continuous_const.sub continuous_id).mul continuous_const)).sub
      (continuous_id.mul continuous_const)
  refine hcont_rhs.continuousOn.congr fun w hw => I_P_eq_binEntropy_diff hw.1 hw.2 hV0 hV1

private lemma D_P_continuousOn_w {V W : Fin 2 → Fin 2 → ℝ} :
    ContinuousOn (fun w => D_P w V W) (Set.Icc 0 1) := by
  have hcont : Continuous (fun w : ℝ => (1 - w) * klDiv (V 0) (W 0) + w * klDiv (V 1) (W 1)) := by
    fun_prop
  refine hcont.continuousOn.congr fun w _ => ?_
  unfold D_P; rw [Fin.sum_univ_two]; simp only [inputProb, Fin.isValue, ↓reduceIte, one_ne_zero]
  split_ifs with h1 h2 <;> simp_all

set_option maxHeartbeats 400000 in
/-- Compound sphere-packing converse (Section IV.B):
    `E_plus b p R ≤ S_bound b p R` for `0 < b < 1`, `0 < p ≤ p_*`, and `R > 0`. -/
theorem E_plus_le_S_bound {b p R : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp_le : p ≤ pStar b) (hR0 : 0 < R) :
    E_plus b p R ≤ S_bound b p R := by
  have hp1 : p < 1 / 2 := lt_of_le_of_lt hp_le (pStar_lt_half hb1)
  have hZ_valid : (∀ i y, 0 ≤ zChannel b i y) ∧ (∀ i, ∑ y : Fin 2, zChannel b i y = 1) ∧
      zChannel b 0 0 ≠ 0 ∧ zChannel b 1 0 ≠ 0 :=
    ⟨fun i y => by fin_cases i <;> fin_cases y <;> simp [zChannel] <;> linarith,
     fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [zChannel],
     by simp [zChannel], by simp [zChannel]; exact hb0.ne'⟩
  have hB_valid : (∀ i y, 0 ≤ bscChannel p i y) ∧ (∀ i, ∑ y : Fin 2, bscChannel p i y = 1) ∧
      bscChannel p 0 0 ≠ 0 ∧ bscChannel p 1 0 ≠ 0 :=
    ⟨fun i y => by fin_cases i <;> fin_cases y <;> simp [bscChannel] <;> linarith,
     fun i => by fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [bscChannel],
     by simp [bscChannel]; linarith, by simp [bscChannel]; exact hp0.ne'⟩
  -- Prove by contradiction: if S_bound + ε < E_plus, extract a subsequence of codes beating S_bound + ε
  by_contra hgt
  push_neg at hgt
  set ε := (E_plus b p R - S_bound b p R) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hEplus_gt : S_bound b p R + ε < E_plus b p R := by dsimp only [ε]; linarith
  -- Infinitely many n ≥ 1 have -n⁻¹ log(P_n b p n R) > S_bound b p R + ε
  have hfreq : ∃ᶠ n : ℕ in atTop, 1 ≤ n ∧ S_bound b p R + ε < -((n : ℝ)⁻¹) * Real.log (P_n b p n R) := by
    have h1 : ∃ᶠ n : ℕ in atTop, S_bound b p R + ε < -((n : ℝ)⁻¹) * Real.log (P_n b p n R) := by
      by_contra hnot
      rw [Filter.not_frequently] at hnot
      have hle : E_plus b p R ≤ S_bound b p R + ε := by
        unfold E_plus
        simp_rw [one_div]
        refine Filter.limsup_le_of_le ?_ (hnot.mono fun n hn => le_of_not_gt hn)
        refine IsBoundedUnder.isCoboundedUnder_le ⟨-(R + 2 * Real.log 2), ?_⟩
        simp only [Filter.eventually_map]
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hP1 : P_n b p n R ≤ 1 := by
          have hM := M_n_ge_two hn hR0
          let hC0 : DetCode n (M_n n R) := ⟨fun _ _ => 0, fun _ => ⟨0, by omega⟩⟩
          have hbdd : BddBelow {e : ℝ | ∃ C : DetCode n (M_n n R),
              e = max (avgErr (zChannel b) C) (avgErr (bscChannel p) C)} :=
            ⟨0, by rintro _ ⟨C, rfl⟩; exact le_max_of_le_left (avgErr_zChannel_pos hM hb0 hb1 C).le⟩
          refine le_trans (csInf_le hbdd ⟨hC0, rfl⟩) (max_le ?_ ?_)
          · unfold avgErr; have hMp : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (by omega)
            calc (M_n n R : ℝ)⁻¹ * ∑ m, condErr (zChannel b) hC0 m
                ≤ (M_n n R : ℝ)⁻¹ * ∑ _m : Fin (M_n n R), (1 : ℝ) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
                    le_trans (Finset.sum_le_sum fun y _ => by
                      split_ifs
                      · exact le_refl _
                      · exact chanProb_nonneg hZ_valid.1 _ _)
                    (chanProb_sum_one hZ_valid.2.1 _).le) (inv_nonneg.mpr hMp.le)
              _ = 1 := by simp [inv_mul_cancel₀ hMp.ne']
          · unfold avgErr; have hMp : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (by omega)
            calc (M_n n R : ℝ)⁻¹ * ∑ m, condErr (bscChannel p) hC0 m
                ≤ (M_n n R : ℝ)⁻¹ * ∑ _m : Fin (M_n n R), (1 : ℝ) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
                    le_trans (Finset.sum_le_sum fun y _ => by
                      split_ifs
                      · exact le_refl _
                      · exact chanProb_nonneg hB_valid.1 _ _)
                    (chanProb_sum_one hB_valid.2.1 _).le) (inv_nonneg.mpr hMp.le)
              _ = 1 := by simp [inv_mul_cancel₀ hMp.ne']
        have hlog_np : Real.log (P_n b p n R) ≤ 0 := Real.log_nonpos (P_n_pos hn hb0 hb1 hR0).le hP1
        have hnn : 0 ≤ -((n : ℝ)⁻¹) * Real.log (P_n b p n R) :=
          mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg n))) hlog_np
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        linarith
      linarith
    exact h1.and_eventually (Filter.eventually_ge_atTop 1) |>.mono fun n ⟨h2, h1⟩ => ⟨h1, h2⟩
  -- Extract strictly increasing sequence φ : ℕ → ℕ with good codes C_m and modal weight classes S_m
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hcode_exists : ∀ m : ℕ, ∃ (C : DetCode (φ m) (M_n (φ m) R)) (k : ℕ) (S : Finset (Fin (M_n (φ m) R))),
      k ≤ φ m ∧ S.Nonempty ∧
      (∀ i ∈ S, hammingWeight (C.enc i) = k) ∧
      (M_n (φ m) R : ℝ) / ((φ m : ℝ) + 1) ≤ (S.card : ℝ) ∧
      max (avgErr (zChannel b) C) (avgErr (bscChannel p) C) < Real.exp (-(φ m : ℝ) * (S_bound b p R + ε)) := by
    intro m
    obtain ⟨hn1, hgt_m⟩ := hφ_prop m
    have hn_pos : (0 : ℝ) < φ m := Nat.cast_pos.mpr hn1
    have hP_lt : P_n b p (φ m) R < Real.exp (-(φ m : ℝ) * (S_bound b p R + ε)) := by
      have hlog_lt : Real.log (P_n b p (φ m) R) < -(φ m : ℝ) * (S_bound b p R + ε) := by
        have hmul := mul_lt_mul_of_pos_left hgt_m hn_pos
        have hrew : (φ m : ℝ) * (-((φ m : ℝ)⁻¹) * Real.log (P_n b p (φ m) R)) = -Real.log (P_n b p (φ m) R) := by
          field_simp [hn_pos.ne']
        linarith
      rw [← Real.exp_log (P_n_pos hn1 hb0 hb1 hR0)]
      exact Real.exp_lt_exp.mpr hlog_lt
    -- Pick code C achieving < exp(-φ m * (S_bound + ε))
    have hM := M_n_ge_two hn1 hR0
    have hne_P : ({e : ℝ | ∃ C : DetCode (φ m) (M_n (φ m) R),
        e = max (avgErr (zChannel b) C) (avgErr (bscChannel p) C)}).Nonempty :=
      ⟨_, ⟨fun _ _ => 0, fun _ => ⟨0, by omega⟩⟩, rfl⟩
    obtain ⟨_, ⟨C, rfl⟩, hC_lt⟩ := exists_lt_of_csInf_lt hne_P hP_lt
    -- Pick largest weight class S_k of C
    let Sk : ℕ → Finset (Fin (M_n (φ m) R)) := fun k =>
      Finset.univ.filter (fun i => hammingWeight (C.enc i) = k)
    have hwt_le : ∀ i : Fin (M_n (φ m) R), hammingWeight (C.enc i) ≤ φ m := fun i => by
      unfold hammingWeight
      calc (Finset.univ.filter (fun j : Fin (φ m) => C.enc i j = 1)).card ≤ Finset.univ.card := Finset.card_filter_le _ _
        _ = φ m := by simp
    obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image (Finset.range (φ m + 1)) (fun k => (Sk k).card)
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    have hk_le : k ≤ φ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    have hsum_card : ∑ j ∈ Finset.range (φ m + 1), (Sk j).card = M_n (φ m) R := by
      rw [← Finset.card_biUnion]
      · have huniv : Finset.biUnion (Finset.range (φ m + 1)) Sk = Finset.univ := by
          ext i; simp [Sk, hwt_le i]
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      · intro j₁ _ j₂ _ hne; dsimp only [Function.onFun, Sk]; rw [Finset.disjoint_filter]; intro i _ h1 h2; exact hne (h1.symm.trans h2)
    have hcard_ge : (M_n (φ m) R : ℝ) / ((φ m : ℝ) + 1) ≤ ((Sk k).card : ℝ) := by
      have hle : M_n (φ m) R ≤ (φ m + 1) * (Sk k).card := by
        calc M_n (φ m) R = ∑ j ∈ Finset.range (φ m + 1), (Sk j).card := hsum_card.symm
          _ ≤ ∑ _j ∈ Finset.range (φ m + 1), (Sk k).card := Finset.sum_le_sum fun j hj => hk_max j hj
          _ = (φ m + 1) * (Sk k).card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hle' : (M_n (φ m) R : ℝ) ≤ ((φ m : ℝ) + 1) * ((Sk k).card : ℝ) := by exact_mod_cast hle
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (φ m : ℝ) + 1)).mpr (by linarith)
    have hne_S : (Sk k).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; rw [hemp, Finset.card_empty, Nat.cast_zero] at hcard_ge
      have : (0 : ℝ) < (M_n (φ m) R : ℝ) / ((φ m : ℝ) + 1) := div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)
      linarith
    exact ⟨C, k, Sk k, hk_le, hne_S, fun i hi => (Finset.mem_filter.mp hi).2, hcard_ge, hC_lt⟩
  choose C k S hk_le hS_ne hS_wt hS_card hC_lt using hcode_exists
  -- Extract convergent subsequence of empirical weights w_m = k m / φ m ∈ [0, 1]
  let wseq : ℕ → ℝ := fun m => (k m : ℝ) / (φ m : ℝ)
  have hw_mem : ∀ m, wseq m ∈ Set.Icc (0 : ℝ) 1 := fun m => by
    have hn_pos : (0 : ℝ) < φ m := Nat.cast_pos.mpr (hφ_prop m).1
    exact ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, (div_le_one hn_pos).mpr (Nat.cast_le.mpr (hk_le m))⟩
  obtain ⟨wStar, hwStar_mem, ψ, hψ_mono, hw_lim⟩ := isCompact_Icc.tendsto_subseq hw_mem
  -- Pick whichever state W ∈ {zChannel b, bscChannel p} achieves ≤ S_bound b p R at wStar
  have hS_bdd : BddAbove {val : ℝ | ∃ w ∈ Set.Icc (0 : ℝ) 1,
      val = min (E_sp R w (zChannel b)) (E_sp R w (bscChannel p))} := by
    refine ⟨D_P 0 constZeroChan (zChannel b) + D_P 1 constZeroChan (zChannel b), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    refine le_trans (min_le_left _ _) ?_
    have hle : E_sp R w (zChannel b) ≤ D_P w constZeroChan (zChannel b) :=
      csInf_le ⟨0, by rintro _ ⟨V, hV, _, rfl⟩; exact D_P_nonneg hw.1 hw.2 hZ_valid.1 hZ_valid.2.1 hV⟩
        ⟨constZeroChan, constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2,
         by rw [I_P_constZeroChan]; exact hR0.le, rfl⟩
    have hD_le : D_P w constZeroChan (zChannel b) ≤
        D_P 0 constZeroChan (zChannel b) + D_P 1 constZeroChan (zChannel b) := by
      unfold D_P; rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [inputProb, Fin.isValue, ↓reduceIte, one_ne_zero, sub_zero, sub_self]
      have h0nn := klDiv_nonneg ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).1 0)
        ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).2.1 0) (hZ_valid.1 0) (hZ_valid.2.1 0)
        ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).2.2 0)
      have h1nn := klDiv_nonneg ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).1 1)
        ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).2.1 1) (hZ_valid.1 1) (hZ_valid.2.1 1)
        ((constZeroChan_supportedOn hZ_valid.2.2.1 hZ_valid.2.2.2).2.2 1)
      split_ifs <;> nlinarith [hw.1, hw.2]
    linarith
  have hmin_le : min (E_sp R wStar (zChannel b)) (E_sp R wStar (bscChannel p)) ≤ S_bound b p R :=
    le_csSup hS_bdd ⟨wStar, hwStar_mem, rfl⟩
  -- Helper: derive contradiction from a state W with E_sp R wStar W ≤ S_bound b p R and avgErr W (C m) < exp(-φ m (S + ε))
  have hcontra_of_state : ∀ (W : Fin 2 → Fin 2 → ℝ),
      (∀ i y, 0 ≤ W i y) → (∀ i, ∑ y : Fin 2, W i y = 1) → W 0 0 ≠ 0 → W 1 0 ≠ 0 →
      E_sp R wStar W ≤ S_bound b p R →
      (∀ m, avgErr W (C m) < Real.exp (-(φ m : ℝ) * (S_bound b p R + ε))) → False := by
    intro W hW0 hW1 hW00 hW10 hEsp_le havg_lt
    -- Pick V₀ supported on W with I_P wStar V₀ ≤ R and D_P wStar V₀ W < S_bound + ε / 4
    have hne_Esp : ({val : ℝ | ∃ V, SupportedOn V W ∧ I_P wStar V ≤ R ∧ val = D_P wStar V W}).Nonempty :=
      ⟨D_P wStar constZeroChan W, constZeroChan, constZeroChan_supportedOn hW00 hW10,
        by rw [I_P_constZeroChan]; exact hR0.le, rfl⟩
    obtain ⟨_, ⟨V₀, hV₀, hI₀, rfl⟩, hD₀⟩ := exists_lt_of_csInf_lt hne_Esp (by linarith : E_sp R wStar W < S_bound b p R + ε / 4)
    -- Mix V₀ with constZeroChan to get strict I_P wStar V < R and D_P wStar V W < S_bound + ε / 2
    set t := min (1 / 2 : ℝ) ((ε / 4) / (D_P wStar constZeroChan W + 1))
    have hD0_nn : 0 ≤ D_P wStar constZeroChan W :=
      D_P_nonneg hwStar_mem.1 hwStar_mem.2 hW0 hW1 (constZeroChan_supportedOn hW00 hW10)
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have ht1 : t ≤ 1 / 2 := min_le_left _ _
    let V : Fin 2 → Fin 2 → ℝ := fun i y => (1 - t) * V₀ i y + t * constZeroChan i y
    have hV_supp : SupportedOn V W := by
      have h0s := constZeroChan_supportedOn hW00 hW10
      refine ⟨fun i y => add_nonneg (mul_nonneg (by linarith) (hV₀.1 i y)) (mul_nonneg ht0.le (h0s.1 i y)),
        fun i => by dsimp only [V]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hV₀.2.1 i, h0s.2.1 i]; ring,
        fun i y hW => by dsimp only [V]; rw [hV₀.2.2 i y hW, h0s.2.2 i y hW]; ring⟩
    have hIV : I_P wStar V < R := by
      have hcv := I_P_convex_in_V hwStar_mem.1 hwStar_mem.2 ht0.le (by linarith) hV₀.1 (constZeroChan_supportedOn hW00 hW10).1
      rw [I_P_constZeroChan, mul_zero, add_zero] at hcv
      nlinarith
    have hDV : D_P wStar V W < S_bound b p R + ε / 2 := by
      have hcv := D_P_convex_in_V hwStar_mem.1 hwStar_mem.2 ht0.le (by linarith) hW0 hV₀ (constZeroChan_supportedOn hW00 hW10)
      have ht_le : t * D_P wStar constZeroChan W < ε / 4 := by
        have h1 : t ≤ (ε / 4) / (D_P wStar constZeroChan W + 1) := min_le_right _ _
        have h2 := mul_le_mul_of_nonneg_right h1 hD0_nn
        have h3 : (ε / 4) / (D_P wStar constZeroChan W + 1) * D_P wStar constZeroChan W < ε / 4 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
        linarith
      have hDV₀_nn : 0 ≤ D_P wStar V₀ W := D_P_nonneg hwStar_mem.1 hwStar_mem.2 hW0 hW1 hV₀
      nlinarith
    set η := min ((R - I_P wStar V) / 4) (ε / 8)
    have hη : 0 < η := lt_min (by linarith) (by linarith)
    -- Continuity of I_P (·) V and D_P (·) V W along wseq (ψ j) → wStar
    have hI_lim : Tendsto (fun j => I_P (wseq (ψ j)) V) atTop (𝓝 (I_P wStar V)) :=
      (I_P_continuousOn_w hV_supp.1 hV_supp.2.1 wStar hwStar_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_lim (Filter.Eventually.of_forall fun j => hw_mem (ψ j)))
    have hD_lim : Tendsto (fun j => D_P (wseq (ψ j)) V W) atTop (𝓝 (D_P wStar V W)) :=
      (D_P_continuousOn_w (V := V) (W := W) wStar hwStar_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_lim (Filter.Eventually.of_forall fun j => hw_mem (ψ j)))
    have hev_I : ∀ᶠ j in atTop, I_P (wseq (ψ j)) V ≤ R - 2 * η :=
      (hI_lim.eventually (Iio_mem_nhds (by have : η ≤ (R - I_P wStar V) / 4 := min_le_left _ _; linarith))).mono fun _ h => h.le
    have hev_D : ∀ᶠ j in atTop, D_P (wseq (ψ j)) V W ≤ S_bound b p R + 5 * ε / 8 :=
      (hD_lim.eventually (Iio_mem_nhds (by linarith))).mono fun _ h => h.le
    -- Uniform variance bound: v1(w_j, V) ≤ (C_V + log n_j)^2 and v2(w_j, V) ≤ C_W
    let C_V : ℝ := ∑ i : Fin 2, ∑ y : Fin 2, if V i y = 0 then 0 else |Real.log (V i y)|
    let C_W : ℝ := ∑ i : Fin 2, ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / W i y)) ^ 2
    have hCV_nn : 0 ≤ C_V := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact le_refl 0
      · exact abs_nonneg _
    have hCW_nn : 0 ≤ C_W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact le_refl 0
      · exact mul_nonneg (hV_supp.1 _ _) (sq_nonneg _)
    have hvar_bound : ∀ j : ℕ,
        let n := φ (ψ j)
        let w := wseq (ψ j)
        (∑ i : Fin 2, inputProb w i * ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / outDist w V y)) ^ 2) +
        (∑ i : Fin 2, inputProb w i * ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / W i y)) ^ 2) ≤
        (C_V + Real.log (n : ℝ)) ^ 2 + C_W := by
      intro j n w
      have hn1 : 1 ≤ n := (hφ_prop (ψ j)).1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hw01 := hw_mem (ψ j)
      have hv2_le : ∑ i : Fin 2, inputProb w i * ∑ y : Fin 2,
          (if V i y = 0 then 0 else V i y * (Real.log (V i y / W i y)) ^ 2) ≤ C_W := by
        dsimp only [C_W]
        apply Finset.sum_le_sum; intro i _
        have hPi_le : inputProb w i ≤ 1 := by unfold inputProb; split_ifs <;> linarith [hw01.1, hw01.2]
        have hsum_nn : 0 ≤ ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / W i y)) ^ 2 :=
          Finset.sum_nonneg fun y _ => by
            split_ifs
            · exact le_refl 0
            · exact mul_nonneg (hV_supp.1 _ _) (sq_nonneg _)
        nlinarith
      have hv1_le : ∑ i : Fin 2, inputProb w i * ∑ y : Fin 2,
          (if V i y = 0 then 0 else V i y * (Real.log (V i y / outDist w V y)) ^ 2) ≤
          (C_V + Real.log (n : ℝ)) ^ 2 := by
        have hrow : ∀ i : Fin 2, inputProb w i * ∑ y : Fin 2,
            (if V i y = 0 then 0 else V i y * (Real.log (V i y / outDist w V y)) ^ 2) ≤
            inputProb w i * (C_V + Real.log (n : ℝ)) ^ 2 := by
          intro i
          by_cases hi : inputProb w i = 0
          · simp [hi]
          · have hPi_pos : 0 < inputProb w i := lt_of_le_of_ne (by unfold inputProb; split_ifs <;> linarith [hw01.1, hw01.2]) (Ne.symm hi)
            -- Since w = k / n, any nonzero inputProb w i is ≥ 1 / n!
            have hPi_ge : (n : ℝ)⁻¹ ≤ inputProb w i := by
              unfold inputProb at hi hPi_pos ⊢
              split_ifs with h0
              · have hlt : k (ψ j) < n := by
                  by_contra hge; push_neg at hge
                  have heq : k (ψ j) = n := le_antisymm (hk_le (ψ j)) hge
                  have hw1' : w = 1 := by dsimp only [w, wseq]; rw [heq, div_self hn_pos.ne']
                  rw [if_pos h0, hw1', sub_self] at hi; exact hi rfl
                have h1 : (1 : ℝ) ≤ (n - k (ψ j) : ℕ) := by exact_mod_cast (by omega : 1 ≤ n - k (ψ j))
                have hrew : 1 - w = ((n - k (ψ j) : ℕ) : ℝ) / (n : ℝ) := by
                  have hφ_ne : (φ (ψ j) : ℝ) ≠ 0 := hn_pos.ne'
                  dsimp only [w, wseq, n]; rw [Nat.cast_sub (hk_le (ψ j))]; field_simp [hφ_ne]
                rw [hrew, inv_eq_one_div]; exact div_le_div_of_nonneg_right h1 hn_pos.le
              · have hpos_k : 1 ≤ k (ψ j) := by
                  by_contra h0'; push_neg at h0'
                  have hk0 : k (ψ j) = 0 := by omega
                  have hw0' : w = 0 := by dsimp only [w, wseq]; rw [hk0, Nat.cast_zero, zero_div]
                  rw [if_neg h0, hw0'] at hi; exact hi rfl
                dsimp only [w, wseq]; rw [inv_eq_one_div]
                exact div_le_div_of_nonneg_right (by exact_mod_cast hpos_k) hn_pos.le
            refine mul_le_mul_of_nonneg_left ?_ hPi_pos.le
            calc ∑ y : Fin 2, (if V i y = 0 then 0 else V i y * (Real.log (V i y / outDist w V y)) ^ 2)
                ≤ ∑ y : Fin 2, V i y * (C_V + Real.log (n : ℝ)) ^ 2 := by
                  apply Finset.sum_le_sum; intro y _
                  by_cases hViy : V i y = 0
                  · simp [hViy]
                  · rw [if_neg hViy]
                    have hVpos : 0 < V i y := lt_of_le_of_ne (hV_supp.1 i y) (Ne.symm hViy)
                    have hQ_ge : inputProb w i * V i y ≤ outDist w V y := by
                      unfold outDist
                      exact Finset.single_le_sum (fun j' _ => mul_nonneg
                        (by unfold inputProb; split_ifs <;> linarith [hw01.1, hw01.2]) (hV_supp.1 j' y)) (Finset.mem_univ i)
                    have hQ_pos : 0 < outDist w V y := lt_of_lt_of_le (mul_pos hPi_pos hVpos) hQ_ge
                    have hQ_le1 : outDist w V y ≤ 1 := by
                      have hsum := outDist_sum_one (w := w) hV_supp.2.1
                      have := Finset.single_le_sum (fun y' _ => outDist_nonneg hw01.1 hw01.2 hV_supp.1 y') (Finset.mem_univ y)
                      linarith
                    have hrat_le : V i y / outDist w V y ≤ (n : ℝ) := by
                      rw [div_le_iff₀ hQ_pos]
                      have h1 : (n : ℝ)⁻¹ * V i y ≤ outDist w V y := le_trans (mul_le_mul_of_nonneg_right hPi_ge hVpos.le) hQ_ge
                      have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
                      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h2
                      linarith
                    have hrat_ge : V i y ≤ V i y / outDist w V y :=
                      (le_div_iff₀ hQ_pos).mpr (by nlinarith)
                    have habs : |Real.log (V i y / outDist w V y)| ≤ C_V + Real.log (n : ℝ) := by
                      have h1 : Real.log (V i y / outDist w V y) ≤ Real.log (n : ℝ) :=
                        Real.log_le_log (div_pos hVpos hQ_pos) hrat_le
                      have h2 : Real.log (V i y) ≤ Real.log (V i y / outDist w V y) :=
                        Real.log_le_log hVpos hrat_ge
                      have h3 : |Real.log (V i y)| ≤ C_V := by
                        dsimp only [C_V]
                        have hinner : |Real.log (V i y)| ≤ ∑ y' : Fin 2, if V i y' = 0 then 0 else |Real.log (V i y')| := by
                          have hs := Finset.single_le_sum (f := fun y' => if V i y' = 0 then 0 else |Real.log (V i y')|)
                            (fun _ _ => by
                              split_ifs
                              · exact le_refl 0
                              · exact abs_nonneg _) (Finset.mem_univ y)
                          rwa [if_neg hViy] at hs
                        exact le_trans hinner (Finset.single_le_sum
                          (f := fun i' => ∑ y' : Fin 2, if V i' y' = 0 then 0 else |Real.log (V i' y')|)
                          (fun _ _ => Finset.sum_nonneg fun _ _ => by
                            split_ifs
                            · exact le_refl 0
                            · exact abs_nonneg _)
                          (Finset.mem_univ i))
                      rw [abs_le]; constructor
                      · linarith [neg_le_abs (Real.log (V i y))]
                      · linarith
                    have hsq : (Real.log (V i y / outDist w V y)) ^ 2 ≤ (C_V + Real.log (n : ℝ)) ^ 2 := by
                      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
                    exact mul_le_mul_of_nonneg_left hsq hVpos.le
              _ = (C_V + Real.log (n : ℝ)) ^ 2 := by rw [← Finset.sum_mul, hV_supp.2.1 i, one_mul]
        calc ∑ i : Fin 2, inputProb w i * ∑ y : Fin 2, (if V i y = 0 then 0 else V i y * (Real.log (V i y / outDist w V y)) ^ 2)
            ≤ ∑ i : Fin 2, inputProb w i * (C_V + Real.log (n : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hrow i
          _ = (C_V + Real.log (n : ℝ)) ^ 2 := by
              rw [← Finset.sum_mul, Fin.sum_univ_two]; simp [inputProb]
      linarith
    -- Since φ (ψ j) → ∞, eventually all error/polynomial terms are tiny, contradicting havg_lt!
    have hn_top : Tendsto (fun j : ℕ => (φ (ψ j) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have hev_var : ∀ᶠ j in atTop, ((C_V + Real.log (φ (ψ j) : ℝ)) ^ 2 + C_W) / ((φ (ψ j) : ℝ) * η ^ 2) ≤ 1 / 4 := by
      have hlog : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      have hlog1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hlim0 : Tendsto (fun x : ℝ => ((C_V + Real.log x) ^ 2 + C_W) / (x * η ^ 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => (C_V ^ 2 + C_W) * x⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_inv_atTop_zero.const_mul (C_V ^ 2 + C_W)
        have h2 : Tendsto (fun x : ℝ => 2 * C_V * (Real.log x / x)) atTop (𝓝 0) := by
          simpa using hlog1.const_mul (2 * C_V)
        have hsum := ((h1.add h2).add hlog).div_const (η ^ 2)
        simp only [add_zero, zero_div] at hsum
        refine hsum.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp [hx.ne', hη.ne']; ring
      exact ((hlim0.comp hn_top).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h => h.le
    have hev_pack : ∀ᶠ j in atTop, ((φ (ψ j) : ℝ) + 1) * Real.exp (-(φ (ψ j) : ℝ) * η) ≤ 1 / 4 := by
      have hlim0 : Tendsto (fun x : ℝ => (x + 1) * Real.exp (-x * η)) atTop (𝓝 0) := by
        have hexp : Tendsto (fun y : ℝ => y * Real.exp (-y)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h1 := (hexp.comp (Tendsto.atTop_mul_const hη tendsto_id)).div_const η
        rw [zero_div] at h1
        have h2 : Tendsto (fun x : ℝ => Real.exp (-x * η)) atTop (𝓝 0) := by
          have hneg : Tendsto (fun x : ℝ => (-η) * x) atTop atBot :=
            Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
          exact (Real.tendsto_exp_atBot.comp hneg).congr fun x => by dsimp only [Function.comp_def]; ring
        have hsum := h1.add h2
        rw [add_zero] at hsum
        refine hsum.congr fun x => ?_
        dsimp only [Function.comp_def, id_eq]
        rw [show -(x * η) = -x * η by ring]; field_simp [hη.ne']
      exact ((hlim0.comp hn_top).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h => h.le
    have hev_poly : ∀ᶠ j in atTop, 2 * ((φ (ψ j) : ℝ) + 1) ≤ Real.exp ((φ (ψ j) : ℝ) * (ε / 4)) := by
      have hlim0 : Tendsto (fun x : ℝ => 2 * (x + 1) * Real.exp (-x * (ε / 4))) atTop (𝓝 0) := by
        have hε4 : 0 < ε / 4 := by linarith
        have hexp : Tendsto (fun y : ℝ => y * Real.exp (-y)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h1 := (hexp.comp (Tendsto.atTop_mul_const hε4 tendsto_id)).div_const (ε / 4)
        rw [zero_div] at h1
        have h2 : Tendsto (fun x : ℝ => Real.exp (-x * (ε / 4))) atTop (𝓝 0) := by
          have hneg : Tendsto (fun x : ℝ => (-(ε / 4)) * x) atTop atBot :=
            Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
          exact (Real.tendsto_exp_atBot.comp hneg).congr fun x => by dsimp only [Function.comp_def]; ring
        have hsum := (h1.add h2).const_mul 2
        rw [add_zero, mul_zero] at hsum
        refine hsum.congr fun x => ?_
        dsimp only [Function.comp_def, id_eq]
        rw [show -(x * (ε / 4)) = -x * (ε / 4) by ring]; field_simp [hε4.ne']
      refine ((hlim0.comp hn_top).eventually (Iio_mem_nhds one_pos)).mono fun j hj => ?_
      dsimp only [Function.comp_def] at hj
      have hmul := mul_le_mul_of_nonneg_right hj.le (Real.exp_pos ((φ (ψ j) : ℝ) * (ε / 4))).le
      rw [mul_assoc, ← Real.exp_add, show -(φ (ψ j) : ℝ) * (ε / 4) + (φ (ψ j) : ℝ) * (ε / 4) = 0 by ring,
        Real.exp_zero, mul_one, one_mul] at hmul
      exact hmul
    obtain ⟨j, hI_j, hD_j, hvar_j, hpack_j, hpoly_j⟩ :=
      (hev_I.and (hev_D.and (hev_var.and (hev_pack.and hev_poly)))).exists
    set m := ψ j
    set n := φ m
    have hn1 : 1 ≤ n := (hφ_prop m).1
    have hM := M_n_ge_two hn1 hR0
    have hM_pos : (0 : ℝ) < M_n n R := Nat.cast_pos.mpr (by omega)
    have hM_ge : Real.exp ((n : ℝ) * R) ≤ (M_n n R : ℝ) := Nat.le_ceil _
    have hS_pos : (0 : ℝ) < (S m).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hS_ne m))
    have hsub := constWeight_subcode_err_sum hn1 (hk_le m) hW0 hV_supp (C m) (S m) (hS_ne m) (hS_wt m) hη
    have hsum_le : ∑ i ∈ S m, condErr W (C m) i ≤ (M_n n R : ℝ) * avgErr W (C m) := by
      unfold avgErr
      rw [mul_inv_cancel_left₀ hM_pos.ne']
      exact Finset.sum_le_univ_sum_of_nonneg fun i =>
        Finset.sum_nonneg fun y _ => by
          split_ifs
          · exact chanProb_nonneg hW0 _ _
          · exact le_refl 0
    have hpack_ratio : Real.exp ((n : ℝ) * (I_P (wseq m) V + η)) ≤ (1 / 4) * ((S m).card : ℝ) := by
      have hS_ge : Real.exp ((n : ℝ) * R) / ((n : ℝ) + 1) ≤ ((S m).card : ℝ) :=
        le_trans (div_le_div_of_nonneg_right hM_ge (by positivity)) (hS_card m)
      have hexp_le : Real.exp ((n : ℝ) * (I_P (wseq m) V + η)) ≤ Real.exp ((n : ℝ) * (R - η)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h1 : Real.exp ((n : ℝ) * (R - η)) = Real.exp ((n : ℝ) * R) * Real.exp (-(n : ℝ) * η) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp ((n : ℝ) * R) * Real.exp (-(n : ℝ) * η) ≤ (1 / 4) * (Real.exp ((n : ℝ) * R) / ((n : ℝ) + 1)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have := mul_le_mul_of_nonneg_left hpack_j (Real.exp_pos ((n : ℝ) * R)).le
        linarith
      linarith
    set v1_m := ∑ i : Fin 2, inputProb (wseq m) i *
      ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / outDist (wseq m) V y)) ^ 2
    set v2_m := ∑ i : Fin 2, inputProb (wseq m) i *
      ∑ y : Fin 2, if V i y = 0 then 0 else V i y * (Real.log (V i y / W i y)) ^ 2
    have hvar_j' : v1_m + v2_m ≤ (C_V + Real.log (n : ℝ)) ^ 2 + C_W := hvar_bound j
    have hsub' : (((S m).card : ℝ) * (1 - (v1_m + v2_m) / ((n : ℝ) * η ^ 2)) -
        Real.exp ((n : ℝ) * (I_P (wseq m) V + η))) *
        Real.exp (-(n : ℝ) * (D_P (wseq m) V W + η)) ≤ ∑ i ∈ S m, condErr W (C m) i := hsub
    clear_value v1_m v2_m
    have hfactor_ge : (1 / 2) * ((S m).card : ℝ) ≤
        ((S m).card : ℝ) * (1 - (v1_m + v2_m) / ((n : ℝ) * η ^ 2)) -
        Real.exp ((n : ℝ) * (I_P (wseq m) V + η)) := by
      have hdiv_le : (v1_m + v2_m) / ((n : ℝ) * η ^ 2) ≤ 1 / 4 :=
        le_trans (div_le_div_of_nonneg_right hvar_j' (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg η))) hvar_j
      have h34 : (3 / 4 : ℝ) ≤ 1 - (v1_m + v2_m) / ((n : ℝ) * η ^ 2) := by linarith only [hdiv_le]
      have hmul := mul_le_mul_of_nonneg_left h34 hS_pos.le
      linarith only [hmul, hpack_ratio]
    have hD_exp : Real.exp (-(n : ℝ) * (S_bound b p R + 3 * ε / 4)) ≤
        Real.exp (-(n : ℝ) * (D_P (wseq m) V W + η)) := by
      apply Real.exp_le_exp.mpr
      have hη_le : η ≤ ε / 8 := min_le_right _ _
      have h1 : D_P (wseq m) V W + η ≤ S_bound b p R + 3 * ε / 4 := by linarith only [hD_j, hη_le]
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
      linarith only [h2]
    have havg_ge : Real.exp (-(n : ℝ) * (S_bound b p R + ε)) ≤ avgErr W (C m) := by
      have h1 : (1 / 2) * ((S m).card : ℝ) * Real.exp (-(n : ℝ) * (S_bound b p R + 3 * ε / 4)) ≤
          (M_n n R : ℝ) * avgErr W (C m) :=
        le_trans (mul_le_mul hfactor_ge hD_exp (Real.exp_pos _).le
          (le_trans (mul_nonneg (by norm_num) hS_pos.le) hfactor_ge))
          (le_trans hsub' hsum_le)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
      have h2 : (M_n n R : ℝ) / (2 * ((n : ℝ) + 1)) ≤ (1 / 2) * ((S m).card : ℝ) := by
        have hSc := hS_card m
        rw [div_le_iff₀ (by linarith only [hn1_pos] : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
        rw [div_le_iff₀ hn1_pos] at hSc
        linarith only [hSc]
      have h3 : (M_n n R : ℝ) * Real.exp (-(n : ℝ) * (S_bound b p R + ε)) ≤
          (M_n n R : ℝ) / (2 * ((n : ℝ) + 1)) * Real.exp (-(n : ℝ) * (S_bound b p R + 3 * ε / 4)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hn1_pos] : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
        have hrew : Real.exp (-(n : ℝ) * (S_bound b p R + ε)) * (2 * ((n : ℝ) + 1)) ≤
            Real.exp (-(n : ℝ) * (S_bound b p R + 3 * ε / 4)) := by
          have hmul := mul_le_mul_of_nonneg_left hpoly_j (Real.exp_pos (-(n : ℝ) * (S_bound b p R + ε))).le
          rw [← Real.exp_add] at hmul
          have hexp : -(n : ℝ) * (S_bound b p R + ε) + (n : ℝ) * (ε / 4) = -(n : ℝ) * (S_bound b p R + 3 * ε / 4) := by ring
          rwa [hexp] at hmul
        have hmul := mul_le_mul_of_nonneg_left hrew hM_pos.le
        linarith only [hmul]
      have h4 : (M_n n R : ℝ) * Real.exp (-(n : ℝ) * (S_bound b p R + ε)) ≤ (M_n n R : ℝ) * avgErr W (C m) :=
        le_trans h3 (le_trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) h1)
      exact le_of_mul_le_mul_left h4 hM_pos
    linarith only [havg_ge, havg_lt m]
  rcases le_total (E_sp R wStar (zChannel b)) (E_sp R wStar (bscChannel p)) with hle | hle
  · rw [min_eq_left hle] at hmin_le
    exact hcontra_of_state (zChannel b) hZ_valid.1 hZ_valid.2.1 hZ_valid.2.2.1 hZ_valid.2.2.2 hmin_le
      (fun m => lt_of_le_of_lt (le_max_left _ _) (hC_lt m))
  · rw [min_eq_right hle] at hmin_le
    exact hcontra_of_state (bscChannel p) hB_valid.1 hB_valid.2.1 hB_valid.2.2.1 hB_valid.2.2.2 hmin_le
      (fun m => lt_of_le_of_lt (le_max_right _ _) (hC_lt m))

end InfoTheory.PaperProofs.CompoundBscZReliability
