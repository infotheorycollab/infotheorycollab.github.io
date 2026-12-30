import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.Defs
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.ScalarEstimates
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.UniversalCoding
import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.FixedCompDual

/-!
# Appendix B: Reversing the Pair Bound via the Reveal Process (Lemma 1)

Proves:
1. Plotkin–Jensen lower bound on pairwise energy `F_z` (also used in Section V).
2. Constant-weight ambiguity expurgation on `Z_b`.
3. The exact finite-sum `Exp(1)` reveal-process ODE contradiction on a minimal violating shell.
4. Lemma 1 (`lemma1_reverse_pair_bound`): for `49/81 ≤ b < 1` and `0 < R ≤ rRate b`,
   `E_Z_minus b R ≤ F_minus R (zParam b)` and `E_Z_plus b R ≤ F_plus R (zParam b)`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.CompoundBscZReliability

open Real Finset Filter Topology

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma powerset_binom {n : ℕ} (S : Finset (Fin n)) (a c : ℝ) :
    ∑ Y ∈ S.powerset, a ^ Y.card * c ^ (S.card - Y.card) = (a + c) ^ S.card := by
  induction S using Finset.induction with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro Y1 h1 Y2 h2 h
        have hx1 : x ∉ Y1 := fun hm => hx (Finset.mem_powerset.mp h1 hm)
        have hx2 : x ∉ Y2 := fun hm => hx (Finset.mem_powerset.mp h2 hm)
        have := congrArg (fun T => T.erase x) h
        simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this)]
      rw [Finset.card_insert_of_notMem hx]
      have h1 : ∑ Y ∈ S.powerset, a ^ Y.card * c ^ (S.card + 1 - Y.card) =
          c * ∑ Y ∈ S.powerset, a ^ Y.card * c ^ (S.card - Y.card) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Y hY => ?_
        have hle : Y.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hY)
        rw [show S.card + 1 - Y.card = (S.card - Y.card) + 1 by omega, pow_succ]; ring
      have h2 : ∑ Y ∈ S.powerset, a ^ (insert x Y).card * c ^ (S.card + 1 - (insert x Y).card) =
          a * ∑ Y ∈ S.powerset, a ^ Y.card * c ^ (S.card - Y.card) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Y hY => ?_
        have hxY : x ∉ Y := fun h => hx (Finset.mem_powerset.mp hY h)
        rw [Finset.card_insert_of_notMem hxY, Nat.add_sub_add_right, pow_succ]; ring
      rw [h1, h2, ih, pow_succ]; ring
    · rw [Finset.disjoint_left]; intro Y hY hY'
      obtain ⟨Z, _, rfl⟩ := Finset.mem_image.mp hY'
      exact hx (Finset.mem_powerset.mp hY (Finset.mem_insert_self x Z))

/-! ### 1. Plotkin–Jensen Lower Bound on Pairwise Energy `F_z` -/

/-- Plotkin–Jensen lower bound on `F_z` for any code of size `N ≥ 2` and `0 < z < 1`:
    `((N - 1) / 2) * z ^ (n * N / (2 * (N - 1))) ≤ F_z z enc`. -/
lemma plotkin_jensen_F_z {n N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (enc : Fin N → (Fin n → Fin 2)) :
    (((N : ℝ) - 1) / 2) * z ^ ((n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1))) ≤ F_z z enc := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  -- Index set of ordered pairs (i, j) with i < j
  let P : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.1 < p.2)
  have hP_card : (P.card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    have h2P : 2 * P.card = N * (N - 1) := by
      have hne : (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).card = N * (N - 1) := by
        have hdiag : (Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2)).card = N := by
          have : Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2) =
              Finset.univ.image (fun i : Fin N => (i, i)) := by
            ext ⟨a, b⟩; simp [eq_comm]
          rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_fin]
        have htot : (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).card +
            (Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2)).card = N * N := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N × Fin N))) (fun p => p.1 = p.2)
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← ne_eq] at this
          omega
        have hsub : N * (N - 1) + N = N * N := by
          cases N with
          | zero => omega
          | succ m => simp [Nat.mul_succ, Nat.add_comm]
        omega
      have hsplit : Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2) =
          P ∪ Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1) := by
        ext ⟨a, b⟩; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint P (Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1)) := by
        rw [Finset.disjoint_filter]; intro ⟨a, b⟩ _ h1 h2; exact lt_asymm h1 h2
      have hswap : (Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1)).card = P.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨a, b⟩ hp; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
        · intro ⟨a, b⟩ hp; exact ⟨(b, a), by simpa [P] using hp, rfl⟩
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hswap] at hne
      omega
    have h2PR : (2 : ℝ) * (P.card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      have hcast : ((2 * P.card : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by exact_mod_cast h2P
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N)] at hcast
      simpa using hcast
    linarith
  have hP_pos : (0 : ℝ) < P.card := by rw [hP_card]; positivity
  -- Rewrite F_z in terms of P
  have hF_eq : F_z z enc = (N : ℝ)⁻¹ * ∑ p ∈ P, z ^ (hammingDist (enc p.1) (enc p.2)) := by
    unfold F_z
    congr 1
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  -- Plotkin bound on total Hamming distance over P
  have hsum_dist : ∑ p ∈ P, (hammingDist (enc p.1) (enc p.2) : ℝ) ≤ (n : ℝ) * (N : ℝ) ^ 2 / 4 := by
    have hcoord : ∑ p ∈ P, (hammingDist (enc p.1) (enc p.2) : ℝ) =
        ∑ k : Fin n, (((Finset.univ.filter (fun i : Fin N => enc i k = 1)).card : ℝ) *
          ((N : ℝ) - ((Finset.univ.filter (fun i : Fin N => enc i k = 1)).card : ℝ))) := by
      have h2sum : 2 * ∑ p ∈ P, (hammingDist (enc p.1) (enc p.2) : ℝ) =
          ∑ i : Fin N, ∑ j : Fin N, (hammingDist (enc i) (enc j) : ℝ) := by
        have hsymm : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1),
            (hammingDist (enc p.1) (enc p.2) : ℝ) =
            ∑ p ∈ P, (hammingDist (enc p.1) (enc p.2) : ℝ) := by
          refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro ⟨a, b⟩ hp; simpa [P] using hp
          · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
          · intro ⟨a, b⟩ hp; exact ⟨(b, a), by simpa [P] using hp, rfl⟩
          · intro ⟨a, b⟩ _; dsimp only; congr 1; unfold hammingDist; congr 1; ext k; simp [ne_comm]
        have hne_sum : ∑ i : Fin N, ∑ j : Fin N, (hammingDist (enc i) (enc j) : ℝ) =
            ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2),
              (hammingDist (enc p.1) (enc p.2) : ℝ) := by
          rw [← Fintype.sum_prod_type', Finset.sum_filter]
          refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
          by_cases hab : a = b
          · subst hab; simp [hammingDist]
          · simp [hab]
        have hsplit : Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2) =
            P ∪ Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1) := by
          ext ⟨a, b⟩; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          exact ne_iff_lt_or_gt
        have hdisj : Disjoint P (Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1)) := by
          rw [Finset.disjoint_filter]; intro ⟨a, b⟩ _ h1 h2; exact lt_asymm h1 h2
        rw [hne_sum, hsplit, Finset.sum_union hdisj, hsymm]; ring
      have hfull : ∑ i : Fin N, ∑ j : Fin N, (hammingDist (enc i) (enc j) : ℝ) =
          2 * ∑ k : Fin n, (((Finset.univ.filter (fun i : Fin N => enc i k = 1)).card : ℝ) *
            ((N : ℝ) - ((Finset.univ.filter (fun i : Fin N => enc i k = 1)).card : ℝ))) := by
        have hinner : ∀ i j : Fin N, (hammingDist (enc i) (enc j) : ℝ) =
            ∑ k : Fin n, if enc i k ≠ enc j k then (1 : ℝ) else 0 := by
          intro i j; unfold hammingDist; rw [Finset.card_filter]; push_cast; rfl
        simp_rw [hinner]
        trans ∑ k : Fin n, ∑ i : Fin N, ∑ j : Fin N, if enc i k ≠ enc j k then (1 : ℝ) else 0
        · trans ∑ i : Fin N, ∑ k : Fin n, ∑ j : Fin N, if enc i k ≠ enc j k then (1 : ℝ) else 0
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          set A := Finset.univ.filter (fun i : Fin N => enc i k = 1)
          set B := Finset.univ.filter (fun i : Fin N => enc i k = 0)
          have hAB_card : (B.card : ℝ) = (N : ℝ) - (A.card : ℝ) := by
            have hadd : A.card + B.card = N := by
              have hcompl : B = Finset.univ.filter (fun i : Fin N => ¬ (enc i k = 1)) := by
                ext i; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
                rcases fin2_cases (enc i k) with h | h <;> simp [h]
              rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
            have : (A.card : ℝ) + (B.card : ℝ) = (N : ℝ) := by exact_mod_cast hadd
            linarith
          rw [← hAB_card]
          have hbij : ∑ i : Fin N, ∑ j : Fin N, (if enc i k ≠ enc j k then (1 : ℝ) else 0) =
              (A.card : ℝ) * (B.card : ℝ) + (B.card : ℝ) * (A.card : ℝ) := by
            have h1 : ∀ i : Fin N, ∑ j : Fin N, (if enc i k ≠ enc j k then (1 : ℝ) else 0) =
                if enc i k = 1 then (B.card : ℝ) else (A.card : ℝ) := by
              intro i
              by_cases hi : enc i k = 1
              · rw [if_pos hi]
                have : ∀ j : Fin N, (enc i k ≠ enc j k) ↔ (enc j k = 0) := by
                  intro j; rw [hi]; rcases fin2_cases (enc j k) with h | h <;> simp [h]
                simp_rw [this]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              · rw [if_neg hi]
                have hi0 : enc i k = 0 := by rcases fin2_cases (enc i k) with h | h <;> simp_all
                have : ∀ j : Fin N, (enc i k ≠ enc j k) ↔ (enc j k = 1) := by
                  intro j; rw [hi0]; rcases fin2_cases (enc j k) with h | h <;> simp [h]
                simp_rw [this]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            simp_rw [h1]
            rw [Finset.sum_ite]
            simp only [Finset.sum_const, nsmul_eq_mul]
            have hcompl : Finset.univ.filter (fun i : Fin N => ¬ enc i k = 1) = B := by
              ext i; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases fin2_cases (enc i k) with h | h <;> simp [h]
            rw [hcompl]
          rw [hbij]; ring
      linarith
    rw [hcoord]
    calc ∑ k : Fin n, (((Finset.univ.filter (fun i : Fin N => enc i k = 1)).card : ℝ) *
          ((N : ℝ) - ((Finset.univ.filter (fun i : Fin N => enc i k = 1)).card : ℝ)))
        ≤ ∑ _k : Fin n, (N : ℝ) ^ 2 / 4 := by
          refine Finset.sum_le_sum fun k _ => ?_
          set c : ℝ := ((Finset.univ.filter (fun i : Fin N => enc i k = 1)).card : ℝ)
          nlinarith [sq_nonneg (c - (N : ℝ) / 2)]
      _ = (n : ℝ) * (N : ℝ) ^ 2 / 4 := by simp [mul_div_assoc]
  -- Average distance d_bar ≤ n N / (2 (N - 1))
  set d_bar : ℝ := (∑ p ∈ P, (hammingDist (enc p.1) (enc p.2) : ℝ)) / (P.card : ℝ)
  have hd_bar_le : d_bar ≤ (n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1)) := by
    rw [div_le_div_iff₀ hP_pos (by positivity)]
    rw [hP_card]
    have hmul := mul_le_mul_of_nonneg_right hsum_dist (by positivity : 0 ≤ 2 * ((N : ℝ) - 1))
    linarith
  -- Jensen via exp(x) ≥ 1 + x applied to (d_{ij} - d_bar) * log z
  have hJ : (P.card : ℝ) * z ^ d_bar ≤ ∑ p ∈ P, z ^ (hammingDist (enc p.1) (enc p.2)) := by
    have hsum_zero : ∑ p ∈ P, ((hammingDist (enc p.1) (enc p.2) : ℝ) - d_bar) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [d_bar]
      field_simp [hP_pos.ne']; ring
    have hterm : ∀ p ∈ P, z ^ d_bar * (1 + ((hammingDist (enc p.1) (enc p.2) : ℝ) - d_bar) * Real.log z) ≤
        z ^ (hammingDist (enc p.1) (enc p.2)) := by
      intro p _
      have hexp := Real.add_one_le_exp (((hammingDist (enc p.1) (enc p.2) : ℝ) - d_bar) * Real.log z)
      have hmul := mul_le_mul_of_nonneg_left hexp (Real.rpow_pos_of_pos hz0 d_bar).le
      have hrhs : z ^ d_bar * Real.exp (((hammingDist (enc p.1) (enc p.2) : ℝ) - d_bar) * Real.log z) =
          z ^ (hammingDist (enc p.1) (enc p.2)) := by
        rw [Real.rpow_def_of_pos hz0, ← Real.exp_add]
        rw [show Real.log z * d_bar + ((hammingDist (enc p.1) (enc p.2) : ℝ) - d_bar) * Real.log z =
            Real.log z * (hammingDist (enc p.1) (enc p.2) : ℝ) by ring]
        rw [Real.exp_mul, Real.exp_log hz0, Real.rpow_natCast]
      linarith
    have hsum := Finset.sum_le_sum hterm
    have hlhs : ∑ p ∈ P, z ^ d_bar * (1 + ((hammingDist (enc p.1) (enc p.2) : ℝ) - d_bar) * Real.log z) =
        (P.card : ℝ) * z ^ d_bar := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Finset.sum_mul, hsum_zero, zero_mul, add_zero, mul_comm]
    linarith
  -- Combine with z^{nN/(2(N-1))} ≤ z^{d_bar}
  have hz_mono : z ^ ((n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1))) ≤ z ^ d_bar :=
    Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le hd_bar_le
  rw [hF_eq]
  calc (((N : ℝ) - 1) / 2) * z ^ ((n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1)))
      ≤ (((N : ℝ) - 1) / 2) * z ^ d_bar :=
        mul_le_mul_of_nonneg_left hz_mono (by positivity)
    _ = (N : ℝ)⁻¹ * ((P.card : ℝ) * z ^ d_bar) := by
        rw [hP_card]; field_simp [hN_pos.ne']
    _ ≤ (N : ℝ)⁻¹ * ∑ p ∈ P, z ^ (hammingDist (enc p.1) (enc p.2)) :=
        mul_le_mul_of_nonneg_left hJ (inv_nonneg.mpr hN_pos.le)

/-! ### 2. Support Representation and Z-Channel Ambiguity Expurgation -/

/-- Support of a binary vector `x : Fin n → Fin 2` as a `Finset (Fin n)`. -/
def binSupp {n : ℕ} (x : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter (fun j => x j = 1)

/-- Indicator binary vector of a `Finset (Fin n)`. -/
def suppToVec {n : ℕ} (S : Finset (Fin n)) : Fin n → Fin 2 :=
  fun j => if j ∈ S then 1 else 0

lemma binSupp_card {n : ℕ} (x : Fin n → Fin 2) :
    (binSupp x).card = hammingWeight x := rfl

lemma binSupp_suppToVec {n : ℕ} (S : Finset (Fin n)) :
    binSupp (suppToVec S) = S := by
  ext j; simp [binSupp, suppToVec]

lemma suppToVec_binSupp {n : ℕ} (x : Fin n → Fin 2) :
    suppToVec (binSupp x) = x := by
  ext j; simp only [suppToVec, binSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases fin2_cases (x j) with h | h <;> simp [h]

lemma hammingDist_eq_two_sdiff_of_same_weight {n : ℕ} {x y : Fin n → Fin 2}
    (hwt : hammingWeight x = hammingWeight y) :
    hammingDist x y = 2 * (binSupp x \ binSupp y).card := by
  have hcard : (binSupp x).card = (binSupp y).card := hwt
  have hsdiff_eq : (binSupp y \ binSupp x).card = (binSupp x \ binSupp y).card := by
    have h1 := Finset.card_sdiff_add_card_inter (binSupp x) (binSupp y)
    have h2 := Finset.card_sdiff_add_card_inter (binSupp y) (binSupp x)
    rw [Finset.inter_comm] at h2
    omega
  have hdist : Finset.univ.filter (fun j => x j ≠ y j) =
      (binSupp x \ binSupp y) ∪ (binSupp y \ binSupp x) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff, binSupp]
    rcases fin2_cases (x j) with hx | hx <;> rcases fin2_cases (y j) with hy | hy <;> simp [hx, hy]
  have hdisj : Disjoint (binSupp x \ binSupp y) (binSupp y \ binSupp x) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  unfold hammingDist
  rw [hdist, Finset.card_union_of_disjoint hdisj, hsdiff_eq]; omega

lemma chanProb_zChannel_eq_of_subset {n : ℕ} {b : ℝ} (x y : Fin n → Fin 2) :
    chanProb n (zChannel b) x y =
      if binSupp y ⊆ binSupp x then
        (1 - b) ^ (binSupp y).card * b ^ ((binSupp x).card - (binSupp y).card)
      else 0 := by
  by_cases hsub : binSupp y ⊆ binSupp x
  · rw [if_pos hsub]
    unfold chanProb
    have hterm : ∀ j : Fin n, zChannel b (x j) (y j) =
        if j ∈ binSupp y then (1 - b) else if j ∈ binSupp x \ binSupp y then b else 1 := by
      intro j
      simp only [binSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      have hj : y j = 1 → x j = 1 := fun hy => by
        have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hy⟩)
        exact (Finset.mem_filter.mp this).2
      unfold zChannel
      rcases fin2_cases (x j) with hx | hx <;> rcases fin2_cases (y j) with hy | hy <;> simp_all
    simp_rw [hterm]
    have hdisj : Disjoint (binSupp y) (binSupp x \ binSupp y) := disjoint_sdiff_self_right
    have hprod : ∏ j : Fin n, (if j ∈ binSupp y then (1 - b) else if j ∈ binSupp x \ binSupp y then b else 1) =
        (∏ _j ∈ binSupp y, (1 - b)) * (∏ _j ∈ binSupp x \ binSupp y, b) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hfilt1 : Finset.univ.filter (fun j : Fin n => j ∈ binSupp y) = binSupp y := by
        ext j; simp
      have hfilt2 : (Finset.univ.filter (fun j : Fin n => j ∉ binSupp y)).filter
          (fun j : Fin n => j ∈ binSupp x \ binSupp y) = binSupp x \ binSupp y := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        tauto
      rw [hfilt1, Finset.prod_ite, hfilt2]
      simp [Finset.prod_const]
    rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hsub]
  · rw [if_neg hsub]
    rw [Finset.not_subset] at hsub
    obtain ⟨j, hjy, hjx⟩ := hsub
    unfold chanProb
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [binSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hjy hjx
    have hx0 : x j = 0 := by rcases fin2_cases (x j) with h | h <;> simp_all
    unfold zChannel; rw [hx0, hjy]; simp

/-- Ambiguity probability of codeword `m` in `enc` under `Z_b`: probability that the received
    output `y` has `binSupp y ⊆ binSupp (enc m')` for some other codeword `m' ≠ m`. -/
def ambigProb {n N : ℕ} (b : ℝ) (enc : Fin N → (Fin n → Fin 2)) (m : Fin N) : ℝ :=
  ∑ y : Fin n → Fin 2,
    if (∃ m' : Fin N, m' ≠ m ∧ binSupp y ⊆ binSupp (enc m')) then
      chanProb n (zChannel b) (enc m) y
    else 0

lemma ambigProb_nonneg {n N : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (enc : Fin N → (Fin n → Fin 2)) (m : Fin N) : 0 ≤ ambigProb b enc m := by
  unfold ambigProb
  refine Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun j _ => by unfold zChannel; split_ifs <;> linarith
  · exact le_refl 0

lemma ambigProb_le_one {n N : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (enc : Fin N → (Fin n → Fin 2)) (m : Fin N) : ambigProb b enc m ≤ 1 := by
  have hsum1 : ∑ y : Fin n → Fin 2, chanProb n (zChannel b) (enc m) y = 1 := by
    unfold chanProb
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Fin.sum_univ_two]
    unfold zChannel
    rcases fin2_cases (enc m j) with h | h <;> simp [h]
  rw [← hsum1]
  unfold ambigProb
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs
  · exact le_refl _
  · exact Finset.prod_nonneg fun j _ => by unfold zChannel; split_ifs <;> linarith

/-- Constant-weight ambiguity expurgation on `Z_b`:
    from any code `C : Code n M` (`M ≥ 1`), extract a constant-weight subcode of size `N`
    with `2 * (n + 1) * N ≥ M` and `ambigProb b enc m ≤ 4 * (n + 1) * avgErr (zChannel b) C`
    for every `m : Fin N`. -/
lemma zChannel_ambiguity_expurgation {n M : ℕ} [NeZero M] {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (C : DetCode n M) :
    ∃ (k N : ℕ) (_ : NeZero N) (enc : Fin N → (Fin n → Fin 2)),
      k ≤ n ∧ M ≤ 2 * (n + 1) * N ∧
      (∀ m : Fin N, hammingWeight (enc m) = k) ∧
      (∀ m : Fin N, ambigProb b enc m ≤ 4 * ((n : ℝ) + 1) * avgErr (zChannel b) C) := by
  -- 1. Pick largest weight class W_k
  have hpart : ∑ k ∈ Finset.range (n + 1),
      (Finset.univ.filter (fun m : Fin M => hammingWeight (C.enc m) = k)).card = M := by
    rw [← Finset.card_biUnion]
    · have : (Finset.range (n + 1)).biUnion
          (fun k => Finset.univ.filter (fun m : Fin M => hammingWeight (C.enc m) = k)) = Finset.univ := by
        ext m; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨hammingWeight (C.enc m), Nat.lt_succ_of_le (by
          unfold hammingWeight; exact le_trans (Finset.card_filter_le _ _) (by simp)), rfl⟩
      rw [this, Finset.card_fin]
    · intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]; intro m _ h1 h2; exact hne (h1.symm.trans h2)
  have hne_range : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun k => (Finset.univ.filter (fun m : Fin M => hammingWeight (C.enc m) = k)).card) hne_range
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
  set W := Finset.univ.filter (fun m : Fin M => hammingWeight (C.enc m) = k)
  have hW_card : M ≤ (n + 1) * W.card := by
    calc M = ∑ j ∈ Finset.range (n + 1),
              (Finset.univ.filter (fun m : Fin M => hammingWeight (C.enc m) = j)).card := hpart.symm
      _ ≤ ∑ _j ∈ Finset.range (n + 1), W.card := Finset.sum_le_sum fun j hj => hk_max j hj
      _ = (n + 1) * W.card := by simp
  have hW_pos : 0 < W.card := by
    have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    by_contra h0; push_neg at h0
    have : W.card = 0 := by omega
    rw [this, mul_zero] at hW_card; omega
  -- 2. Relate ambiguity sum on W to conditional error sum on W (factor 2)
  have hW_ambig_le : ∑ m ∈ W, (∑ y : Fin n → Fin 2,
      if (∃ m' ∈ W, m' ≠ m ∧ binSupp y ⊆ binSupp (C.enc m')) then
        chanProb n (zChannel b) (C.enc m) y else 0) ≤
      2 * ∑ m ∈ W, condErr (zChannel b) C m := by
    simp_rw [condErr]
    rw [Finset.sum_comm, Finset.sum_comm (s := W), Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    set R_y := W.filter (fun m => binSupp y ⊆ binSupp (C.enc m))
    have hq_eq : ∀ m ∈ R_y, chanProb n (zChannel b) (C.enc m) y =
        (1 - b) ^ (binSupp y).card * b ^ (k - (binSupp y).card) := by
      intro m hm
      have hmW : m ∈ W := (Finset.mem_filter.mp hm).1
      have hsub : binSupp y ⊆ binSupp (C.enc m) := (Finset.mem_filter.mp hm).2
      have hwt : (binSupp (C.enc m)).card = k := (Finset.mem_filter.mp hmW).2
      rw [chanProb_zChannel_eq_of_subset, if_pos hsub, hwt]
    set q := (1 - b) ^ (binSupp y).card * b ^ (k - (binSupp y).card)
    have hq_nn : 0 ≤ q := mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hb0 _)
    have hchan_zero : ∀ m ∈ W, m ∉ R_y → chanProb n (zChannel b) (C.enc m) y = 0 := by
      intro m hmW hmR
      have hnsub : ¬ binSupp y ⊆ binSupp (C.enc m) := fun hsub =>
        hmR (Finset.mem_filter.mpr ⟨hmW, hsub⟩)
      rw [chanProb_zChannel_eq_of_subset, if_neg hnsub]
    by_cases hR2 : 2 ≤ R_y.card
    · -- LHS ≤ R_y.card * q, RHS ≥ 2 * (R_y.card - 1) * q ≥ R_y.card * q
      have hlhs : ∑ m ∈ W, (if (∃ m' ∈ W, m' ≠ m ∧ binSupp y ⊆ binSupp (C.enc m')) then
          chanProb n (zChannel b) (C.enc m) y else 0) ≤ (R_y.card : ℝ) * q := by
        calc _ ≤ ∑ m ∈ W, chanProb n (zChannel b) (C.enc m) y := by
                refine Finset.sum_le_sum fun m _ => ?_
                split_ifs
                · exact le_refl _
                · exact Finset.prod_nonneg fun j _ => by unfold zChannel; split_ifs <;> linarith
          _ = ∑ m ∈ R_y, chanProb n (zChannel b) (C.enc m) y :=
                (Finset.sum_subset (Finset.filter_subset (fun m => binSupp y ⊆ binSupp (C.enc m)) W)
                  (fun m hmW hmR => hchan_zero m hmW hmR)).symm
          _ = (R_y.card : ℝ) * q := by
                rw [Finset.sum_congr rfl hq_eq, Finset.sum_const, nsmul_eq_mul]
      have hrhs : ((R_y.card : ℝ) - 1) * q ≤ ∑ m ∈ W, (if C.dec y ≠ m then chanProb n (zChannel b) (C.enc m) y else 0) := by
        have hsub_R : R_y.erase (C.dec y) ⊆ W := (Finset.erase_subset _ _).trans (Finset.filter_subset _ W)
        have hcard_er : R_y.card - 1 ≤ (R_y.erase (C.dec y)).card := Finset.pred_card_le_card_erase
        calc ((R_y.card : ℝ) - 1) * q
            ≤ ((R_y.erase (C.dec y)).card : ℝ) * q := by
              refine mul_le_mul_of_nonneg_right ?_ hq_nn
              have : (R_y.card - 1 : ℕ) ≤ (R_y.erase (C.dec y)).card := hcard_er
              have hcast : ((R_y.card - 1 : ℕ) : ℝ) ≤ ((R_y.erase (C.dec y)).card : ℝ) := by exact_mod_cast this
              rw [Nat.cast_sub (by omega : 1 ≤ R_y.card)] at hcast; simpa using hcast
          _ = ∑ m ∈ R_y.erase (C.dec y), chanProb n (zChannel b) (C.enc m) y := by
              rw [Finset.sum_congr rfl (fun m hm => hq_eq m (Finset.mem_of_mem_erase hm)),
                Finset.sum_const, nsmul_eq_mul]
          _ = ∑ m ∈ R_y.erase (C.dec y), (if C.dec y ≠ m then chanProb n (zChannel b) (C.enc m) y else 0) := by
              refine Finset.sum_congr rfl fun m hm => ?_
              rw [if_pos (Finset.ne_of_mem_erase hm).symm]
          _ ≤ ∑ m ∈ W, (if C.dec y ≠ m then chanProb n (zChannel b) (C.enc m) y else 0) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub_R fun m _ _ => ?_
              split_ifs
              · exact Finset.prod_nonneg fun j _ => by unfold zChannel; split_ifs <;> linarith
              · exact le_refl 0
      have h2R : (R_y.card : ℝ) ≤ 2 * ((R_y.card : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (R_y.card : ℝ) := by exact_mod_cast hR2
        linarith
      nlinarith
    · -- R_y.card ≤ 1: no m ∈ R_y can have another m' ∈ R_y, and m ∉ R_y has chanProb = 0
      have hlhs0 : ∑ m ∈ W, (if (∃ m' ∈ W, m' ≠ m ∧ binSupp y ⊆ binSupp (C.enc m')) then
          chanProb n (zChannel b) (C.enc m) y else 0) = 0 := by
        refine Finset.sum_eq_zero fun m hmW => ?_
        by_cases hmR : m ∈ R_y
        · rw [if_neg]
          rintro ⟨m', hm'W, hne, hsub'⟩
          have hm'R : m' ∈ R_y := Finset.mem_filter.mpr ⟨hm'W, hsub'⟩
          have hpair : ({m, m'} : Finset (Fin M)) ⊆ R_y := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hcard2 : 2 ≤ R_y.card := by
            have := Finset.card_le_card hpair
            rw [Finset.card_pair hne.symm] at this; exact this
          omega
        · split_ifs
          · exact hchan_zero m hmW hmR
          · rfl
      rw [hlhs0]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => ?_)
      split_ifs
      · exact Finset.prod_nonneg fun j _ => by unfold zChannel; split_ifs <;> linarith
      · exact le_refl 0
  -- 3. Markov expurgation: keep half of W with smallest ambiguity
  let aW : Fin M → ℝ := fun m => ∑ y : Fin n → Fin 2,
    if (∃ m' ∈ W, m' ≠ m ∧ binSupp y ⊆ binSupp (C.enc m')) then
      chanProb n (zChannel b) (C.enc m) y else 0
  have haW_nn : ∀ m, 0 ≤ aW m := fun m => Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact Finset.prod_nonneg fun j _ => by unfold zChannel; split_ifs <;> linarith
    · exact le_refl 0
  have hsum_aW : ∑ m ∈ W, aW m ≤ 2 * (M : ℝ) * avgErr (zChannel b) C := by
    have hcond_le : ∑ m ∈ W, condErr (zChannel b) C m ≤ (M : ℝ) * avgErr (zChannel b) C := by
      unfold avgErr
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
      rw [mul_inv_cancel_left₀ hM_pos.ne']
      refine Finset.sum_le_univ_sum_of_nonneg fun m => ?_
      unfold condErr
      exact Finset.sum_nonneg fun y _ => by
        split_ifs
        · exact Finset.prod_nonneg fun j _ => by unfold zChannel; split_ifs <;> linarith
        · exact le_refl 0
    linarith [hW_ambig_le]
  set B := 4 * ((n : ℝ) + 1) * avgErr (zChannel b) C
  set G := W.filter (fun m => aW m ≤ B)
  have hG_card : W.card ≤ 2 * G.card := by
    by_contra hlt; push_neg at hlt
    have hbad_card : W.card < 2 * (W \ G).card := by
      have hadd : (W \ G).card + G.card = W.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun m => aW m ≤ B) W)
      omega
    have hsum_bad : ((W \ G).card : ℝ) * B < ∑ m ∈ W \ G, aW m := by
      have hne : (W \ G).Nonempty := Finset.card_pos.mp (by omega)
      calc ((W \ G).card : ℝ) * B = ∑ _m ∈ W \ G, B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ m ∈ W \ G, aW m := Finset.sum_lt_sum_of_nonempty hne fun m hm => by
            have hmW : m ∈ W := (Finset.mem_sdiff.mp hm).1
            have hmG : m ∉ G := (Finset.mem_sdiff.mp hm).2
            by_contra hle; push_neg at hle
            exact hmG (Finset.mem_filter.mpr ⟨hmW, hle⟩)
    have hsub_sum : ∑ m ∈ W \ G, aW m ≤ ∑ m ∈ W, aW m :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun m _ _ => haW_nn m
    have hB_nn : 0 ≤ B := by
      dsimp only [B]
      have havg_nn : 0 ≤ avgErr (zChannel b) C := by
        unfold avgErr
        refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun m _ => ?_)
        unfold condErr
        exact Finset.sum_nonneg fun y _ => by
          split_ifs
          · exact Finset.prod_nonneg fun j _ => by unfold zChannel; split_ifs <;> linarith
          · exact le_refl 0
      positivity
    have hM_le_R : (M : ℝ) ≤ ((n : ℝ) + 1) * (W.card : ℝ) := by exact_mod_cast hW_card
    have hbad_R : (W.card : ℝ) < 2 * ((W \ G).card : ℝ) := by exact_mod_cast hbad_card
    have h1 : 2 * (M : ℝ) * avgErr (zChannel b) C ≤ ((W \ G).card : ℝ) * B := by
      dsimp only [B]
      have havg_nn : 0 ≤ avgErr (zChannel b) C := by
        unfold avgErr
        refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun m _ => ?_)
        unfold condErr
        exact Finset.sum_nonneg fun y _ => by
          split_ifs
          · exact Finset.prod_nonneg fun j _ => by unfold zChannel; split_ifs <;> linarith
          · exact le_refl 0
      nlinarith
    linarith
  have hG_pos : 0 < G.card := by omega
  let _ : NeZero G.card := ⟨hG_pos.ne'⟩
  let eG := G.orderEmbOfFin rfl
  refine ⟨k, G.card, ⟨hG_pos.ne'⟩, fun i => C.enc (eG i), hk_le, ?_, ?_, ?_⟩
  · calc M ≤ (n + 1) * W.card := hW_card
      _ ≤ (n + 1) * (2 * G.card) := Nat.mul_le_mul_left _ hG_card
      _ = 2 * (n + 1) * G.card := by ring
  · intro i
    have hiW : eG i ∈ W := (Finset.mem_filter.mp (G.orderEmbOfFin_mem rfl i)).1
    exact (Finset.mem_filter.mp hiW).2
  · intro i
    have hiG : eG i ∈ G := G.orderEmbOfFin_mem rfl i
    have hiB : aW (eG i) ≤ B := (Finset.mem_filter.mp hiG).2
    refine le_trans ?_ hiB
    unfold ambigProb
    dsimp only [aW]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs with h1 h2
    · exact le_refl _
    · exfalso; apply h2
      obtain ⟨j, hne, hsub⟩ := h1
      refine ⟨eG j, (Finset.mem_filter.mp (G.orderEmbOfFin_mem rfl j)).1, ?_, hsub⟩
      intro heq; exact hne (eG.injective heq)
    · exact Finset.prod_nonneg fun j _ => by unfold zChannel; split_ifs <;> linarith
    · exact le_refl 0

/-! ### 3. Finite-Sum Reveal Process on a Minimal Violating Shell -/

section RevealProcess

variable {n N : ℕ}

/-- Subset weight `g_Y(u) = (1 - e^{-u})^{|Y|} * e^{-u (m - |Y|)}` for a reveal set `Y`
    of size `|Y| ≤ m`. -/
private def revWeight (m : ℕ) (u : ℝ) (Y : Finset (Fin n)) : ℝ :=
  (1 - Real.exp (-u)) ^ Y.card * Real.exp (-u * ((m - Y.card : ℕ) : ℝ))

/-- Sum of `revWeight m u Y` over all `Y ⊆ A` (when `A.card = m`) equals `1`. -/
private lemma sum_revWeight_powerset (A : Finset (Fin n)) (u : ℝ) :
    ∑ Y ∈ A.powerset, revWeight A.card u Y = 1 := by
  have heq : ∀ Y ∈ A.powerset, revWeight A.card u Y =
      (1 - Real.exp (-u)) ^ Y.card * (Real.exp (-u)) ^ (A.card - Y.card) := by
    intro Y _
    unfold revWeight
    rw [← Real.exp_nat_mul]; congr 2; ring
  rw [Finset.sum_congr rfl heq, powerset_binom, sub_add_cancel, one_pow]

/-- Expected number of unrevealed elements `A.card - Y.card` under `revWeight A.card u Y`
    equals `A.card * e^{-u}`. -/
private lemma sum_revWeight_unrevealed (A : Finset (Fin n)) (u : ℝ) :
    ∑ Y ∈ A.powerset, revWeight A.card u Y * ((A.card - Y.card : ℕ) : ℝ) =
      (A.card : ℝ) * Real.exp (-u) := by
  have hsum_j : ∑ Y ∈ A.powerset, revWeight A.card u Y * ((A.card - Y.card : ℕ) : ℝ) =
      ∑ j ∈ A, ∑ Y ∈ (A.erase j).powerset, revWeight A.card u Y := by
    have hinner : ∀ Y ∈ A.powerset, revWeight A.card u Y * ((A.card - Y.card : ℕ) : ℝ) =
        ∑ j ∈ A, if j ∉ Y then revWeight A.card u Y else 0 := by
      intro Y hY
      have hsub : Y ⊆ A := Finset.mem_powerset.mp hY
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have : A.filter (fun j => j ∉ Y) = A \ Y := by ext j; simp [Finset.mem_sdiff]
      rw [this, Finset.card_sdiff_of_subset hsub]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Y; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
  rw [hsum_j]
  have hterm : ∀ j ∈ A, ∑ Y ∈ (A.erase j).powerset, revWeight A.card u Y = Real.exp (-u) := by
    intro j hj
    have hcard : A.card = (A.erase j).card + 1 := (Finset.card_erase_add_one hj).symm
    have hrew : ∀ Y ∈ (A.erase j).powerset,
        revWeight A.card u Y = Real.exp (-u) * revWeight (A.erase j).card u Y := by
      intro Y hY
      have hle : Y.card ≤ (A.erase j).card := Finset.card_le_card (Finset.mem_powerset.mp hY)
      unfold revWeight
      rw [hcard, show (A.erase j).card + 1 - Y.card = ((A.erase j).card - Y.card) + 1 by omega]
      push_cast
      rw [mul_add, mul_one, Real.exp_add]; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, sum_revWeight_powerset, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- Exact derivative of `revWeight m u Y` with respect to `u`, valid for all `u ∈ ℝ`. -/
private lemma hasDerivAt_revWeight {m : ℕ} {Y : Finset (Fin n)} (hY : Y.card ≤ m) (u : ℝ) :
    HasDerivAt (fun t => revWeight m t Y)
      ((∑ j ∈ Y, revWeight m u (Y.erase j)) - ((m - Y.card : ℕ) : ℝ) * revWeight m u Y) u := by
  set a := Y.card
  have h1 : HasDerivAt (fun t => 1 - Real.exp (-t)) (Real.exp (-u)) u := by
    have he : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
      (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    have hs := (hasDerivAt_const u (1 : ℝ)).fun_sub he
    convert hs using 1; ring
  have h2 : HasDerivAt (fun t => (1 - Real.exp (-t)) ^ a)
      ((a : ℝ) * (1 - Real.exp (-u)) ^ (a - 1) * Real.exp (-u)) u :=
    h1.pow a
  have h3 : HasDerivAt (fun t => Real.exp (-t * ((m - a : ℕ) : ℝ)))
      (-((m - a : ℕ) : ℝ) * Real.exp (-u * ((m - a : ℕ) : ℝ))) u := by
    have hl : HasDerivAt (fun t => -t * ((m - a : ℕ) : ℝ)) (-((m - a : ℕ) : ℝ)) u := by
      simpa using (hasDerivAt_neg u).mul_const ((m - a : ℕ) : ℝ)
    exact hl.exp.congr_deriv (by ring)
  have hprod := h2.mul h3
  have hsum_er : ∑ j ∈ Y, revWeight m u (Y.erase j) =
      (a : ℝ) * (1 - Real.exp (-u)) ^ (a - 1) * Real.exp (-u) * Real.exp (-u * ((m - a : ℕ) : ℝ)) := by
    by_cases hne : Y.Nonempty
    · have ha1 : 1 ≤ a := Finset.card_pos.mpr hne
      have hsub : m - (a - 1) = (m - a) + 1 := by omega
      have hterm : ∀ j ∈ Y, revWeight m u (Y.erase j) =
          (1 - Real.exp (-u)) ^ (a - 1) * Real.exp (-u) * Real.exp (-u * ((m - a : ℕ) : ℝ)) := by
        intro j hj
        unfold revWeight
        rw [Finset.card_erase_of_mem hj, hsub]
        push_cast; rw [mul_add, mul_one, Real.exp_add]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
    · have hY0 : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have ha0 : a = 0 := Finset.card_eq_zero.mpr hY0
      rw [hY0, Finset.sum_empty, ha0]; simp
  rw [hsum_er]
  unfold revWeight
  convert hprod using 1; ring

/-- Monotonicity of `E_u[1 / L_u]` in `u`: for `0 ≤ u ≤ T`, `E_u[1 / L_u] ≤ E_T[1 / L_T]`
    via the exact algebraic thinning coupling. -/
private lemma reveal_inv_L_mono
    {I : Finset (Fin n)} {S_sel : Finset (Fin N)}
    (enc : Fin N → (Fin n → Fin 2)) {m : ℕ}
    (hinter : ∀ U ∈ S_sel, (I ∩ binSupp (enc U)).card = m)
    {u T : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) :
    ∑ U ∈ S_sel, ∑ Y ∈ (I ∩ binSupp (enc U)).powerset,
      revWeight m u Y * ((S_sel.filter (fun V => Y ⊆ binSupp (enc V))).card : ℝ)⁻¹ ≤
    ∑ U ∈ S_sel, ∑ Y ∈ (I ∩ binSupp (enc U)).powerset,
      revWeight m T Y * ((S_sel.filter (fun V => Y ⊆ binSupp (enc V))).card : ℝ)⁻¹ := by
  refine Finset.sum_le_sum fun U hU => ?_
  set A := I ∩ binSupp (enc U)
  have hAcard : A.card = m := hinter U hU
  let L : Finset (Fin n) → ℕ := fun Y => (S_sel.filter (fun V => Y ⊆ binSupp (enc V))).card
  have hL_pos : ∀ Y ∈ A.powerset, 1 ≤ L Y := by
    intro Y hY
    exact Finset.card_pos.mpr ⟨U, Finset.mem_filter.mpr ⟨hU, (Finset.mem_powerset.mp hY).trans Finset.inter_subset_right⟩⟩
  have hL_anti : ∀ Y1 Y2 : Finset (Fin n), Y1 ⊆ Y2 → L Y2 ≤ L Y1 := by
    intro Y1 Y2 hsub
    refine Finset.card_le_card fun V hV => ?_
    simp only [Finset.mem_filter] at hV ⊢
    exact ⟨hV.1, hsub.trans hV.2⟩
  set p1 := 1 - Real.exp (-u)
  set p2 := 1 - Real.exp (-T)
  set q := 1 - Real.exp (-(T - u))
  have hp1_nn : 0 ≤ p1 := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hq_nn : 0 ≤ q := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h1p1 : 1 - p1 = Real.exp (-u) := by dsimp only [p1]; ring
  have h1q : 1 - q = Real.exp (-(T - u)) := by dsimp only [q]; ring
  have hprod_1 : (1 - p1) * (1 - q) = Real.exp (-T) := by
    rw [h1p1, h1q, ← Real.exp_add]; congr 1; ring
  have hsum_p : p1 + (1 - p1) * q = p2 := by
    have : p1 + (1 - p1) * q = 1 - (1 - p1) * (1 - q) := by ring
    rw [this, hprod_1]
  have hrev_eq : ∀ (t : ℝ) (Y : Finset (Fin n)), Y ⊆ A →
      revWeight m t Y = (1 - Real.exp (-t)) ^ Y.card * (Real.exp (-t)) ^ (A.card - Y.card) := by
    intro t Y _; unfold revWeight; rw [hAcard, ← Real.exp_nat_mul]; congr 2; ring
  have hbinom := @powerset_binom n
  calc ∑ Y ∈ A.powerset, revWeight m u Y * (L Y : ℝ)⁻¹
      = ∑ Y ∈ A.powerset, (∑ Z ∈ (A \ Y).powerset,
          p1 ^ Y.card * ((1 - p1) * q) ^ Z.card * (Real.exp (-T)) ^ (A.card - Y.card - Z.card) * (L Y : ℝ)⁻¹) := by
        refine Finset.sum_congr rfl fun Y hY => ?_
        have hYA : Y ⊆ A := Finset.mem_powerset.mp hY
        rw [hrev_eq u Y hYA]
        have h1 : ∑ Z ∈ (A \ Y).powerset, q ^ Z.card * (1 - q) ^ ((A \ Y).card - Z.card) = 1 := by
          rw [hbinom, add_sub_cancel, one_pow]
        calc p1 ^ Y.card * (Real.exp (-u)) ^ (A.card - Y.card) * (L Y : ℝ)⁻¹
            = p1 ^ Y.card * (Real.exp (-u)) ^ (A.card - Y.card) * (L Y : ℝ)⁻¹ *
                ∑ Z ∈ (A \ Y).powerset, q ^ Z.card * (1 - q) ^ ((A \ Y).card - Z.card) := by rw [h1, mul_one]
          _ = ∑ Z ∈ (A \ Y).powerset, p1 ^ Y.card * ((1 - p1) * q) ^ Z.card *
                (Real.exp (-T)) ^ (A.card - Y.card - Z.card) * (L Y : ℝ)⁻¹ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun Z hZ => ?_
              have hZ_sub : Z ⊆ A \ Y := Finset.mem_powerset.mp hZ
              have hZ_card : Z.card ≤ A.card - Y.card := by
                rw [← Finset.card_sdiff_of_subset hYA]; exact Finset.card_le_card hZ_sub
              rw [Finset.card_sdiff_of_subset hYA, ← hprod_1, mul_pow, mul_pow]
              have hsplit : (Real.exp (-u)) ^ (A.card - Y.card) =
                  (1 - p1) ^ Z.card * (1 - p1) ^ (A.card - Y.card - Z.card) := by
                rw [← pow_add, Nat.add_sub_of_le hZ_card, h1p1]
              rw [hsplit]; ring
    _ ≤ ∑ Y ∈ A.powerset, ∑ Z ∈ (A \ Y).powerset,
          p1 ^ Y.card * ((1 - p1) * q) ^ Z.card * (Real.exp (-T)) ^ (A.card - Y.card - Z.card) * (L (Y ∪ Z) : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun Y hY => Finset.sum_le_sum fun Z hZ => ?_
        have hYA : Y ⊆ A := Finset.mem_powerset.mp hY
        have hZA : Z ⊆ A := (Finset.mem_powerset.mp hZ).trans Finset.sdiff_subset
        have hYZ : Y ∪ Z ∈ A.powerset := Finset.mem_powerset.mpr (Finset.union_subset hYA hZA)
        have hinv : (L Y : ℝ)⁻¹ ≤ (L (Y ∪ Z) : ℝ)⁻¹ :=
          inv_anti₀ (Nat.cast_pos.mpr (hL_pos _ hYZ)) (Nat.cast_le.mpr (hL_anti Y (Y ∪ Z) Finset.subset_union_left))
        have hcoeff_nn : 0 ≤ p1 ^ Y.card * ((1 - p1) * q) ^ Z.card * (Real.exp (-T)) ^ (A.card - Y.card - Z.card) :=
          mul_nonneg (mul_nonneg (pow_nonneg hp1_nn _) (pow_nonneg (mul_nonneg (by rw [h1p1]; exact (Real.exp_pos _).le) hq_nn) _))
            (pow_nonneg (Real.exp_pos _).le _)
        exact mul_le_mul_of_nonneg_left hinv hcoeff_nn
    _ = ∑ Y' ∈ A.powerset, ∑ Y ∈ Y'.powerset,
          p1 ^ Y.card * ((1 - p1) * q) ^ (Y'.card - Y.card) * (Real.exp (-T)) ^ (A.card - Y'.card) * (L Y' : ℝ)⁻¹ := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_
        · rintro ⟨Y, Z⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
          exact ⟨Finset.union_subset hp.1 (hp.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
        · rintro ⟨Y1, Z1⟩ hp1 ⟨Y2, Z2⟩ hp2 heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨hu, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_powerset] at hp1 hp2
          have hdisj1 : Disjoint Y1 Z1 := disjoint_sdiff_self_right.mono_right hp1.2
          have hdisj2 : Disjoint Y1 Z2 := disjoint_sdiff_self_right.mono_right hp2.2
          have hZeq : Z1 = Z2 := by
            have h1 : (Y1 ∪ Z1) \ Y1 = Z1 := Finset.union_sdiff_cancel_left hdisj1
            have h2 : (Y1 ∪ Z2) \ Y1 = Z2 := Finset.union_sdiff_cancel_left hdisj2
            rw [← h1, hu, h2]
          subst hZeq; rfl
        · rintro ⟨Y', Y⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
          refine ⟨⟨Y, Y' \ Y⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_powerset]
            exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 (Subset.refl Y)⟩
          · simp [Finset.union_sdiff_of_subset hp.2]
        · rintro ⟨Y, Z⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
          have hdisj : Disjoint Y Z := disjoint_sdiff_self_right.mono_right hp.2
          have hcard : (Y ∪ Z).card = Y.card + Z.card := Finset.card_union_of_disjoint hdisj
          rw [hcard, Nat.add_sub_cancel_left, Nat.sub_add_eq]
    _ = ∑ Y' ∈ A.powerset, revWeight m T Y' * (L Y' : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun Y' hY' => ?_
        rw [hrev_eq T Y' (Finset.mem_powerset.mp hY')]
        have : ∑ Y ∈ Y'.powerset, p1 ^ Y.card * ((1 - p1) * q) ^ (Y'.card - Y.card) *
              (Real.exp (-T)) ^ (A.card - Y'.card) * (L Y' : ℝ)⁻¹ =
            (∑ Y ∈ Y'.powerset, p1 ^ Y.card * ((1 - p1) * q) ^ (Y'.card - Y.card)) *
              (Real.exp (-T)) ^ (A.card - Y'.card) * (L Y' : ℝ)⁻¹ := by
          rw [Finset.sum_mul, Finset.sum_mul]
        rw [this, hbinom, hsum_p]

/-- Helper: if `ambigProb b enc m < 1` for all `m`, then `enc` is injective. -/
private lemma enc_injective_of_ambigProb_lt_one {n N : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {enc : Fin N → (Fin n → Fin 2)} (hambig : ∀ m : Fin N, ambigProb b enc m < 1) :
    Function.Injective enc := by
  intro m1 m2 heq
  by_contra hne
  have h1 : ambigProb b enc m1 = 1 := by
    have hsum1 : ∑ y : Fin n → Fin 2, chanProb n (zChannel b) (enc m1) y = 1 := by
      unfold chanProb; rw [← Fintype.prod_sum]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [Fin.sum_univ_two]; unfold zChannel; rcases fin2_cases (enc m1 j) with h | h <;> simp [h]
    rw [← hsum1]
    unfold ambigProb
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hsub : binSupp y ⊆ binSupp (enc m1)
    · rw [if_pos ⟨m2, fun h => hne h.symm, by rw [← heq]; exact hsub⟩]
    · rw [chanProb_zChannel_eq_of_subset, if_neg hsub]; split_ifs <;> rfl
  linarith [hambig m1]

set_option maxHeartbeats 800000 in
/-- Core deterministic reveal-process lower bound on `log K / (n T)` for a minimal violating shell. -/
lemma reveal_process_log_K_lb
    {b ε : ℝ} (hb_lo : 49 / 81 ≤ b) (hb1 : b < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    {n N k d_half : ℕ} (hn : 1 ≤ n) (hk0 : 0 < k) (hkn : k < n)
    (hd1 : 1 ≤ d_half) (hdk : d_half ≤ k)
    (hs_half : (d_half : ℝ) / (n : ℝ) ≤ 1 / 2)
    (enc : Fin N → (Fin n → Fin 2))
    (hwt : ∀ m : Fin N, hammingWeight (enc m) = k)
    (hambig : ∀ m : Fin N, ambigProb b enc m ≤ ε)
    (m₀ : Fin N) (S_sel : Finset (Fin N))
    (hS_sub : ∀ U ∈ S_sel, U ≠ m₀ ∧ hammingDist (enc m₀) (enc U) = 2 * d_half)
    (hK_pos : 1 ≤ S_sel.card)
    (hK_lb : ε * Real.exp (Real.sqrt (n : ℝ)) ≤ (S_sel.card : ℝ) * b ^ d_half)
    (hmin : ∀ (m₁ : Fin N) (d' : ℕ), 1 ≤ d' → d' < d_half →
      ((Finset.univ.filter (fun m₂ : Fin N => m₂ ≠ m₁ ∧ hammingDist (enc m₁) (enc m₂) = 2 * d')).card : ℝ) * b ^ d' ≤
        ε * Real.exp (Real.sqrt (n : ℝ))) :
    let T := TParam b
    let s := (d_half : ℝ) / (n : ℝ)
    let δ := 1 / Real.sqrt (n : ℝ) +
      (1 / 2) * (Real.exp (-Real.sqrt (n : ℝ)) + ((n : ℝ) + 1) * Real.exp (-T * Real.sqrt (n : ℝ)))
    s - JRev b s - A0Rev * δ ≤ Real.log (S_sel.card : ℝ) / ((n : ℝ) * T) := by
  intro T s δ
  have hb0 : 0 < b := by linarith
  have hT_pos : 0 < T := (TParam_lt_of_ge_49_81 hb_lo hb1).1
  have hT_lt_lam : T < lambdaRev := by
    have := (TParam_lt_of_ge_49_81 hb_lo hb1).2
    unfold lambdaRev; linarith
  have hT_eq : T = -Real.log b := TParam_eq_neg_log hb0
  have hexp_negT : Real.exp (-T) = b := by rw [hT_eq, neg_neg, Real.exp_log hb0]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_R_pos : (0 : ℝ) < S_sel.card := Nat.cast_pos.mpr hK_pos
  set I := binSupp (enc m₀)
  have hI_card : I.card = k := hwt m₀
  set m := k - d_half
  set w : ℝ := (k : ℝ) / (n : ℝ)
  have hw0 : 0 < w := div_pos (Nat.cast_pos.mpr hk0) hn_pos
  have hw1 : w < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn)
  have hinter : ∀ U ∈ S_sel, (I ∩ binSupp (enc U)).card = m := by
    intro U hU
    have hdist := (hS_sub U hU).2
    have h2sdiff := hammingDist_eq_two_sdiff_of_same_weight ((hwt m₀).trans (hwt U).symm)
    have hsdiff : (I \ binSupp (enc U)).card = d_half := by dsimp only [I]; omega
    have hadd := Finset.card_sdiff_add_card_inter I (binSupp (enc U))
    omega
  have houtside : ∀ U ∈ S_sel, (binSupp (enc U) \ I).card = d_half := by
    intro U hU
    have hi := hinter U hU
    have hadd := Finset.card_sdiff_add_card_inter (binSupp (enc U)) I
    rw [Finset.inter_comm] at hadd
    have hUcard : (binSupp (enc U)).card = k := hwt U
    omega
  -- List L(Y) and active reveal sets Ω = {Y ⊆ I : L(Y) ≥ 1}
  let Lset : Finset (Fin n) → Finset (Fin N) := fun Y => S_sel.filter (fun U => Y ⊆ binSupp (enc U))
  let L : Finset (Fin n) → ℕ := fun Y => (Lset Y).card
  let Ω : Finset (Finset (Fin n)) := I.powerset.filter (fun Y => 1 ≤ L Y)
  have hY_le_m : ∀ Y ∈ Ω, Y.card ≤ m := by
    intro Y hY
    have hYI : Y ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
    have hL1 : 1 ≤ L Y := (Finset.mem_filter.mp hY).2
    obtain ⟨U, hU⟩ := Finset.card_pos.mp hL1
    have hUS : U ∈ S_sel := (Finset.mem_filter.mp hU).1
    have hYU : Y ⊆ binSupp (enc U) := (Finset.mem_filter.mp hU).2
    rw [← hinter U hUS]
    exact Finset.card_le_card (Finset.subset_inter hYI hYU)
  have hL_le_K : ∀ Y : Finset (Fin n), L Y ≤ S_sel.card := fun Y => Finset.card_filter_le _ _
  -- Marginal probability P_u(Y) = (L Y / K) * revWeight m u Y
  let P : ℝ → Finset (Fin n) → ℝ := fun u Y => ((L Y : ℝ) / (S_sel.card : ℝ)) * revWeight m u Y
  have hP_nn : ∀ u : ℝ, 0 ≤ u → ∀ Y ∈ Ω, 0 ≤ P u Y := by
    intro u hu0 Y _
    dsimp only [P, revWeight]
    have h1e : 0 ≤ 1 - Real.exp (-u) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hK_R_pos.le)
      (mul_nonneg (pow_nonneg h1e _) (Real.exp_pos _).le)
  -- Double counting: ∑_{Y ∈ Ω} P u Y * φ Y = K⁻¹ ∑_{U ∈ S_sel} ∑_{Y ⊆ I ∩ U} revWeight m u Y * φ Y
  have hdouble : ∀ (u : ℝ) (φ : Finset (Fin n) → ℝ),
      ∑ Y ∈ Ω, P u Y * φ Y =
      (S_sel.card : ℝ)⁻¹ * ∑ U ∈ S_sel, ∑ Y ∈ (I ∩ binSupp (enc U)).powerset, revWeight m u Y * φ Y := by
    intro u φ
    have hlhs : ∑ Y ∈ Ω, P u Y * φ Y =
        (S_sel.card : ℝ)⁻¹ * ∑ Y ∈ I.powerset, ∑ U ∈ Lset Y, revWeight m u Y * φ Y := by
      have hfilt : ∑ Y ∈ I.powerset, ∑ U ∈ Lset Y, revWeight m u Y * φ Y =
          ∑ Y ∈ Ω, ∑ U ∈ Lset Y, revWeight m u Y * φ Y := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun Y hYp hYΩ => ?_
        have hL0 : L Y = 0 := by
          by_contra hne; exact hYΩ (Finset.mem_filter.mpr ⟨hYp, by omega⟩)
        rw [Finset.card_eq_zero.mp hL0, Finset.sum_empty]
      rw [hfilt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      dsimp only [P, L]; ring
    rw [hlhs]; congr 1
    simp_rw [Lset, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Y; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
  have hP_sum_one : ∀ u : ℝ, ∑ Y ∈ Ω, P u Y = 1 := by
    intro u
    have := hdouble u (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    have h1 : ∀ U ∈ S_sel, ∑ Y ∈ (I ∩ binSupp (enc U)).powerset, revWeight m u Y = 1 := by
      intro U hU; rw [← hinter U hU]; exact sum_revWeight_powerset _ u
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hK_R_pos.ne']
  -- Step 1: E_u[1 / L] ≤ E_T[1 / L] ≤ exp(-√n)
  have hinvL_T : ∑ Y ∈ Ω, P T Y * (L Y : ℝ)⁻¹ ≤ Real.exp (-Real.sqrt (n : ℝ)) := by
    have hP_div : ∀ Y ∈ Ω, P T Y * (L Y : ℝ)⁻¹ =
        ((S_sel.card : ℝ) * b ^ d_half)⁻¹ * chanProb n (zChannel b) (enc m₀) (suppToVec Y) := by
      intro Y hY
      have hYI : Y ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
      have hL_pos : (0 : ℝ) < L Y := Nat.cast_pos.mpr (Finset.mem_filter.mp hY).2
      have hYle : Y.card ≤ m := hY_le_m Y hY
      rw [chanProb_zChannel_eq_of_subset, binSupp_suppToVec, if_pos hYI, hI_card]
      dsimp only [P, revWeight]
      rw [hexp_negT, show -T * ((m - Y.card : ℕ) : ℝ) = ((m - Y.card : ℕ) : ℝ) * (-T) by ring,
        Real.exp_nat_mul, hexp_negT]
      have hpow : b ^ (k - Y.card) = b ^ d_half * b ^ (m - Y.card) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      have hb_pow_ne : b ^ d_half ≠ 0 := pow_ne_zero d_half hb0.ne'
      field_simp [hL_pos.ne', hK_R_pos.ne', hb_pow_ne]
    rw [Finset.sum_congr rfl hP_div, ← Finset.mul_sum]
    have hsum_le_ambig : ∑ Y ∈ Ω, chanProb n (zChannel b) (enc m₀) (suppToVec Y) ≤ ambigProb b enc m₀ := by
      unfold ambigProb
      have hsub : Ω.image suppToVec ⊆ Finset.univ := Finset.subset_univ _
      calc ∑ Y ∈ Ω, chanProb n (zChannel b) (enc m₀) (suppToVec Y)
          = ∑ y ∈ Ω.image suppToVec, chanProb n (zChannel b) (enc m₀) y := by
            rw [Finset.sum_image]
            intro Y1 _ Y2 _ heq
            have := congr_arg binSupp heq
            simpa [binSupp_suppToVec] using this
        _ = ∑ y ∈ Ω.image suppToVec,
              if (∃ m' : Fin N, m' ≠ m₀ ∧ binSupp y ⊆ binSupp (enc m')) then
                chanProb n (zChannel b) (enc m₀) y else 0 := by
            refine Finset.sum_congr rfl fun y hy => ?_
            obtain ⟨Y, hYΩ, rfl⟩ := Finset.mem_image.mp hy
            rw [if_pos]
            obtain ⟨U, hU⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hYΩ).2
            exact ⟨U, (hS_sub U (Finset.mem_filter.mp hU).1).1, by rw [binSupp_suppToVec]; exact (Finset.mem_filter.mp hU).2⟩
        _ ≤ ∑ y : Fin n → Fin 2,
              if (∃ m' : Fin N, m' ≠ m₀ ∧ binSupp y ⊆ binSupp (enc m')) then
                chanProb n (zChannel b) (enc m₀) y else 0 := by
            refine Finset.sum_le_univ_sum_of_nonneg fun y => ?_
            split_ifs
            · exact Finset.prod_nonneg fun j _ => by unfold zChannel; split_ifs <;> linarith
            · exact le_refl 0
    have hKb_pos : 0 < (S_sel.card : ℝ) * b ^ d_half := mul_pos hK_R_pos (pow_pos hb0 _)
    calc ((S_sel.card : ℝ) * b ^ d_half)⁻¹ * ∑ Y ∈ Ω, chanProb n (zChannel b) (enc m₀) (suppToVec Y)
        ≤ ((S_sel.card : ℝ) * b ^ d_half)⁻¹ * ε :=
          mul_le_mul_of_nonneg_left (le_trans hsum_le_ambig (hambig m₀)) (inv_nonneg.mpr hKb_pos.le)
      _ ≤ Real.exp (-Real.sqrt (n : ℝ)) := by
          rw [inv_mul_le_iff₀ hKb_pos, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
          linarith
  have hinvL_u : ∀ u ∈ Set.Icc (0 : ℝ) T,
      ∑ Y ∈ Ω, P u Y * (L Y : ℝ)⁻¹ ≤ Real.exp (-Real.sqrt (n : ℝ)) := by
    intro u hu
    refine le_trans ?_ hinvL_T
    rw [hdouble u (fun Y => (L Y : ℝ)⁻¹), hdouble T (fun Y => (L Y : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (reveal_inv_L_mono enc hinter hu.1 hu.2) (inv_nonneg.mpr hK_R_pos.le)
  -- Step 2: Define f(u) = (n T)⁻¹ ∑ P_u(Y) log(K / L(Y))
  let f : ℝ → ℝ := fun u => ((n : ℝ) * T)⁻¹ * ∑ Y ∈ Ω, P u Y * Real.log ((S_sel.card : ℝ) / (L Y : ℝ))
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    have h0 : ∑ Y ∈ Ω, P 0 Y * Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun Y hY => ?_
      by_cases hY0 : Y = ∅
      · subst hY0
        have hL_eq : L ∅ = S_sel.card := by
          dsimp only [L, Lset]
          have : S_sel.filter (fun U => (∅ : Finset (Fin n)) ⊆ binSupp (enc U)) = S_sel := by
            ext U; simp
          rw [this]
        rw [hL_eq, div_self hK_R_pos.ne', Real.log_one, mul_zero]
      · have hcard_pos : 0 < Y.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hY0)
        dsimp only [P, revWeight]
        rw [neg_zero, Real.exp_zero, sub_self, zero_pow hcard_pos.ne', zero_mul, mul_zero, zero_mul]
    rw [h0, mul_zero]
  have hfT_le : f T ≤ Real.log (S_sel.card : ℝ) / ((n : ℝ) * T) := by
    dsimp only [f]
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_nonneg hn_pos.le hT_pos.le))
    calc ∑ Y ∈ Ω, P T Y * Real.log ((S_sel.card : ℝ) / (L Y : ℝ))
        ≤ ∑ Y ∈ Ω, P T Y * Real.log (S_sel.card : ℝ) := by
          refine Finset.sum_le_sum fun Y hY => ?_
          have hL1 : (1 : ℝ) ≤ (L Y : ℝ) := Nat.one_le_cast.mpr (Finset.mem_filter.mp hY).2
          have hdiv : (S_sel.card : ℝ) / (L Y : ℝ) ≤ (S_sel.card : ℝ) := div_le_self hK_R_pos.le hL1
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hK_R_pos (by linarith)) hdiv)
            (hP_nn T hT_pos.le Y hY)
      _ = (∑ Y ∈ Ω, P T Y) * Real.log (S_sel.card : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = Real.log (S_sel.card : ℝ) := by rw [hP_sum_one T, one_mul]
  -- Step 3: Posterior inclusion probabilities r_j(Y) and variance lower bound
  let rj : Finset (Fin n) → Fin n → ℝ := fun Y j =>
    (((Lset Y).filter (fun U => j ∈ binSupp (enc U))).card : ℝ) / (L Y : ℝ)
  have hrj_bounds : ∀ Y ∈ Ω, ∀ j : Fin n, 0 ≤ rj Y j ∧ rj Y j ≤ 1 := by
    intro Y hY j
    have hL_pos : (0 : ℝ) < L Y := Nat.cast_pos.mpr (Finset.mem_filter.mp hY).2
    refine ⟨div_nonneg (Nat.cast_nonneg _) hL_pos.le, (div_le_one hL_pos).mpr ?_⟩
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  -- Pairwise distance identity for fixed Y ∈ Ω
  have hdist_id : ∀ Y ∈ Ω,
      ((L Y : ℝ) ^ 2)⁻¹ * ∑ U1 ∈ Lset Y, ∑ U2 ∈ Lset Y, (hammingDist (enc U1) (enc U2) : ℝ) / (2 * (n : ℝ)) =
      (n : ℝ)⁻¹ * ∑ j : Fin n, rj Y j * (1 - rj Y j) := by
    intro Y hY
    have hL_pos : (0 : ℝ) < L Y := Nat.cast_pos.mpr (Finset.mem_filter.mp hY).2
    have hsum_d : ∑ U1 ∈ Lset Y, ∑ U2 ∈ Lset Y, (hammingDist (enc U1) (enc U2) : ℝ) =
        2 * (L Y : ℝ) ^ 2 * ∑ j : Fin n, rj Y j * (1 - rj Y j) := by
      have hinner : ∀ U1 U2 : Fin N, (hammingDist (enc U1) (enc U2) : ℝ) =
          ∑ j : Fin n, if enc U1 j ≠ enc U2 j then (1 : ℝ) else 0 := by
        intro U1 U2; unfold hammingDist; rw [Finset.card_filter]; push_cast; rfl
      simp_rw [hinner]
      trans ∑ j : Fin n, ∑ U1 ∈ Lset Y, ∑ U2 ∈ Lset Y, if enc U1 j ≠ enc U2 j then (1 : ℝ) else 0
      · trans ∑ U1 ∈ Lset Y, ∑ j : Fin n, ∑ U2 ∈ Lset Y, if enc U1 j ≠ enc U2 j then (1 : ℝ) else 0
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        set A := (Lset Y).filter (fun U => j ∈ binSupp (enc U))
        set B := (Lset Y).filter (fun U => j ∉ binSupp (enc U))
        have hAB : (B.card : ℝ) = (L Y : ℝ) - (A.card : ℝ) := by
          have hadd : A.card + B.card = L Y := Finset.card_filter_add_card_filter_not _
          have : (A.card : ℝ) + (B.card : ℝ) = (L Y : ℝ) := by exact_mod_cast hadd
          linarith
        have h1 : ∀ U1 ∈ Lset Y, ∑ U2 ∈ Lset Y, (if enc U1 j ≠ enc U2 j then (1 : ℝ) else 0) =
            if j ∈ binSupp (enc U1) then (B.card : ℝ) else (A.card : ℝ) := by
          intro U1 _
          by_cases h1j : j ∈ binSupp (enc U1)
          · rw [if_pos h1j]
            have hu1 : enc U1 j = 1 := (Finset.mem_filter.mp h1j).2
            have heq : ∀ U2, (enc U1 j ≠ enc U2 j) ↔ (j ∉ binSupp (enc U2)) := by
              intro U2; rw [hu1]; simp only [binSupp, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases fin2_cases (enc U2 j) with h | h <;> simp [h]
            simp_rw [heq]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          · rw [if_neg h1j]
            have hu0 : enc U1 j = 0 := by
              simp only [binSupp, Finset.mem_filter, Finset.mem_univ, true_and] at h1j
              rcases fin2_cases (enc U1 j) with h | h <;> simp_all
            have heq : ∀ U2, (enc U1 j ≠ enc U2 j) ↔ (j ∈ binSupp (enc U2)) := by
              intro U2; rw [hu0]; simp only [binSupp, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases fin2_cases (enc U2 j) with h | h <;> simp [h]
            simp_rw [heq]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        dsimp only [rj]
        change (A.card : ℝ) * (B.card : ℝ) + (B.card : ℝ) * (A.card : ℝ) =
            2 * (L Y : ℝ) ^ 2 * ((A.card : ℝ) / (L Y : ℝ) * (1 - (A.card : ℝ) / (L Y : ℝ)))
        rw [hAB]; field_simp [hL_pos.ne']; ring
    have hpull : ∑ U1 ∈ Lset Y, ∑ U2 ∈ Lset Y, (hammingDist (enc U1) (enc U2) : ℝ) / (2 * (n : ℝ)) =
        (∑ U1 ∈ Lset Y, ∑ U2 ∈ Lset Y, (hammingDist (enc U1) (enc U2) : ℝ)) / (2 * (n : ℝ)) := by
      simp_rw [← Finset.sum_div]
    rw [hpull, hsum_d]; field_simp [hL_pos.ne', hn_pos.ne']
  -- Pointwise lower bound on posterior distance for each Y ∈ Ω via minimality of d_half
  have hpost_lb : ∀ Y ∈ Ω,
      s - Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) / ((n : ℝ) * T) - 1 / Real.sqrt (n : ℝ) -
        (1 / 2) * ((L Y : ℝ)⁻¹ + ((n : ℝ) + 1) * Real.exp (-T * Real.sqrt (n : ℝ))) ≤
      (n : ℝ)⁻¹ * ∑ j : Fin n, rj Y j * (1 - rj Y j) := by
    intro Y hY
    rw [← hdist_id Y hY]
    have hL_pos : (0 : ℝ) < L Y := Nat.cast_pos.mpr (Finset.mem_filter.mp hY).2
    set θ := s - Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) / ((n : ℝ) * T) - 1 / Real.sqrt (n : ℝ)
    have hθ_le_s : θ ≤ s := by
      have hLle : (L Y : ℝ) ≤ (S_sel.card : ℝ) := Nat.cast_le.mpr (hL_le_K Y)
      have hlog_nn : 0 ≤ Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) :=
        Real.log_nonneg ((one_le_div hL_pos).mpr hLle)
      have hdiv_nn : 0 ≤ Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) / ((n : ℝ) * T) :=
        div_nonneg hlog_nn (mul_nonneg hn_pos.le hT_pos.le)
      have hrt_nn : 0 ≤ 1 / Real.sqrt (n : ℝ) := div_nonneg zero_le_one (Real.sqrt_nonneg _)
      dsimp only [θ]; linarith
    have hθ_le_half : θ ≤ 1 / 2 := le_trans hθ_le_s hs_half
    -- For each U1 ∈ Lset Y, bound the number of U2 ∈ Lset Y with d_H/(2n) < θ
    have hU1_bound : ∀ U1 ∈ Lset Y,
        θ - (1 / 2) * ((L Y : ℝ)⁻¹ + ((n : ℝ) + 1) * Real.exp (-T * Real.sqrt (n : ℝ))) ≤
        (L Y : ℝ)⁻¹ * ∑ U2 ∈ Lset Y, (hammingDist (enc U1) (enc U2) : ℝ) / (2 * (n : ℝ)) := by
      intro U1 hU1
      set Bad := (Lset Y).filter (fun U2 => (hammingDist (enc U1) (enc U2) : ℝ) / (2 * (n : ℝ)) < θ)
      have hBad_card : (Bad.card : ℝ) ≤ 1 + (L Y : ℝ) * ((n : ℝ) + 1) * Real.exp (-T * Real.sqrt (n : ℝ)) := by
        -- Partition Bad into {U1} and shells d' with 1 ≤ d' < n * θ (so d' < d_half)
        have hBad_sub : Bad ⊆ {U1} ∪ (Finset.range (n + 1)).biUnion (fun d' =>
            if 1 ≤ d' ∧ (d' : ℝ) < (n : ℝ) * θ then
              Finset.univ.filter (fun U2 : Fin N => U2 ≠ U1 ∧ hammingDist (enc U1) (enc U2) = 2 * d')
            else ∅) := by
          intro U2 hU2
          simp only [Bad, Finset.mem_filter] at hU2
          rw [Finset.mem_union, Finset.mem_singleton]
          by_cases heq : U2 = U1
          · exact Or.inl heq
          · right
            have h2sdiff := hammingDist_eq_two_sdiff_of_same_weight ((hwt U1).trans (hwt U2).symm)
            set d' := (binSupp (enc U1) \ binSupp (enc U2)).card
            have hd'_pos : 1 ≤ d' := by
              by_contra h0; push_neg at h0
              have hd0 : d' = 0 := by omega
              have hdist0 : hammingDist (enc U1) (enc U2) = 0 := by rw [h2sdiff, hd0]
              have hsupp_eq : enc U1 = enc U2 := by
                funext j
                by_contra hne_j
                have hmem : j ∈ Finset.univ.filter (fun k : Fin n => enc U1 k ≠ enc U2 k) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
                have hpos : 0 < hammingDist (enc U1) (enc U2) := Finset.card_pos.mpr ⟨j, hmem⟩
                omega
              have hinj := enc_injective_of_ambigProb_lt_one hb0.le hb1.le
                (fun m => lt_of_le_of_lt (hambig m) hε1)
              exact heq (hinj hsupp_eq.symm)
            refine Finset.mem_biUnion.mpr ⟨d', Finset.mem_range.mpr ?_, ?_⟩
            · have : d' ≤ n := by
                dsimp only [d']
                exact le_trans (Finset.card_le_card Finset.sdiff_subset)
                  (le_trans (Finset.card_filter_le _ _) (by simp))
              omega
            · have hd'_lt : (d' : ℝ) < (n : ℝ) * θ := by
                have hlt := hU2.2
                rw [h2sdiff] at hlt
                have : ((2 * d' : ℕ) : ℝ) / (2 * (n : ℝ)) = (d' : ℝ) / (n : ℝ) := by
                  push_cast; field_simp [hn_pos.ne']
                rw [this, div_lt_iff₀ hn_pos] at hlt; linarith
              rw [if_pos ⟨hd'_pos, hd'_lt⟩]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ U2, heq, h2sdiff⟩
        have hcard_le := Finset.card_le_card hBad_sub
        have h1 : (Bad.card : ℝ) ≤ 1 + ∑ d' ∈ Finset.range (n + 1),
            if 1 ≤ d' ∧ (d' : ℝ) < (n : ℝ) * θ then
              ((Finset.univ.filter (fun U2 : Fin N => U2 ≠ U1 ∧ hammingDist (enc U1) (enc U2) = 2 * d')).card : ℝ)
            else 0 := by
          have hu := le_trans hcard_le (Finset.card_union_le _ _)
          have hbi := Finset.card_biUnion_le (s := Finset.range (n + 1)) (t := fun d' =>
            if 1 ≤ d' ∧ (d' : ℝ) < (n : ℝ) * θ then
              Finset.univ.filter (fun U2 : Fin N => U2 ≠ U1 ∧ hammingDist (enc U1) (enc U2) = 2 * d')
            else ∅)
          rw [Finset.card_singleton] at hu
          have hnat : Bad.card ≤ 1 + ∑ d' ∈ Finset.range (n + 1),
              (if 1 ≤ d' ∧ (d' : ℝ) < (n : ℝ) * θ then
                (Finset.univ.filter (fun U2 : Fin N => U2 ≠ U1 ∧ hammingDist (enc U1) (enc U2) = 2 * d')).card
              else 0) := by
            refine le_trans hu (Nat.add_le_add_left (le_trans hbi (le_of_eq ?_)) 1)
            refine Finset.sum_congr rfl fun d' _ => by split_ifs <;> simp
          have hcast : (Bad.card : ℝ) ≤ ((1 + ∑ d' ∈ Finset.range (n + 1),
              (if 1 ≤ d' ∧ (d' : ℝ) < (n : ℝ) * θ then
                (Finset.univ.filter (fun U2 : Fin N => U2 ≠ U1 ∧ hammingDist (enc U1) (enc U2) = 2 * d')).card
              else 0) : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at hcast
          exact hcast
        refine le_trans h1 ?_
        have hsum_le : ∑ d' ∈ Finset.range (n + 1),
            (if 1 ≤ d' ∧ (d' : ℝ) < (n : ℝ) * θ then
              ((Finset.univ.filter (fun U2 : Fin N => U2 ≠ U1 ∧ hammingDist (enc U1) (enc U2) = 2 * d')).card : ℝ)
            else 0) ≤
            ∑ _d' ∈ Finset.range (n + 1), (L Y : ℝ) * Real.exp (-T * Real.sqrt (n : ℝ)) := by
          refine Finset.sum_le_sum fun d' _ => ?_
          split_ifs with hcond
          · have hd'_lt_dh : d' < d_half := by
              have hns : (n : ℝ) * θ ≤ (d_half : ℝ) := by
                have := mul_le_mul_of_nonneg_left hθ_le_s hn_pos.le
                dsimp only [s] at this
                rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
              have : (d' : ℝ) < (d_half : ℝ) := lt_of_lt_of_le hcond.2 hns
              exact_mod_cast this
            have hsh := hmin U1 d' hcond.1 hd'_lt_dh
            have hsh2 : ((Finset.univ.filter (fun U2 : Fin N => U2 ≠ U1 ∧ hammingDist (enc U1) (enc U2) = 2 * d')).card : ℝ) * b ^ d' ≤
                (S_sel.card : ℝ) * b ^ d_half := le_trans hsh hK_lb
            have hdiv : ((Finset.univ.filter (fun U2 : Fin N => U2 ≠ U1 ∧ hammingDist (enc U1) (enc U2) = 2 * d')).card : ℝ) ≤
                (S_sel.card : ℝ) * b ^ (d_half - d') := by
              have hpow : b ^ d_half = b ^ (d_half - d') * b ^ d' := by
                rw [← pow_add, Nat.sub_add_cancel hd'_lt_dh.le]
              rw [hpow, ← mul_assoc] at hsh2
              exact le_of_mul_le_mul_right hsh2 (pow_pos hb0 d')
            refine le_trans hdiv ?_
            have hb_exp : b ^ (d_half - d') = Real.exp (-T * ((d_half - d' : ℕ) : ℝ)) := by
              rw [← hexp_negT, ← Real.exp_nat_mul]; congr 1; ring
            rw [hb_exp]
            have hdiff_gt : Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) / T + Real.sqrt (n : ℝ) ≤
                ((d_half - d' : ℕ) : ℝ) := by
              rw [Nat.cast_sub hd'_lt_dh.le]
              have h1' : (n : ℝ) * θ = (d_half : ℝ) - Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) / T - Real.sqrt (n : ℝ) := by
                dsimp only [θ, s]
                have hrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
                have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
                field_simp [hn_pos.ne', hT_pos.ne', hrt_pos.ne']
                nlinarith [hrt_sq]
              linarith [hcond.2]
            have hexp_le : Real.exp (-T * ((d_half - d' : ℕ) : ℝ)) ≤
                ((L Y : ℝ) / (S_sel.card : ℝ)) * Real.exp (-T * Real.sqrt (n : ℝ)) := by
              have harg : -T * ((d_half - d' : ℕ) : ℝ) ≤
                  Real.log ((L Y : ℝ) / (S_sel.card : ℝ)) + (-T * Real.sqrt (n : ℝ)) := by
                have hlog_inv : Real.log ((L Y : ℝ) / (S_sel.card : ℝ)) = -Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) := by
                  rw [← Real.log_inv, inv_div]
                rw [hlog_inv]
                have hmul := mul_le_mul_of_nonpos_left hdiff_gt (neg_nonpos.mpr hT_pos.le)
                have hsimp : -T * (Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) / T + Real.sqrt (n : ℝ)) =
                    -Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) + (-T * Real.sqrt (n : ℝ)) := by
                  field_simp [hT_pos.ne']; ring
                linarith
              calc Real.exp (-T * ((d_half - d' : ℕ) : ℝ))
                  ≤ Real.exp (Real.log ((L Y : ℝ) / (S_sel.card : ℝ)) + (-T * Real.sqrt (n : ℝ))) :=
                    Real.exp_le_exp.mpr harg
                _ = ((L Y : ℝ) / (S_sel.card : ℝ)) * Real.exp (-T * Real.sqrt (n : ℝ)) := by
                    rw [Real.exp_add, Real.exp_log (div_pos hL_pos hK_R_pos)]
            have hmul := mul_le_mul_of_nonneg_left hexp_le hK_R_pos.le
            have hsimp : (S_sel.card : ℝ) * (((L Y : ℝ) / (S_sel.card : ℝ)) * Real.exp (-T * Real.sqrt (n : ℝ))) =
                (L Y : ℝ) * Real.exp (-T * Real.sqrt (n : ℝ)) := by
              field_simp [hK_R_pos.ne']
            linarith
          · exact mul_nonneg hL_pos.le (Real.exp_pos _).le
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
        push_cast at hsum_le
        linarith
      -- Pointwise inequality: d_H/(2n) ≥ θ - (1/2) * 1[U2 ∈ Bad]
      have hpt : ∀ U2 ∈ Lset Y,
          θ - (if U2 ∈ Bad then (1 / 2 : ℝ) else 0) ≤ (hammingDist (enc U1) (enc U2) : ℝ) / (2 * (n : ℝ)) := by
        intro U2 hU2
        by_cases hB : U2 ∈ Bad
        · rw [if_pos hB]
          have hnn : 0 ≤ (hammingDist (enc U1) (enc U2) : ℝ) / (2 * (n : ℝ)) := by positivity
          linarith
        · rw [if_neg hB]
          have hge : θ ≤ (hammingDist (enc U1) (enc U2) : ℝ) / (2 * (n : ℝ)) := by
            by_contra hlt; push_neg at hlt
            exact hB (Finset.mem_filter.mpr ⟨hU2, hlt⟩)
          linarith
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hL_pos.le)
      have hlhs : (L Y : ℝ)⁻¹ * ((L Y : ℝ) * θ - (Bad.card : ℝ) * (1 / 2)) =
          θ - (1 / 2) * ((L Y : ℝ)⁻¹ * (Bad.card : ℝ)) := by
        field_simp [hL_pos.ne']
      have hBad_div : (L Y : ℝ)⁻¹ * (Bad.card : ℝ) ≤ (L Y : ℝ)⁻¹ + ((n : ℝ) + 1) * Real.exp (-T * Real.sqrt (n : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hBad_card (inv_nonneg.mpr hL_pos.le)
        have h2 : (L Y : ℝ)⁻¹ * (1 + (L Y : ℝ) * ((n : ℝ) + 1) * Real.exp (-T * Real.sqrt (n : ℝ))) =
            (L Y : ℝ)⁻¹ + ((n : ℝ) + 1) * Real.exp (-T * Real.sqrt (n : ℝ)) := by
          field_simp [hL_pos.ne']
        linarith
      linarith
    have hsumU1 := Finset.sum_le_sum hU1_bound
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsumU1
    have hmul := mul_le_mul_of_nonneg_left hsumU1 (inv_nonneg.mpr hL_pos.le)
    have hlhs : (L Y : ℝ)⁻¹ * ((L Y : ℝ) * (θ - (1 / 2) * ((L Y : ℝ)⁻¹ + ((n : ℝ) + 1) * Real.exp (-T * Real.sqrt (n : ℝ))))) =
        θ - (1 / 2) * ((L Y : ℝ)⁻¹ + ((n : ℝ) + 1) * Real.exp (-T * Real.sqrt (n : ℝ))) := by
      field_simp [hL_pos.ne']
    have hrhs : (L Y : ℝ)⁻¹ * ((L Y : ℝ)⁻¹ * ∑ U1 ∈ Lset Y, ∑ U2 ∈ Lset Y, (hammingDist (enc U1) (enc U2) : ℝ) / (2 * (n : ℝ))) =
        ((L Y : ℝ) ^ 2)⁻¹ * ∑ U1 ∈ Lset Y, ∑ U2 ∈ Lset Y, (hammingDist (enc U1) (enc U2) : ℝ) / (2 * (n : ℝ)) := by
      rw [← mul_assoc, ← mul_inv, sq]
    linarith
  -- Step 4: Outside I, ∑_{j ∉ I} r_j = d_half, Cauchy-Schwarz gives n⁻¹ ∑_{j ∉ I} r_j(1 - r_j) ≤ s - s^2/(1 - w)
  have houtside_cs : ∀ Y ∈ Ω,
      (n : ℝ)⁻¹ * ∑ j ∈ Iᶜ, rj Y j * (1 - rj Y j) ≤ s - s ^ 2 / (1 - w) := by
    intro Y hY
    have hL_pos : (0 : ℝ) < L Y := Nat.cast_pos.mpr (Finset.mem_filter.mp hY).2
    have hsum_r : ∑ j ∈ Iᶜ, rj Y j = (d_half : ℝ) := by
      dsimp only [rj]
      rw [← Finset.sum_div]
      have hnum : ∑ j ∈ Iᶜ, (((Lset Y).filter (fun U => j ∈ binSupp (enc U))).card : ℝ) =
          (L Y : ℝ) * (d_half : ℝ) := by
        have h1 : ∀ j : Fin n, (((Lset Y).filter (fun U => j ∈ binSupp (enc U))).card : ℝ) =
            ∑ U ∈ Lset Y, if j ∈ binSupp (enc U) then (1 : ℝ) else 0 := by
          intro j; rw [Finset.card_filter]; push_cast; rfl
        simp_rw [h1]
        rw [Finset.sum_comm]
        have h2 : ∀ U ∈ Lset Y, ∑ j ∈ Iᶜ, (if j ∈ binSupp (enc U) then (1 : ℝ) else 0) = (d_half : ℝ) := by
          intro U hU
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have : Iᶜ.filter (fun j => j ∈ binSupp (enc U)) = binSupp (enc U) \ I := by
            ext j; simp [Finset.mem_sdiff, Finset.mem_compl]; tauto
          rw [this, houtside U (Finset.mem_filter.mp hU).1]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
      rw [hnum, mul_div_cancel_left₀ _ hL_pos.ne']
    have hIc_card : (Iᶜ.card : ℝ) = (n : ℝ) * (1 - w) := by
      have h1 : Iᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hI_card]
      rw [h1, Nat.cast_sub hkn.le]
      dsimp only [w]; field_simp [hn_pos.ne']
    have h1w_pos : 0 < 1 - w := by linarith
    have hcs : (∑ j ∈ Iᶜ, rj Y j) ^ 2 ≤ (Iᶜ.card : ℝ) * ∑ j ∈ Iᶜ, (rj Y j) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Iᶜ (fun _ => (1 : ℝ)) (fun j => rj Y j)
      simpa using h
    rw [hsum_r, hIc_card] at hcs
    have hsum_sq : (d_half : ℝ) ^ 2 / ((n : ℝ) * (1 - w)) ≤ ∑ j ∈ Iᶜ, (rj Y j) ^ 2 :=
      (div_le_iff₀ (mul_pos hn_pos h1w_pos)).mpr (by linarith)
    have hrew : ∑ j ∈ Iᶜ, rj Y j * (1 - rj Y j) = (∑ j ∈ Iᶜ, rj Y j) - ∑ j ∈ Iᶜ, (rj Y j) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, hsum_r]
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hsum_sq (d_half : ℝ)) (inv_nonneg.mpr hn_pos.le)
    refine le_trans hmul (le_of_eq ?_)
    dsimp only [s]; field_simp [hn_pos.ne', h1w_pos.ne']
  -- Combine Step 3 & Step 4: lower bound on E_u[n⁻¹ ∑_{j ∈ I \ Y} r_j(1 - r_j)]
  -- Note: for j ∈ Y, r_j(Y) = 1 so r_j(1 - r_j) = 0!
  have hI_var_lb : ∀ u ∈ Set.Icc (0 : ℝ) T,
      s ^ 2 / (1 - w) - f u - δ ≤
      (n : ℝ)⁻¹ * ∑ Y ∈ Ω, P u Y * ∑ j ∈ I \ Y, rj Y j * (1 - rj Y j) := by
    intro u hu
    have hY_in : ∀ Y ∈ Ω, ∑ j ∈ I \ Y, rj Y j * (1 - rj Y j) = ∑ j ∈ I, rj Y j * (1 - rj Y j) := by
      intro Y hY
      refine Finset.sum_subset Finset.sdiff_subset fun j hjI hj_nsdiff => ?_
      have hjY : j ∈ Y := by
        by_contra hnot; exact hj_nsdiff (Finset.mem_sdiff.mpr ⟨hjI, hnot⟩)
      have hr1 : rj Y j = 1 := by
        dsimp only [rj]
        have hfilt : (Lset Y).filter (fun U => j ∈ binSupp (enc U)) = Lset Y := by
          ext U; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hU; exact (Finset.mem_filter.mp hU).2 hjY
        rw [hfilt, div_self (Nat.cast_pos.mpr (Finset.mem_filter.mp hY).2).ne']
      rw [hr1]; ring
    have hsplit_all : ∀ Y ∈ Ω,
        (n : ℝ)⁻¹ * ∑ j ∈ I, rj Y j * (1 - rj Y j) =
        (n : ℝ)⁻¹ * ∑ j : Fin n, rj Y j * (1 - rj Y j) - (n : ℝ)⁻¹ * ∑ j ∈ Iᶜ, rj Y j * (1 - rj Y j) := by
      intro Y _
      have hu_all : ∑ j : Fin n, rj Y j * (1 - rj Y j) =
          (∑ j ∈ I, rj Y j * (1 - rj Y j)) + (∑ j ∈ Iᶜ, rj Y j * (1 - rj Y j)) := by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      rw [hu_all]; ring
    have hpt : ∀ Y ∈ Ω,
        s ^ 2 / (1 - w) - Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) / ((n : ℝ) * T) - 1 / Real.sqrt (n : ℝ) -
          (1 / 2) * ((L Y : ℝ)⁻¹ + ((n : ℝ) + 1) * Real.exp (-T * Real.sqrt (n : ℝ))) ≤
        (n : ℝ)⁻¹ * ∑ j ∈ I \ Y, rj Y j * (1 - rj Y j) := by
      intro Y hY
      rw [hY_in Y hY, hsplit_all Y hY]
      linarith [hpost_lb Y hY, houtside_cs Y hY]
    have havg := Finset.sum_le_sum fun Y hY => mul_le_mul_of_nonneg_left (hpt Y hY) (hP_nn u hu.1 Y hY)
    have hrhs_eq : ∑ Y ∈ Ω, P u Y * ((n : ℝ)⁻¹ * ∑ j ∈ I \ Y, rj Y j * (1 - rj Y j)) =
        (n : ℝ)⁻¹ * ∑ Y ∈ Ω, P u Y * ∑ j ∈ I \ Y, rj Y j * (1 - rj Y j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hlhs_eq : ∑ Y ∈ Ω, P u Y * (s ^ 2 / (1 - w) - Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) / ((n : ℝ) * T) -
          1 / Real.sqrt (n : ℝ) - (1 / 2) * ((L Y : ℝ)⁻¹ + ((n : ℝ) + 1) * Real.exp (-T * Real.sqrt (n : ℝ)))) =
        s ^ 2 / (1 - w) - f u - 1 / Real.sqrt (n : ℝ) -
          (1 / 2) * ((∑ Y ∈ Ω, P u Y * (L Y : ℝ)⁻¹) + ((n : ℝ) + 1) * Real.exp (-T * Real.sqrt (n : ℝ))) := by
      have h1 : ∀ Y ∈ Ω,
          P u Y * (s ^ 2 / (1 - w) - Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) / ((n : ℝ) * T) -
            1 / Real.sqrt (n : ℝ) - (1 / 2) * ((L Y : ℝ)⁻¹ + ((n : ℝ) + 1) * Real.exp (-T * Real.sqrt (n : ℝ)))) =
          P u Y * (s ^ 2 / (1 - w) - 1 / Real.sqrt (n : ℝ) - (1 / 2) * (((n : ℝ) + 1) * Real.exp (-T * Real.sqrt (n : ℝ)))) -
          ((n : ℝ) * T)⁻¹ * (P u Y * Real.log ((S_sel.card : ℝ) / (L Y : ℝ))) -
          (1 / 2) * (P u Y * (L Y : ℝ)⁻¹) := fun Y _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hP_sum_one u, one_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp only [f]; ring
    rw [hlhs_eq, hrhs_eq] at havg
    have hinv := hinvL_u u hu
    dsimp only [δ]
    linarith
  -- Step 5: Exact derivative T * f'(u) = n⁻¹ ∑_{Y ∈ Ω} P_u(Y) ∑_{j ∈ I \ Y} (-r_j log r_j)
  have hf_deriv : ∀ u : ℝ,
      HasDerivAt f ((n : ℝ)⁻¹ * T⁻¹ * ∑ Y ∈ Ω, P u Y * ∑ j ∈ I \ Y, (-(rj Y j * Real.log (rj Y j)))) u := by
    intro u
    -- First differentiate each term P u Y * log(K / L Y)
    have hterm_d : ∀ Y ∈ Ω,
        HasDerivAt (fun t => P t Y * Real.log ((S_sel.card : ℝ) / (L Y : ℝ)))
          (((L Y : ℝ) / (S_sel.card : ℝ)) * Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) *
            ((∑ j ∈ Y, revWeight m u (Y.erase j)) - ((m - Y.card : ℕ) : ℝ) * revWeight m u Y)) u := by
      intro Y hY
      have hd := hasDerivAt_revWeight (hY_le_m Y hY) u
      have hmul := (hd.const_mul ((L Y : ℝ) / (S_sel.card : ℝ))).mul_const (Real.log ((S_sel.card : ℝ) / (L Y : ℝ)))
      convert hmul using 1; ring
    have hsum_d := HasDerivAt.fun_sum (u := Ω) hterm_d
    have hf_d := hsum_d.const_mul (((n : ℝ) * T)⁻¹)
    -- Now reindex the sum of derivatives
    have hreindex : ∑ Y ∈ Ω, ((L Y : ℝ) / (S_sel.card : ℝ)) * Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) *
          ((∑ j ∈ Y, revWeight m u (Y.erase j)) - ((m - Y.card : ℕ) : ℝ) * revWeight m u Y) =
        ∑ Y ∈ Ω, P u Y * ∑ j ∈ I \ Y, (-(rj Y j * Real.log (rj Y j))) := by
      have hsplit_sub : ∑ Y ∈ Ω, ((L Y : ℝ) / (S_sel.card : ℝ)) * Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) *
            ((∑ j ∈ Y, revWeight m u (Y.erase j)) - ((m - Y.card : ℕ) : ℝ) * revWeight m u Y) =
          (∑ Y ∈ Ω, ∑ j ∈ Y, ((L Y : ℝ) / (S_sel.card : ℝ)) * revWeight m u (Y.erase j) * Real.log ((S_sel.card : ℝ) / (L Y : ℝ))) -
          (∑ Y ∈ Ω, ((L Y : ℝ) / (S_sel.card : ℝ)) * ((m - Y.card : ℕ) : ℝ) * revWeight m u Y * Real.log ((S_sel.card : ℝ) / (L Y : ℝ))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [mul_sub, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => by ring
        · ring
      rw [hsplit_sub]
      -- Reindex first sum: (Y, j ∈ Y) ↔ (Y' = Y.erase j, j ∈ I \ Y' with L(insert j Y') ≥ 1)
      have hfirst : ∑ Y ∈ Ω, ∑ j ∈ Y, ((L Y : ℝ) / (S_sel.card : ℝ)) * revWeight m u (Y.erase j) * Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) =
          ∑ Y' ∈ Ω, ∑ j ∈ (I \ Y').filter (fun j => 1 ≤ L (insert j Y')),
            ((L (insert j Y') : ℝ) / (S_sel.card : ℝ)) * revWeight m u Y' * Real.log ((S_sel.card : ℝ) / (L (insert j Y') : ℝ)) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨Y, j⟩ hp
          simp only [Finset.mem_sigma, Ω, Finset.mem_filter, Finset.mem_powerset, Finset.mem_sdiff] at hp ⊢
          have hjI : j ∈ I := hp.1.1 hp.2
          have hL_er : 1 ≤ L (Y.erase j) := le_trans hp.1.2 (Finset.card_le_card fun U hU =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hU).1, (Finset.erase_subset j Y).trans (Finset.mem_filter.mp hU).2⟩)
          refine ⟨⟨(Finset.erase_subset j Y).trans hp.1.1, hL_er⟩, ⟨hjI, Finset.notMem_erase j Y⟩, ?_⟩
          rw [Finset.insert_erase hp.2]; exact hp.1.2
        · rintro ⟨Y1, j1⟩ hp1 ⟨Y2, j2⟩ hp2 heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨her, rfl⟩
          simp only [Finset.mem_sigma] at hp1 hp2
          have hYeq : Y1 = Y2 := by
            rw [← Finset.insert_erase hp1.2, ← Finset.insert_erase hp2.2, her]
          subst hYeq; rfl
        · rintro ⟨Y', j⟩ hp
          simp only [Finset.mem_sigma, Ω, Finset.mem_filter, Finset.mem_powerset, Finset.mem_sdiff] at hp
          refine ⟨⟨insert j Y', j⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Ω, Finset.mem_filter, Finset.mem_powerset]
            exact ⟨⟨Finset.insert_subset hp.2.1.1 hp.1.1, hp.2.2⟩, Finset.mem_insert_self j Y'⟩
          · simp [Finset.erase_insert hp.2.1.2]
        · rintro ⟨Y, j⟩ hp
          simp only [Finset.mem_sigma] at hp
          rw [Finset.insert_erase hp.2]
      -- Rewrite second sum using L(Y) * (m - |Y|) = ∑_{j ∈ I \ Y} L(insert j Y)
      have hL_m_sub : ∀ Y ∈ Ω, (L Y : ℝ) * ((m - Y.card : ℕ) : ℝ) =
          ∑ j ∈ (I \ Y).filter (fun j => 1 ≤ L (insert j Y)), (L (insert j Y) : ℝ) := by
        intro Y hY
        have h1 : (L Y : ℝ) * ((m - Y.card : ℕ) : ℝ) = ∑ U ∈ Lset Y, ((m - Y.card : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [h1]
        have h2 : ∀ U ∈ Lset Y, ((m - Y.card : ℕ) : ℝ) =
            ∑ j ∈ I \ Y, if j ∈ binSupp (enc U) then (1 : ℝ) else 0 := by
          intro U hU
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hsub : Y ⊆ I ∩ binSupp (enc U) :=
            Finset.subset_inter (Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1) (Finset.mem_filter.mp hU).2
          have hfilt : (I \ Y).filter (fun j => j ∈ binSupp (enc U)) = (I ∩ binSupp (enc U)) \ Y := by
            ext j; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]; tauto
          rw [hfilt, Finset.card_sdiff_of_subset hsub, hinter U (Finset.mem_filter.mp hU).1]
        rw [Finset.sum_congr rfl h2, Finset.sum_comm]
        have h3 : ∀ j ∈ I \ Y, ∑ U ∈ Lset Y, (if j ∈ binSupp (enc U) then (1 : ℝ) else 0) =
            (L (insert j Y) : ℝ) := by
          intro j _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1; dsimp only [L, Lset]
          congr 1; ext U; simp only [Finset.mem_filter, Finset.insert_subset_iff]; tauto
        rw [Finset.sum_congr rfl h3]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjnot => ?_
        have h0 : L (insert j Y) = 0 := by
          by_contra hne; exact hjnot (Finset.mem_filter.mpr ⟨by assumption, by omega⟩)
        simp [h0]
      rw [hfirst, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun Y hY => ?_
      have hL_pos : (0 : ℝ) < L Y := Nat.cast_pos.mpr (Finset.mem_filter.mp hY).2
      have hsec : ((L Y : ℝ) / (S_sel.card : ℝ)) * ((m - Y.card : ℕ) : ℝ) * revWeight m u Y * Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) =
          ∑ j ∈ (I \ Y).filter (fun j => 1 ≤ L (insert j Y)),
            ((L (insert j Y) : ℝ) / (S_sel.card : ℝ)) * revWeight m u Y * Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) := by
        rw [show ((L Y : ℝ) / (S_sel.card : ℝ)) * ((m - Y.card : ℕ) : ℝ) * revWeight m u Y * Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) =
            ((L Y : ℝ) * ((m - Y.card : ℕ) : ℝ)) * ((S_sel.card : ℝ)⁻¹ * revWeight m u Y * Real.log ((S_sel.card : ℝ) / (L Y : ℝ))) by ring]
        rw [hL_m_sub Y hY, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsec, ← Finset.sum_sub_distrib, Finset.mul_sum]
      have hrj_eq : ∀ j ∈ I \ Y, rj Y j = (L (insert j Y) : ℝ) / (L Y : ℝ) := by
        intro j _
        dsimp only [rj, L, Lset]
        congr 1; congr 1; congr 1; ext U; simp only [Finset.mem_filter, Finset.insert_subset_iff]; tauto
      have hrhs_filt : ∑ j ∈ I \ Y, P u Y * (-(rj Y j * Real.log (rj Y j))) =
          ∑ j ∈ (I \ Y).filter (fun j => 1 ≤ L (insert j Y)), P u Y * (-(rj Y j * Real.log (rj Y j))) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjnot => ?_
        have h0 : L (insert j Y) = 0 := by
          by_contra hne; exact hjnot (Finset.mem_filter.mpr ⟨hj, by omega⟩)
        rw [hrj_eq j hj, h0, Nat.cast_zero, zero_div, zero_mul, neg_zero, mul_zero]
      rw [hrhs_filt]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjI : j ∈ I \ Y := (Finset.mem_filter.mp hj).1
      have hLj_pos : (0 : ℝ) < L (insert j Y) := Nat.cast_pos.mpr (Finset.mem_filter.mp hj).2
      rw [hrj_eq j hjI]
      dsimp only [P]
      have hlog_diff : Real.log ((S_sel.card : ℝ) / (L (insert j Y) : ℝ)) - Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) =
          -Real.log ((L (insert j Y) : ℝ) / (L Y : ℝ)) := by
        rw [Real.log_div hK_R_pos.ne' hLj_pos.ne', Real.log_div hK_R_pos.ne' hL_pos.ne',
          Real.log_div hLj_pos.ne' hL_pos.ne']; ring
      have hfactor : ((L (insert j Y) : ℝ) / (S_sel.card : ℝ)) * revWeight m u Y * Real.log ((S_sel.card : ℝ) / (L (insert j Y) : ℝ)) -
          ((L (insert j Y) : ℝ) / (S_sel.card : ℝ)) * revWeight m u Y * Real.log ((S_sel.card : ℝ) / (L Y : ℝ)) =
          ((L (insert j Y) : ℝ) / (S_sel.card : ℝ)) * revWeight m u Y *
            (Real.log ((S_sel.card : ℝ) / (L (insert j Y) : ℝ)) - Real.log ((S_sel.card : ℝ) / (L Y : ℝ))) := by ring
      rw [hfactor, hlog_diff]
      field_simp [hL_pos.ne', hK_R_pos.ne']
    rw [hreindex] at hf_d
    exact hf_d.congr_deriv (by rw [mul_inv])
  -- Step 6: Expected unrevealed inclusion mass = n (w - s) e^{-u}
  have hunrev_mass : ∀ u : ℝ,
      (n : ℝ)⁻¹ * ∑ Y ∈ Ω, P u Y * ∑ j ∈ I \ Y, rj Y j = (w - s) * Real.exp (-u) := by
    intro u
    have hinner : ∀ Y ∈ Ω, ∑ j ∈ I \ Y, rj Y j = ((m - Y.card : ℕ) : ℝ) := by
      intro Y hY
      have hL_pos : (0 : ℝ) < L Y := Nat.cast_pos.mpr (Finset.mem_filter.mp hY).2
      dsimp only [rj]
      rw [← Finset.sum_div]
      have h1 : ∀ j : Fin n, (((Lset Y).filter (fun U => j ∈ binSupp (enc U))).card : ℝ) =
          ∑ U ∈ Lset Y, if j ∈ binSupp (enc U) then (1 : ℝ) else 0 := by
        intro j; rw [Finset.card_filter]; push_cast; rfl
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ U ∈ Lset Y, ∑ j ∈ I \ Y, (if j ∈ binSupp (enc U) then (1 : ℝ) else 0) = ((m - Y.card : ℕ) : ℝ) := by
        intro U hU
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : Y ⊆ I ∩ binSupp (enc U) :=
          Finset.subset_inter (Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1) (Finset.mem_filter.mp hU).2
        have hfilt : (I \ Y).filter (fun j => j ∈ binSupp (enc U)) = (I ∩ binSupp (enc U)) \ Y := by
          ext j; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]; tauto
        rw [hfilt, Finset.card_sdiff_of_subset hsub, hinter U (Finset.mem_filter.mp hU).1]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hL_pos.ne']
    rw [Finset.sum_congr rfl (fun Y hY => by rw [hinner Y hY])]
    rw [hdouble u (fun Y => ((m - Y.card : ℕ) : ℝ))]
    have hU_eq : ∀ U ∈ S_sel, ∑ Y ∈ (I ∩ binSupp (enc U)).powerset,
        revWeight m u Y * ((m - Y.card : ℕ) : ℝ) = (m : ℝ) * Real.exp (-u) := by
      intro U hU
      rw [← hinter U hU]
      exact sum_revWeight_unrevealed _ u
    rw [Finset.sum_congr rfl hU_eq, Finset.sum_const, nsmul_eq_mul,
      inv_mul_cancel_left₀ hK_R_pos.ne']
    have hm_eq : (m : ℝ) / (n : ℝ) = w - s := by
      dsimp only [m, w, s]; rw [Nat.cast_sub hdk]; ring
    rw [← div_eq_inv_mul, mul_div_right_comm, hm_eq]
  -- Step 7: Tangent inequality -y log y ≥ λ y (1 - y) - D_0 y for y ∈ [0, 1]
  have htan : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      lambdaRev * (y * (1 - y)) - D0Rev * y ≤ -(y * Real.log y) := by
    intro y hy0 _
    rcases eq_or_lt_of_le hy0 with rfl | hypos
    · simp
    · have hlam_pos : (0 : ℝ) < lambdaRev := by unfold lambdaRev; norm_num
      have hlog := Real.log_le_sub_one_of_pos (mul_pos hlam_pos hypos)
      rw [Real.log_mul hlam_pos.ne' hypos.ne'] at hlog
      unfold D0Rev
      have h1 : lambdaRev * (1 - y) - (lambdaRev - 1 - Real.log lambdaRev) ≤ -Real.log y := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hypos.le
      linarith
  -- Step 8: Differential inequality T f'(u) + λ f(u) ≥ λ (s^2/(1-w) - δ) - D_0 (w-s) e^{-u}
  -- Integrate via H(u) = e^{λ u / T} f(u) - (s^2/(1-w) - δ)(e^{λ u / T} - 1) + D_0 (w-s) (e^{(λ/T - 1) u} - 1) / (λ - T)
  let H : ℝ → ℝ := fun u =>
    Real.exp (lambdaRev * u / T) * f u -
    (s ^ 2 / (1 - w) - δ) * (Real.exp (lambdaRev * u / T) - 1) +
    D0Rev * (w - s) * (Real.exp ((lambdaRev / T - 1) * u) - 1) / (lambdaRev - T)
  have hH_deriv : ∀ u ∈ Set.Icc (0 : ℝ) T,
      ∃ dH : ℝ, HasDerivAt H dH u ∧ 0 ≤ dH := by
    intro u hu
    set f' := (n : ℝ)⁻¹ * T⁻¹ * ∑ Y ∈ Ω, P u Y * ∑ j ∈ I \ Y, (-(rj Y j * Real.log (rj Y j)))
    have hfd : HasDerivAt f f' u := hf_deriv u
    have he1 : HasDerivAt (fun t => Real.exp (lambdaRev * t / T))
        ((lambdaRev / T) * Real.exp (lambdaRev * u / T)) u := by
      have hl : HasDerivAt (fun t => lambdaRev * t / T) (lambdaRev / T) u := by
        simpa using ((hasDerivAt_id' u).const_mul lambdaRev).div_const T
      exact hl.exp.congr_deriv (by ring)
    have he2 : HasDerivAt (fun t => Real.exp ((lambdaRev / T - 1) * t) - 1)
        ((lambdaRev / T - 1) * Real.exp ((lambdaRev / T - 1) * u)) u := by
      have hl : HasDerivAt (fun t => (lambdaRev / T - 1) * t) (lambdaRev / T - 1) u := by
        simpa using (hasDerivAt_id' u).const_mul (lambdaRev / T - 1)
      exact (hl.exp.sub_const 1).congr_deriv (by ring)
    have hH_d : HasDerivAt H
        ((Real.exp (lambdaRev * u / T) / T) *
          (T * f' + lambdaRev * f u - lambdaRev * (s ^ 2 / (1 - w) - δ) + D0Rev * (w - s) * Real.exp (-u))) u := by
      have hpart1 := he1.mul hfd
      have hpart2 := (he1.sub_const 1).const_mul (s ^ 2 / (1 - w) - δ)
      have hpart3 := (he2.const_mul (D0Rev * (w - s))).div_const (lambdaRev - T)
      have htot := (hpart1.sub hpart2).add hpart3
      refine htot.congr_deriv ?_
      have hlamT_ne : lambdaRev - T ≠ 0 := by linarith
      have hexp_split : Real.exp ((lambdaRev / T - 1) * u) =
          Real.exp (lambdaRev * u / T) * Real.exp (-u) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1w_ne : 1 - w ≠ 0 := by linarith
      rw [hexp_split]
      field_simp [hT_pos.ne', hlamT_ne, h1w_ne]; ring
    refine ⟨_, hH_d, ?_⟩
    refine mul_nonneg (div_nonneg (Real.exp_pos _).le hT_pos.le) ?_
    have hTf' : T * f' = (n : ℝ)⁻¹ * ∑ Y ∈ Ω, P u Y * ∑ j ∈ I \ Y, (-(rj Y j * Real.log (rj Y j))) := by
      dsimp only [f']; field_simp [hT_pos.ne']
    have htan_sum : lambdaRev * ((n : ℝ)⁻¹ * ∑ Y ∈ Ω, P u Y * ∑ j ∈ I \ Y, rj Y j * (1 - rj Y j)) -
        D0Rev * ((n : ℝ)⁻¹ * ∑ Y ∈ Ω, P u Y * ∑ j ∈ I \ Y, rj Y j) ≤ T * f' := by
      rw [hTf']
      have hpt_sum : ∀ Y ∈ Ω,
          lambdaRev * (∑ j ∈ I \ Y, rj Y j * (1 - rj Y j)) - D0Rev * (∑ j ∈ I \ Y, rj Y j) ≤
          ∑ j ∈ I \ Y, (-(rj Y j * Real.log (rj Y j))) := by
        intro Y hY
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun j _ => htan (rj Y j) (hrj_bounds Y hY j).1 (hrj_bounds Y hY j).2
      have havg := Finset.sum_le_sum fun Y hY => mul_le_mul_of_nonneg_left (hpt_sum Y hY) (hP_nn u hu.1 Y hY)
      have hmul := mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr hn_pos.le)
      have hlhs_rew : (n : ℝ)⁻¹ * ∑ Y ∈ Ω, P u Y * (lambdaRev * (∑ j ∈ I \ Y, rj Y j * (1 - rj Y j)) -
            D0Rev * (∑ j ∈ I \ Y, rj Y j)) =
          lambdaRev * ((n : ℝ)⁻¹ * ∑ Y ∈ Ω, P u Y * ∑ j ∈ I \ Y, rj Y j * (1 - rj Y j)) -
          D0Rev * ((n : ℝ)⁻¹ * ∑ Y ∈ Ω, P u Y * ∑ j ∈ I \ Y, rj Y j) := by
        have : ∀ Y ∈ Ω, P u Y * (lambdaRev * (∑ j ∈ I \ Y, rj Y j * (1 - rj Y j)) -
              D0Rev * (∑ j ∈ I \ Y, rj Y j)) =
            lambdaRev * (P u Y * ∑ j ∈ I \ Y, rj Y j * (1 - rj Y j)) -
            D0Rev * (P u Y * ∑ j ∈ I \ Y, rj Y j) := fun _ _ => by ring
        rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      linarith
    have hlam_pos : (0 : ℝ) < lambdaRev := by unfold lambdaRev; norm_num
    have hvar := mul_le_mul_of_nonneg_left (hI_var_lb u hu) hlam_pos.le
    rw [hunrev_mass u] at htan_sum
    linarith
  have hH_mono : MonotoneOn H (Set.Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · intro u hu; obtain ⟨_, hd, _⟩ := hH_deriv u hu; exact hd.continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Icc] at hu
      obtain ⟨_, hd, _⟩ := hH_deriv u ⟨hu.1.le, hu.2.le⟩
      exact hd.differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu
      obtain ⟨dH, hd, hnn⟩ := hH_deriv u ⟨hu.1.le, hu.2.le⟩
      rw [hd.deriv]; exact hnn
  have hH0 : H 0 = 0 := by
    dsimp only [H]; rw [hf0]; simp
  have hHT_nn : 0 ≤ H T := by
    rw [← hH0]; exact hH_mono ⟨le_refl 0, hT_pos.le⟩ ⟨hT_pos.le, le_refl T⟩ hT_pos.le
  -- Divide H T ≥ 0 by exp(lambdaRev) to get f T ≥ A0Rev * (s^2/(1-w) - δ) - cRev b * (w - s)
  have hfT_lb : A0Rev * (s ^ 2 / (1 - w) - δ) - cRev b * (w - s) ≤ f T := by
    dsimp only [H] at hHT_nn
    rw [mul_div_cancel_right₀ _ hT_pos.ne'] at hHT_nn
    have hexp_pos : 0 < Real.exp lambdaRev := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hHT_nn (Real.exp_pos (-lambdaRev)).le
    rw [mul_zero] at hmul
    have hterm1 : Real.exp (-lambdaRev) * (Real.exp lambdaRev * f T) = f T := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hterm2 : Real.exp (-lambdaRev) * ((s ^ 2 / (1 - w) - δ) * (Real.exp lambdaRev - 1)) =
        A0Rev * (s ^ 2 / (1 - w) - δ) := by
      unfold A0Rev
      have h1 : Real.exp (-lambdaRev) * (Real.exp lambdaRev - 1) = 1 - Real.exp (-lambdaRev) := by
        rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [mul_left_comm, h1, mul_comm]
    have hterm3 : Real.exp (-lambdaRev) * (D0Rev * (w - s) * (Real.exp ((lambdaRev / T - 1) * T) - 1) / (lambdaRev - T)) =
        cRev b * (w - s) := by
      have harg : (lambdaRev / T - 1) * T = lambdaRev - T := by field_simp [hT_pos.ne']
      rw [harg]
      have he : Real.exp (-lambdaRev) * (Real.exp (lambdaRev - T) - 1) = b - Real.exp (-lambdaRev) := by
        rw [mul_sub, ← Real.exp_add, show -lambdaRev + (lambdaRev - T) = -T by ring, hexp_negT, mul_one]
      unfold cRev
      rw [show Real.exp (-lambdaRev) * (D0Rev * (w - s) * (Real.exp (lambdaRev - T) - 1) / (lambdaRev - T)) =
          D0Rev * (Real.exp (-lambdaRev) * (Real.exp (lambdaRev - T) - 1)) / (lambdaRev - T) * (w - s) by ring, he]
    have hdist_mul : Real.exp (-lambdaRev) * (Real.exp lambdaRev * f T -
          (s ^ 2 / (1 - w) - δ) * (Real.exp lambdaRev - 1) +
          D0Rev * (w - s) * (Real.exp ((lambdaRev / T - 1) * T) - 1) / (lambdaRev - T)) =
        f T - A0Rev * (s ^ 2 / (1 - w) - δ) + cRev b * (w - s) := by
      rw [mul_add, mul_sub, hterm1, hterm2, hterm3]
    linarith
  -- AM-GM: A0 * s^2 / (1 - w) + c * (1 - w) ≥ 2 s √(A0 * c)
  have hamgm : s - JRev b s ≤ A0Rev * (s ^ 2 / (1 - w)) - cRev b * (w - s) := by
    have h1w_pos : 0 < 1 - w := by linarith
    have hA0_pos : 0 < A0Rev := by linarith [A0Rev_bounds.1]
    have hc_pos : 0 < cRev b := by linarith [(cRev_bounds hb_lo hb1).1]
    have hsq : 0 ≤ (Real.sqrt A0Rev * s / Real.sqrt (1 - w) - Real.sqrt (cRev b) * Real.sqrt (1 - w)) ^ 2 :=
      sq_nonneg _
    have hexpand : (Real.sqrt A0Rev * s / Real.sqrt (1 - w) - Real.sqrt (cRev b) * Real.sqrt (1 - w)) ^ 2 =
        A0Rev * (s ^ 2 / (1 - w)) - 2 * s * Real.sqrt (A0Rev * cRev b) + cRev b * (1 - w) := by
      have hrt1 : (Real.sqrt (1 - w)) ^ 2 = 1 - w := Real.sq_sqrt h1w_pos.le
      have hrtA : (Real.sqrt A0Rev) ^ 2 = A0Rev := Real.sq_sqrt hA0_pos.le
      have hrtc : (Real.sqrt (cRev b)) ^ 2 = cRev b := Real.sq_sqrt hc_pos.le
      have hrtAc : Real.sqrt A0Rev * Real.sqrt (cRev b) = Real.sqrt (A0Rev * cRev b) :=
        (Real.sqrt_mul hA0_pos.le _).symm
      have hrt1_ne : Real.sqrt (1 - w) ≠ 0 := (Real.sqrt_pos.mpr h1w_pos).ne'
      rw [sub_sq, div_pow, mul_pow, mul_pow, hrtA, hrtc, hrt1]
      have hmid : 2 * (Real.sqrt A0Rev * s / Real.sqrt (1 - w)) * (Real.sqrt (cRev b) * Real.sqrt (1 - w)) =
          2 * s * Real.sqrt (A0Rev * cRev b) := by
        rw [← hrtAc]; field_simp [hrt1_ne]
      rw [hmid]; ring
    unfold JRev
    linarith
  linarith

end RevealProcess

/-! ### 4. Lemma 1: Reverse Pair Bound `E_{Z,±}(R) ≤ F_±(R, z)` on `(0, r]` -/

/-- A single rival codeword at distance `2 * d_half` contributes at least `b ^ d_half`
    to `ambigProb b enc m₀`. -/
private lemma b_pow_le_ambigProb_of_rival {n N k d_half : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {enc : Fin N → (Fin n → Fin 2)} (hwt : ∀ m, hammingWeight (enc m) = k)
    {m₀ m₁ : Fin N} (hne : m₁ ≠ m₀) (hdist : hammingDist (enc m₀) (enc m₁) = 2 * d_half) :
    b ^ d_half ≤ ambigProb b enc m₀ := by
  set I := binSupp (enc m₀)
  set A := I ∩ binSupp (enc m₁)
  have h2sdiff := hammingDist_eq_two_sdiff_of_same_weight ((hwt m₀).trans (hwt m₁).symm)
  have hsdiff : (I \ binSupp (enc m₁)).card = d_half := by dsimp only [I]; omega
  have hI_card : I.card = k := hwt m₀
  have hA_card : A.card + d_half = k := by
    have hadd := Finset.card_sdiff_add_card_inter I (binSupp (enc m₁))
    dsimp only [A]; omega
  have hbinom : ∑ Y ∈ A.powerset, (1 - b) ^ Y.card * b ^ (A.card - Y.card) = 1 := by
    rw [powerset_binom, sub_add_cancel, one_pow]
  have hsum_A : ∑ Y ∈ A.powerset, chanProb n (zChannel b) (enc m₀) (suppToVec Y) = b ^ d_half := by
    have hterm : ∀ Y ∈ A.powerset, chanProb n (zChannel b) (enc m₀) (suppToVec Y) =
        b ^ d_half * ((1 - b) ^ Y.card * b ^ (A.card - Y.card)) := by
      intro Y hY
      have hYA : Y ⊆ A := Finset.mem_powerset.mp hY
      have hYI : Y ⊆ I := hYA.trans Finset.inter_subset_left
      have hYle : Y.card ≤ A.card := Finset.card_le_card hYA
      rw [chanProb_zChannel_eq_of_subset, binSupp_suppToVec, if_pos hYI, hI_card]
      have hpow : b ^ (k - Y.card) = b ^ d_half * b ^ (A.card - Y.card) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hbinom, mul_one]
  rw [← hsum_A]
  unfold ambigProb
  calc ∑ Y ∈ A.powerset, chanProb n (zChannel b) (enc m₀) (suppToVec Y)
      = ∑ y ∈ A.powerset.image suppToVec, chanProb n (zChannel b) (enc m₀) y := by
        rw [Finset.sum_image]
        intro Y1 _ Y2 _ heq; simpa [binSupp_suppToVec] using congr_arg binSupp heq
    _ = ∑ y ∈ A.powerset.image suppToVec,
          if (∃ m' : Fin N, m' ≠ m₀ ∧ binSupp y ⊆ binSupp (enc m')) then
            chanProb n (zChannel b) (enc m₀) y else 0 := by
        refine Finset.sum_congr rfl fun y hy => ?_
        obtain ⟨Y, hYA, rfl⟩ := Finset.mem_image.mp hy
        rw [if_pos ⟨m₁, hne, by rw [binSupp_suppToVec]; exact (Finset.mem_powerset.mp hYA).trans Finset.inter_subset_right⟩]
    _ ≤ ∑ y : Fin n → Fin 2,
          if (∃ m' : Fin N, m' ≠ m₀ ∧ binSupp y ⊆ binSupp (enc m')) then
            chanProb n (zChannel b) (enc m₀) y else 0 := by
        refine Finset.sum_le_univ_sum_of_nonneg fun y => ?_
        split_ifs
        · exact Finset.prod_nonneg fun j _ => by unfold zChannel; split_ifs <;> linarith
        · exact le_refl 0

/-- Surjectivity of `n ↦ n - ⌈√n⌉` onto all natural numbers `m`. -/
private lemma surj_sub_ceil_sqrt (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ n - Nat.ceil (Real.sqrt (n : ℝ)) = m := by
  let g : ℕ → ℕ := fun n => n - Nat.ceil (Real.sqrt (n : ℝ))
  have hg_step : ∀ n : ℕ, g n ≤ g (n + 1) ∧ g (n + 1) ≤ g n + 1 := by
    intro n
    have hsqrt_mono : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ n))
    have hceil_mono : Nat.ceil (Real.sqrt (n : ℝ)) ≤ Nat.ceil (Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
      Nat.ceil_mono hsqrt_mono
    have hsqrt_step : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      push_cast
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hceil_step : Nat.ceil (Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤ Nat.ceil (Real.sqrt (n : ℝ)) + 1 :=
      Nat.ceil_le.mpr (le_trans hsqrt_step (by rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil (Real.sqrt (n : ℝ))]))
    dsimp only [g]; omega
  have hg_exists : ∃ n : ℕ, m ≤ g n := by
    refine ⟨(m + 2) ^ 2, ?_⟩
    dsimp only [g]
    have hrt : Real.sqrt (((m + 2) ^ 2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
    have hceil : Nat.ceil (Real.sqrt (((m + 2) ^ 2 : ℕ) : ℝ)) = m + 2 := by
      rw [hrt, Nat.ceil_natCast]
    rw [hceil]
    have : (m + 2) ^ 2 = m * m + 4 * m + 4 := by ring
    omega
  classical
  let n0 := Nat.find hg_exists
  have hn0_ge : m ≤ g n0 := Nat.find_spec hg_exists
  have hn0_eq : g n0 = m := by
    cases hn0_z : n0 with
    | zero =>
      have hg0 : g 0 = 0 := by simp [g]
      rw [hn0_z, hg0] at hn0_ge; omega
    | succ k =>
      have hlt : g k < m := not_le.mp (Nat.find_min hg_exists (by omega : k < n0))
      have hst := (hg_step k).2
      rw [hn0_z] at hn0_ge; omega
  exact ⟨n0, by dsimp only [g] at hn0_eq; omega, hn0_eq⟩

set_option maxHeartbeats 1200000 in
/-- **Lemma 1 (Appendix B):** For `49/81 ≤ b < 1` and `0 < R ≤ rRate b`,
    `E_Z_minus b R ≤ F_minus R (zParam b)` and `E_Z_plus b R ≤ F_plus R (zParam b)`. -/
theorem lemma1_reverse_pair_bound {b R : ℝ} (hb_lo : 49 / 81 ≤ b) (hb1 : b < 1)
    (hR0 : 0 < R) (hR_le : R ≤ rRate b) :
    E_Z_minus b R ≤ F_minus R (zParam b) ∧ E_Z_plus b R ≤ F_plus R (zParam b) := by
  have hb0 : 0 < b := by linarith
  have hz0 : 0 < zParam b := zParam_pos hb0
  have hz1 : zParam b < 1 := zParam_lt_one hb1
  have hz_sq : (zParam b) ^ 2 = b := by unfold zParam; exact Real.sq_sqrt hb0.le
  have hT_pos : 0 < TParam b := (TParam_lt_of_ge_49_81 hb_lo hb1).1
  have hT_eq : TParam b = -Real.log b := TParam_eq_neg_log hb0
  obtain ⟨η, hη0, hη_quarter, hTJ_lt⟩ := exists_eta_reveal hb_lo hb1
  -- Pick E strictly between T * J(1/4 + η) and a - r
  set E := (TParam b * JRev b (1 / 4 + η) + (aParam b - rRate b)) / 2
  have hE_gt : TParam b * JRev b (1 / 4 + η) < E := by dsimp only [E]; linarith
  have hE_lt : E < aParam b - rRate b := by dsimp only [E]; linarith
  have hE_lt_aR : E < aParam b - R := by linarith
  have hE_pos : 0 < E := by
    have hJ0 : 0 < JRev b (1 / 4 + η) := by
      have h0 : 0 ≤ JRev b 0 := by unfold JRev; linarith [(cRev_bounds hb_lo hb1).1]
      exact lt_of_le_of_lt h0 (JRev_strictMono hb_lo hb1 (by linarith))
    nlinarith
  -- Order-one coding gives aParam b - R ≤ E_Z_minus b R
  have hE_Z_ge : aParam b - R ≤ E_Z_minus b R := by
    have hpStar0 : 0 < pStar b := pStar_pos hb0 hb1
    have hach := achievability_A_sub_rho_R hb0 hb1 hpStar0 (le_refl _) hR0 zero_lt_one (le_refl 1)
    have hA1 : A_func b 1 = aParam b := A_func_one hb0 hb1
    have hE_le_EZ := (pairwise_energy_chain hb0 hb1 hpStar0 (le_refl _) hR0).2.1
    rw [hA1, one_mul] at hach
    linarith
  -- Bound on P_Zn: eventually 8 * (n + 1) * P_Zn b n R ≤ exp(-n * E)
  have hev_PZn : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 8 * ((n : ℝ) + 1) * P_Zn b n R ≤ Real.exp (-(n : ℝ) * E) := by
    set E' := (E + (aParam b - R)) / 2
    have hE_lt_E' : E < E' := by dsimp only [E']; linarith
    have hE'_lt_EZ : E' < E_Z_minus b R := by dsimp only [E']; linarith
    have hev_lim : ∀ᶠ n : ℕ in atTop, E' < -(1 / (n : ℝ)) * Real.log (P_Zn b n R) :=
      Filter.eventually_lt_of_lt_liminf hE'_lt_EZ ⟨0, by
        simp only [Filter.eventually_map]
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hP_pos : 0 < P_Zn b n R :=
          lt_of_lt_of_le (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))) (pow_pos hb0 n))
            (P_Zn_lb hn hb0 hb1 hR0)
        have hP1 : P_Zn b n R ≤ 1 := by
          unfold P_Zn
          let hC0 : DetCode n (M_n n R) := ⟨fun _ _ => 0, fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
          refine le_trans (csInf_le ⟨0, ?_⟩ ⟨hC0, rfl⟩) ?_
          · rintro _ ⟨C', rfl⟩
            unfold avgErr
            refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
            split_ifs
            · exact Finset.prod_nonneg fun _ _ => by unfold zChannel; split_ifs <;> linarith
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
                        · exact Finset.prod_nonneg fun _ _ => by unfold zChannel; split_ifs <;> linarith
                  _ = 1 := by
                      unfold chanProb; rw [← Fintype.prod_sum]
                      refine Finset.prod_eq_one fun _ _ => by rw [Fin.sum_univ_two]; simp [zChannel]
            _ = 1 := by simp [inv_mul_cancel₀ hMpos.ne']
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr (Nat.cast_nonneg n)))
          (Real.log_nonpos hP_pos.le hP1)⟩
    have hgap : 0 < E' - E := by linarith
    have hev_poly : ∀ᶠ n : ℕ in atTop, 8 * ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * (E' - E)) ≤ 1 := by
      have h1 : Tendsto (fun x : ℝ => 8 * (x + 1) * Real.exp (-x * (E' - E))) atTop (𝓝 0) := by
        have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h0 : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        have hc1 := (hpow.comp (Tendsto.atTop_mul_const hgap tendsto_id)).const_mul (8 / (E' - E))
        have hc0 := (h0.comp (Tendsto.atTop_mul_const hgap tendsto_id)).const_mul 8
        rw [mul_zero] at hc1 hc0
        have hsum := hc1.add hc0; rw [add_zero] at hsum
        refine hsum.congr fun x => ?_; dsimp only [Function.comp_def, id_eq]
        rw [pow_one, show -(x * (E' - E)) = -x * (E' - E) by ring]; field_simp [hgap.ne']
      exact ((h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (Iio_mem_nhds one_pos)).mono fun _ h => h.le
    filter_upwards [Filter.eventually_ge_atTop 1, hev_lim, hev_poly] with n hn hlim hpoly
    refine ⟨hn, ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hPpos : 0 < P_Zn b n R :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))) (pow_pos hb0 n))
        (P_Zn_lb hn hb0 hb1 hR0)
    have hlog_le : Real.log (P_Zn b n R) ≤ -(n : ℝ) * E' := by
      have hmul := mul_le_mul_of_nonpos_left hlim.le (neg_nonpos.mpr hn_pos.le)
      have hrew : -(n : ℝ) * (-(1 / (n : ℝ)) * Real.log (P_Zn b n R)) = Real.log (P_Zn b n R) := by
        field_simp [hn_pos.ne']
      linarith
    have hP_le : P_Zn b n R ≤ Real.exp (-(n : ℝ) * E') := by
      rw [← Real.exp_log hPpos]; exact Real.exp_le_exp.mpr hlog_le
    calc 8 * ((n : ℝ) + 1) * P_Zn b n R
        ≤ 8 * ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * E') :=
          mul_le_mul_of_nonneg_left hP_le (by positivity)
      _ = (8 * ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * (E' - E))) * Real.exp (-(n : ℝ) * E) := by
          rw [mul_assoc (8 * ((n : ℝ) + 1)), ← Real.exp_add]; congr 2; ring
      _ ≤ 1 * Real.exp (-(n : ℝ) * E) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = Real.exp (-(n : ℝ) * E) := one_mul _
  -- Asymptotic thresholds for reveal contradiction, Plotkin absorption, and sampling
  have hgap_rev : 0 < E / TParam b - JRev b (1 / 4 + η) := by
    rw [sub_pos, lt_div_iff₀ hT_pos]; linarith
  have hev_rev_err : ∀ᶠ n : ℕ in atTop,
      A0Rev * (1 / Real.sqrt (n : ℝ) + (1 / 2) * (Real.exp (-Real.sqrt (n : ℝ)) +
        ((n : ℝ) + 1) * Real.exp (-TParam b * Real.sqrt (n : ℝ)))) +
      Real.log (Real.exp (Real.sqrt (n : ℝ)) + 1) / ((n : ℝ) * TParam b) <
      E / TParam b - JRev b (1 / 4 + η) := by
    have hrt_inv : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have h : Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
      exact (h.comp tendsto_natCast_atTop_atTop).congr fun n => by dsimp only [Function.comp_def]; rw [one_div]
    have hexp1 : Tendsto (fun n : ℕ => Real.exp (-Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp Real.tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop
    have hexp2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.exp (-TParam b * Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (t ^ 2 + 1) * Real.exp (-TParam b * t)) atTop (𝓝 0) := by
        have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
        have h0 : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        have hc2 := (h2.comp (Tendsto.atTop_mul_const hT_pos tendsto_id)).const_mul (1 / (TParam b) ^ 2)
        have hc0 := h0.comp (Tendsto.atTop_mul_const hT_pos tendsto_id)
        rw [mul_zero] at hc2
        have hsum := hc2.add hc0; rw [add_zero] at hsum
        refine hsum.congr fun t => ?_; dsimp only [Function.comp_def, id_eq]
        rw [show -(t * TParam b) = -TParam b * t by ring]; field_simp [hT_pos.ne']
      refine ((h1.comp Real.tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n _
      dsimp only [Function.comp_def]; rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    have hlog_e : Tendsto (fun n : ℕ => Real.log (Real.exp (Real.sqrt (n : ℝ)) + 1) / ((n : ℝ) * TParam b)) atTop (𝓝 0) := by
      have hhi : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ) + Real.log 2) / ((n : ℝ) * TParam b)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun x : ℝ => Real.sqrt x / x) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
          refine h1.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
          have hsq' : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
          field_simp [(Real.sqrt_pos.mpr hx).ne', hx.ne']; linarith
        have h1 := ((hsq.comp tendsto_natCast_atTop_atTop).const_mul (TParam b)⁻¹).add
          ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (Real.log 2 / TParam b))
        simp only [mul_zero, add_zero] at h1
        refine h1.congr fun n => ?_; dsimp only [Function.comp_def]; ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        exact div_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (Real.sqrt (n : ℝ))])) (by positivity)
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hle : Real.exp (Real.sqrt (n : ℝ)) + 1 ≤ 2 * Real.exp (Real.sqrt (n : ℝ)) := by
          linarith [Real.one_le_exp (Real.sqrt_nonneg (n : ℝ))]
        have hlog := Real.log_le_log (by positivity) hle
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
        linarith
    have htot := ((hrt_inv.add ((hexp1.add hexp2).const_mul (1 / 2))).const_mul A0Rev).add hlog_e
    simp only [add_zero, mul_zero] at htot
    exact htot.eventually (Iio_mem_nhds hgap_rev)
  -- Helper: size N ≥ M_n n R / (2(n+1)) satisfies N ≥ 2, N/(2(N-1)) ≤ 1/2 + η, 2 z^{nη} ≤ 1/2, M_n (n - ⌈√n⌉) R ≤ N
  let mOf : ℕ → ℕ := fun n => n - Nat.ceil (Real.sqrt (n : ℝ))
  have hm_top : Tendsto mOf atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B; refine ⟨(B + 2) ^ 2, fun n hn => ?_⟩
    dsimp only [mOf]
    have hrt_le : Real.sqrt (n : ℝ) + 1 ≤ (n : ℝ) - (B : ℝ) := by
      have hnR : ((B + 2 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
      have hrt_ge : (B : ℝ) + 2 ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg n)]; push_cast at hnR; linarith
      have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      nlinarith
    have hceil : (Nat.ceil (Real.sqrt (n : ℝ)) : ℝ) < Real.sqrt (n : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have hnat : B + Nat.ceil (Real.sqrt (n : ℝ)) ≤ n := by
      have : (B : ℝ) + (Nat.ceil (Real.sqrt (n : ℝ)) : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hev_N_props : ∀ᶠ n : ℕ in atTop,
      1 ≤ mOf n ∧
      (1 / η + 2) * (2 * ((n : ℝ) + 1)) ≤ (M_n n R : ℝ) ∧
      2 * (zParam b) ^ ((n : ℝ) * η) ≤ 1 / 2 ∧
      2 * (n + 1) * M_n (mOf n) R ≤ M_n n R := by
    have hev_m1 := hm_top.eventually (Filter.eventually_ge_atTop 1)
    have hev_bigM : ∀ᶠ n : ℕ in atTop, (1 / η + 2) * (2 * ((n : ℝ) + 1)) ≤ (M_n n R : ℝ) := by
      have h1 : Tendsto (fun x : ℝ => (1 / η + 2) * (2 * (x + 1)) * Real.exp (-x * R)) atTop (𝓝 0) := by
        have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h0 : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        have hc1 := (hpow.comp (Tendsto.atTop_mul_const hR0 tendsto_id)).const_mul (2 * (1 / η + 2) / R)
        have hc0 := (h0.comp (Tendsto.atTop_mul_const hR0 tendsto_id)).const_mul (2 * (1 / η + 2))
        rw [mul_zero] at hc1 hc0
        have hsum := hc1.add hc0; rw [add_zero] at hsum
        refine hsum.congr fun x => ?_; dsimp only [Function.comp_def, id_eq]
        rw [pow_one, show -(x * R) = -x * R by ring]; field_simp [hR0.ne']
      filter_upwards [(h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (Iio_mem_nhds one_pos)] with n hn
      dsimp only [Function.comp_def] at hn
      have hmul := mul_le_mul_of_nonneg_right hn.le (Real.exp_pos ((n : ℝ) * R)).le
      rw [mul_assoc, ← Real.exp_add, show -(n : ℝ) * R + (n : ℝ) * R = 0 by ring, Real.exp_zero, mul_one, one_mul] at hmul
      exact le_trans hmul (Nat.le_ceil _)
    have hev_zη : ∀ᶠ n : ℕ in atTop, 2 * (zParam b) ^ ((n : ℝ) * η) ≤ 1 / 2 := by
      have hz_log : 0 < -Real.log (zParam b) * η := mul_pos (neg_pos.mpr (Real.log_neg hz0 hz1)) hη0
      have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-((n : ℝ) * (-Real.log (zParam b) * η)))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        have h := ((h0.comp (Tendsto.atTop_mul_const hz_log tendsto_id)).const_mul 2).comp (tendsto_natCast_atTop_atTop (R := ℝ))
        simpa [Function.comp_def] using h
      filter_upwards [hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
      have heq : (zParam b) ^ ((n : ℝ) * η) = Real.exp (-((n : ℝ) * (-Real.log (zParam b) * η))) := by
        rw [Real.rpow_def_of_pos hz0]; congr 1; ring
      rw [heq]; exact hn.le
    have hev_samp : ∀ᶠ n : ℕ in atTop, 2 * (n + 1) * M_n (mOf n) R ≤ M_n n R := by
      have hlim : Tendsto (fun x : ℝ => 4 * (x + 1) * Real.exp (-Real.sqrt x * R)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => 4 * (t ^ 2 + 1) * Real.exp (-t * R)) atTop (𝓝 0) := by
          have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
          have h0 : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
          have hc2 := (h2.comp (Tendsto.atTop_mul_const hR0 tendsto_id)).const_mul (4 / R ^ 2)
          have hc0 := (h0.comp (Tendsto.atTop_mul_const hR0 tendsto_id)).const_mul 4
          rw [mul_zero] at hc2 hc0
          have hsum := hc2.add hc0; rw [add_zero] at hsum
          refine hsum.congr fun t => ?_; dsimp only [Function.comp_def, id_eq]
          rw [show -(t * R) = -t * R by ring]; field_simp [hR0.ne']
        refine (h1.comp Real.tendsto_sqrt_atTop).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
        dsimp only [Function.comp_def]; rw [Real.sq_sqrt hx]
      filter_upwards [(hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (Iio_mem_nhds one_pos), hev_m1] with n hn hm1
      dsimp only [Function.comp_def] at hn
      have hMn_le : (M_n (mOf n) R : ℝ) ≤ 2 * Real.exp ((mOf n : ℝ) * R) := by
        unfold M_n
        have he1 : (1 : ℝ) ≤ Real.exp ((mOf n : ℝ) * R) := Real.one_le_exp (by positivity)
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp ((mOf n : ℝ) * R))]
      have hdiff_ge : Real.sqrt (n : ℝ) ≤ (n : ℝ) - (mOf n : ℝ) := by
        dsimp only [mOf] at hm1 ⊢
        rw [Nat.cast_sub (by omega : Nat.ceil (Real.sqrt (n : ℝ)) ≤ n)]
        linarith [Nat.le_ceil (Real.sqrt (n : ℝ))]
      have hexp_le : Real.exp ((mOf n : ℝ) * R) ≤ Real.exp (-Real.sqrt (n : ℝ) * R) * Real.exp ((n : ℝ) * R) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hprod : 2 * ((n : ℝ) + 1) * (M_n (mOf n) R : ℝ) ≤ (M_n n R : ℝ) := by
        have h1 : 2 * ((n : ℝ) + 1) * (M_n (mOf n) R : ℝ) ≤ 4 * ((n : ℝ) + 1) * Real.exp ((mOf n : ℝ) * R) := by
          nlinarith [Real.exp_pos ((mOf n : ℝ) * R)]
        have h2 : 4 * ((n : ℝ) + 1) * Real.exp ((mOf n : ℝ) * R) ≤ Real.exp ((n : ℝ) * R) := by
          have := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 4 * ((n : ℝ) + 1))
          have hmul := mul_le_mul_of_nonneg_right hn.le (Real.exp_pos ((n : ℝ) * R)).le
          linarith
        exact le_trans h1 (le_trans h2 (Nat.le_ceil _))
      exact_mod_cast hprod
    filter_upwards [hev_m1, hev_bigM, hev_zη, hev_samp] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  -- Core per-blocklength inequality: eventually F_min (mOf n) (M_n (mOf n) R) z ≤ 8 n (n+1) e^{√n} z^{-(n - mOf n)} P_Zn b n R
  have hev_core : ∀ᶠ n : ℕ in atTop,
      1 ≤ mOf n ∧ mOf n ≤ n ∧
      F_min (mOf n) (M_n (mOf n) R) (zParam b) ≤
        8 * (n : ℝ) * ((n : ℝ) + 1) * Real.exp (Real.sqrt (n : ℝ)) *
          (zParam b) ^ (-((n - mOf n : ℕ) : ℝ)) * P_Zn b n R := by
    filter_upwards [hev_PZn, hev_rev_err, hev_N_props] with n ⟨hn1, hPZn_exp⟩ hrev_err ⟨hm1, hbigM, hzη, hsamp⟩
    refine ⟨hm1, Nat.sub_le _ _, ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hPpos : 0 < P_Zn b n R :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))) (pow_pos hb0 n))
        (P_Zn_lb hn1 hb0 hb1 hR0)
    -- Pick a code C with avgErr (zChannel b) C ≤ 2 * P_Zn b n R
    have hlt_2P : P_Zn b n R < 2 * P_Zn b n R := by linarith
    let hC0 : DetCode n (M_n n R) := ⟨fun _ _ => 0, fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
    have hne_set : {e : ℝ | ∃ C : DetCode n (M_n n R), e = avgErr (zChannel b) C}.Nonempty :=
      ⟨avgErr (zChannel b) hC0, hC0, rfl⟩
    obtain ⟨eC, ⟨C, rfl⟩, hC_le⟩ := exists_lt_of_csInf_lt hne_set hlt_2P
    -- Ambiguity expurgation
    obtain ⟨k, N, hN_nz, enc, hk_le, hM_le_N, hwt, hambig⟩ :=
      zChannel_ambiguity_expurgation hb0.le hb1.le C
    set ε_n : ℝ := 8 * ((n : ℝ) + 1) * P_Zn b n R
    have hε_pos : 0 < ε_n := by positivity
    have hε_le_exp : ε_n ≤ Real.exp (-(n : ℝ) * E) := hPZn_exp
    have hε_lt_one : ε_n < 1 := lt_of_le_of_lt hε_le_exp (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hambig_ε : ∀ m : Fin N, ambigProb b enc m ≤ ε_n := fun m => by
      have h1 := mul_le_mul_of_nonneg_left hC_le.le (by positivity : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1))
      have h2 := hambig m
      dsimp only [ε_n]; linarith
    have hinj : Function.Injective enc :=
      enc_injective_of_ambigProb_lt_one hb0.le hb1.le fun m => lt_of_le_of_lt (hambig_ε m) hε_lt_one
    have hN_big : 1 / η + 2 ≤ (N : ℝ) := by
      have hM_R : (M_n n R : ℝ) ≤ 2 * ((n : ℝ) + 1) * (N : ℝ) := by exact_mod_cast hM_le_N
      nlinarith
    have hN2 : 2 ≤ N := by
      have : (2 : ℝ) ≤ (N : ℝ) := by linarith [div_pos one_pos hη0]
      exact_mod_cast this
    have hk0 : 0 < k := by
      by_contra h0; push_neg at h0
      have hk_eq : k = 0 := by omega
      have hall0 : ∀ m : Fin N, enc m = fun _ => 0 := by
        intro m; ext j
        have hw0 : hammingWeight (enc m) = 0 := by rw [hwt m, hk_eq]
        by_contra hne
        have h1 : enc m j = 1 := by rcases fin2_cases (enc m j) with h | h <;> simp_all
        have hpos : 0 < hammingWeight (enc m) := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩⟩
        omega
      have heq := hinj ((hall0 ⟨0, by omega⟩).trans (hall0 ⟨1, by omega⟩).symm)
      simp at heq
    have hkn : k < n := by
      by_contra hge; push_neg at hge
      have hk_eq : k = n := by omega
      have hall1 : ∀ m : Fin N, enc m = fun _ => 1 := by
        intro m; funext j
        have hwn : (Finset.univ.filter (fun i : Fin n => enc m i = 1)).card = n := by rw [← hammingWeight, hwt m, hk_eq]
        have huniv : Finset.univ.filter (fun i : Fin n => enc m i = 1) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hwn)
        have hmem : j ∈ Finset.univ.filter (fun i : Fin n => enc m i = 1) := by rw [huniv]; exact Finset.mem_univ j
        exact (Finset.mem_filter.mp hmem).2
      have heq := hinj ((hall1 ⟨0, by omega⟩).trans (hall1 ⟨1, by omega⟩).symm)
      simp at heq
    -- Every short shell (1 ≤ d_half, d_half / n ≤ 1/4 + η) satisfies count * b^{d_half} ≤ ε_n * exp(√n)
    have hshort_shells : ∀ (m₀ : Fin N) (d_half : ℕ), 1 ≤ d_half → (d_half : ℝ) / (n : ℝ) ≤ 1 / 4 + η →
        ((Finset.univ.filter (fun m : Fin N => m ≠ m₀ ∧ hammingDist (enc m₀) (enc m) = 2 * d_half)).card : ℝ) *
          b ^ d_half ≤ ε_n * Real.exp (Real.sqrt (n : ℝ)) := by
      by_contra hviol
      push_neg at hviol
      have hex_d : ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) / (n : ℝ) ≤ 1 / 4 + η ∧
          ∃ m₀ : Fin N, ε_n * Real.exp (Real.sqrt (n : ℝ)) <
            ((Finset.univ.filter (fun m : Fin N => m ≠ m₀ ∧ hammingDist (enc m₀) (enc m) = 2 * d)).card : ℝ) * b ^ d := by
        obtain ⟨m₀, d, hd1, hds, hgt⟩ := hviol
        exact ⟨d, hd1, hds, m₀, hgt⟩
      classical
      let d_half := Nat.find hex_d
      obtain ⟨hd1, hds, m₀, hgt⟩ := Nat.find_spec hex_d
      set S_full := Finset.univ.filter (fun m : Fin N => m ≠ m₀ ∧ hammingDist (enc m₀) (enc m) = 2 * d_half)
      have hS_ne : S_full.Nonempty := by
        refine Finset.card_pos.mp ?_
        by_contra h0; push_neg at h0
        have hc0 : S_full.card = 0 := by omega
        rw [hc0] at hgt; simp at hgt; linarith [mul_pos hε_pos (Real.exp_pos (Real.sqrt (n : ℝ)))]
      obtain ⟨m₁, hm₁⟩ := hS_ne
      have hdk : d_half ≤ k := by
        have hdist := (Finset.mem_filter.mp hm₁).2.2
        have h2sdiff := hammingDist_eq_two_sdiff_of_same_weight ((hwt m₀).trans (hwt m₁).symm)
        have hle : (binSupp (enc m₀) \ binSupp (enc m₁)).card ≤ (binSupp (enc m₀)).card :=
          Finset.card_le_card Finset.sdiff_subset
        have hcard : (binSupp (enc m₀)).card = k := hwt m₀
        omega
      have hb_le_ε : b ^ d_half ≤ ε_n :=
        le_trans (b_pow_le_ambigProb_of_rival hb0.le hb1.le hwt (Finset.mem_filter.mp hm₁).2.1
          (Finset.mem_filter.mp hm₁).2.2) (hambig_ε m₀)
      let K := Nat.ceil (ε_n * Real.exp (Real.sqrt (n : ℝ)) * (b ^ d_half)⁻¹)
      have hK_pos : 1 ≤ K := by
        refine Nat.one_le_iff_ne_zero.mpr ?_
        have hpos : 0 < ε_n * Real.exp (Real.sqrt (n : ℝ)) * (b ^ d_half)⁻¹ := by positivity
        exact (Nat.ceil_pos.mpr hpos).ne'
      have hK_le_S : K ≤ S_full.card := by
        refine Nat.ceil_le.mpr ?_
        rw [mul_inv_le_iff₀ (pow_pos hb0 d_half)]
        exact hgt.le
      obtain ⟨S_sel, hS_sub_full, hS_card⟩ := Finset.exists_subset_card_eq hK_le_S
      have hK_lb : ε_n * Real.exp (Real.sqrt (n : ℝ)) ≤ (S_sel.card : ℝ) * b ^ d_half := by
        rw [hS_card]
        have := Nat.le_ceil (ε_n * Real.exp (Real.sqrt (n : ℝ)) * (b ^ d_half)⁻¹)
        have hmul := mul_le_mul_of_nonneg_right this (pow_pos hb0 d_half).le
        rwa [inv_mul_cancel_right₀ (pow_pos hb0 d_half).ne'] at hmul
      have hK_ub : (S_sel.card : ℝ) * b ^ d_half ≤ ε_n * (Real.exp (Real.sqrt (n : ℝ)) + 1) := by
        rw [hS_card]
        have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ ε_n * Real.exp (Real.sqrt (n : ℝ)) * (b ^ d_half)⁻¹)
        have hmul := mul_le_mul_of_nonneg_right h1.le (pow_pos hb0 d_half).le
        rw [add_mul, inv_mul_cancel_right₀ (pow_pos hb0 d_half).ne', one_mul] at hmul
        linarith
      have hmin : ∀ (m' : Fin N) (d' : ℕ), 1 ≤ d' → d' < d_half →
          ((Finset.univ.filter (fun m₂ : Fin N => m₂ ≠ m' ∧ hammingDist (enc m') (enc m₂) = 2 * d')).card : ℝ) * b ^ d' ≤
            ε_n * Real.exp (Real.sqrt (n : ℝ)) := by
        intro m' d' hd'1 hd'_lt
        by_contra hgt'
        push_neg at hgt'
        have hd'_s : (d' : ℝ) / (n : ℝ) ≤ 1 / 4 + η :=
          le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hd'_lt.le) hn_pos.le) hds
        exact Nat.find_min hex_d hd'_lt ⟨hd'1, hd'_s, m', hgt'⟩
      have hrev := reveal_process_log_K_lb hb_lo hb1 hε_pos hε_lt_one hn1 hk0 hkn hd1 hdk
        (by linarith) enc hwt hambig_ε m₀ S_sel
        (fun U hU => (Finset.mem_filter.mp (hS_sub_full hU)).2)
        (by rw [hS_card]; exact hK_pos) hK_lb hmin
      dsimp only at hrev
      -- Upper bound on log K / (n T): from K * b^{d_half} ≤ exp(-n E) * (exp(√n) + 1)
      have hlogK_ub : Real.log (S_sel.card : ℝ) / ((n : ℝ) * TParam b) ≤
          (d_half : ℝ) / (n : ℝ) - E / TParam b +
            Real.log (Real.exp (Real.sqrt (n : ℝ)) + 1) / ((n : ℝ) * TParam b) := by
        have hK_R_pos : (0 : ℝ) < S_sel.card := Nat.cast_pos.mpr (by rw [hS_card]; exact hK_pos)
        have hprod_le : (S_sel.card : ℝ) * b ^ d_half ≤ Real.exp (-(n : ℝ) * E) * (Real.exp (Real.sqrt (n : ℝ)) + 1) :=
          le_trans hK_ub (mul_le_mul_of_nonneg_right hε_le_exp (by positivity))
        have hlog := Real.log_le_log (mul_pos hK_R_pos (pow_pos hb0 d_half)) hprod_le
        rw [Real.log_mul hK_R_pos.ne' (pow_pos hb0 d_half).ne', Real.log_pow,
          Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
        have hlogb : Real.log b = -TParam b := by linarith [hT_eq]
        rw [hlogb] at hlog
        rw [div_le_iff₀ (mul_pos hn_pos hT_pos)]
        have hrew : ((d_half : ℝ) / (n : ℝ) - E / TParam b +
              Real.log (Real.exp (Real.sqrt (n : ℝ)) + 1) / ((n : ℝ) * TParam b)) * ((n : ℝ) * TParam b) =
            (d_half : ℝ) * TParam b - (n : ℝ) * E + Real.log (Real.exp (Real.sqrt (n : ℝ)) + 1) := by
          field_simp [hn_pos.ne', hT_pos.ne']
        rw [hrew]; linarith
      have hJ_le : JRev b ((d_half : ℝ) / (n : ℝ)) ≤ JRev b (1 / 4 + η) :=
        (JRev_strictMono hb_lo hb1).monotone hds
      linarith
    -- Sum short shells + absorb long shells into F_z
    have hFz_le : F_z (zParam b) enc ≤ (n : ℝ) * ε_n * Real.exp (Real.sqrt (n : ℝ)) := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      -- First bound ∑_{m₀} ∑_{m ≠ m₀} z^{d_H(m₀, m)} = 2 * N * F_z
      have h2NF : 2 * (N : ℝ) * F_z (zParam b) enc =
          ∑ m₀ : Fin N, ∑ m ∈ Finset.univ.filter (fun m : Fin N => m ≠ m₀),
            (zParam b) ^ (hammingDist (enc m₀) (enc m)) := by
        unfold F_z
        rw [← mul_assoc, mul_assoc (2 : ℝ), mul_inv_cancel₀ hN_pos.ne', mul_one]
        have hsplit : ∀ m₀ : Fin N, Finset.univ.filter (fun m : Fin N => m ≠ m₀) =
            (Finset.univ.filter (fun m : Fin N => m₀ < m)) ∪ (Finset.univ.filter (fun m : Fin N => m < m₀)) := by
          intro m₀; ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          exact ne_iff_lt_or_gt.trans or_comm
        have hdisj : ∀ m₀ : Fin N, Disjoint (Finset.univ.filter (fun m : Fin N => m₀ < m))
            (Finset.univ.filter (fun m : Fin N => m < m₀)) := by
          intro m₀; rw [Finset.disjoint_filter]; intro m _ h1 h2; exact lt_asymm h1 h2
        simp_rw [hsplit, Finset.sum_union (hdisj _), Finset.sum_add_distrib]
        have hsymm : ∑ m₀ : Fin N, ∑ m ∈ Finset.univ.filter (fun m : Fin N => m < m₀),
            (zParam b) ^ (hammingDist (enc m₀) (enc m)) =
            ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            (zParam b) ^ (hammingDist (enc i) (enc j)) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · congr 1; unfold hammingDist; congr 1; ext idx; simp [ne_comm]
          · rfl
        rw [hsymm]; ring
      -- For each m₀, bound inner sum by n * ε_n * exp(√n) + N * z^{n * (1/2 + 2 η)}
      have hinner : ∀ m₀ : Fin N,
          ∑ m ∈ Finset.univ.filter (fun m : Fin N => m ≠ m₀), (zParam b) ^ (hammingDist (enc m₀) (enc m)) ≤
          (n : ℝ) * ε_n * Real.exp (Real.sqrt (n : ℝ)) + (N : ℝ) * (zParam b) ^ ((n : ℝ) * (1 / 2 + 2 * η)) := by
        intro m₀
        set S_ne := Finset.univ.filter (fun m : Fin N => m ≠ m₀)
        set S_short := S_ne.filter (fun m => (hammingDist (enc m₀) (enc m) : ℝ) ≤ (n : ℝ) * (1 / 2 + 2 * η))
        set S_long := S_ne.filter (fun m => ¬ (hammingDist (enc m₀) (enc m) : ℝ) ≤ (n : ℝ) * (1 / 2 + 2 * η))
        have hpart : ∑ m ∈ S_ne, (zParam b) ^ (hammingDist (enc m₀) (enc m)) =
            (∑ m ∈ S_short, (zParam b) ^ (hammingDist (enc m₀) (enc m))) +
            (∑ m ∈ S_long, (zParam b) ^ (hammingDist (enc m₀) (enc m))) :=
          (Finset.sum_filter_add_sum_filter_not S_ne _ _).symm
        rw [hpart]
        refine add_le_add ?_ ?_
        · -- Short shells: partition by d ∈ 1..n with d / n ≤ 1/4 + η
          have hsub_short : S_short ⊆ (Finset.Icc 1 n).biUnion (fun d =>
              if (d : ℝ) / (n : ℝ) ≤ 1 / 4 + η then
                Finset.univ.filter (fun m : Fin N => m ≠ m₀ ∧ hammingDist (enc m₀) (enc m) = 2 * d)
              else ∅) := by
            intro m hm
            have hm_ne : m ≠ m₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
            have hm_le : (hammingDist (enc m₀) (enc m) : ℝ) ≤ (n : ℝ) * (1 / 2 + 2 * η) := (Finset.mem_filter.mp hm).2
            have h2sdiff := hammingDist_eq_two_sdiff_of_same_weight ((hwt m₀).trans (hwt m).symm)
            set d := (binSupp (enc m₀) \ binSupp (enc m)).card
            have hd1 : 1 ≤ d := by
              by_contra h0; push_neg at h0
              have hd0 : d = 0 := by omega
              have hdist0 : hammingDist (enc m₀) (enc m) = 0 := by rw [h2sdiff, hd0]
              have heq : enc m₀ = enc m := by
                funext j; by_contra hnej
                have hpos : 0 < hammingDist (enc m₀) (enc m) :=
                  Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnej⟩⟩
                omega
              exact hm_ne (hinj heq.symm)
            have hdn : d ≤ n := le_trans (Finset.card_le_card Finset.sdiff_subset)
              (le_trans (Finset.card_filter_le _ _) (by simp))
            have hds : (d : ℝ) / (n : ℝ) ≤ 1 / 4 + η := by
              rw [div_le_iff₀ hn_pos]; rw [h2sdiff] at hm_le; push_cast at hm_le; linarith
            refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd1, hdn⟩, ?_⟩
            rw [if_pos hds]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_ne, h2sdiff⟩
          calc ∑ m ∈ S_short, (zParam b) ^ (hammingDist (enc m₀) (enc m))
              ≤ ∑ m ∈ (Finset.Icc 1 n).biUnion (fun d =>
                  if (d : ℝ) / (n : ℝ) ≤ 1 / 4 + η then
                    Finset.univ.filter (fun m : Fin N => m ≠ m₀ ∧ hammingDist (enc m₀) (enc m) = 2 * d)
                  else ∅), (zParam b) ^ (hammingDist (enc m₀) (enc m)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_short fun _ _ _ => pow_nonneg hz0.le _
            _ = ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ (if (d : ℝ) / (n : ℝ) ≤ 1 / 4 + η then
                  Finset.univ.filter (fun m : Fin N => m ≠ m₀ ∧ hammingDist (enc m₀) (enc m) = 2 * d)
                else ∅), (zParam b) ^ (hammingDist (enc m₀) (enc m)) := by
                refine Finset.sum_biUnion fun d1 _ d2 _ hne => ?_
                dsimp only [Function.onFun]
                split_ifs
                · rw [Finset.disjoint_filter]; intro m _ h1 h2; omega
                · exact Finset.disjoint_empty_right _
                · exact Finset.disjoint_empty_left _
                · exact Finset.disjoint_empty_left _
            _ ≤ ∑ _d ∈ Finset.Icc 1 n, ε_n * Real.exp (Real.sqrt (n : ℝ)) := by
                refine Finset.sum_le_sum fun d hd => ?_
                split_ifs with hds
                · have hconst : ∀ m ∈ Finset.univ.filter (fun m : Fin N => m ≠ m₀ ∧ hammingDist (enc m₀) (enc m) = 2 * d),
                      (zParam b) ^ (hammingDist (enc m₀) (enc m)) = b ^ d := by
                    intro m hm
                    rw [(Finset.mem_filter.mp hm).2.2, pow_mul, hz_sq]
                  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
                  exact hshort_shells m₀ d (Finset.mem_Icc.mp hd).1 hds
                · rw [Finset.sum_empty]; positivity
            _ = (n : ℝ) * ε_n * Real.exp (Real.sqrt (n : ℝ)) := by
                rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]; ring
        · -- Long shells: each has d_H > n * (1/2 + 2 η), at most N words
          calc ∑ m ∈ S_long, (zParam b) ^ (hammingDist (enc m₀) (enc m))
              ≤ ∑ _m ∈ S_long, (zParam b) ^ ((n : ℝ) * (1 / 2 + 2 * η)) := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hgt : (n : ℝ) * (1 / 2 + 2 * η) < (hammingDist (enc m₀) (enc m) : ℝ) :=
                  not_le.mp (Finset.mem_filter.mp hm).2
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le hgt.le
            _ = (S_long.card : ℝ) * (zParam b) ^ ((n : ℝ) * (1 / 2 + 2 * η)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (N : ℝ) * (zParam b) ^ ((n : ℝ) * (1 / 2 + 2 * η)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hz0 _).le
                have hle : S_long.card ≤ N := le_trans (Finset.card_filter_le _ _)
                  (le_trans (Finset.card_filter_le _ _) (by simp))
                exact_mod_cast hle
      have hsum_all := Finset.sum_le_sum fun m₀ (_ : m₀ ∈ Finset.univ) => hinner m₀
      rw [← h2NF, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_all
      have hFz_split : F_z (zParam b) enc ≤
          (1 / 2) * ((n : ℝ) * ε_n * Real.exp (Real.sqrt (n : ℝ))) +
          (1 / 2) * ((N : ℝ) * (zParam b) ^ ((n : ℝ) * (1 / 2 + 2 * η))) := by
        have hmul := mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hN_pos.le))
        have hlhs : (2 * (N : ℝ))⁻¹ * (2 * (N : ℝ) * F_z (zParam b) enc) = F_z (zParam b) enc := by
          field_simp [hN_pos.ne']
        have hrhs : (2 * (N : ℝ))⁻¹ * ((N : ℝ) * ((n : ℝ) * ε_n * Real.exp (Real.sqrt (n : ℝ)) +
            (N : ℝ) * (zParam b) ^ ((n : ℝ) * (1 / 2 + 2 * η)))) =
            (1 / 2) * ((n : ℝ) * ε_n * Real.exp (Real.sqrt (n : ℝ))) +
            (1 / 2) * ((N : ℝ) * (zParam b) ^ ((n : ℝ) * (1 / 2 + 2 * η))) := by
          field_simp [hN_pos.ne']
        linarith
      -- Plotkin-Jensen absorbs the long-shell term: (1/2) * N * z^{n(1/2 + 2η)} ≤ (1/2) * F_z
      have hlong_abs : (1 / 2) * ((N : ℝ) * (zParam b) ^ ((n : ℝ) * (1 / 2 + 2 * η))) ≤
          (1 / 2) * F_z (zParam b) enc := by
        have hpj := plotkin_jensen_F_z hN2 hz0 hz1 enc
        have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
        have hrat_le : (N : ℝ) / (2 * ((N : ℝ) - 1)) ≤ 1 / 2 + η := by
          rw [div_le_iff₀ (by positivity)]
          have : 1 ≤ η * ((N : ℝ) - 1) := by
            have h1 : 1 / η ≤ (N : ℝ) - 1 := by linarith
            have := mul_le_mul_of_nonneg_left h1 hη0.le
            rwa [mul_one_div_cancel hη0.ne'] at this
          linarith
        have hexp_le : (n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1)) + (n : ℝ) * η ≤ (n : ℝ) * (1 / 2 + 2 * η) := by
          have hmul := mul_le_mul_of_nonneg_left hrat_le hn_pos.le
          have hrew : (n : ℝ) * ((N : ℝ) / (2 * ((N : ℝ) - 1))) = (n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1)) := by ring
          linarith
        have hz_split : (zParam b) ^ ((n : ℝ) * (1 / 2 + 2 * η)) ≤
            (zParam b) ^ ((n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1))) * (zParam b) ^ ((n : ℝ) * η) := by
          rw [← Real.rpow_add hz0]
          exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le hexp_le
        have hN_div : (N : ℝ) ≤ 2 * ((N : ℝ) - 1) := by linarith
        have h1 : (N : ℝ) * (zParam b) ^ ((n : ℝ) * (1 / 2 + 2 * η)) ≤
            2 * ((N : ℝ) - 1) * (zParam b) ^ ((n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1))) * (zParam b) ^ ((n : ℝ) * η) := by
          calc (N : ℝ) * (zParam b) ^ ((n : ℝ) * (1 / 2 + 2 * η))
              ≤ (2 * ((N : ℝ) - 1)) * ((zParam b) ^ ((n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1))) * (zParam b) ^ ((n : ℝ) * η)) :=
                mul_le_mul hN_div hz_split (Real.rpow_pos_of_pos hz0 _).le (by positivity)
            _ = _ := by ring
        have h2 : 2 * ((N : ℝ) - 1) * (zParam b) ^ ((n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1))) * (zParam b) ^ ((n : ℝ) * η) =
            (2 * (zParam b) ^ ((n : ℝ) * η)) * (2 * ((((N : ℝ) - 1) / 2) * (zParam b) ^ ((n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1))))) := by ring
        rw [h2] at h1
        have h3 : (2 * (zParam b) ^ ((n : ℝ) * η)) * (2 * ((((N : ℝ) - 1) / 2) * (zParam b) ^ ((n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1))))) ≤
            (1 / 2) * (2 * F_z (zParam b) enc) := by
          refine mul_le_mul hzη (by linarith) (by positivity) (by norm_num)
        linarith
      linarith
    -- Puncture enc to m = mOf n and sample down to M_n m R
    set m := mOf n
    have hmn : m ≤ n := Nat.sub_le _ _
    let encP : Fin N → (Fin m → Fin 2) := fun i j => enc i ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩
    have hdist_punc : ∀ i j : Fin N, hammingDist (enc i) (enc j) ≤ hammingDist (encP i) (encP j) + (n - m) := by
      intro i j
      unfold hammingDist
      set A := Finset.univ.filter (fun idx : Fin n => enc i idx ≠ enc j idx)
      set A₁ := A.filter (fun idx : Fin n => idx.val < m)
      set A₂ := A.filter (fun idx : Fin n => ¬ idx.val < m)
      have hpart : A.card = A₁.card + A₂.card := (Finset.card_filter_add_card_filter_not _).symm
      have hA1 : A₁.card ≤ (Finset.univ.filter (fun idx : Fin m => encP i idx ≠ encP j idx)).card := by
        refine Finset.card_le_card_of_injOn (fun idx => if h : idx.val < m then ⟨idx.val, h⟩ else ⟨0, hm1⟩) ?_ ?_
        · intro idx hidx
          obtain ⟨hA, hlt⟩ := Finset.mem_filter.mp hidx
          simp only [dif_pos hlt]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩
        · intro a ha b' hb' heq
          have ha' : a.val < m := (Finset.mem_filter.mp ha).2
          have hb'' : b'.val < m := (Finset.mem_filter.mp hb').2
          simp only [dif_pos ha', dif_pos hb''] at heq
          exact Fin.ext (by simpa using congrArg Fin.val heq)
      have hA2 : A₂.card ≤ n - m := by
        have hsub : A₂ ⊆ Finset.univ.filter (fun idx : Fin n => m ≤ idx.val) := by
          intro idx hidx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hidx).2; omega⟩
        have hcard_ge : (Finset.univ.filter (fun idx : Fin n => m ≤ idx.val)).card = n - m := by
          have hlt_card : (Finset.univ.filter (fun idx : Fin n => idx.val < m)).card = m := by
            have hbij : (Finset.univ.filter (fun idx : Fin n => idx.val < m)).card = (Finset.univ : Finset (Fin m)).card :=
              Finset.card_bij (fun idx h => ⟨idx.val, (Finset.mem_filter.mp h).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
            simpa using hbij
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun idx => idx.val < m)
          rw [Finset.card_univ, Fintype.card_fin, hlt_card] at htot
          have heq_f : Finset.univ.filter (fun idx : Fin n => m ≤ idx.val) =
              Finset.univ.filter (fun idx : Fin n => ¬ idx.val < m) := by ext idx; simp [not_lt]
          rw [heq_f]; omega
        exact le_trans (Finset.card_le_card hsub) hcard_ge.le
      omega
    have hFzP_le : F_z (zParam b) encP ≤ (zParam b) ^ (-((n - m : ℕ) : ℝ)) * F_z (zParam b) enc := by
      unfold F_z
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ)))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hd := hdist_punc i j
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hz0]
      refine Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le ?_
      have hdR : (hammingDist (enc i) (enc j) : ℝ) ≤ (hammingDist (encP i) (encP j) : ℝ) + ((n - m : ℕ) : ℝ) := by
        exact_mod_cast hd
      linarith
    have hMm_le_N : M_n m R ≤ N := by
      have : 2 * (n + 1) * M_n m R ≤ 2 * (n + 1) * N := le_trans hsamp hM_le_N
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    obtain ⟨ι, _, hsub_F⟩ := exists_subcode_F_z_le (M_n_ge_two hm1 hR0) hMm_le_N hz0.le encP
    have hFmin_le : F_min m (M_n m R) (zParam b) ≤ F_z (zParam b) (encP ∘ ι) := by
      unfold F_min
      refine csInf_le ⟨0, ?_⟩ ⟨encP ∘ ι, rfl⟩
      rintro _ ⟨C', rfl⟩; unfold F_z
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hz0.le _)
    have hfin := le_trans hFmin_le (le_trans hsub_F (le_trans hFzP_le
      (mul_le_mul_of_nonneg_left hFz_le (Real.rpow_pos_of_pos hz0 _).le)))
    refine le_trans hfin (le_of_eq ?_)
    dsimp only [ε_n]; ring
  -- Now pass to liminf (E_Z_minus ≤ F_minus) and limsup (E_Z_plus ≤ F_plus)!
  let gF : ℕ → ℝ := fun m => -(1 / (m : ℝ)) * Real.log (F_min m (M_n m R) (zParam b))
  let gP : ℕ → ℝ := fun n => -(1 / (n : ℝ)) * Real.log (P_Zn b n R)
  have hrat : Tendsto (fun n : ℕ => (n : ℝ) / (mOf n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => (mOf n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hsq : Tendsto (fun x : ℝ => Real.sqrt x / x) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        have hsq' : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
        field_simp [(Real.sqrt_pos.mpr hx).ne', hx.ne']; linarith
      have hlo : Tendsto (fun n : ℕ => 1 - Real.sqrt (n : ℝ) / (n : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hsq.comp tendsto_natCast_atTop_atTop) |>.sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        simpa using h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [hev_core] with n ⟨hm1, hmn, _⟩
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hm1 hmn)
        have hceil : (Nat.ceil (Real.sqrt (n : ℝ)) : ℝ) < Real.sqrt (n : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
        dsimp only [mOf] at hm1 ⊢
        rw [Nat.cast_sub (by omega : Nat.ceil (Real.sqrt (n : ℝ)) ≤ n), le_div_iff₀ hn_pos]
        field_simp [hn_pos.ne']; linarith
      · filter_upwards [hev_core] with n ⟨hm1, hmn, _⟩
        exact (div_le_one (Nat.cast_pos.mpr (lt_of_lt_of_le hm1 hmn))).mpr (Nat.cast_le.mpr hmn)
    simpa using (hinv.inv₀ one_ne_zero).congr fun n => by rw [inv_div]
  have herr_o : Tendsto (fun n : ℕ =>
      (Real.log 8 + Real.log (n : ℝ) + Real.log ((n : ℝ) + 1) + Real.sqrt (n : ℝ) +
        ((n - mOf n : ℕ) : ℝ) * (-Real.log (zParam b))) / (mOf n : ℝ)) atTop (𝓝 0) := by
    have hlog_o : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlog_n : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      hlog_o.comp tendsto_natCast_atTop_atTop
    have hlog_n1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      have hcomp := hlog_o.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have hrat1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
        have h1' := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [add_zero] at h1'
        refine h1'.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        dsimp only [Function.comp_def]; field_simp [(Nat.cast_pos.mpr hn).ne']
      have hp := hcomp.mul hrat1; rw [zero_mul] at hp
      refine hp.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      dsimp only [Function.comp_def]; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
    have hsq_n : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
      refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsq' : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      dsimp only [Function.comp_def]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']; linarith
    have hdiff : Tendsto (fun n : ℕ => ((n - mOf n : ℕ) : ℝ) / (mOf n : ℝ)) atTop (𝓝 0) := by
      have h := hrat.sub (tendsto_const_nhds (x := (1 : ℝ))); rw [sub_self] at h
      refine h.congr' ?_
      filter_upwards [hev_core] with n ⟨hm1, hmn, _⟩
      rw [Nat.cast_sub hmn]; field_simp [(Nat.cast_pos.mpr hm1).ne']
    have hinv : Tendsto (fun n : ℕ => (mOf n : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hm_top
    have hcomb := (((((hinv.const_mul (Real.log 8)).add (hlog_n.mul hrat)).add
      (hlog_n1.mul hrat)).add (hsq_n.mul hrat)).add (hdiff.const_mul (-Real.log (zParam b))))
    simp only [mul_zero, zero_mul, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hev_core] with n ⟨hm1, hmn, _⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hm1 hmn)
    have hm_pos : (0 : ℝ) < mOf n := Nat.cast_pos.mpr hm1
    field_simp [hn_pos.ne', hm_pos.ne']
  -- Pointwise log-exponent comparison along n ↦ mOf n
  have hev_exp_cmp : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) / (mOf n : ℝ)) * gP n -
        (Real.log 8 + Real.log (n : ℝ) + Real.log ((n : ℝ) + 1) + Real.sqrt (n : ℝ) +
          ((n - mOf n : ℕ) : ℝ) * (-Real.log (zParam b))) / (mOf n : ℝ) ≤ gF (mOf n) := by
    filter_upwards [hev_core] with n ⟨hm1, hmn, hle⟩
    have hn1 : 1 ≤ n := le_trans hm1 hmn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hm_pos : (0 : ℝ) < mOf n := Nat.cast_pos.mpr hm1
    have hF_pos : 0 < F_min (mOf n) (M_n (mOf n) R) (zParam b) := by
      -- Plotkin-Jensen gives F_min > 0
      unfold F_min
      have hM2 : 2 ≤ M_n (mOf n) R := M_n_ge_two hm1 hR0
      have hM_pos : (0 : ℝ) < M_n (mOf n) R := Nat.cast_pos.mpr (by omega)
      have hlb_pos : 0 < (((M_n (mOf n) R : ℝ) - 1) / 2) *
          (zParam b) ^ ((mOf n : ℝ) * (M_n (mOf n) R : ℝ) / (2 * ((M_n (mOf n) R : ℝ) - 1))) := by
        have : (2 : ℝ) ≤ (M_n (mOf n) R : ℝ) := by exact_mod_cast hM2
        exact mul_pos (by linarith) (Real.rpow_pos_of_pos hz0 _)
      refine lt_of_lt_of_le hlb_pos (le_csInf ⟨F_z (zParam b) (fun _ _ => 0), _, rfl⟩ ?_)
      rintro _ ⟨C', rfl⟩
      exact plotkin_jensen_F_z hM2 hz0 hz1 C'
    have hP_pos : 0 < P_Zn b n R :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))) (pow_pos hb0 n))
        (P_Zn_lb hn1 hb0 hb1 hR0)
    have hlog := Real.log_le_log hF_pos hle
    have hp1 : (8 : ℝ) * (n : ℝ) ≠ 0 := by positivity
    have hp2 : 8 * (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
    have hp3 : 8 * (n : ℝ) * ((n : ℝ) + 1) * Real.exp (Real.sqrt (n : ℝ)) ≠ 0 := by positivity
    have hp4 : 8 * (n : ℝ) * ((n : ℝ) + 1) * Real.exp (Real.sqrt (n : ℝ)) * (zParam b) ^ (-((n - mOf n : ℕ) : ℝ)) ≠ 0 :=
      mul_ne_zero hp3 (Real.rpow_pos_of_pos hz0 _).ne'
    rw [Real.log_mul hp4 hP_pos.ne', Real.log_mul hp3 (Real.rpow_pos_of_pos hz0 _).ne',
      Real.log_mul hp2 (Real.exp_pos _).ne', Real.log_mul hp1 (by positivity),
      Real.log_mul (by norm_num) hn_pos.ne', Real.log_exp, Real.log_rpow hz0] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hm_pos.le))
    dsimp only [gF, gP]
    have hrew : -(1 / (mOf n : ℝ)) * (Real.log 8 + Real.log (n : ℝ) + Real.log ((n : ℝ) + 1) + Real.sqrt (n : ℝ) +
          -((n - mOf n : ℕ) : ℝ) * Real.log (zParam b) + Real.log (P_Zn b n R)) =
        ((n : ℝ) / (mOf n : ℝ)) * (-(1 / (n : ℝ)) * Real.log (P_Zn b n R)) -
          (Real.log 8 + Real.log (n : ℝ) + Real.log ((n : ℝ) + 1) + Real.sqrt (n : ℝ) +
            ((n - mOf n : ℕ) : ℝ) * (-Real.log (zParam b))) / (mOf n : ℝ) := by
      field_simp [hn_pos.ne', hm_pos.ne']; ring
    linarith
  -- Boundedness of gF (for liminf/limsup)
  have hbdd_gF_le' : IsBoundedUnder (· ≤ ·) atTop gF := by
    refine ⟨-Real.log (zParam b) + Real.log 2, ?_⟩
    simp only [Filter.eventually_map]
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hM2 : 2 ≤ M_n m R := M_n_ge_two hm hR0
    have hlb : (1 / 2 : ℝ) * (zParam b) ^ ((m : ℝ) * 1) ≤ F_min m (M_n m R) (zParam b) := by
      unfold F_min
      refine le_csInf ⟨F_z (zParam b) (fun _ _ => 0), _, rfl⟩ ?_
      rintro _ ⟨C', rfl⟩
      refine le_trans ?_ (plotkin_jensen_F_z hM2 hz0 hz1 C')
      have hM_R : (2 : ℝ) ≤ (M_n m R : ℝ) := by exact_mod_cast hM2
      have h1 : (1 / 2 : ℝ) ≤ ((M_n m R : ℝ) - 1) / 2 := by linarith
      have h2 : (m : ℝ) * (M_n m R : ℝ) / (2 * ((M_n m R : ℝ) - 1)) ≤ (m : ℝ) * 1 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le h2)
        (Real.rpow_pos_of_pos hz0 _).le (by linarith)
    have hlog := Real.log_le_log (by positivity) hlb
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hz0 _).ne', Real.log_rpow hz0] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hm_pos.le))
    dsimp only [gF]
    have hrew : -(1 / (m : ℝ)) * (Real.log (1 / 2) + (m : ℝ) * 1 * Real.log (zParam b)) =
        -Real.log (zParam b) + Real.log 2 / (m : ℝ) := by
      rw [one_div (2 : ℝ), Real.log_inv]; field_simp [hm_pos.ne']; ring
    have hdiv : Real.log 2 / (m : ℝ) ≤ Real.log 2 := div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast hm)
    linarith
  have hbdd_PZn_le : IsBoundedUnder (· ≤ ·) atTop gP := by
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
    dsimp only [gP]
    have hrew : -(1 / (n : ℝ)) * (-(Real.log 2 + (n : ℝ) * R) + (n : ℝ) * Real.log b) =
        -Real.log b + R + Real.log 2 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
    have hdiv : Real.log 2 / (n : ℝ) ≤ Real.log 2 := div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast hn)
    linarith
  have hbdd_PZn_ge : IsBoundedUnder (· ≥ ·) atTop gP := by
    refine ⟨0, ?_⟩
    simp only [Filter.eventually_map]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hP1 : P_Zn b n R ≤ 1 := by
      unfold P_Zn
      let hC0 : DetCode n (M_n n R) := ⟨fun _ _ => 0, fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨hC0, rfl⟩) ?_
      · rintro _ ⟨C', rfl⟩
        unfold avgErr
        refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
        split_ifs
        · exact Finset.prod_nonneg fun _ _ => by unfold zChannel; split_ifs <;> linarith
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
                    · exact Finset.prod_nonneg fun _ _ => by unfold zChannel; split_ifs <;> linarith
              _ = 1 := by
                  unfold chanProb; rw [← Fintype.prod_sum]
                  refine Finset.prod_eq_one fun _ _ => by rw [Fin.sum_univ_two]; simp [zChannel]
        _ = 1 := by simp [inv_mul_cancel₀ hMpos.ne']
    have hP_pos : 0 < P_Zn b n R :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))) (pow_pos hb0 n))
        (P_Zn_lb hn hb0 hb1 hR0)
    have hlog := Real.log_nonpos hP_pos.le hP1
    dsimp only [gP]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr (Nat.cast_nonneg n))) hlog
  constructor
  · -- Part 1: E_Z_minus b R ≤ F_minus R (zParam b)
    refine le_of_forall_lt_imp_le_of_dense fun L hL => ?_
    have hev_P : ∀ᶠ n : ℕ in atTop, L < gP n :=
      Filter.eventually_lt_of_lt_liminf hL hbdd_PZn_ge
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev_L : ∀ᶠ n : ℕ in atTop, L - ε < ((n : ℝ) / (mOf n : ℝ)) * L -
        (Real.log 8 + Real.log (n : ℝ) + Real.log ((n : ℝ) + 1) + Real.sqrt (n : ℝ) +
          ((n - mOf n : ℕ) : ℝ) * (-Real.log (zParam b))) / (mOf n : ℝ) :=
      ((hrat.mul_const L).sub herr_o).eventually (Ioi_mem_nhds (by linarith))
    have hev_n : ∀ᶠ n : ℕ in atTop, L - ε < gF (mOf n) := by
      filter_upwards [hev_P, hev_exp_cmp, hev_L, hev_core] with n hPn hcmp hLn ⟨hm1, hmn, _⟩
      have hratio_pos : 0 < (n : ℝ) / (mOf n : ℝ) :=
        div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hm1 hmn)) (Nat.cast_pos.mpr hm1)
      have hmul := mul_lt_mul_of_pos_left hPn hratio_pos
      linarith
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_n
    have hev_m : ∀ᶠ m : ℕ in atTop, L - ε ≤ gF m := by
      refine Filter.eventually_atTop.mpr ⟨N₀, fun m hm => ?_⟩
      obtain ⟨n, hmn, hgn⟩ := surj_sub_ceil_sqrt m
      have hn_ge : N₀ ≤ n := le_trans hm hmn
      have := hN₀ n hn_ge
      rw [show mOf n = m from hgn] at this
      exact this.le
    have hle : L - ε ≤ F_minus R (zParam b) := by
      unfold F_minus
      exact Filter.le_liminf_of_le hbdd_gF_le'.isCoboundedUnder_ge hev_m
    linarith
  · -- Part 2: E_Z_plus b R ≤ F_plus R (zParam b)
    refine le_of_forall_lt_imp_le_of_dense fun L hL => ?_
    have hfreq_P : ∃ᶠ n : ℕ in atTop, L < gP n :=
      Filter.frequently_lt_of_lt_limsup hbdd_PZn_ge.isCoboundedUnder_le hL
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev_L : ∀ᶠ n : ℕ in atTop, L - ε < ((n : ℝ) / (mOf n : ℝ)) * L -
        (Real.log 8 + Real.log (n : ℝ) + Real.log ((n : ℝ) + 1) + Real.sqrt (n : ℝ) +
          ((n - mOf n : ℕ) : ℝ) * (-Real.log (zParam b))) / (mOf n : ℝ) :=
      ((hrat.mul_const L).sub herr_o).eventually (Ioi_mem_nhds (by linarith))
    have hfreq_n : ∃ᶠ n : ℕ in atTop, L - ε < gF (mOf n) := by
      refine (hfreq_P.and_eventually (hev_exp_cmp.and (hev_L.and hev_core))).mono fun n ⟨hPn, hcmp, hLn, hm1, hmn, _⟩ => ?_
      have hratio_pos : 0 < (n : ℝ) / (mOf n : ℝ) :=
        div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hm1 hmn)) (Nat.cast_pos.mpr hm1)
      have hmul := mul_lt_mul_of_pos_left hPn hratio_pos
      linarith
    have hfreq_m : ∃ᶠ m : ℕ in atTop, L - ε < gF m := by
      rw [Filter.frequently_atTop] at hfreq_n ⊢
      intro M₀
      obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp hm_top M₀
      obtain ⟨n, hnN₀, hnF⟩ := hfreq_n N₀
      exact ⟨mOf n, hN₀ n hnN₀, hnF⟩
    have hle : L - ε ≤ F_plus R (zParam b) := by
      unfold F_plus
      exact Filter.le_limsup_of_frequently_le (hfreq_m.mono fun _ h => h.le) hbdd_gF_le'
    linarith

end InfoTheory.PaperProofs.CompoundBscZReliability
