import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Lemma 1 (`lem:cone`): Simplicial-Cone Extreme-Ray Bound

Complete Lean 4 formalization of Lemma 1 (`lem:cone`) from
`paper/monostatic-isac-finite-coherence-tradeoff/main.tex`:
- Conic decomposition of the ordered `κ`-condition-number cone `C_κ` into its `M` extreme rays;
- Exact minimum pairwise inner product `c_κ(M)` over `C_κ ∩ S^{M-1}` attained on extreme rays;
- Universal AM-GM lower bound `c_κ(M) ≥ 2√κ / (κ + 1)`;
- Existence and uniqueness of the root `κ_0(M) > 1` of `c_κ(M) = θ_κ(M)` and of
  `κ_univ(M) > 1` solving `κ(κ - 1)² = 4(M - 1)`, with `κ_0(M) ≥ κ_univ(M) > 1`;
- Exact closed-form values `κ_0(2) = 1 + √2`, `κ_0(3) = 1 + √3`, `κ_0(4) = 3`.
-/

noncomputable section
namespace InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff

open Finset Filter
open scoped RealInnerProductSpace Topology

section ConicExtension

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

def conic (v : ι → E) (a : ι → ℝ) : E := ∑ i, a i • v i

theorem extend_left {v : ι → E} {y : E} {c : ℝ} (hc : 0 ≤ c)
    (H : ∀ i, c * ‖v i‖ * ‖y‖ ≤ ⟪v i, y⟫)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    c * ‖conic v a‖ * ‖y‖ ≤ ⟪conic v a, y⟫ := by
  unfold conic
  rw [sum_inner]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc) (norm_nonneg _))
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha i), real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left (H i) (ha i)]

theorem extend_pair {v : ι → E} {c : ℝ} (hc : 0 ≤ c)
    (H : ∀ i j, c * ‖v i‖ * ‖v j‖ ≤ ⟪v i, v j⟫)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    c * ‖conic v a‖ * ‖conic v b‖ ≤ ⟪conic v a, conic v b⟫ := by
  apply extend_left hc _ ha
  intro i
  rw [real_inner_comm]
  have h := extend_left hc (fun j => H j i) hb
  linarith only [h]

end ConicExtension

/-- Squared Euclidean norm of the `i`-th extreme ray `(κ,...,κ,1,...,1)` (`i` copies of `κ`). -/
def mass (k m i : ℝ) : ℝ := i * k ^ 2 + (m - i)

/-- Inner product of the `i`-th and `j`-th extreme rays (`i ≤ j`). -/
def overlap (k m i j : ℝ) : ℝ := i * k ^ 2 + (j - i) * k + (m - j)

theorem ray_gap (k m i j : ℝ) :
    (k + 1) ^ 2 * overlap k m i j ^ 2 - 4 * k * mass k m i * mass k m j =
      (k * mass k m i - mass k m j) ^ 2 := by
  unfold overlap mass
  ring

theorem ray_bound {k m i j : ℝ} (hk : 1 ≤ k) (hi : 0 < i)
    (hij : i ≤ j) (hj : j ≤ m) :
    2 * Real.sqrt k / (k + 1) ≤ overlap k m i j / Real.sqrt (mass k m i * mass k m j) := by
  have hk0 : 0 < k := by linarith
  have h1 : 0 < mass k m i :=
    add_pos_of_pos_of_nonneg (by positivity) (sub_nonneg.mpr (hij.trans hj))
  have h2 : 0 < mass k m j :=
    add_pos_of_pos_of_nonneg (mul_pos (hi.trans_le hij) (by positivity)) (sub_nonneg.mpr hj)
  have hd : 0 ≤ overlap k m i j :=
    add_nonneg (add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hij) hk0.le))
      (sub_nonneg.mpr hj)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hk0.le, Real.sq_sqrt (by positivity), mul_pow]
  linarith only [ray_gap k m i j, sq_nonneg (k * mass k m i - mass k m j)]

theorem threshold_sq {k : ℝ} (hk : 0 < k) (m : ℝ) :
    k ^ 2 * (1 + k) ^ 2 ≤ 4 * k * (k ^ 2 + m - 1) ↔ k * (k - 1) ^ 2 ≤ 4 * (m - 1) := by
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ hk
    linarith only [h]
  · intro h
    linarith only [mul_le_mul_of_nonneg_left h hk.le]

/-- Ordered `κ`-condition-number cone `C_κ = {u ∈ ℝ_{≥ 0}^M : u_0 ≥ ... ≥ u_{M-1}, κ u_{M-1} ≥ u_0}`. -/
def orderedCone (M : ℕ) (κ : ℝ) : Set (EuclideanSpace ℝ (Fin M)) :=
  {u | (∀ i : Fin M, 0 ≤ u i) ∧ Antitone u ∧ (∀ i j : Fin M, u i ≤ κ * u j)}

/-- Extreme ray `v^{(j)} = (κ,...,κ,1,...,1)` with `j + 1` copies of `κ`. -/
def extremeRay (M : ℕ) (κ : ℝ) (j : Fin M) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun i : Fin M => if i.val ≤ j.val then κ else 1)

lemma extremeRay_mem_orderedCone {M : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) (j : Fin M) :
    extremeRay M κ j ∈ orderedCone M κ := by
  have hκ0 : 0 ≤ κ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [extremeRay, WithLp.ofLp_toLp]
    split_ifs <;> linarith
  · intro a b hab
    simp only [extremeRay, WithLp.ofLp_toLp]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; exact h2 (le_trans hab h1)
    · exact hκ
    · exact le_rfl
  · intro a b
    simp only [extremeRay, WithLp.ofLp_toLp]
    split_ifs <;> nlinarith

lemma extremeRay_inner {M : ℕ} {κ : ℝ} (i j : Fin M) (hij : i ≤ j) :
    ⟪extremeRay M κ i, extremeRay M κ j⟫ = overlap κ (M : ℝ) (i.val + 1 : ℝ) (j.val + 1 : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hsum :
      ∑ k : Fin M, (if k.val ≤ j.val then κ else 1) * (if k.val ≤ i.val then κ else 1) =
        ∑ k : Fin M, (if k.val ≤ i.val then κ ^ 2 else if k.val ≤ j.val then κ else 1) := by
    apply Finset.sum_congr rfl
    intro k _
    have hij' : i.val ≤ j.val := hij
    by_cases hki : k.val ≤ i.val
    · have hkj : k.val ≤ j.val := le_trans hki hij'
      simp [hki, hkj, sq]
    · by_cases hkj : k.val ≤ j.val <;> simp [hki, hkj]
  simp only [extremeRay, WithLp.ofLp_toLp, star_trivial]
  rw [hsum]
  have h1 : (Finset.univ.filter (fun k : Fin M => k.val ≤ i.val)).card = i.val + 1 := by
    have hbij : Finset.univ.filter (fun k : Fin M => k.val ≤ i.val) =
        (Finset.range (i.val + 1)).attach.image
          (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) i.isLt⟩) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Subtype.exists, Finset.mem_range]
      constructor
      · intro hk
        exact ⟨k.val, Nat.lt_succ_of_le hk, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact Nat.lt_succ_iff.mp ha
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
  have h2 : (Finset.univ.filter (fun k : Fin M => k.val ≤ j.val)).card = j.val + 1 := by
    have hbij : Finset.univ.filter (fun k : Fin M => k.val ≤ j.val) =
        (Finset.range (j.val + 1)).attach.image
          (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) j.isLt⟩) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Subtype.exists, Finset.mem_range]
      constructor
      · intro hk
        exact ⟨k.val, Nat.lt_succ_of_le hk, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact Nat.lt_succ_iff.mp ha
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
  have hsub : Finset.univ.filter (fun k : Fin M => k.val ≤ i.val) ⊆
      Finset.univ.filter (fun k : Fin M => k.val ≤ j.val) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact le_trans hk hij
  let S1 := Finset.univ.filter (fun k : Fin M => k.val ≤ i.val)
  let S2 := Finset.univ.filter (fun k : Fin M => k.val ≤ j.val)
  have hsplit : ∑ k : Fin M, (if k.val ≤ i.val then κ ^ 2 else if k.val ≤ j.val then κ else 1) =
      (S1.card : ℝ) * κ ^ 2 + ((S2 \ S1).card : ℝ) * κ + ((Finset.univ \ S2).card : ℝ) * 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin M => k.val ≤ i.val)]
    have hA : ∑ k ∈ S1, (if k.val ≤ i.val then κ ^ 2 else if k.val ≤ j.val then κ else 1) =
        (S1.card : ℝ) * κ ^ 2 := by
      calc ∑ k ∈ S1, (if k.val ≤ i.val then κ ^ 2 else if k.val ≤ j.val then κ else 1)
          = ∑ _k ∈ S1, κ ^ 2 := Finset.sum_congr rfl (fun k hk => by
              simp [(Finset.mem_filter.mp hk).2])
        _ = (S1.card : ℝ) * κ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hB : ∑ k ∈ Finset.univ.filter (fun k : Fin M => ¬ k.val ≤ i.val),
        (if k.val ≤ i.val then κ ^ 2 else if k.val ≤ j.val then κ else 1) =
        ((S2 \ S1).card : ℝ) * κ + ((Finset.univ \ S2).card : ℝ) * 1 := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun k : Fin M => k.val ≤ j.val)]
      have hB1 : (Finset.univ.filter (fun k : Fin M => ¬ k.val ≤ i.val)).filter
          (fun k : Fin M => k.val ≤ j.val) = S2 \ S1 := by
        ext k; simp [S1, S2, and_comm]
      have hB2 : (Finset.univ.filter (fun k : Fin M => ¬ k.val ≤ i.val)).filter
          (fun k : Fin M => ¬ k.val ≤ j.val) = Finset.univ \ S2 := by
        ext k
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        constructor
        · exact fun h => h.2
        · intro hkj
          exact ⟨fun hki => hkj (le_trans hki hij), hkj⟩
      rw [hB1, hB2]
      have h1' : ∑ k ∈ S2 \ S1, (if k.val ≤ i.val then κ ^ 2 else if k.val ≤ j.val then κ else 1) =
          ((S2 \ S1).card : ℝ) * κ := by
        calc ∑ k ∈ S2 \ S1, (if k.val ≤ i.val then κ ^ 2 else if k.val ≤ j.val then κ else 1)
            = ∑ _k ∈ S2 \ S1, κ := Finset.sum_congr rfl (fun k hk => by
                have hk' := Finset.mem_sdiff.mp hk
                have hkj : k.val ≤ j.val := (Finset.mem_filter.mp hk'.1).2
                have hki : ¬ k.val ≤ i.val := fun h => hk'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                simp [hki, hkj])
          _ = ((S2 \ S1).card : ℝ) * κ := by simp [Finset.sum_const, nsmul_eq_mul]
      have h2' : ∑ k ∈ Finset.univ \ S2,
          (if k.val ≤ i.val then κ ^ 2 else if k.val ≤ j.val then κ else 1) =
          ((Finset.univ \ S2).card : ℝ) * 1 := by
        calc ∑ k ∈ Finset.univ \ S2,
              (if k.val ≤ i.val then κ ^ 2 else if k.val ≤ j.val then κ else 1)
            = ∑ _k ∈ Finset.univ \ S2, (1 : ℝ) := Finset.sum_congr rfl (fun k hk => by
                have hk' := Finset.mem_sdiff.mp hk
                have hkj : ¬ k.val ≤ j.val := fun h => hk'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                have hki : ¬ k.val ≤ i.val := fun h => hkj (le_trans h hij)
                simp [hki, hkj])
          _ = ((Finset.univ \ S2).card : ℝ) * 1 := by simp [Finset.sum_const, nsmul_eq_mul]
      rw [h1', h2']
    rw [hA, hB, add_assoc]
  rw [hsplit]
  have hc1 : (S1.card : ℝ) = (i.val : ℝ) + 1 := by
    change ((Finset.univ.filter (fun k : Fin M => k.val ≤ i.val)).card : ℝ) = _
    rw [h1]; push_cast; rfl
  have hc2 : ((S2 \ S1).card : ℝ) = (j.val : ℝ) - (i.val : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    change (((Finset.univ.filter (fun k : Fin M => k.val ≤ j.val)).card -
      (Finset.univ.filter (fun k : Fin M => k.val ≤ i.val)).card : ℕ) : ℝ) = _
    rw [h1, h2]
    have hij' : i.val + 1 ≤ j.val + 1 := Nat.succ_le_succ hij
    rw [Nat.cast_sub hij']
    push_cast; ring
  have hc3 : ((Finset.univ \ S2).card : ℝ) = (M : ℝ) - ((j.val : ℝ) + 1) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S2), Finset.card_univ, Fintype.card_fin]
    change ((M - (Finset.univ.filter (fun k : Fin M => k.val ≤ j.val)).card : ℕ) : ℝ) = _
    rw [h2]
    have hjM : j.val + 1 ≤ M := j.isLt
    rw [Nat.cast_sub hjM]
    push_cast; ring
  rw [hc1, hc2, hc3]
  unfold overlap
  ring

lemma extremeRay_norm_sq {M : ℕ} {κ : ℝ} (i : Fin M) :
    ‖extremeRay M κ i‖ ^ 2 = mass κ (M : ℝ) (i.val + 1 : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, extremeRay_inner i i le_rfl]
  unfold overlap mass
  ring

lemma extremeRay_norm {M : ℕ} {κ : ℝ} (i : Fin M) :
    ‖extremeRay M κ i‖ = Real.sqrt (mass κ (M : ℝ) (i.val + 1 : ℝ)) := by
  rw [← extremeRay_norm_sq, Real.sqrt_sq (norm_nonneg _)]

lemma extremeRay_norm_pos {M : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) (i : Fin M) :
    0 < ‖extremeRay M κ i‖ := by
  rw [extremeRay_norm]
  apply Real.sqrt_pos.mpr
  unfold mass
  have hi : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
  have hM : (i.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast i.isLt
  have hk0 : 0 < κ := by linarith
  nlinarith

/-- Conic decomposition of any `u ∈ orderedCone M κ` into nonnegative combinations of extreme rays
for `κ > 1`. -/
lemma orderedCone_conic_decomp {M : ℕ} (hM : 1 ≤ M) {κ : ℝ} (hκ : 1 < κ)
    {u : EuclideanSpace ℝ (Fin M)} (hu : u ∈ orderedCone M κ) :
    ∃ a : Fin M → ℝ, (∀ j, 0 ≤ a j) ∧ u = conic (extremeRay M κ) a := by
  have hκ1 : 0 < κ - 1 := sub_pos.mpr hκ
  have hκ0 : 0 < κ := by linarith
  let a : Fin M → ℝ := fun j =>
    if hj : j.val + 1 < M then
      (u j - u ⟨j.val + 1, hj⟩) / (κ - 1)
    else
      (κ * u ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ - u ⟨0, hM⟩) / (κ * (κ - 1))
  refine ⟨a, ?_, ?_⟩
  · intro j
    dsimp only [a]
    split_ifs with hj
    · apply div_nonneg _ hκ1.le
      have hle : j ≤ (⟨j.val + 1, hj⟩ : Fin M) := Nat.le_succ j.val
      exact sub_nonneg.mpr (hu.2.1 hle)
    · apply div_nonneg _ (mul_pos hκ0 hκ1).le
      exact sub_nonneg.mpr (hu.2.2 ⟨0, hM⟩ ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩)
  · ext i
    unfold conic
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      extremeRay, WithLp.ofLp_toLp]
    have hsplit :
        ∑ j : Fin M, a j * (if i.val ≤ j.val then κ else 1) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < i.val), a j) +
          κ * (∑ j ∈ Finset.univ.filter (fun j : Fin M => i.val ≤ j.val ∧ j.val + 1 < M), a j) +
          κ * a ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := by
      have hlast : (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hlast]
      have hlast_ge : i.val ≤ (M - 1) := Nat.le_sub_one_of_lt i.isLt
      simp only [hlast_ge, ↓reduceIte]
      have hpart :
          ∑ j ∈ Finset.univ.erase ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩,
              a j * (if i.val ≤ j.val then κ else 1) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < i.val), a j) +
            κ * (∑ j ∈ Finset.univ.filter (fun j : Fin M => i.val ≤ j.val ∧ j.val + 1 < M), a j) := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.erase ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) (fun j : Fin M => j.val < i.val)]
        congr 1
        · have hf1 : (Finset.univ.erase ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩).filter
              (fun j : Fin M => j.val < i.val) =
              Finset.univ.filter (fun j : Fin M => j.val < i.val) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
            constructor
            · exact fun h => h.2
            · intro hj
              refine ⟨?_, hj⟩
              intro heq
              have := congrArg Fin.val heq
              dsimp only at this
              omega
          rw [hf1]
          apply Finset.sum_congr rfl
          intro j hj
          have hj' : ¬ i.val ≤ j.val := not_le.mpr (Finset.mem_filter.mp hj).2
          simp [hj']
        · have hf2 : (Finset.univ.erase ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩).filter
              (fun j : Fin M => ¬ j.val < i.val) =
              Finset.univ.filter (fun j : Fin M => i.val ≤ j.val ∧ j.val + 1 < M) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
              not_lt]
            constructor
            · rintro ⟨hne, hge⟩
              refine ⟨hge, ?_⟩
              have hjne : j.val ≠ M - 1 := fun h => hne (Fin.ext h)
              omega
            · rintro ⟨hge, hlt⟩
              refine ⟨?_, hge⟩
              intro heq
              have := congrArg Fin.val heq
              dsimp only at this
              omega
          rw [hf2, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          have hj' : i.val ≤ j.val := (Finset.mem_filter.mp hj).2.1
          simp [hj', mul_comm]
      rw [hpart]
      ring
    rw [hsplit]
    -- Telescope the two sums using a padded sequence u' : ℕ → ℝ
    let u' : ℕ → ℝ := fun k => if hk : k < M then u ⟨k, hk⟩ else 0
    have hu'_eq : ∀ (k : ℕ) (hk : k < M), u' k = u ⟨k, hk⟩ := fun k hk => dite_eq_left hk
    have htele_gen : ∀ (m n : ℕ),
        ∑ k ∈ Finset.range n, (u' (m + k) - u' (m + k + 1)) = u' m - u' (m + n) := by
      intro m n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have : m + (n + 1) = m + n + 1 := by omega
        rw [this]; ring
    have hiLt : i.val < M := i.isLt
    have htele1 : ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < i.val), a j =
        (u ⟨0, hM⟩ - u i) / (κ - 1) := by
      have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < i.val), a j =
          ∑ k ∈ Finset.range i.val, ((u' (0 + k) - u' (0 + k + 1)) / (κ - 1)) := by
        symm
        apply Finset.sum_bij (fun k hk => ⟨k, lt_trans (Finset.mem_range.mp hk) hiLt⟩)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.mem_range.mp hk
        · intro k1 _ k2 _ heq
          exact congrArg Fin.val heq
        · intro j hj
          exact ⟨j.val, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
        · intro k hk
          have hk1 : k < M := lt_trans (Finset.mem_range.mp hk) hiLt
          have hk2 : k + 1 < M := lt_of_le_of_lt (Nat.succ_le_of_lt (Finset.mem_range.mp hk)) hiLt
          dsimp only [a]
          simp only [hk2, ↓reduceDIte, zero_add, hu'_eq k hk1, hu'_eq (k + 1) hk2]
      rw [hbij, ← Finset.sum_div, htele_gen 0 i.val, zero_add, hu'_eq 0 hM, hu'_eq i.val hiLt]
    have htele2 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin M => i.val ≤ j.val ∧ j.val + 1 < M), a j =
          (u i - u ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) / (κ - 1) := by
      have hbij :
          ∑ j ∈ Finset.univ.filter (fun j : Fin M => i.val ≤ j.val ∧ j.val + 1 < M), a j =
            ∑ k ∈ Finset.range (M - 1 - i.val), ((u' (i.val + k) - u' (i.val + k + 1)) / (κ - 1)) := by
        symm
        apply Finset.sum_bij (fun k hk => ⟨i.val + k, by have := Finset.mem_range.mp hk; omega⟩)
        · intro k hk
          have := Finset.mem_range.mp hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro k1 _ k2 _ heq
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        · intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          exact ⟨j.val - i.val, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
        · intro k hk
          have hkr := Finset.mem_range.mp hk
          have hk1 : i.val + k < M := by omega
          have hk2 : i.val + k + 1 < M := by omega
          dsimp only [a]
          simp only [hk2, ↓reduceDIte, hu'_eq (i.val + k) hk1, hu'_eq (i.val + k + 1) hk2]
      rw [hbij, ← Finset.sum_div, htele_gen i.val (M - 1 - i.val)]
      have hadd : i.val + (M - 1 - i.val) = M - 1 := by omega
      rw [hadd, hu'_eq i.val hiLt, hu'_eq (M - 1) (Nat.sub_lt hM zero_lt_one)]
    have hlast_a : a ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ =
        (κ * u ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ - u ⟨0, hM⟩) / (κ * (κ - 1)) := by
      dsimp only [a]
      have hnot : ¬ (M - 1) + 1 < M := by omega
      simp [hnot]
    rw [htele1, htele2, hlast_a]
    have hκ1_ne : κ - 1 ≠ 0 := hκ1.ne'
    have hκ0_ne : κ ≠ 0 := hκ0.ne'
    field_simp
    ring

/-- Cosine of the angle between extreme rays `i` and `j`. -/
def rayCos (M : ℕ) (κ : ℝ) (i j : Fin M) : ℝ :=
  overlap κ (M : ℝ) ((min i.val j.val : ℕ) + 1 : ℝ) ((max i.val j.val : ℕ) + 1 : ℝ) /
    Real.sqrt (mass κ (M : ℝ) (i.val + 1 : ℝ) * mass κ (M : ℝ) (j.val + 1 : ℝ))

lemma rayCos_eq_inner_div {M : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) (i j : Fin M) :
    rayCos M κ i j = ⟪extremeRay M κ i, extremeRay M κ j⟫ /
      (‖extremeRay M κ i‖ * ‖extremeRay M κ j‖) := by
  unfold rayCos
  rw [extremeRay_norm i, extremeRay_norm j]
  have hm1 : 0 ≤ mass κ (M : ℝ) (i.val + 1 : ℝ) := by
    unfold mass
    have : (i.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast i.isLt
    have : 0 ≤ κ := by linarith
    nlinarith
  have hm2 : 0 ≤ mass κ (M : ℝ) (j.val + 1 : ℝ) := by
    unfold mass
    have : (j.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
    have : 0 ≤ κ := by linarith
    nlinarith
  rw [← Real.sqrt_mul hm1]
  congr 1
  rcases le_total i j with hij | hji
  · rw [extremeRay_inner i j hij]
    have hmin : min i.val j.val = i.val := min_eq_left hij
    have hmax : max i.val j.val = j.val := max_eq_right hij
    rw [hmin, hmax]
  · rw [real_inner_comm, extremeRay_inner j i hji]
    have hmin : min i.val j.val = j.val := min_eq_right hji
    have hmax : max i.val j.val = i.val := max_eq_left hji
    rw [hmin, hmax]

/-- Exact minimum pairwise inner product `c_κ(M)` on `C_κ ∩ S^{M-1}` (expressed over extreme rays). -/
def cKappa (M : ℕ) (hM : 1 ≤ M) (κ : ℝ) : ℝ :=
  haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  Finset.univ.inf' Finset.univ_nonempty (fun p : Fin M × Fin M => rayCos M κ p.1 p.2)

/-- Top-coordinate cosine `θ_κ(M) = κ / √(κ² + M - 1)`. -/
def thetaKappa (M : ℕ) (κ : ℝ) : ℝ :=
  κ / Real.sqrt (κ ^ 2 + (M : ℝ) - 1)

lemma rayCos_ge_universal {M : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) (i j : Fin M) :
    2 * Real.sqrt κ / (κ + 1) ≤ rayCos M κ i j := by
  unfold rayCos
  have h1 : (0 : ℝ) < (min i.val j.val : ℕ) + 1 := by positivity
  have h2 : ((min i.val j.val : ℕ) : ℝ) + 1 ≤ ((max i.val j.val : ℕ) : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (min_le_max)
  have h3 : ((max i.val j.val : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by
    have : max i.val j.val < M := max_lt i.isLt j.isLt
    exact_mod_cast this
  have hprod : mass κ (M : ℝ) (i.val + 1 : ℝ) * mass κ (M : ℝ) (j.val + 1 : ℝ) =
      mass κ (M : ℝ) ((min i.val j.val : ℕ) + 1 : ℝ) *
        mass κ (M : ℝ) ((max i.val j.val : ℕ) + 1 : ℝ) := by
    rcases le_total i.val j.val with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  rw [hprod]
  exact ray_bound hκ h1 h2 h3

/-- Universal lower bound `c_κ(M) ≥ 2√κ / (κ + 1)` for all `M ≥ 1`, `κ ≥ 1`. -/
theorem cKappa_ge_universal {M : ℕ} (hM : 1 ≤ M) {κ : ℝ} (hκ : 1 ≤ κ) :
    2 * Real.sqrt κ / (κ + 1) ≤ cKappa M hM κ := by
  unfold cKappa
  rw [Finset.le_inf'_iff]
  intro p _
  exact rayCos_ge_universal hκ p.1 p.2

/-- Every pair of unit vectors in `C_κ` has inner product at least `c_κ(M)`. -/
theorem cKappa_le_inner {M : ℕ} (hM : 1 ≤ M) {κ : ℝ} (hκ : 1 ≤ κ)
    {u v : EuclideanSpace ℝ (Fin M)} (hu : u ∈ orderedCone M κ) (hv : v ∈ orderedCone M κ)
    (hu1 : ‖u‖ = 1) (hv1 : ‖v‖ = 1) :
    cKappa M hM κ ≤ ⟪u, v⟫ := by
  rcases eq_or_lt_of_le hκ with rfl | hκlt
  · -- κ = 1: u and v are both positive multiples of 1, hence equal on the unit sphere
    have hu_const : ∀ i j : Fin M, u i = u j := fun i j =>
      le_antisymm (by simpa using hu.2.2 i j) (by simpa using hu.2.2 j i)
    have hv_const : ∀ i j : Fin M, v i = v j := fun i j =>
      le_antisymm (by simpa using hv.2.2 i j) (by simpa using hv.2.2 j i)
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    let i0 : Fin M := ⟨0, hM⟩
    have hu_sq : (M : ℝ) * (u i0) ^ 2 = 1 := by
      have h1 : ‖u‖ ^ 2 = 1 := by rw [hu1]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      have hcongr : ∑ i : Fin M, (u i) ^ 2 = (M : ℝ) * (u i0) ^ 2 := by
        calc ∑ i : Fin M, (u i) ^ 2 = ∑ _i : Fin M, (u i0) ^ 2 :=
              Finset.sum_congr rfl (fun i _ => by rw [hu_const i i0])
          _ = (M : ℝ) * (u i0) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      linarith
    have hv_sq : (M : ℝ) * (v i0) ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [hv1]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      have hcongr : ∑ i : Fin M, (v i) ^ 2 = (M : ℝ) * (v i0) ^ 2 := by
        calc ∑ i : Fin M, (v i) ^ 2 = ∑ _i : Fin M, (v i0) ^ 2 :=
              Finset.sum_congr rfl (fun i _ => by rw [hv_const i i0])
          _ = (M : ℝ) * (v i0) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      linarith
    have huv : u i0 = v i0 := by
      have hsq : (u i0) ^ 2 = (v i0) ^ 2 := by nlinarith
      nlinarith [hu.1 i0, hv.1 i0]
    have heq : u = v := by ext i; rw [hu_const i i0, hv_const i i0, huv]
    have hinn : ⟪u, v⟫ = 1 := by rw [heq, real_inner_self_eq_norm_sq, hv1]; norm_num
    rw [hinn]
    haveI : Nonempty (Fin M) := ⟨i0⟩
    unfold cKappa
    have hle : Finset.univ.inf' Finset.univ_nonempty
        (fun p : Fin M × Fin M => rayCos M 1 p.1 p.2) ≤ rayCos M 1 i0 i0 :=
      Finset.inf'_le _ (Finset.mem_univ (i0, i0))
    refine hle.trans_eq ?_
    rw [rayCos_eq_inner_div le_rfl i0 i0, real_inner_self_eq_norm_sq]
    have hpos : 0 < ‖extremeRay M 1 i0‖ := extremeRay_norm_pos le_rfl i0
    rw [sq, div_self (mul_pos hpos hpos).ne']
  · -- κ > 1: use conic decomposition and extend_pair
    obtain ⟨a, ha, rfl⟩ := orderedCone_conic_decomp hM hκlt hu
    obtain ⟨b, hb, rfl⟩ := orderedCone_conic_decomp hM hκlt hv
    have hc0 : 0 ≤ cKappa M hM κ :=
      le_trans (by positivity) (cKappa_ge_universal hM hκ)
    have hpair : ∀ i j : Fin M,
        cKappa M hM κ * ‖extremeRay M κ i‖ * ‖extremeRay M κ j‖ ≤
          ⟪extremeRay M κ i, extremeRay M κ j⟫ := by
      intro i j
      have hle : cKappa M hM κ ≤ rayCos M κ i j :=
        Finset.inf'_le _ (Finset.mem_univ (i, j))
      rw [rayCos_eq_inner_div hκ i j] at hle
      have hpos : 0 < ‖extremeRay M κ i‖ * ‖extremeRay M κ j‖ :=
        mul_pos (extremeRay_norm_pos hκ i) (extremeRay_norm_pos hκ j)
      have := (le_div_iff₀ hpos).mp hle
      linarith
    have hres := extend_pair hc0 hpair ha hb
    rw [hu1, hv1, mul_one, mul_one] at hres
    exact hres

/-- `c_κ(M)` is attained by a pair of unit vectors in `C_κ`. -/
theorem cKappa_attained {M : ℕ} (hM : 1 ≤ M) {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ u v : EuclideanSpace ℝ (Fin M),
      u ∈ orderedCone M κ ∧ v ∈ orderedCone M κ ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      ⟪u, v⟫ = cKappa M hM κ := by
  haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨⟨i, j⟩, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun p : Fin M × Fin M => rayCos M κ p.1 p.2)
  let u := (‖extremeRay M κ i‖⁻¹) • extremeRay M κ i
  let v := (‖extremeRay M κ j‖⁻¹) • extremeRay M κ j
  have hi_pos : 0 < ‖extremeRay M κ i‖ := extremeRay_norm_pos hκ i
  have hj_pos : 0 < ‖extremeRay M κ j‖ := extremeRay_norm_pos hκ j
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩
  · have hmem := extremeRay_mem_orderedCone hκ i
    refine ⟨fun k => mul_nonneg (inv_nonneg.mpr hi_pos.le) (hmem.1 k),
      fun a b hab => mul_le_mul_of_nonneg_left (hmem.2.1 hab) (inv_nonneg.mpr hi_pos.le),
      fun a b => ?_⟩
    simp only [u, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (hmem.2.2 a b) (inv_nonneg.mpr hi_pos.le)
    linarith
  · have hmem := extremeRay_mem_orderedCone hκ j
    refine ⟨fun k => mul_nonneg (inv_nonneg.mpr hj_pos.le) (hmem.1 k),
      fun a b hab => mul_le_mul_of_nonneg_left (hmem.2.1 hab) (inv_nonneg.mpr hj_pos.le),
      fun a b => ?_⟩
    simp only [v, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (hmem.2.2 a b) (inv_nonneg.mpr hj_pos.le)
    linarith
  · simp [u, norm_smul, inv_mul_cancel₀ hi_pos.ne']
  · simp [v, norm_smul, inv_mul_cancel₀ hj_pos.ne']
  · rw [real_inner_smul_left, real_inner_smul_right]
    have hc : cKappa M hM κ = rayCos M κ i j := hmin
    rw [hc, rayCos_eq_inner_div hκ i j]
    field_simp

/-- Monotonicity: `C_κ₁ ⊆ C_κ₂` for `1 ≤ κ₁ ≤ κ₂`, hence `c_κ(M)` is antitone on `[1, ∞)`. -/
theorem cKappa_antitone {M : ℕ} (hM : 1 ≤ M) {κ₁ κ₂ : ℝ} (h1 : 1 ≤ κ₁) (h12 : κ₁ ≤ κ₂) :
    cKappa M hM κ₂ ≤ cKappa M hM κ₁ := by
  obtain ⟨u, v, hu, hv, hu1, hv1, huv⟩ := cKappa_attained hM h1
  rw [← huv]
  have hu2 : u ∈ orderedCone M κ₂ :=
    ⟨hu.1, hu.2.1, fun i j => (hu.2.2 i j).trans (mul_le_mul_of_nonneg_right h12 (hu.1 j))⟩
  have hv2 : v ∈ orderedCone M κ₂ :=
    ⟨hv.1, hv.2.1, fun i j => (hv.2.2 i j).trans (mul_le_mul_of_nonneg_right h12 (hv.1 j))⟩
  exact cKappa_le_inner hM (h1.trans h12) hu2 hv2 hu1 hv1

/-- Continuity of `cKappa M hM` on `[1, ∞)`. -/
theorem cKappa_continuousOn {M : ℕ} (hM : 1 ≤ M) :
    ContinuousOn (cKappa M hM) (Set.Ici 1) := by
  haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  unfold cKappa
  -- inf' over a finite set of continuous functions is continuous
  suffices h : ∀ (S : Finset (Fin M × Fin M)) (hS : S.Nonempty),
      ContinuousOn (fun κ => S.inf' hS (fun p => rayCos M κ p.1 p.2)) (Set.Ici 1) from
    h Finset.univ Finset.univ_nonempty
  have hcont_one : ∀ p : Fin M × Fin M, ContinuousOn (fun κ => rayCos M κ p.1 p.2) (Set.Ici 1) := by
    intro p
    unfold rayCos overlap mass
    refine ContinuousOn.div ?_ ?_ ?_
    · exact Continuous.continuousOn (by continuity)
    · exact Continuous.continuousOn (Real.continuous_sqrt.comp (by continuity))
    · intro κ hκ
      apply (Real.sqrt_pos.mpr _).ne'
      have hκ' : (1 : ℝ) ≤ κ := hκ
      have hp1 : (0 : ℝ) < (p.1.val : ℝ) + 1 := by positivity
      have hp2 : (0 : ℝ) < (p.2.val : ℝ) + 1 := by positivity
      have hM1 : (p.1.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast p.1.isLt
      have hM2 : (p.2.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast p.2.isLt
      exact mul_pos (by nlinarith) (by nlinarith)
  intro S
  induction S using Finset.cons_induction with
  | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
  | cons p S hnot ih =>
    intro hcons
    by_cases hS : S.Nonempty
    · have heq : (fun κ => (Finset.cons p S hnot).inf' hcons
          (fun q => rayCos M κ q.1 q.2)) =
          (fun κ => rayCos M κ p.1 p.2 ⊓ S.inf' hS (fun q => rayCos M κ q.1 q.2)) := by
        ext κ
        exact Finset.inf'_cons (f := fun q => rayCos M κ q.1 q.2) hS
      rw [heq]
      exact (hcont_one p).inf (ih hS)
    · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have heq : (fun κ => (Finset.cons p S hnot).inf' hcons
          (fun q => rayCos M κ q.1 q.2)) = (fun κ => rayCos M κ p.1 p.2) := by
        ext κ; simp [hSe]
      rw [heq]
      exact hcont_one p

/-- `thetaKappa M` is continuous and strictly increasing on `[1, ∞)` for `M ≥ 2`. -/
theorem thetaKappa_continuousOn {M : ℕ} (hM : 2 ≤ M) :
    ContinuousOn (thetaKappa M) (Set.Ici 1) := by
  unfold thetaKappa
  refine ContinuousOn.div continuousOn_id ?_ ?_
  · exact Continuous.continuousOn (Real.continuous_sqrt.comp (by continuity))
  · intro κ hκ
    have hκ' : (1 : ℝ) ≤ κ := hκ
    have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
    exact (Real.sqrt_pos.mpr (by nlinarith)).ne'

theorem thetaKappa_strictMonoOn {M : ℕ} (hM : 2 ≤ M) :
    StrictMonoOn (thetaKappa M) (Set.Ici 1) := by
  intro κ₁ h1 κ₂ h2 hlt
  have h1' : (1 : ℝ) ≤ κ₁ := h1
  have h2' : (1 : ℝ) ≤ κ₂ := h2
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  unfold thetaKappa
  have hd1 : 0 < Real.sqrt (κ₁ ^ 2 + (M : ℝ) - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hd2 : 0 < Real.sqrt (κ₂ ^ 2 + (M : ℝ) - 1) := Real.sqrt_pos.mpr (by nlinarith)
  rw [div_lt_div_iff₀ hd1 hd2]
  have hsq : (κ₁ * Real.sqrt (κ₂ ^ 2 + (M : ℝ) - 1)) ^ 2 <
      (κ₂ * Real.sqrt (κ₁ ^ 2 + (M : ℝ) - 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
    have hk : κ₁ ^ 2 < κ₂ ^ 2 := by nlinarith
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (mul_pos (by linarith : 0 < κ₂) hd1).le hsq

/-- Universal equation `κ(κ - 1)² = 4(M - 1)` has a unique root `κ_univ > 1` for `M ≥ 2`. -/
theorem existsUnique_kappaUniv {M : ℕ} (hM : 2 ≤ M) :
    ∃! κ : ℝ, 1 < κ ∧ κ * (κ - 1) ^ 2 = 4 * ((M : ℝ) - 1) := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  let f : ℝ → ℝ := fun κ => κ * (κ - 1) ^ 2
  have hf_strict : StrictMonoOn f (Set.Ici 1) := by
    intro a ha b hb hab
    have ha' : (1 : ℝ) ≤ a := ha
    have hb' : (1 : ℝ) ≤ b := hb
    dsimp only [f]
    have h1 : (a - 1) ^ 2 < (b - 1) ^ 2 := by nlinarith
    have h2 : a * (a - 1) ^ 2 ≤ a * (b - 1) ^ 2 :=
      mul_le_mul_of_nonneg_left h1.le (by linarith)
    have h3 : a * (b - 1) ^ 2 < b * (b - 1) ^ 2 :=
      mul_lt_mul_of_pos_right hab (by nlinarith)
    linarith
  have hf_cont : ContinuousOn f (Set.Icc 1 (4 * (M : ℝ) + 2)) := by
    unfold f; fun_prop
  have h1le : (1 : ℝ) ≤ 4 * (M : ℝ) + 2 := by linarith
  have hf1 : f 1 = 0 := by simp [f]
  have hfB : 4 * ((M : ℝ) - 1) ≤ f (4 * (M : ℝ) + 2) := by
    dsimp only [f]
    nlinarith
  have hmem : 4 * ((M : ℝ) - 1) ∈ Set.Icc (f 1) (f (4 * (M : ℝ) + 2)) :=
    ⟨by linarith, hfB⟩
  obtain ⟨κ, hκIcc, hκeq⟩ := intermediate_value_Icc h1le hf_cont hmem
  have hκgt : 1 < κ := by
    rcases eq_or_lt_of_le hκIcc.1 with rfl | hgt
    · exfalso; rw [hf1] at hκeq; linarith
    · exact hgt
  refine ⟨κ, ⟨hκgt, hκeq⟩, ?_⟩
  rintro κ' ⟨hκ'gt, hκ'eq⟩
  exact hf_strict.injOn hκ'gt.le hκgt.le (hκ'eq.trans hκeq.symm)

/-- The universal condition-number floor in Lemma 1 is asymptotic to `(4M)^(1/3)`.
The sequence starts at `M = 2`, the first dimension covered by the lemma. -/
theorem kappaUniv_asymptotic (κ : ℕ → ℝ)
    (hκ : ∀ n, 1 < κ n ∧ κ n * (κ n - 1)^2 = 4 * ((n : ℝ) + 1)) :
    Filter.Tendsto (fun n : ℕ ↦ κ n / (4 * ((n : ℝ) + 2)) ^ (1 / 3 : ℝ))
      Filter.atTop (𝓝 1) := by
  have hpos (n : ℕ) : 0 < κ n := zero_lt_one.trans (hκ n).1
  have hlarge : Filter.Tendsto κ Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun a ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (a ^ 3)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    by_cases ha : 0 ≤ a
    · have hmn : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hb : (κ n - 1)^2 ≤ (κ n)^2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr (hκ n).1.le) (by linarith) 2
      have hc := mul_le_mul_of_nonneg_left hb (hpos n).le
      rw [(hκ n).2] at hc
      apply (pow_le_pow_iff_left₀ ha (hpos n).le (by decide : (3 : ℕ) ≠ 0)).mp
      calc
        a^3 ≤ 4 * ((n : ℝ) + 1) := by linarith
        _ ≤ (κ n)^3 := by exact hc.trans_eq (by ring)
    · exact (le_of_not_ge ha).trans (hpos n).le
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (κ n)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlarge
  have hden : Filter.Tendsto (fun n : ℕ ↦ 4 * ((κ n)⁻¹)^3 + (1 - (κ n)⁻¹)^2)
      Filter.atTop (𝓝 1) := by
    simpa using ((hinv.pow 3).const_mul (4 : ℝ)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv |>.pow 2)
  have hden_eq (n : ℕ) :
      4 * ((κ n)⁻¹)^3 + (1 - (κ n)⁻¹)^2 = (4 * ((n : ℝ) + 2)) / (κ n)^3 := by
    have hEq := (hκ n).2
    field_simp [(hpos n).ne']
    nlinarith [hEq]
  have hnorm : Filter.Tendsto (fun n : ℕ ↦ (4 * ((n : ℝ) + 2)) / (κ n)^3)
      Filter.atTop (𝓝 1) := hden.congr hden_eq
  have hstep : Filter.Tendsto (fun n : ℕ ↦ ((4 * ((n : ℝ) + 2)) / (κ n)^3) ^ (1 / 3 : ℝ))
      Filter.atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (1 / 3) (.inl one_ne_zero)).tendsto.comp hnorm
  have hInverse := hstep.inv₀ one_ne_zero
  rw [inv_one] at hInverse
  refine hInverse.congr fun n ↦ ?_
  have hn : 0 ≤ 4 * ((n : ℝ) + 2) := by positivity
  rw [Real.div_rpow hn (pow_nonneg (hpos n).le _),
    ← Real.rpow_natCast, ← Real.rpow_mul (hpos n).le]
  norm_num [inv_div]

/-- Existence and uniqueness of `κ_0(M) > 1` solving `c_κ(M) = θ_κ(M)`, and `κ_0(M) ≥ κ_univ(M)`. -/
theorem existsUnique_kappa0 {M : ℕ} (hM : 2 ≤ M) :
    ∃! κ : ℝ, 1 < κ ∧ cKappa M (by omega) κ = thetaKappa M κ := by
  have hM1 : 1 ≤ M := by omega
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  let g : ℝ → ℝ := fun κ => cKappa M hM1 κ - thetaKappa M κ
  have hg_anti : StrictAntiOn g (Set.Ici 1) := by
    intro a ha b hb hab
    have hc : cKappa M hM1 b ≤ cKappa M hM1 a := cKappa_antitone hM1 ha hab.le
    have ht : thetaKappa M a < thetaKappa M b := thetaKappa_strictMonoOn hM ha hb hab
    dsimp only [g]
    linarith
  have hg_cont : ContinuousOn g (Set.Ici 1) :=
    (cKappa_continuousOn hM1).sub (thetaKappa_continuousOn hM)
  have hg1 : 0 < g 1 := by
    dsimp only [g]
    have hc1 : 1 ≤ cKappa M hM1 1 := by
      have := cKappa_ge_universal hM1 (le_refl 1)
      norm_num at this
      exact this
    have ht1 : thetaKappa M 1 < 1 := by
      unfold thetaKappa
      have hsq : 1 < Real.sqrt (1 ^ 2 + (M : ℝ) - 1) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
      exact (div_lt_one (by linarith)).mpr hsq
    linarith
  -- At B = 2 * M + 2, cKappa ≤ rayCos 0 (M-1) < thetaKappa
  let B : ℝ := 2 * (M : ℝ) + 2
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hBpos : (0 : ℝ) < B := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hgB : g B < 0 := by
    dsimp only [g]
    let i0 : Fin M := ⟨0, hM1⟩
    let iM : Fin M := ⟨M - 1, Nat.sub_lt hM1 zero_lt_one⟩
    have hcB : cKappa M hM1 B ≤ rayCos M B i0 iM :=
      Finset.inf'_le _ (Finset.mem_univ (i0, iM))
    have hray : rayCos M B i0 iM ≤ (B ^ 2 + (M : ℝ) * B) / (B * Real.sqrt ((M : ℝ) * B ^ 2)) := by
      unfold rayCos overlap mass
      have hmin : min (0 : ℕ) (M - 1) = 0 := Nat.zero_min _
      have hmax : max (0 : ℕ) (M - 1) = M - 1 := Nat.max_eq_right (Nat.zero_le _)
      simp only [i0, iM, hmin, hmax]
      have hMsub : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
        rw [Nat.cast_sub hM1]; push_cast; ring
      rw [hMsub]
      push_cast
      have hnum : (0 + 1 : ℝ) * B ^ 2 + ((M : ℝ) - (0 + 1)) * B + ((M : ℝ) - M) ≤
          B ^ 2 + (M : ℝ) * B := by nlinarith
      have hden_ge : B * Real.sqrt ((M : ℝ) * B ^ 2) ≤
          Real.sqrt (((0 + 1 : ℝ) * B ^ 2 + ((M : ℝ) - (0 + 1))) *
            ((M : ℝ) * B ^ 2 + ((M : ℝ) - M))) := by
        conv_lhs => arg 1; rw [← Real.sqrt_sq hBpos.le]
        rw [← Real.sqrt_mul (sq_nonneg B)]
        apply Real.sqrt_le_sqrt
        have h1 : 0 ≤ ((M : ℝ) - 1) * ((M : ℝ) * B ^ 2) := mul_nonneg (by linarith) (by positivity)
        nlinarith
      have hden_pos : 0 < B * Real.sqrt ((M : ℝ) * B ^ 2) := by positivity
      have hnum_nonneg : 0 ≤ (0 + 1 : ℝ) * B ^ 2 + ((M : ℝ) - (0 + 1)) * B + ((M : ℝ) - M) := by
        nlinarith
      exact (div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_ge).trans
        (div_le_div_of_nonneg_right hnum hden_pos.le)
    have hsimp : (B ^ 2 + (M : ℝ) * B) / (B * Real.sqrt ((M : ℝ) * B ^ 2)) =
        (B + M) / (B * Real.sqrt M) := by
      rw [Real.sqrt_mul hMpos.le, Real.sqrt_sq hBpos.le]
      have hBne : B ≠ 0 := hBpos.ne'
      have hMne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
      field_simp
    have hbound1 : (B + M) / (B * Real.sqrt M) < thetaKappa M B := by
      unfold thetaKappa
      have hd1 : 0 < B * Real.sqrt M := by positivity
      have hd2 : 0 < Real.sqrt (B ^ 2 + (M : ℝ) - 1) := Real.sqrt_pos.mpr (by nlinarith)
      rw [div_lt_div_iff₀ hd1 hd2]
      have hsq : ((B + M) * Real.sqrt (B ^ 2 + (M : ℝ) - 1)) ^ 2 <
          (B * (B * Real.sqrt M)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt hMpos.le]
        have hBdef : B = 2 * (M : ℝ) + 2 := rfl
        rw [hBdef]
        have hdiff : (2 * (M : ℝ) + 2) ^ 2 * ((2 * (M : ℝ) + 2) ^ 2 * (M : ℝ)) -
            (2 * (M : ℝ) + 2 + (M : ℝ)) ^ 2 * ((2 * (M : ℝ) + 2) ^ 2 + (M : ℝ) - 1) =
            ((M : ℝ) - 2) * (16 * (M : ℝ) ^ 4 + 60 * (M : ℝ) ^ 3 + 87 * (M : ℝ) ^ 2 +
              87 * (M : ℝ) + 118) + 224 := by
          ring
        have hpos_poly : 0 < ((M : ℝ) - 2) * (16 * (M : ℝ) ^ 4 + 60 * (M : ℝ) ^ 3 +
            87 * (M : ℝ) ^ 2 + 87 * (M : ℝ) + 118) + 224 := by
          have h1 : 0 ≤ (M : ℝ) - 2 := by linarith
          have h2 : 0 ≤ 16 * (M : ℝ) ^ 4 + 60 * (M : ℝ) ^ 3 +
              87 * (M : ℝ) ^ 2 + 87 * (M : ℝ) + 118 := by positivity
          nlinarith
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (mul_pos hBpos hd1).le hsq
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (g B) (g 1) := ⟨hgB.le, hg1.le⟩
  obtain ⟨κ, hκIcc, hκeq⟩ := intermediate_value_Icc' hB1
    (hg_cont.mono (fun x hx => hx.1)) hmem
  have hκgt : 1 < κ := by
    rcases eq_or_lt_of_le hκIcc.1 with rfl | hgt
    · exfalso; linarith
    · exact hgt
  refine ⟨κ, ⟨hκgt, sub_eq_zero.mp hκeq⟩, ?_⟩
  rintro κ' ⟨hκ'gt, hκ'eq⟩
  exact hg_anti.injOn hκ'gt.le hκgt.le ((sub_eq_zero.mpr hκ'eq).trans hκeq.symm)

/-- Lower bound `κ_0(M) ≥ κ_univ(M) > 1`. -/
theorem kappa0_ge_kappaUniv {M : ℕ} (hM : 2 ≤ M) {κ0 κu : ℝ}
    (h0 : 1 < κ0 ∧ cKappa M (by omega) κ0 = thetaKappa M κ0)
    (hu : 1 < κu ∧ κu * (κu - 1) ^ 2 = 4 * ((M : ℝ) - 1)) :
    κu ≤ κ0 := by
  have hM1 : 1 ≤ M := by omega
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  -- At κu, thetaKappa M κu = 2√κu / (κu + 1) ≤ cKappa M hM1 κu
  have hle : thetaKappa M κu ≤ cKappa M hM1 κu := by
    have hEq : thetaKappa M κu = 2 * Real.sqrt κu / (κu + 1) := by
      unfold thetaKappa
      rw [div_eq_div_iff (Real.sqrt_pos.mpr (by nlinarith)).ne' (by linarith)]
      have hsq : (κu * (κu + 1)) ^ 2 =
          (2 * Real.sqrt κu * Real.sqrt (κu ^ 2 + (M : ℝ) - 1)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by nlinarith)]
        have h1 : κu * (κu - 1) ^ 2 = 4 * ((M : ℝ) - 1) := hu.2
        have h2 : κu ^ 2 * (κu + 1) ^ 2 - 4 * κu * (κu ^ 2 + (M : ℝ) - 1) =
            κu * (κu * (κu - 1) ^ 2 - 4 * ((M : ℝ) - 1)) := by ring
        nlinarith
      have hl : 0 ≤ κu * (κu + 1) := by nlinarith
      have hr : 0 ≤ 2 * Real.sqrt κu * Real.sqrt (κu ^ 2 + (M : ℝ) - 1) := by positivity
      nlinarith [sq_nonneg (κu * (κu + 1) - 2 * Real.sqrt κu * Real.sqrt (κu ^ 2 + (M : ℝ) - 1))]
    rw [hEq]
    exact cKappa_ge_universal hM1 hu.1.le
  by_contra hlt
  push_neg at hlt
  have hc : cKappa M hM1 κu ≤ cKappa M hM1 κ0 := cKappa_antitone hM1 h0.1.le hlt.le
  have ht : thetaKappa M κ0 < thetaKappa M κu := thetaKappa_strictMonoOn hM h0.1.le hu.1.le hlt
  linarith [h0.2]

/-- Explicit closed-form root `κ_0(2) = 1 + √2`. -/
theorem kappa0_two :
    cKappa 2 (by omega) (1 + Real.sqrt 2) = thetaKappa 2 (1 + Real.sqrt 2) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hk1 : 1 ≤ 1 + Real.sqrt 2 := by linarith
  -- Evaluate all 4 pairs (i, j) ∈ Fin 2 × Fin 2
  have htheta : thetaKappa 2 (1 + Real.sqrt 2) = (1 + Real.sqrt 2) / Real.sqrt (4 + 2 * Real.sqrt 2) := by
    unfold thetaKappa
    congr 2; push_cast; nlinarith
  have hray01 : rayCos 2 (1 + Real.sqrt 2) 0 1 = thetaKappa 2 (1 + Real.sqrt 2) := by
    rw [htheta]
    unfold rayCos overlap mass
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_min, max_eq_right (Nat.zero_le 1)]
    push_cast
    have hnum : (0 + 1 : ℝ) * (1 + Real.sqrt 2) ^ 2 + ((1 + 1) - (0 + 1)) * (1 + Real.sqrt 2) +
        (2 - (1 + 1)) = (1 + Real.sqrt 2) * (2 + Real.sqrt 2) := by nlinarith
    have hden : ((0 + 1 : ℝ) * (1 + Real.sqrt 2) ^ 2 + (2 - (0 + 1))) *
        ((1 + 1 : ℝ) * (1 + Real.sqrt 2) ^ 2 + (2 - (1 + 1))) =
        (4 + 2 * Real.sqrt 2) * (2 + Real.sqrt 2) ^ 2 := by nlinarith
    rw [hnum, hden, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
    have hne : (2 + Real.sqrt 2) ≠ 0 := by linarith
    field_simp
  have hdiag : ∀ i : Fin 2, rayCos 2 (1 + Real.sqrt 2) i i = 1 := by
    intro i
    rw [rayCos_eq_inner_div hk1 i i, real_inner_self_eq_norm_sq, sq]
    have hpos := extremeRay_norm_pos hk1 i
    exact div_self (mul_pos hpos hpos).ne'
  have hsym : rayCos 2 (1 + Real.sqrt 2) 1 0 = rayCos 2 (1 + Real.sqrt 2) 0 1 := by
    rw [rayCos_eq_inner_div hk1 1 0, rayCos_eq_inner_div hk1 0 1, real_inner_comm, mul_comm]
  have hlt1 : thetaKappa 2 (1 + Real.sqrt 2) ≤ 1 := by
    unfold thetaKappa
    rw [div_le_one (Real.sqrt_pos.mpr (by nlinarith))]
    conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + Real.sqrt 2)]
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))).trans_eq hray01
  · unfold cKappa
    rw [Finset.le_inf'_iff]
    rintro ⟨i, j⟩ _
    fin_cases i <;> fin_cases j <;> dsimp only
    · change thetaKappa 2 (1 + Real.sqrt 2) ≤ rayCos 2 (1 + Real.sqrt 2) 0 0
      rw [hdiag 0]; exact hlt1
    · change thetaKappa 2 (1 + Real.sqrt 2) ≤ rayCos 2 (1 + Real.sqrt 2) 0 1
      rw [hray01]
    · change thetaKappa 2 (1 + Real.sqrt 2) ≤ rayCos 2 (1 + Real.sqrt 2) 1 0
      rw [hsym, hray01]
    · change thetaKappa 2 (1 + Real.sqrt 2) ≤ rayCos 2 (1 + Real.sqrt 2) 1 1
      rw [hdiag 1]; exact hlt1

/-- Explicit closed-form root `κ_0(3) = 1 + √3`. -/
theorem kappa0_three :
    cKappa 3 (by omega) (1 + Real.sqrt 3) = thetaKappa 3 (1 + Real.sqrt 3) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hk1 : 1 ≤ 1 + Real.sqrt 3 := by linarith
  have htheta : thetaKappa 3 (1 + Real.sqrt 3) = (1 + Real.sqrt 3) / Real.sqrt (6 + 2 * Real.sqrt 3) := by
    unfold thetaKappa
    congr 2; push_cast; nlinarith
  have hray02 : rayCos 3 (1 + Real.sqrt 3) 0 2 = thetaKappa 3 (1 + Real.sqrt 3) := by
    rw [htheta]
    unfold rayCos overlap mass
    simp only [Fin.val_zero, Fin.val_two, Nat.zero_min, max_eq_right (Nat.zero_le 2)]
    push_cast
    have hnum : (0 + 1 : ℝ) * (1 + Real.sqrt 3) ^ 2 + ((2 + 1) - (0 + 1)) * (1 + Real.sqrt 3) +
        (3 - (2 + 1)) = (1 + Real.sqrt 3) * (3 + Real.sqrt 3) := by nlinarith
    have hden : ((0 + 1 : ℝ) * (1 + Real.sqrt 3) ^ 2 + (3 - (0 + 1))) *
        ((2 + 1 : ℝ) * (1 + Real.sqrt 3) ^ 2 + (3 - (2 + 1))) =
        (6 + 2 * Real.sqrt 3) * (3 + Real.sqrt 3) ^ 2 := by nlinarith
    rw [hnum, hden, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
    have hne : (3 + Real.sqrt 3) ≠ 0 := by linarith
    field_simp
  have hdiag : ∀ i : Fin 3, rayCos 3 (1 + Real.sqrt 3) i i = 1 := by
    intro i
    rw [rayCos_eq_inner_div hk1 i i, real_inner_self_eq_norm_sq, sq]
    have hpos := extremeRay_norm_pos hk1 i
    exact div_self (mul_pos hpos hpos).ne'
  have hsym : ∀ i j : Fin 3, rayCos 3 (1 + Real.sqrt 3) j i = rayCos 3 (1 + Real.sqrt 3) i j := by
    intro i j
    rw [rayCos_eq_inner_div hk1 j i, rayCos_eq_inner_div hk1 i j, real_inner_comm, mul_comm]
  have hlt1 : thetaKappa 3 (1 + Real.sqrt 3) ≤ 1 := by
    unfold thetaKappa
    rw [div_le_one (Real.sqrt_pos.mpr (by nlinarith))]
    conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + Real.sqrt 3)]
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  have hray01 : thetaKappa 3 (1 + Real.sqrt 3) ≤ rayCos 3 (1 + Real.sqrt 3) 0 1 := by
    rw [htheta]
    unfold rayCos overlap mass
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_min, max_eq_right (Nat.zero_le 1)]
    push_cast
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by nlinarith)) (Real.sqrt_pos.mpr (by nlinarith))]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
    have h1 : (1 + Real.sqrt 3) ^ 2 = 4 + 2 * Real.sqrt 3 := by nlinarith [hsq3]
    have h2 : (1 + Real.sqrt 3) ^ 3 = 10 + 6 * Real.sqrt 3 := by nlinarith [hsq3, h1]
    have h3 : (1 + Real.sqrt 3) ^ 4 = 28 + 16 * Real.sqrt 3 := by nlinarith [hsq3, h1]
    nlinarith [hpos3, hsq3, h1, h2, h3]
  have hray12 : thetaKappa 3 (1 + Real.sqrt 3) ≤ rayCos 3 (1 + Real.sqrt 3) 1 2 := by
    rw [htheta]
    unfold rayCos overlap mass
    simp only [Fin.val_one, Fin.val_two, min_eq_left (by decide : (1 : ℕ) ≤ 2),
      max_eq_right (by decide : (1 : ℕ) ≤ 2)]
    push_cast
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by nlinarith)) (Real.sqrt_pos.mpr (by nlinarith))]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
    have h1 : (1 + Real.sqrt 3) ^ 2 = 4 + 2 * Real.sqrt 3 := by nlinarith [hsq3]
    have h2 : (1 + Real.sqrt 3) ^ 3 = 10 + 6 * Real.sqrt 3 := by nlinarith [hsq3, h1]
    have h3 : (1 + Real.sqrt 3) ^ 4 = 28 + 16 * Real.sqrt 3 := by nlinarith [hsq3, h1]
    nlinarith [hpos3, hsq3, h1, h2, h3]
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ ((0 : Fin 3), (2 : Fin 3)))).trans_eq hray02
  · unfold cKappa
    rw [Finset.le_inf'_iff]
    rintro ⟨i, j⟩ _
    fin_cases i <;> fin_cases j <;> dsimp only
    · change thetaKappa 3 (1 + Real.sqrt 3) ≤ rayCos 3 (1 + Real.sqrt 3) 0 0
      rw [hdiag 0]; exact hlt1
    · exact hray01
    · change thetaKappa 3 (1 + Real.sqrt 3) ≤ rayCos 3 (1 + Real.sqrt 3) 0 2
      rw [hray02]
    · change thetaKappa 3 (1 + Real.sqrt 3) ≤ rayCos 3 (1 + Real.sqrt 3) 1 0
      rw [hsym 0 1]; exact hray01
    · change thetaKappa 3 (1 + Real.sqrt 3) ≤ rayCos 3 (1 + Real.sqrt 3) 1 1
      rw [hdiag 1]; exact hlt1
    · exact hray12
    · change thetaKappa 3 (1 + Real.sqrt 3) ≤ rayCos 3 (1 + Real.sqrt 3) 2 0
      rw [hsym 0 2, hray02]
    · change thetaKappa 3 (1 + Real.sqrt 3) ≤ rayCos 3 (1 + Real.sqrt 3) 2 1
      rw [hsym 1 2]; exact hray12
    · change thetaKappa 3 (1 + Real.sqrt 3) ≤ rayCos 3 (1 + Real.sqrt 3) 2 2
      rw [hdiag 2]; exact hlt1

/-- Explicit closed-form root `κ_0(4) = 3`. -/
theorem kappa0_four :
    cKappa 4 (by omega) 3 = thetaKappa 4 3 := by
  have hk1 : (1 : ℝ) ≤ 3 := by norm_num
  have htheta : thetaKappa 4 3 = 3 / Real.sqrt 12 := by
    unfold thetaKappa; norm_num
  have hray03 : rayCos 4 3 0 3 = thetaKappa 4 3 := by
    rw [htheta]
    unfold rayCos overlap mass
    simp only [Fin.val_zero, show (3 : Fin 4).val = 3 from rfl, Nat.zero_min,
      max_eq_right (Nat.zero_le 3)]
    norm_num
    rw [show (432 : ℝ) = 12 * 6 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
    field_simp
    ring
  have hle_all : ∀ i j : Fin 4, thetaKappa 4 3 ≤ rayCos 4 3 i j := by
    intro i j
    rw [htheta]
    have hge := rayCos_ge_universal (M := 4) hk1 i j
    have heq : 3 / Real.sqrt 12 = 2 * Real.sqrt 3 / (3 + 1) := by
      have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
        rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h12]
      have hpos : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [heq]
    exact hge
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ ((0 : Fin 4), (3 : Fin 4)))).trans_eq hray03
  · unfold cKappa
    rw [Finset.le_inf'_iff]
    rintro ⟨i, j⟩ _
    exact hle_all i j

end InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff
