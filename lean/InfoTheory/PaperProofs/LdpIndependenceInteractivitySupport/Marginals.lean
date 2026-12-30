import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.Feasibility
import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.SubsquareConverse

/-!
# Large-`F` Lower Bound (Lemma 3, Part 1), Marginal Row-Sum Cap & Moments (Lemma 4), and Small-`α` Regime

Formalizes:
- Lemma 3 (lower bound `eq:R-large-F-lb`): for every `k ≥ 2` and feasible `α ≥ 1/6`,
  `R(k, α) ≥ 1 / (36 k F)`.
- Lemma 4 (Marginal row-sum cap and moment bounds): for `k ≥ 10^6`, `h(k) ≤ F ≤ 100 √k`,
  `r₀ = ⌊k / (F + 1)⌋`, and every `P ∈ ℱ(k, α)`:
  1. `∀ S : Finset (Fin k), S.card = r₀ → ∑ i ∈ S, k * p_i ≤ F`;
  2. `max_i p_i ≤ 5 g / k`, `∑ p_i² ≤ C₂ / k`, `∑ p_i³ ≤ C₃ (k + g³) / k³` (and same for `q`).
- Regime (i) (`0 < α ≤ 1/6`, all `k ≥ 2`): `4 α² / k² ≤ R(k, α) ≤ 81 α² / k²` and
  `2 k² / (729 (e - 1)² ε² α²) ≤ n` for every SI `ε`-LDP protocol (`ε ∈ (0, 1]`).
-/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open scoped BigOperators
open InfoTheory

/-! ### Lemma 3, Part 1: Cauchy–Schwarz Lower Bound `R(k, α) ≥ 1 / (36 k F)` -/

/-- Pointwise lower bound `‖D(P)‖_F² ≥ 1 / (36 k F)` for every `P ∈ ℱ(k, α)` with `α ≥ 1/6`. -/
theorem frobeniusSqK_ge_largeF {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 1 / 6 ≤ α) (hα1 : α < 1)
    (P : ProbDist (Fin k × Fin k)) (hP : AlternativeK k α P) :
    1 / (36 * (k : ℝ) * FParam k α) ≤ frobeniusSqK P := by
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  have hF_pos : 0 < FParam k α := mul_pos hkR (by linarith)
  by_cases hFbig : (k : ℝ) / 4 ≤ FParam k α
  · -- Use Cauchy–Schwarz floor 4 α² / k² ≥ 1 / (9 k²) ≥ 1 / (36 k F)
    have htv : α ≤ tvDistance P (P.fst.prod P.snd) := hP P.fst P.snd
    have hl1 : 2 * α ≤ ∑ x : Fin k × Fin k, |covMatrix P x| := by
      unfold tvDistance at htv; unfold covMatrix; linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k × Fin k))
      (fun _ => (1 : ℝ)) (fun x => |covMatrix P x|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hcast : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
    rw [hcast] at hcs
    have hsq : (2 * α) ^ 2 ≤ (∑ x : Fin k × Fin k, |covMatrix P x|) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hl1 2
    have hfloor : 4 * α ^ 2 / (k : ℝ) ^ 2 ≤ frobeniusSqK P := by
      rw [div_le_iff₀ (by positivity)]; unfold frobeniusSqK; nlinarith
    have hcmp : 1 / (36 * (k : ℝ) * FParam k α) ≤ 4 * α ^ 2 / (k : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hαsq : (1 / 36 : ℝ) ≤ α ^ 2 := by nlinarith
      have hkF : (k : ℝ) ^ 2 ≤ 4 * (k : ℝ) * FParam k α := by nlinarith
      nlinarith [hαsq, hkF]
    exact hcmp.trans hfloor
  · push Not at hFbig
    -- Let E = {x | P.pmf x > 1 / k²}
    classical
    let E : Finset (Fin k × Fin k) := Finset.univ.filter (fun x => 1 / (k : ℝ) ^ 2 < P.pmf x)
    have : Nonempty (Fin k) := ⟨⟨0, hkpos⟩⟩
    let u : ProbDist (Fin k) := ProbDist.uniform
    have hL_le : scaledOverlap P ≤ FParam k α := (scaledOverlap_le_FParam_iff hkpos P α).mpr hP
    have hov_u : prodOverlap P u u ≤ FParam k α / (k : ℝ) := by
      have h1 := scaledOverlap_ge_k_mul_prodOverlap P u u
      rw [le_div_iff₀ hkR]; linarith
    have hprod_u (x : Fin k × Fin k) : (u.prod u).pmf x = 1 / (k : ℝ) ^ 2 := by
      simp only [u, ProbDist.prod, ProbDist.uniform, Fintype.card_fin]; ring
    have hov_split : prodOverlap P u u =
        (E.card : ℝ) / (k : ℝ) ^ 2 + ∑ x ∈ Finset.univ \ E, P.pmf x := by
      unfold prodOverlap
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin k × Fin k => 1 / (k : ℝ) ^ 2 < P.pmf x)]
      congr 1
      · have h1 : ∑ x ∈ E, min (P.pmf x) ((u.prod u).pmf x) = ∑ _x ∈ E, (1 / (k : ℝ) ^ 2) :=
          Finset.sum_congr rfl fun x hx => by
            rw [hprod_u x, min_eq_right (Finset.mem_filter.mp hx).2.le]
        rw [h1, Finset.sum_const, nsmul_eq_mul]; ring
      · have h2 : Finset.univ.filter (fun x : Fin k × Fin k => ¬ 1 / (k : ℝ) ^ 2 < P.pmf x) =
            Finset.univ \ E := by
          ext x; simp [E, Finset.mem_sdiff]
        rw [h2]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hle : P.pmf x ≤ 1 / (k : ℝ) ^ 2 := by
          have := (Finset.mem_sdiff.mp hx).2
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
          exact this
        rw [hprod_u x, min_eq_left hle]
    have hEcard_le : (E.card : ℝ) ≤ (k : ℝ) * FParam k α := by
      have hnn : 0 ≤ ∑ x ∈ Finset.univ \ E, P.pmf x := Finset.sum_nonneg fun x _ => P.nonneg x
      have h1 : (E.card : ℝ) / (k : ℝ) ^ 2 ≤ FParam k α / (k : ℝ) := by linarith
      rw [div_le_div_iff₀ (by positivity) hkR] at h1
      nlinarith
    have hsumE_ge : 1 - FParam k α / (k : ℝ) ≤ ∑ x ∈ E, P.pmf x := by
      have hsplit : (∑ x ∈ E, P.pmf x) + ∑ x ∈ Finset.univ \ E, P.pmf x = 1 := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ E)]; exact P.sum_one
      have hnn : 0 ≤ (E.card : ℝ) / (k : ℝ) ^ 2 := by positivity
      linarith
    have hov_pq : prodOverlap P P.fst P.snd ≤ FParam k α / (k : ℝ) := by
      have h1 := scaledOverlap_ge_k_mul_prodOverlap P P.fst P.snd
      rw [le_div_iff₀ hkR]; linarith
    have hpos_sum : (1 / 2 : ℝ) < ∑ x ∈ E, max (covMatrix P x) 0 := by
      have h1 : ∑ x ∈ E, P.pmf x - prodOverlap P P.fst P.snd ≤ ∑ x ∈ E, max (covMatrix P x) 0 := by
        have hsub : ∑ x ∈ E, min (P.pmf x) ((P.fst.prod P.snd).pmf x) ≤ prodOverlap P P.fst P.snd :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
            (fun x _ _ => le_min (P.nonneg x) ((P.fst.prod P.snd).nonneg x))
        have hpt (x : Fin k × Fin k) :
            P.pmf x - min (P.pmf x) ((P.fst.prod P.snd).pmf x) = max (covMatrix P x) 0 := by
          unfold covMatrix
          rcases le_total (P.pmf x) ((P.fst.prod P.snd).pmf x) with h | h
          · rw [min_eq_left h, sub_self, max_eq_right (by linarith)]
          · rw [min_eq_right h, max_eq_left (by linarith)]
        calc ∑ x ∈ E, P.pmf x - prodOverlap P P.fst P.snd
            ≤ ∑ x ∈ E, P.pmf x - ∑ x ∈ E, min (P.pmf x) ((P.fst.prod P.snd).pmf x) := by linarith
          _ = ∑ x ∈ E, (P.pmf x - min (P.pmf x) ((P.fst.prod P.snd).pmf x)) :=
              (Finset.sum_sub_distrib ..).symm
          _ = ∑ x ∈ E, max (covMatrix P x) 0 := Finset.sum_congr rfl fun x _ => hpt x
      have h2F : 2 * FParam k α / (k : ℝ) < 1 / 2 := by
        rw [div_lt_iff₀ hkR]; linarith
      have h2eq : 2 * FParam k α / (k : ℝ) = FParam k α / (k : ℝ) + FParam k α / (k : ℝ) := by ring
      linarith
    have hE_ne : E.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hpos_sum
      linarith
    have hEpos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE_ne.card_pos
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) (fun x => max (covMatrix P x) 0)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq_pos : (1 / 4 : ℝ) ≤ (E.card : ℝ) * ∑ x ∈ E, (max (covMatrix P x) 0) ^ 2 := by
      have : (1 / 2 : ℝ) ^ 2 ≤ (∑ x ∈ E, max (covMatrix P x) 0) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hpos_sum.le 2
      linarith
    have hmax_le : ∑ x ∈ E, (max (covMatrix P x) 0) ^ 2 ≤ frobeniusSqK P := by
      calc ∑ x ∈ E, (max (covMatrix P x) 0) ^ 2
          ≤ ∑ x ∈ E, (covMatrix P x) ^ 2 := Finset.sum_le_sum fun x _ => by
            rcases le_total (covMatrix P x) 0 with h | h
            · rw [max_eq_right h]; norm_num; exact sq_nonneg _
            · rw [max_eq_left h]
        _ ≤ ∑ x : Fin k × Fin k, (covMatrix P x) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun _ _ _ => sq_nonneg _)
    have h4kF : 1 / (4 * (k : ℝ) * FParam k α) ≤ frobeniusSqK P := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hmax_le hEpos.le
      have hmul2 := mul_le_mul_of_nonneg_right hEcard_le (frobeniusSqK_nonneg P)
      linarith
    have h36 : 1 / (36 * (k : ℝ) * FParam k α) ≤ 1 / (4 * (k : ℝ) * FParam k α) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    exact h36.trans h4kF

/-- **Lemma 3 (Lower Bound on `R(k, α)`)**: For every `k ≥ 2` and feasible `α ∈ [1/6, 1)`,
    `1 / (36 k F) ≤ R(k, α)`. -/
theorem variationalK_ge_largeF {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 1 / 6 ≤ α) (hα1 : α < 1)
    (hF : hParam k ≤ FParam k α) :
    1 / (36 * (k : ℝ) * FParam k α) ≤ variationalK k α := by
  obtain ⟨⟨PStar, hPStar, hEq⟩, _, _, _⟩ :=
    variational_attainment_and_envelope hk (by linarith) hF
  rw [← hEq]
  exact frobeniusSqK_ge_largeF hk hα hα1 PStar hPStar

/-! ### Lemma 4: Marginal Row-Sum Cap and Moment Bounds -/

/-- **Lemma 4, Part 1 (Marginal Row-Sum Cap)**:
    For `k ≥ 1`, `F = FParam k α > 0`, `r₀ = ⌊k / (F + 1)⌋`, and any `P ∈ ℱ(k, α)`,
    every subset `S ⊆ Fin k` of size `r₀` satisfies `∑_{i ∈ S} k * p_i ≤ F`. -/
theorem marginal_row_sum_cap {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα1 : α < 1)
    (P : ProbDist (Fin k × Fin k)) (hP : AlternativeK k α P)
    (S : Finset (Fin k)) (hScard : S.card = ⌊(k : ℝ) / (FParam k α + 1)⌋₊) :
    ∑ i ∈ S, (k : ℝ) * P.fst.pmf i ≤ FParam k α := by
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  have hF_pos : 0 < FParam k α := mul_pos hkR (by linarith)
  have hF1_pos : 0 < FParam k α + 1 := by linarith
  by_contra hgt
  push Not at hgt
  -- Sum of p_i over S is strictly > F / k
  have hsum_p : FParam k α / (k : ℝ) < ∑ i ∈ S, P.fst.pmf i := by
    rw [div_lt_iff₀ hkR]
    have : ∑ i ∈ S, (k : ℝ) * P.fst.pmf i = (k : ℝ) * ∑ i ∈ S, P.fst.pmf i :=
      (Finset.mul_sum ..).symm
    linarith
  let M' : ℝ := min ((FParam k α + 1 / 2) / (k : ℝ)) (∑ i ∈ S, P.fst.pmf i)
  have hM'_gt : FParam k α / (k : ℝ) < M' :=
    lt_min (div_lt_div_of_pos_right (by linarith) hkR) hsum_p
  have hM'_le_sum : M' ≤ ∑ i ∈ S, P.fst.pmf i := min_le_right _ _
  have hM'_le_F1 : M' ≤ (FParam k α + 1) / (k : ℝ) :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_right (by linarith) hkR.le)
  have hM'_pos : 0 < M' := (div_pos hF_pos hkR).trans hM'_gt
  have hsum_pos : 0 < ∑ i ∈ S, P.fst.pmf i := hM'_pos.trans_le hM'_le_sum
  let c : ℝ := M' / ∑ i ∈ S, P.fst.pmf i
  have hc0 : 0 ≤ c := div_nonneg hM'_pos.le hsum_pos.le
  have hc1 : c ≤ 1 := (div_le_one hsum_pos).mpr hM'_le_sum
  let t : Fin k → ℝ := fun i => if i ∈ S then Real.sqrt (c * P.fst.pmf i) else 0
  have ht_bd : ∀ i : Fin k, 0 ≤ t i ∧ t i ≤ Real.sqrt (P.fst.pmf i) := by
    intro i; dsimp [t]; split_ifs
    · exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (by nlinarith [P.fst.nonneg i])⟩
    · exact ⟨le_rfl, Real.sqrt_nonneg _⟩
  have ht_sum_sq : ∑ i : Fin k, (t i) ^ 2 = M' := by
    have h1 : ∑ i : Fin k, (t i) ^ 2 = ∑ i ∈ S, c * P.fst.pmf i := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [t, hi])]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [t, hi, Real.sq_sqrt (mul_nonneg hc0 (P.fst.nonneg i))]
    rw [h1, ← Finset.mul_sum]
    dsimp [c]; field_simp [hsum_pos.ne']
  have ht_sum_le : ∑ i : Fin k, t i ≤ 1 := by
    have h1 : ∑ i : Fin k, t i = ∑ i ∈ S, Real.sqrt (c * P.fst.pmf i) := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [t, hi])]
      refine Finset.sum_congr rfl fun i hi => by simp [t, hi]
    rw [h1]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => Real.sqrt (c * P.fst.pmf i))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq_eq : ∑ i ∈ S, (Real.sqrt (c * P.fst.pmf i)) ^ 2 = M' := by
      simp_rw [Real.sq_sqrt (mul_nonneg hc0 (P.fst.nonneg _)), ← Finset.mul_sum]
      dsimp [c]; field_simp [hsum_pos.ne']
    rw [hsq_eq] at hcs
    have hr0_le : (S.card : ℝ) ≤ (k : ℝ) / (FParam k α + 1) := by
      rw [hScard]; exact Nat.floor_le (by positivity)
    have hprod_le : (S.card : ℝ) * M' ≤ 1 := by
      calc (S.card : ℝ) * M'
          ≤ ((k : ℝ) / (FParam k α + 1)) * ((FParam k α + 1) / (k : ℝ)) :=
            mul_le_mul hr0_le hM'_le_F1 hM'_pos.le (by positivity)
        _ = 1 := by field_simp [hkR.ne', hF1_pos.ne']
    have hsum_nn : 0 ≤ ∑ i ∈ S, Real.sqrt (c * P.fst.pmf i) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    nlinarith [sq_nonneg ((∑ i ∈ S, Real.sqrt (c * P.fst.pmf i)) - 1)]
  have hphi_ge : M' ≤ capPhi P.fst :=
    le_csSup (capPhi_bddAbove P.fst) ⟨t, ht_bd, ht_sum_le, ht_sum_sq.symm⟩
  have hL_ge : (k : ℝ) * M' ≤ scaledOverlap P := by
    calc (k : ℝ) * M' ≤ (k : ℝ) * capPhi P.fst := mul_le_mul_of_nonneg_left hphi_ge hkR.le
      _ = scaledOverlap (diagDist P.fst) := (scaledOverlap_diag_eq_k_mul_capPhi hkpos P.fst).symm
      _ ≤ scaledOverlap P := scaledOverlap_ge_diag hkpos P
  have hL_le : scaledOverlap P ≤ FParam k α := (scaledOverlap_le_FParam_iff hkpos P α).mpr hP
  have hlt : FParam k α < (k : ℝ) * M' := (div_lt_iff₀ hkR).mp hM'_gt |> fun h => by linarith
  linarith

set_option maxHeartbeats 800000 in
/-- **Lemma 4, Part 2 (Row Marginal Moment Bounds)**:
    For `k ≥ 10^6`, `h(k) ≤ F ≤ 100 √k`, and `P ∈ ℱ(k, α)`:
    - `∀ i, p_i ≤ 5 g / k`
    - `∑ p_i² ≤ 600000000 / k` (i.e. `O(1 / k)`)
    - `∑ p_i³ ≤ 20000000000000 * ((k : ℝ) + g³) / k³` (i.e. `O((k + g³) / k³)`). -/
theorem marginal_moment_bounds {k : ℕ} (hk : 1000000 ≤ k) {α : ℝ}
    (hF_lo : hParam k ≤ FParam k α) (hF_hi : FParam k α ≤ 100 * Real.sqrt k)
    (P : ProbDist (Fin k × Fin k)) (hP : AlternativeK k α P) :
    (∀ i : Fin k, P.fst.pmf i ≤ 5 * gParam k α / (k : ℝ)) ∧
    (∑ i : Fin k, (P.fst.pmf i) ^ 2 ≤ 600000000 / (k : ℝ)) ∧
    (∑ i : Fin k, (P.fst.pmf i) ^ 3 ≤ 15000000000000 * ((k : ℝ) + (gParam k α) ^ 3) / (k : ℝ) ^ 3) := by
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  have hk106 : (1000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs1000 : (1000 : ℝ) ≤ Real.sqrt k := by
    have h1 : Real.sqrt 1000000 ≤ Real.sqrt k := Real.sqrt_le_sqrt hk106
    have h2 : Real.sqrt 1000000 = 1000 := by
      rw [show (1000000 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsk : (Real.sqrt k) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
  set F := FParam k α
  set s := Real.sqrt k
  set g := gParam k α
  have hF_gt_s : s < F + 1 := by linarith [hParam_ge_sqrt_sub_quarter k, hF_lo]
  have hF_pos : 0 < F := by linarith [hParam_ge_sqrt_sub_quarter k, hF_lo]
  have hα1 : α < 1 := by
    have : 0 < (k : ℝ) * (1 - α) := hF_pos
    nlinarith
  have hg1 : 1 ≤ g := by dsimp [g, gParam]; linarith [le_max_right (F - s) 0]
  have hg_le : g ≤ 100 * s := by
    dsimp [g, gParam]
    have : max (F - s) 0 ≤ 99 * s := max_le (by linarith) (by linarith)
    linarith
  -- Sort w_i = k * p_i in decreasing order via σ
  let σ := Tuple.sort (fun i : Fin k => -(P.fst.pmf i))
  let w : Fin k → ℝ := fun i => (k : ℝ) * P.fst.pmf (σ i)
  have hw_nn : ∀ i, 0 ≤ w i := fun i => mul_nonneg hkR.le (P.fst.nonneg _)
  have hw_anti : Antitone w := fun i j hij => by
    dsimp [w]
    have hmono := Tuple.monotone_sort (fun i : Fin k => -(P.fst.pmf i)) hij
    simp only [Function.comp_apply, neg_le_neg_iff] at hmono
    exact mul_le_mul_of_nonneg_left hmono hkR.le
  have hw_sum : ∑ i : Fin k, w i = (k : ℝ) := by
    simp only [w, ← Finset.mul_sum, Equiv.sum_comp σ P.fst.pmf, P.fst.sum_one, mul_one]
  let r₀ : ℕ := ⌊(k : ℝ) / (F + 1)⌋₊
  have hr0_le_s : (r₀ : ℝ) < s := by
    have h1 : (r₀ : ℝ) ≤ (k : ℝ) / (F + 1) := Nat.floor_le (by positivity)
    have h2 : (k : ℝ) / (F + 1) < s := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [hsk]
    linarith
  have hr0_gt : s / 120 < (r₀ : ℝ) := by
    have h1 : (k : ℝ) / (F + 1) - 1 < (r₀ : ℝ) := by
      have := Nat.lt_floor_add_one ((k : ℝ) / (F + 1)); linarith
    have h2 : (k : ℝ) / (100 * s + 1) ≤ (k : ℝ) / (F + 1) :=
      div_le_div_of_nonneg_left hkR.le (by linarith) (by linarith)
    have h3 : s / 120 + 1 < (k : ℝ) / (100 * s + 1) := by
      rw [lt_div_iff₀ (by linarith)]
      nlinarith [hsk, hs1000]
    linarith
  have hr0_pos : 0 < r₀ := by
    have : (0 : ℝ) < (r₀ : ℝ) := by linarith
    exact Nat.cast_pos.mp this
  have hr0_lt_k : r₀ < k := by
    have : (r₀ : ℝ) < (k : ℝ) := by nlinarith [hsk, hs1000]
    exact_mod_cast this
  -- Apply Part 1 to the top r₀ indices S = {σ i | i.1 < r₀}
  let topFin : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.1 < r₀)
  have htop_card : topFin.card = r₀ := by
    have hbij : topFin = (Finset.univ : Finset (Fin r₀)).map
        ⟨fun x => ⟨x.1, lt_trans x.2 hr0_lt_k⟩, fun x y h => Fin.ext (by simpa using h)⟩ := by
      ext i; simp only [topFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun h => ⟨⟨i.1, h⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have htop_sum : ∑ i ∈ topFin, w i ≤ F := by
    let S : Finset (Fin k) := topFin.map σ.toEmbedding
    have hScard : S.card = r₀ := by rw [Finset.card_map, htop_card]
    have hcap := marginal_row_sum_cap (by omega) hα1 P hP S hScard
    simpa [S, w] using hcap
  -- F - r₀ < 2 g
  have hF_sub_r0 : F - (r₀ : ℝ) < 2 * g := by
    have h1 : (k : ℝ) / (F + 1) - 1 < (r₀ : ℝ) := by
      have := Nat.lt_floor_add_one ((k : ℝ) / (F + 1)); linarith
    have h2 : F - (k : ℝ) / (F + 1) = ((F - s) * (F + s) + F) / (F + 1) := by
      field_simp [show F + 1 ≠ 0 by linarith]; nlinarith [hsk]
    have h3 : ((F - s) * (F + s) + F) / (F + 1) ≤ 2 * max (F - s) 0 + 1 := by
      rw [div_le_iff₀ (by linarith)]
      by_cases hFs : s ≤ F
      · rw [max_eq_left (by linarith)]
        nlinarith [hFs, hs1000]
      · rw [max_eq_right (by linarith)]
        have hneg : (F - s) * (F + s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        linarith
    dsimp [g, gParam]
    linarith
  -- Excess bound: ∑_{i ∈ topFin} max (w i - 1) 0 < 4 g
  have htop_ge_r0 : (r₀ : ℝ) ≤ ∑ i ∈ topFin, w i := by
    -- Average of top r₀ elements ≥ overall average 1
    let r0Idx : Fin k := ⟨r₀, hr0_lt_k⟩
    have h1 : (r₀ : ℝ) * w r0Idx ≤ ∑ i ∈ topFin, w i := by
      rw [← htop_card, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi => hw_anti (Finset.mem_filter.mp hi).2.le
    have h2 : ∑ i ∈ Finset.univ \ topFin, w i ≤ ((k - r₀ : ℕ) : ℝ) * w r0Idx := by
      have hcard_c : (Finset.univ \ topFin).card = k - r₀ := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, htop_card]
      rw [← hcard_c, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i hi => ?_
      have hnot : ¬ i.1 < r₀ := by
        have := (Finset.mem_sdiff.mp hi).2
        simpa [topFin] using this
      exact hw_anti (show r0Idx ≤ i from Nat.le_of_not_lt hnot)
    have hsplit : (∑ i ∈ topFin, w i) + ∑ i ∈ Finset.univ \ topFin, w i = (k : ℝ) := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ topFin)]; exact hw_sum
    have hkr : ((k - r₀ : ℕ) : ℝ) = (k : ℝ) - (r₀ : ℝ) := by rw [Nat.cast_sub hr0_lt_k.le]
    rw [hkr] at h2
    have hkr_pos : (0 : ℝ) < (k : ℝ) - (r₀ : ℝ) := by
      have : (r₀ : ℝ) < (k : ℝ) := by exact_mod_cast hr0_lt_k
      linarith
    nlinarith only [h1, h2, hsplit, hkr_pos, hr0_pos]
  have hexcess : ∑ i ∈ topFin, max (w i - 1) 0 < 4 * g := by
    have hsplit_top : ∑ i ∈ topFin, max (w i - 1) 0 =
        (∑ i ∈ topFin, (w i - 1)) + ∑ i ∈ topFin, max (1 - w i) 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases le_total (w i) 1 with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have hsum1 : ∑ i ∈ topFin, (w i - 1) = (∑ i ∈ topFin, w i) - (r₀ : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, htop_card, nsmul_eq_mul, mul_one]
    have hdef_each : ∀ i ∈ topFin, max (1 - w i) 0 ≤ 2 * g / ((k : ℝ) - (r₀ : ℝ)) := by
      intro i hi
      have hkr_pos : (0 : ℝ) < (k : ℝ) - (r₀ : ℝ) := by
        have : (r₀ : ℝ) < (k : ℝ) := by exact_mod_cast hr0_lt_k
        linarith
      apply max_le _ (div_nonneg (by linarith) hkr_pos.le)
      -- 1 - w i ≤ 1 - w (r₀ - 1) ≤ (1 / (k - r₀)) * ∑_{j ∉ topFin} (1 - w j)
      have hcard_c : (Finset.univ \ topFin).card = k - r₀ := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, htop_card]
      rw [le_div_iff₀ hkr_pos]
      have hrest : ((k : ℝ) - (r₀ : ℝ)) * (1 - w i) ≤ ∑ j ∈ Finset.univ \ topFin, (1 - w j) := by
        have hkr : ((k - r₀ : ℕ) : ℝ) = (k : ℝ) - (r₀ : ℝ) := by rw [Nat.cast_sub hr0_lt_k.le]
        rw [← hkr, ← hcard_c, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_ge : r₀ ≤ j.1 := by
          have := (Finset.mem_sdiff.mp hj).2
          simp only [topFin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
          exact this
        have hi_lt : i.1 < r₀ := (Finset.mem_filter.mp hi).2
        have hle : w j ≤ w i := hw_anti (show i ≤ j from (hi_lt.trans_le hj_ge).le)
        linarith
      have hrest_eq : ∑ j ∈ Finset.univ \ topFin, (1 - w j) = (∑ i ∈ topFin, w i) - (r₀ : ℝ) := by
        have hsplit : (∑ i ∈ topFin, w i) + ∑ j ∈ Finset.univ \ topFin, w j = (k : ℝ) := by
          rw [add_comm, Finset.sum_sdiff (Finset.subset_univ topFin)]; exact hw_sum
        rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_c, nsmul_eq_mul, mul_one,
          Nat.cast_sub hr0_lt_k.le]
        linarith only [hsplit]
      linarith only [hrest, hrest_eq, htop_sum, hF_sub_r0]
    have hsum2 : ∑ i ∈ topFin, max (1 - w i) 0 ≤ (r₀ : ℝ) * (2 * g / ((k : ℝ) - (r₀ : ℝ))) := by
      calc ∑ i ∈ topFin, max (1 - w i) 0
          ≤ ∑ _i ∈ topFin, (2 * g / ((k : ℝ) - (r₀ : ℝ))) := Finset.sum_le_sum hdef_each
        _ = (r₀ : ℝ) * (2 * g / ((k : ℝ) - (r₀ : ℝ))) := by
            rw [Finset.sum_const, htop_card, nsmul_eq_mul]
    have hratio : (r₀ : ℝ) * (2 * g / ((k : ℝ) - (r₀ : ℝ))) ≤ 2 * g := by
      have hkr_pos : (0 : ℝ) < (k : ℝ) - (r₀ : ℝ) := by
        have : (r₀ : ℝ) < (k : ℝ) := by exact_mod_cast hr0_lt_k
        linarith
      rw [mul_div_assoc', div_le_iff₀ hkr_pos]
      have h2r0 : 2 * (r₀ : ℝ) ≤ (k : ℝ) := by nlinarith [hr0_le_s, hs1000, hsk]
      nlinarith [hg1]
    linarith
  -- 1. Max bound: ∀ i, p_i ≤ 5 g / k
  have hmax_w : ∀ i : Fin k, w i ≤ 5 * g := by
    intro i
    have h0mem : (⟨0, hkpos⟩ : Fin k) ∈ topFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0_pos⟩
    have hw0_le : max (w ⟨0, hkpos⟩ - 1) 0 < 4 * g :=
      (Finset.single_le_sum (fun j _ => le_max_right (w j - 1) 0) h0mem).trans_lt hexcess
    have hwi_le_w0 : w i ≤ w ⟨0, hkpos⟩ := hw_anti (Nat.zero_le i.1)
    have : w ⟨0, hkpos⟩ - 1 < 4 * g := (le_max_left _ _).trans_lt hw0_le
    linarith
  have hmax_p : ∀ i : Fin k, P.fst.pmf i ≤ 5 * g / (k : ℝ) := by
    intro i
    rw [le_div_iff₀ hkR]
    have := hmax_w (σ.symm i)
    dsimp [w] at this
    rw [Equiv.apply_symm_apply] at this
    linarith
  -- Bound on tail w_i for i ∉ topFin: w_i ≤ 24001
  have htail_w : ∀ i ∈ Finset.univ \ topFin, w i ≤ 24001 := by
    intro i hi
    have hi_ge : r₀ ≤ i.1 := by
      have := (Finset.mem_sdiff.mp hi).2
      simp only [topFin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
      exact this
    have havg_ge : (r₀ : ℝ) * w i ≤ ∑ j ∈ topFin, w j := by
      rw [← htop_card, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj => hw_anti ((Finset.mem_filter.mp hj).2.trans_le hi_ge).le
    have hr0_Rpos : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr hr0_pos
    have hwi_le : w i ≤ 1 + 2 * g / (r₀ : ℝ) := by
      have : (r₀ : ℝ) * w i ≤ (r₀ : ℝ) + 2 * g := by linarith [htop_sum, hF_sub_r0]
      rw [← mul_le_mul_iff_right₀ hr0_Rpos]
      have : (r₀ : ℝ) * (1 + 2 * g / (r₀ : ℝ)) = (r₀ : ℝ) + 2 * g := by field_simp [hr0_Rpos.ne']
      linarith
    have h2gr : 2 * g / (r₀ : ℝ) ≤ 24000 := by
      rw [div_le_iff₀ hr0_Rpos]
      linarith [hg_le, hr0_gt]
    linarith
  -- 2. Second moment ∑ p_i² ≤ 600000000 / k
  have hsum_w2 : ∑ i : Fin k, (w i) ^ 2 ≤ 600000000 * (k : ℝ) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ topFin)]
    have htop2 : ∑ i ∈ topFin, (w i) ^ 2 ≤ 2 * (r₀ : ℝ) + 32 * g ^ 2 := by
      have hpt (i : Fin k) : (w i) ^ 2 ≤ 2 + 2 * (max (w i - 1) 0) ^ 2 := by
        rcases le_total (w i) 1 with h | h
        · rw [max_eq_right (by linarith)]; nlinarith [hw_nn i]
        · rw [max_eq_left (by linarith)]; nlinarith [sq_nonneg (w i - 2)]
      have hsum_sq_le : ∑ i ∈ topFin, (max (w i - 1) 0) ^ 2 ≤
          (∑ i ∈ topFin, max (w i - 1) 0) ^ 2 := by
        -- For nonnegative reals, ∑ x_i² ≤ (∑ x_i)²
        have h1 : ∀ s : Finset (Fin k), ∑ i ∈ s, (max (w i - 1) 0) ^ 2 ≤
            (∑ i ∈ s, max (w i - 1) 0) ^ 2 := by
          intro s; induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            have ha0 : 0 ≤ max (w a - 1) 0 := le_max_right _ _
            have hs0 : 0 ≤ ∑ i ∈ s, max (w i - 1) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
            nlinarith only [ih, ha0, hs0]
        exact h1 topFin
      calc ∑ i ∈ topFin, (w i) ^ 2
          ≤ ∑ i ∈ topFin, (2 + 2 * (max (w i - 1) 0) ^ 2) := Finset.sum_le_sum fun i _ => hpt i
        _ = 2 * (r₀ : ℝ) + 2 * ∑ i ∈ topFin, (max (w i - 1) 0) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, htop_card, nsmul_eq_mul, ← Finset.mul_sum]; ring
        _ ≤ 2 * (r₀ : ℝ) + 2 * (4 * g) ^ 2 := by
            have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => le_max_right _ _) hexcess.le 2
            linarith
        _ = 2 * (r₀ : ℝ) + 32 * g ^ 2 := by ring
    have htail2 : ∑ i ∈ Finset.univ \ topFin, (w i) ^ 2 ≤ (k : ℝ) * (24001 : ℝ) ^ 2 := by
      calc ∑ i ∈ Finset.univ \ topFin, (w i) ^ 2
          ≤ ∑ _i ∈ Finset.univ \ topFin, (24001 : ℝ) ^ 2 :=
            Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (hw_nn i) (htail_w i hi) 2
        _ ≤ ∑ _i : Fin k, (24001 : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
        _ = (k : ℝ) * (24001 : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg2 : g ^ 2 ≤ 10000 * (k : ℝ) := by
      have := pow_le_pow_left₀ (by linarith) hg_le 2
      nlinarith [hsk]
    have hr0_le_k : (r₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr0_lt_k.le
    linarith only [htop2, htail2, hg2, hr0_le_k, hk106]
  have hmom2 : ∑ i : Fin k, (P.fst.pmf i) ^ 2 ≤ 600000000 / (k : ℝ) := by
    have heq : ∑ i : Fin k, (w i) ^ 2 = (k : ℝ) ^ 2 * ∑ i : Fin k, (P.fst.pmf i) ^ 2 := by
      rw [← Equiv.sum_comp σ (fun i => (P.fst.pmf i) ^ 2), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by dsimp [w]; ring
    rw [le_div_iff₀ hkR]
    nlinarith only [heq, hsum_w2, hkR]
  -- 3. Third moment ∑ p_i³ ≤ 15000000000000 * (k + g³) / k³
  have hsum_w3 : ∑ i : Fin k, (w i) ^ 3 ≤ 15000000000000 * ((k : ℝ) + g ^ 3) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ topFin)]
    have htop3 : ∑ i ∈ topFin, (w i) ^ 3 ≤ 4 * (r₀ : ℝ) + 256 * g ^ 3 := by
      have hpt (i : Fin k) : (w i) ^ 3 ≤ 4 + 4 * (max (w i - 1) 0) ^ 3 := by
        rcases le_total (w i) 1 with h | h
        · rw [max_eq_right (by linarith)]
          have h1 : (w i) ^ 3 ≤ 1 := by
            have := pow_le_pow_left₀ (hw_nn i) h 3; simpa using this
          linarith
        · rw [max_eq_left (by linarith)]
          -- (1 + x)^3 = 1 + 3x + 3x^2 + x^3 ≤ 4 + 4x^3 for x ≥ 0 (since 3x + 3x^2 ≤ 3 + 3x^3)
          set x := w i - 1
          have hx : 0 ≤ x := by linarith
          have h3 : 3 * x + 3 * x ^ 2 ≤ 3 + 3 * x ^ 3 := by
            nlinarith only [hx, sq_nonneg (x - 1)]
          have : (w i) ^ 3 = 1 + 3 * x + 3 * x ^ 2 + x ^ 3 := by dsimp [x]; ring
          linarith
      have hsum_cube_le : ∑ i ∈ topFin, (max (w i - 1) 0) ^ 3 ≤
          (∑ i ∈ topFin, max (w i - 1) 0) ^ 3 := by
        have h1 : ∀ s : Finset (Fin k), ∑ i ∈ s, (max (w i - 1) 0) ^ 3 ≤
            (∑ i ∈ s, max (w i - 1) 0) ^ 3 := by
          intro s; induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            have ha0 : 0 ≤ max (w a - 1) 0 := le_max_right _ _
            have hs0 : 0 ≤ ∑ i ∈ s, max (w i - 1) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
            nlinarith only [ih, ha0, hs0, sq_nonneg (max (w a - 1) 0), sq_nonneg (∑ i ∈ s, max (w i - 1) 0)]
        exact h1 topFin
      calc ∑ i ∈ topFin, (w i) ^ 3
          ≤ ∑ i ∈ topFin, (4 + 4 * (max (w i - 1) 0) ^ 3) := Finset.sum_le_sum fun i _ => hpt i
        _ = 4 * (r₀ : ℝ) + 4 * ∑ i ∈ topFin, (max (w i - 1) 0) ^ 3 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, htop_card, nsmul_eq_mul, ← Finset.mul_sum]; ring
        _ ≤ 4 * (r₀ : ℝ) + 4 * (4 * g) ^ 3 := by
            have hcb := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => le_max_right _ _) hexcess.le 3
            linarith
        _ = 4 * (r₀ : ℝ) + 256 * g ^ 3 := by ring
    have htail3 : ∑ i ∈ Finset.univ \ topFin, (w i) ^ 3 ≤ (k : ℝ) * (24001 : ℝ) ^ 3 := by
      calc ∑ i ∈ Finset.univ \ topFin, (w i) ^ 3
          ≤ ∑ _i ∈ Finset.univ \ topFin, (24001 : ℝ) ^ 3 :=
            Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (hw_nn i) (htail_w i hi) 3
        _ ≤ ∑ _i : Fin k, (24001 : ℝ) ^ 3 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
        _ = (k : ℝ) * (24001 : ℝ) ^ 3 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hr0_le_k : (r₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr0_lt_k.le
    have hg3_nn : 0 ≤ g ^ 3 := by positivity
    linarith only [htop3, htail3, hr0_le_k, hg3_nn]
  have hmom3 : ∑ i : Fin k, (P.fst.pmf i) ^ 3 ≤
      15000000000000 * ((k : ℝ) + g ^ 3) / (k : ℝ) ^ 3 := by
    have heq : ∑ i : Fin k, (w i) ^ 3 = (k : ℝ) ^ 3 * ∑ i : Fin k, (P.fst.pmf i) ^ 3 := by
      rw [← Equiv.sum_comp σ (fun i => (P.fst.pmf i) ^ 3), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by dsimp [w]; ring
    rw [le_div_iff₀ (by positivity)]
    linarith only [heq, hsum_w3]
  exact ⟨hmax_p, hmom2, hmom3⟩

/-- Transposing a joint distribution preserves `AlternativeK`, so Lemma 4 also holds for `P.snd`. -/
theorem marginal_moment_bounds_snd {k : ℕ} (hk : 1000000 ≤ k) {α : ℝ}
    (hF_lo : hParam k ≤ FParam k α) (hF_hi : FParam k α ≤ 100 * Real.sqrt k)
    (P : ProbDist (Fin k × Fin k)) (hP : AlternativeK k α P) :
    (∀ j : Fin k, P.snd.pmf j ≤ 5 * gParam k α / (k : ℝ)) ∧
    (∑ j : Fin k, (P.snd.pmf j) ^ 2 ≤ 600000000 / (k : ℝ)) ∧
    (∑ j : Fin k, (P.snd.pmf j) ^ 3 ≤ 15000000000000 * ((k : ℝ) + (gParam k α) ^ 3) / (k : ℝ) ^ 3) := by
  let Pt : ProbDist (Fin k × Fin k) :=
    { pmf := fun x => P.pmf (x.2, x.1)
      nonneg := fun x => P.nonneg (x.2, x.1)
      sum_one := (Equiv.sum_comp (Equiv.prodComm (Fin k) (Fin k)) P.pmf).trans P.sum_one }
  have hPt_fst : Pt.fst = P.snd := by
    cases P; simp [Pt, ProbDist.fst, ProbDist.snd]
  have hPt_alt : AlternativeK k α Pt := by
    intro a b
    have htv : tvDistance Pt (a.prod b) = tvDistance P (b.prod a) := by
      unfold tvDistance
      congr 1
      rw [← Equiv.sum_comp (Equiv.prodComm (Fin k) (Fin k)) (fun x => |P.pmf x - (b.prod a).pmf x|)]
      refine Finset.sum_congr rfl fun x _ => by simp [Pt, ProbDist.prod, Prod.swap, mul_comm]
    rw [htv]; exact hP b a
  simpa only [hPt_fst] using marginal_moment_bounds hk hF_lo hF_hi Pt hPt_alt

end InfoTheory.PaperProofs.LdpIndependenceInteractivity
