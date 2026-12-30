import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogConverses
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# CSS codes whose distance merely grows

`cor_css_growing`: if the distance of binary CSS codes with checks of weight at most `w ≥ 4` tends to
infinity, at any speed, then the rate is asymptotically at most `1 - 4 / w`; for `w ≤ 4` it tends to
zero. The codes are `RowWeightCodes.ExistsRowWeightCSSCode`: a qubit may be in any number of checks.

The proof uses the deletion rounds of `WeightedDeletion.quantum_deletion_of_lt`, which need only
`d > (w + 1)^(3T)`. In the reduced code all but `D` sites have a column of weight at least two in
`Hx` and in `Hz`, so that `4 (m - D) ≤ w s`.
-/

open Filter
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.GrowingDistance

open InfoTheory.Problems.QuantumLdpcRateDistance
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.RowWeightCodes
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.WeightedDeletion
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogConverses

open scoped Classical in
/-- Each light-good site of a pure CSS state has at least two `X` checks and two `Z` checks, so there
are at most `w s / 4` of them. -/
theorem four_mul_lightGood_le {w : ℕ} {d M : ℝ} (st : StabState w d true) :
    4 * (Finset.univ.filter fun q : Fin st.m => st.IsLightGood M q).card ≤ w * st.s := by
  have hrow : ∀ a : Fin st.s,
      ∑ q : Fin st.m, ((if (st.R a).1 q ≠ 0 then 1 else 0) + (if (st.R a).2 q ≠ 0 then 1 else 0)) ≤
        w := by
    intro a
    refine le_trans (le_of_eq ?_) (st.row_wt a)
    rw [pauliWeight, pauliSupp, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases st.pure_ok rfl a with h | h
    · simp [h]
    · simp [h]
  have hcol : ∀ q : Fin st.m, st.IsLightGood M q →
      4 ≤ ∑ a : Fin st.s,
        ((if (st.R a).1 q ≠ 0 then 1 else 0) + (if (st.R a).2 q ≠ 0 then 1 else 0)) := by
    intro q hq
    have h1 := hq.2 (0, 1) (by decide)
    have h2 := hq.2 (1, 0) (by decide)
    simp only [binWeight, syndrome, symp_single, mul_one, mul_zero, add_zero, zero_add,
      Finset.card_eq_sum_ones, Finset.sum_filter] at h1 h2
    rw [Finset.sum_add_distrib]
    exact add_le_add h1 h2
  calc 4 * (Finset.univ.filter fun q : Fin st.m => st.IsLightGood M q).card
      = ∑ _q ∈ Finset.univ.filter (fun q : Fin st.m => st.IsLightGood M q), 4 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin st.m => st.IsLightGood M q), ∑ a : Fin st.s,
          ((if (st.R a).1 q ≠ 0 then 1 else 0) + (if (st.R a).2 q ≠ 0 then 1 else 0)) :=
        Finset.sum_le_sum fun q hq => hcol q (Finset.mem_filter.mp hq).2
    _ ≤ ∑ q : Fin st.m, ∑ a : Fin st.s,
          ((if (st.R a).1 q ≠ 0 then 1 else 0) + (if (st.R a).2 q ≠ 0 then 1 else 0)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = ∑ a : Fin st.s, ∑ q : Fin st.m,
          ((if (st.R a).1 q ≠ 0 then 1 else 0) + (if (st.R a).2 q ≠ 0 then 1 else 0)) :=
        Finset.sum_comm
    _ ≤ ∑ _a : Fin st.s, w := Finset.sum_le_sum fun a _ => hrow a
    _ = w * st.s := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Finite bound: `d > (w + 1)^(3T)` implies `k / n < 1 - 4 / w + 6 / T`. -/
theorem css_growing_finite {n k d w T : ℕ} (hn : 1 ≤ n) (hw : 4 ≤ w) (hT : 1 ≤ T)
    (hcode : ExistsRowWeightCSSCode n k d w) (hd : ((w : ℝ) + 1) ^ (3 * T) < (d : ℝ)) :
    (k : ℝ) / (n : ℝ) < 1 - 4 / (w : ℝ) + 6 / (T : ℝ) := by
  classical
  obtain ⟨mX, mZ, Hx0, Hz0, hcomm0, hxr0, hzr0, hdim0, hdZ0, hdX0⟩ := hcode
  obtain ⟨st0, hst0_m, hst0_s, hst0_c⟩ :=
    css_initial_state Hx0 Hz0 hcomm0 hxr0 hzr0 hdZ0 hdX0
  obtain ⟨st, -, hs, hdim, -, hbad⟩ :=
    quantum_deletion_of_lt (by omega : 3 ≤ w) hT hn
      (by rw [← pow_mul, mul_comm T 3]; push_cast; exact hd) st0 hst0_m
      (by simp [StabState.totalCost, hst0_c, hst0_m])
  have hcount := four_mul_lightGood_le (M := (((w + 1 : ℕ) : ℝ) ^ T) ^ 3) st
  have hsplit : (Finset.univ.filter fun q : Fin st.m =>
        st.IsLightGood ((((w + 1 : ℕ) : ℝ) ^ T) ^ 3) q).card +
      (Finset.univ.filter fun q : Fin st.m =>
        ¬ st.IsLightGood ((((w + 1 : ℕ) : ℝ) ^ T) ^ 3) q).card = st.m := by
    simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun q : Fin st.m => st.IsLightGood ((((w + 1 : ℕ) : ℝ) ^ T) ^ 3) q)
  set g := (Finset.univ.filter fun q : Fin st.m =>
    st.IsLightGood ((((w + 1 : ℕ) : ℝ) ^ T) ^ 3) q).card
  set b := (Finset.univ.filter fun q : Fin st.m =>
    ¬ st.IsLightGood ((((w + 1 : ℕ) : ℝ) ^ T) ^ 3) q).card
  have hks : k + st.s ≤ g + b := by omega
  have hsn : st.s + k ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hwR : (4 : ℝ) ≤ w := by exact_mod_cast hw
  have hcountR : 4 * (g : ℝ) ≤ w * (st.s : ℝ) := by exact_mod_cast hcount
  have hksR : (k : ℝ) + st.s ≤ g + b := by exact_mod_cast hks
  have hsnR : (st.s : ℝ) + k ≤ n := by exact_mod_cast hsn
  -- `w k ≤ (w - 4) n + 4 b`
  have hmain : (w : ℝ) * k ≤ ((w : ℝ) - 4) * n + 4 * b := by
    have := mul_le_mul_of_nonneg_left hsnR (by linarith : (0 : ℝ) ≤ (w : ℝ) - 4)
    nlinarith
  -- `4 b < 6 w n / T`
  have hBT : (T : ℝ) < ((w + 1 : ℕ) : ℝ) ^ T := by
    exact_mod_cast Nat.lt_pow_self (by omega : 1 < w + 1)
  have hTpos : (0 : ℝ) < T := by linarith
  have hE : (n : ℝ) / ((w + 1 : ℕ) : ℝ) ^ T < (n : ℝ) / T :=
    div_lt_div_of_pos_left hnR hTpos hBT
  have hb : (b : ℝ) < ((w : ℝ) + 2) * ((n : ℝ) / T) := by
    have h : (b : ℝ) ≤ (n : ℝ) / ((w + 1 : ℕ) : ℝ) ^ T + ((w + 1 : ℕ) : ℝ) * (n : ℝ) / (T : ℝ) := hbad
    have e : ((w + 1 : ℕ) : ℝ) * (n : ℝ) / (T : ℝ) = ((w : ℝ) + 1) * ((n : ℝ) / T) := by
      push_cast; ring
    rw [e] at h
    linarith
  have hb' : 4 * (b : ℝ) < 6 * (w : ℝ) * ((n : ℝ) / T) := by
    have hq : 0 < (n : ℝ) / T := div_pos hnR hTpos
    nlinarith
  have hwpos : (0 : ℝ) < w := by linarith
  rw [div_lt_iff₀ hnR]
  have e2 : (w : ℝ) * ((1 - 4 / (w : ℝ) + 6 / (T : ℝ)) * n) =
      ((w : ℝ) - 4) * n + 6 * (w : ℝ) * ((n : ℝ) / T) := by
    field_simp
  exact lt_of_mul_lt_mul_left (by rw [e2]; linarith) hwpos.le

/-- The rate is eventually below every number above `1 - 4 / w`. -/
theorem css_growing_eventually {w : ℕ} (hw : 4 ≤ w) (n k d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop) (hcode : ∀ i, ExistsRowWeightCSSCode (n i) (k i) (d i) w) {c : ℝ}
    (hc : 1 - 4 / (w : ℝ) < c) : ∀ᶠ i in atTop, (k i : ℝ) / (n i : ℝ) < c := by
  have hgap : 0 < c - (1 - 4 / (w : ℝ)) := sub_pos.mpr hc
  obtain ⟨T, hT⟩ := exists_nat_gt (max 1 (6 / (c - (1 - 4 / (w : ℝ)))))
  have hT1 : 1 ≤ T := by exact_mod_cast (le_max_left _ _).trans hT.le
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have h6 : 6 / (T : ℝ) < c - (1 - 4 / (w : ℝ)) := by
    have h := (le_max_right _ _).trans_lt hT
    rw [div_lt_iff₀ hgap] at h
    rw [div_lt_iff₀ hTpos]
    linarith
  filter_upwards [hd.eventually (eventually_gt_atTop ((w + 1) ^ (3 * T)))] with i hi
  rcases Nat.eq_zero_or_pos (n i) with h0 | hpos
  · have hwR : (4 : ℝ) ≤ w := by exact_mod_cast hw
    have : 4 / (w : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hwR
    rw [h0, Nat.cast_zero, div_zero]
    linarith
  · have hdR : ((w : ℝ) + 1) ^ (3 * T) < (d i : ℝ) := by exact_mod_cast hi
    linarith [css_growing_finite hpos hw hT1 (hcode i) hdR]

/-- **Corollary `cor:css-growing`.** Let `w ≥ 4`. Codes are binary CSS codes whose *rows* have
weight at most `w`; column weights are not restricted.
1. If `d > (w + 1)^(3T)` for an integer `T ≥ 1`, then `k / n < 1 - 4 / w + 6 / T`.
2. If `d → ∞` along a sequence of codes, then `limsup k / n ≤ 1 - 4 / w`.
3. If `d → ∞` along a sequence of codes of check weight at most `4`, then `k / n → 0`. -/
theorem cor_css_growing {w : ℕ} (hw : 4 ≤ w) :
    (∀ n k d T : ℕ, 1 ≤ n → 1 ≤ T → ExistsRowWeightCSSCode n k d w →
      ((w : ℝ) + 1) ^ (3 * T) < (d : ℝ) →
      (k : ℝ) / (n : ℝ) < 1 - 4 / (w : ℝ) + 6 / (T : ℝ)) ∧
    (∀ n k d : ℕ → ℕ, Tendsto d atTop atTop →
      (∀ i, ExistsRowWeightCSSCode (n i) (k i) (d i) w) →
      limsup (fun i => (k i : ℝ) / (n i : ℝ)) atTop ≤ 1 - 4 / (w : ℝ)) ∧
    (∀ w' : ℕ, w' ≤ 4 → ∀ n k d : ℕ → ℕ, Tendsto d atTop atTop →
      (∀ i, ExistsRowWeightCSSCode (n i) (k i) (d i) w') →
      Tendsto (fun i => (k i : ℝ) / (n i : ℝ)) atTop (𝓝 0)) := by
  refine ⟨fun n k d T hn hT hcode hd => css_growing_finite hn hw hT hcode hd, ?_, ?_⟩
  · intro n k d hd hcode
    have h0 : ∀ i, (0 : ℝ) ≤ (k i : ℝ) / (n i : ℝ) := fun i => by positivity
    refine le_of_forall_pos_le_add fun η hη => ?_
    exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop h0)
      ((css_growing_eventually hw n k d hd hcode (by linarith)).mono fun _ hi => hi.le)
  · intro w' hw' n k d hd hcode
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun i => ?_, fun a ha => ?_⟩
    · exact ha.trans_le (by positivity)
    · exact css_growing_eventually le_rfl n k d hd (fun i => (hcode i).mono_weight hw')
        (by norm_num; exact ha)

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.GrowingDistance
