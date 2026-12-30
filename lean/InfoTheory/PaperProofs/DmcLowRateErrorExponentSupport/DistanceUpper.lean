import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.SubcriticalExact
import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.GvDistanceLower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.LiminfLimsup

/-! Converse relating the error exponent to optimal minimum Hamming distance. -/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open InfoTheory Set Filter
open InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter
open scoped BigOperators Topology

private lemma codeMinDist_le_length {n K : ℕ} (hK : 2 ≤ K) (enc : Fin K → Fin n → Bool) :
    codeMinDist enc ≤ n := by
  let i : Fin K := ⟨0, by omega⟩
  let j : Fin K := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro he
    have := congrArg Fin.val he
    norm_num [i, j] at this
  calc
    codeMinDist enc ≤ hammingDist (enc i) (enc j) := Nat.sInf_le ⟨i, j, hij, rfl⟩
    _ ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)

private lemma pair_overlap_le_conditional_error {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) {n M : ℕ} (enc : Fin M → Fin n → Bool)
    (dec : (Fin n → β) → Fin M) {i j : Fin M} (hij : i ≠ j) :
    ∑ y : Fin n → β, min ((W.power n).trans (enc i) y) ((W.power n).trans (enc j) y) ≤
      (∑ y : Fin n → β, if dec y ≠ i then (W.power n).trans (enc i) y else 0) +
      (∑ y : Fin n → β, if dec y ≠ j then (W.power n).trans (enc j) y else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hi : dec y = i
  · simp [hi, hij]
  by_cases hj : dec y = j
  · simp [hj, Ne.symm hij]
  rw [ite_eq_left hi, ite_eq_left hj]
  exact (min_le_left _ _).trans (le_add_of_nonneg_right ((W.power n).nonneg (enc j) y))

/-- A subexponential factor times the Bhattacharyya power is a lower bound for
average error once the equal-weight subcode has at least `K` messages. -/
theorem minError_ge_distance_power {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {M K : ℕ}, 2 ≤ K → 1 ≤ M →
      (K : ℝ) ≤ (M : ℝ) / (2 * ((n : ℝ) + 1)) →
      (1 / 8 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3)) * (bhatt W) ^ (Dn n K) ≤
        dmcMinError W n M := by
  classical
  obtain ⟨T, _, _, _⟩ := (thm5_unweighted_dominance W hW).1
  obtain ⟨N, _, hpair⟩ := step1_restricted_pair_overlap W hW T
  refine ⟨N, ?_⟩
  intro n hn M K hK hM hsize
  unfold dmcMinError
  refine le_csInf ⟨_, fun _ _ => false, fun _ => ⟨0, hM⟩, rfl⟩ ?_
  rintro _ ⟨enc, dec, rfl⟩
  obtain ⟨w, U, hUsize, hUweight, hUerror⟩ :=
    extract_equal_weight_good_subcode W hM enc dec
  have hKU : K ≤ U.card := by exact_mod_cast hsize.trans hUsize
  let e : Fin K → Fin M := fun i => (U.equivFin.symm ⟨i.val, i.isLt.trans_le hKU⟩).val
  have he (i : Fin K) : e i ∈ U := (U.equivFin.symm ⟨i.val, i.isLt.trans_le hKU⟩).property
  have he_inj : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    have h := U.equivFin.symm.injective (Subtype.ext hij)
    exact congrArg (fun k : Fin U.card => k.val) h
  let subcode : Fin K → Fin n → Bool := fun i => enc (e i)
  have hbdd : BddAbove {d : ℕ | ∃ c : Fin K → Fin n → Bool, d = codeMinDist c} := by
    refine ⟨n, ?_⟩
    rintro d ⟨c, rfl⟩
    exact codeMinDist_le_length hK c
  have hdist : codeMinDist subcode ≤ Dn n K := le_csSup hbdd ⟨subcode, rfl⟩
  have hpairs : {d : ℕ | ∃ i j : Fin K, i ≠ j ∧
      d = hammingDist (subcode i) (subcode j)}.Nonempty := by
    let i : Fin K := ⟨0, by omega⟩
    let j : Fin K := ⟨1, by omega⟩
    refine ⟨_, i, j, ?_, rfl⟩
    intro eqij
    have := congrArg Fin.val eqij
    norm_num [i, j] at this
  obtain ⟨i, j, hij, hd⟩ := Nat.sInf_mem hpairs
  have hij' : e i ≠ e j := fun h => hij (he_inj h)
  have hweights := (hUweight (e i) (he i)).trans (hUweight (e j) (he j)).symm
  have hrestricted := hpair n hn (enc (e i)) (enc (e j)) hweights
  have hunrestricted :
      (∑ y ∈ agreeEvent T.g (enc (e i)) (enc (e j)),
        min ((W.power n).trans (enc (e i)) y) ((W.power n).trans (enc (e j)) y)) ≤
      ∑ y : Fin n → β, min ((W.power n).trans (enc (e i)) y) ((W.power n).trans (enc (e j)) y) :=
    Finset.sum_le_univ_sum_of_nonneg fun y => le_min ((W.power n).nonneg (enc (e i)) y)
      ((W.power n).nonneg (enc (e j)) y)
  have hsum := (hrestricted.trans hunrestricted).trans (pair_overlap_le_conditional_error W enc dec hij')
  have hz := pow_le_pow_of_le_one hW.1.le hW.2.le hdist
  change codeMinDist subcode = hammingDist (enc (e i)) (enc (e j)) at hd
  rw [hd] at hz
  have hb := (mul_le_mul_of_nonneg_left hz (by positivity :
    0 ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3)))).trans hsum
  linarith [hUerror (e i) (he i), hUerror (e j) (he j)]

/-- Relative distance with the manuscript's rounded message count. -/
private def relativeDist (n : ℕ) (R : ℝ) : ℝ :=
  (Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) / n

private lemma rate_count_two {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    2 ≤ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) := by
  have h : 1 < (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) : ℝ) :=
    (Real.one_lt_rpow one_lt_two (mul_pos (Nat.cast_pos.mpr hn) hr)).trans_le (Nat.le_ceil _)
  exact Nat.succ_le_of_lt (by exact_mod_cast h)

private lemma eventual_weight_class_size {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∀ᶠ n : ℕ in atTop, (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) : ℝ) ≤
      (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) / (2 * ((n : ℝ) + 1)) := by
  have hc : 0 < Real.log 2 * (R - r) := mul_pos (Real.log_pos one_lt_two) (sub_pos.mpr hR)
  have hgrowth := (isLittleO_pow_exp_pos_mul_atTop 1 hc).bound (by norm_num : 0 < (1 / 8 : ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hgrowth,
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  simp only [pow_one, Real.norm_eq_abs, abs_of_nonneg hnnonneg, abs_of_pos (Real.exp_pos _)] at hn
  have hpoly : 4 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ ((n : ℝ) * (R - r)) := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    have heq : Real.log 2 * ((n : ℝ) * (R - r)) = Real.log 2 * (R - r) * n := by ring
    rw [heq]
    linarith
  have hv : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * r) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hnnonneg hr.le)
  have hceil : (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * r) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hv)]
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * r)) * (2 * ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hceil (by positivity)
    _ = (2 : ℝ) ^ ((n : ℝ) * r) * (4 * ((n : ℝ) + 1)) := by ring
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * r) * (2 : ℝ) ^ ((n : ℝ) * (R - r)) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = (2 : ℝ) ^ ((n : ℝ) * R) := by rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    _ ≤ _ := Nat.le_ceil _

private lemma eventual_distance_error_exp {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) {r R ε : ℝ}
    (hr : 0 < r) (hR : r < R) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(n : ℝ) * (bParam (bhatt W) * relativeDist n r + ε)) ≤
        dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) := by
  obtain ⟨N, hfinite⟩ := minError_ge_distance_power W hW
  have ht3 : Tendsto (fun x : ℝ => 3 * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (3 : ℝ)
  have htp : Tendsto (fun x : ℝ => x ^ ((2 : ℝ) / 3 - 1)) atTop (𝓝 0) := by
    rw [show (2 : ℝ) / 3 - 1 = -(1 / 3) by norm_num]
    exact tendsto_rpow_neg_atTop (by norm_num)
  have ht : Tendsto (fun x : ℝ => 3 * x⁻¹ + x ^ ((2 : ℝ) / 3 - 1)) atTop (𝓝 0) := by
    simpa using ht3.add htp
  filter_upwards [eventual_weight_class_size hr hR, eventually_ge_atTop (max N 1),
    (ht.comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds hε)] with n hsize hn hthin
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hloss : 3 + (n : ℝ) ^ ((2 : ℝ) / 3) < (n : ℝ) * ε := by
    have hh : 3 * (n : ℝ)⁻¹ + (n : ℝ) ^ ((2 : ℝ) / 3 - 1) < ε := hthin
    rw [Real.rpow_sub hnpos, Real.rpow_one, ← div_eq_mul_inv, ← add_div] at hh
    exact ((div_lt_iff₀ hnpos).1 hh).trans_eq (mul_comm _ _)
  let K := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))
  let M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
  have hK : 2 ≤ K := rate_count_two (show 0 < n by omega) hr
  have hM : 1 ≤ M := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos zero_lt_two _)
  have hfin := hfinite n ((le_max_left N 1).trans hn) hK hM hsize
  refine le_trans ?_ hfin
  have hzd : (bhatt W) ^ (Dn n K) = (2 : ℝ) ^ (-((Dn n K : ℕ) : ℝ) * bParam (bhatt W)) := by
    conv_lhs => rw [← Real.rpow_natCast (bhatt W), ← two_rpow_log2 hW.1,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    unfold bParam
    congr 1
    ring
  rw [hzd, show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) by norm_num,
    ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hrel : relativeDist n r * (n : ℝ) = (Dn n K : ℝ) :=
    div_mul_cancel₀ _ hnpos.ne'
  rw [show -(n : ℝ) * (bParam (bhatt W) * relativeDist n r + ε) =
      -(relativeDist n r * (n : ℝ)) * bParam (bhatt W) - (n : ℝ) * ε by ring, hrel]
  linarith

private lemma relativeDist_le_one {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    relativeDist n r ≤ 1 := by
  let K := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))
  have hK : 2 ≤ K := rate_count_two hn hr
  have hDn : Dn n K ≤ n := by
    unfold Dn
    refine csSup_le ⟨_, fun _ _ => false, rfl⟩ ?_
    rintro d ⟨enc, rfl⟩
    exact codeMinDist_le_length hK enc
  exact (div_le_one (Nat.cast_pos.mpr hn)).2 (Nat.cast_le.mpr hDn)

private lemma relativeDist_nonneg (n : ℕ) (r : ℝ) : 0 ≤ relativeDist n r := by
  unfold relativeDist
  positivity

private lemma zero_mem_delta_minus (r : ℝ) : (0 : ℝ) ∈
    {d : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d - ε ≤ relativeDist n r} :=
  fun _ hε => ⟨0, fun n _ => (sub_nonpos.mpr hε.le).trans (relativeDist_nonneg n r)⟩

private lemma zero_mem_delta_plus (r : ℝ) : (0 : ℝ) ∈
    {d : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, d - ε ≤ relativeDist n r} :=
  fun _ hε N => ⟨N, le_rfl, (sub_nonpos.mpr hε.le).trans (relativeDist_nonneg N r)⟩

private lemma delta_plus_admissible_bdd {r : ℝ} (hr : 0 < r) :
    BddAbove {d : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, d - ε ≤ relativeDist n r} := by
  refine ⟨1, ?_⟩
  intro d hd
  by_contra hn
  have hpos : 0 < (d - 1) / 2 := by linarith [not_le.mp hn]
  obtain ⟨n, hn', hdist⟩ := hd ((d - 1) / 2) hpos 1
  linarith [relativeDist_le_one (show 0 < n by omega) hr]

private lemma delta_minus_admissible_bdd {r : ℝ} (hr : 0 < r) :
    BddAbove {d : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d - ε ≤ relativeDist n r} := by
  refine (delta_plus_admissible_bdd hr).mono ?_
  intro d hd ε hε N
  obtain ⟨N₀, hN₀⟩ := hd ε hε
  exact ⟨max N N₀, le_max_left _ _, hN₀ _ (le_max_right _ _)⟩

private lemma eventual_distance_bound_from_error {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) {r R E η : ℝ}
    (hr : 0 < r) (hR : r < R) (hη : 0 < η) :
    ∃ ε > 0, ∀ᶠ n : ℕ in atTop,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) →
      E / bParam (bhatt W) - η ≤ relativeDist n r := by
  let b := bParam (bhatt W)
  have hb : 0 < b := neg_pos.mpr (log2_neg_of_lt_one hW.1 hW.2)
  let ε := b * η / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventual_distance_error_exp W hW hr hR hε, eventually_ge_atTop (1 : ℕ)]
    with n hdist hn herror
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := (Real.rpow_le_rpow_left_iff one_lt_two).1 (hdist.trans herror)
  have h' := (mul_le_mul_left_of_neg (neg_neg_of_pos hnpos)).1 h
  change E / b - η ≤ relativeDist n r
  rw [sub_le_iff_le_add, div_le_iff₀ hb]
  change E - ε ≤ b * relativeDist n r + ε at h'
  linarith only [h', show 2 * ε = b * η by dsimp [ε]; ring]

private lemma admissible_minus_le_distance {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) {r R E : ℝ} (hr : 0 < r) (hR : r < R)
    (hE : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E - ε))) :
    E ≤ bParam (bhatt W) * delta_minus r := by
  have hb : 0 < bParam (bhatt W) := neg_pos.mpr (log2_neg_of_lt_one hW.1 hW.2)
  have hEδ : E / bParam (bhatt W) ≤ delta_minus r := by
    refine le_csSup (delta_minus_admissible_bdd hr) ?_
    intro η hη
    obtain ⟨ε, hε, hdist⟩ := eventual_distance_bound_from_error W hW hr hR hη (E := E)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hdist
    obtain ⟨M, hM⟩ := hE ε hε
    exact ⟨max N M, fun n hn => hN n ((le_max_left _ _).trans hn)
      (hM n ((le_max_right _ _).trans hn))⟩
  simpa only [mul_comm] using (div_le_iff₀ hb).1 hEδ

private lemma admissible_plus_le_distance {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) {r R E : ℝ} (hr : 0 < r) (hR : r < R)
    (hE : ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E - ε))) :
    E ≤ bParam (bhatt W) * delta_plus r := by
  have hb : 0 < bParam (bhatt W) := neg_pos.mpr (log2_neg_of_lt_one hW.1 hW.2)
  have hEδ : E / bParam (bhatt W) ≤ delta_plus r := by
    refine le_csSup (delta_plus_admissible_bdd hr) ?_
    intro η hη M
    obtain ⟨ε, hε, hdist⟩ := eventual_distance_bound_from_error W hW hr hR hη (E := E)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hdist
    obtain ⟨n, hn, herror⟩ := hE ε hε (max M N)
    exact ⟨n, (le_max_left _ _).trans hn, hN n ((le_max_right _ _).trans hn) herror⟩
  simpa only [mul_comm] using (div_le_iff₀ hb).1 hEδ

/-- Both error exponents are bounded by the corresponding distance at a smaller rate. -/
theorem error_exponents_le_distance_at_lower_rate {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    E_minus W R ≤ bParam (bhatt W) * delta_minus r ∧
    E_plus W R ≤ bParam (bhatt W) * delta_plus r := by
  have hb : 0 ≤ bParam (bhatt W) := (neg_pos.mpr (log2_neg_of_lt_one hW.1 hW.2)).le
  constructor
  · unfold E_minus reliabilityFunction
    by_cases hne : {E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
          (2 : ℝ) ^ (-(n : ℝ) * (E - ε))}.Nonempty
    · exact csSup_le hne fun _ hE => admissible_minus_le_distance W hW hr hR hE
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact mul_nonneg hb (le_csSup (delta_minus_admissible_bdd hr) (zero_mem_delta_minus r))
  · unfold E_plus
    by_cases hne : {E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
        dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
          (2 : ℝ) ^ (-(n : ℝ) * (E - ε))}.Nonempty
    · exact csSup_le hne fun _ hE => admissible_plus_le_distance W hW hr hR hE
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact mul_nonneg hb (le_csSup (delta_plus_admissible_bdd hr) (zero_mem_delta_plus r))

private lemma relativeDist_puncture {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {n m : ℕ} (hn : 0 < n) (hlo : (R / r) * (n : ℝ) ≤ m)
    (hhi : (m : ℝ) ≤ (R / r) * ((n : ℝ) + 1)) :
    (R / r) * relativeDist m r - (R / r - 1) - (R / r) / n ≤ relativeDist n R := by
  let a := R / r
  have ha : 1 < a := (one_lt_div hr).2 hR
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnm : n ≤ m := by
    have hc : (n : ℝ) ≤ m := by nlinarith [hlo]
    exact_mod_cast hc
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr (hn.trans_le hnm)
  have hrate : (n : ℝ) * R ≤ (m : ℝ) * r := by
    have hh := mul_le_mul_of_nonneg_right hlo hr.le
    rw [mul_right_comm, div_mul_cancel₀ _ hr.ne'] at hh
    simpa [mul_comm] using hh
  have hK :
      Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) ≤ Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * r)) :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) hrate)
  have hp := Dn_puncturing hnm (rate_count_two hn (hr.trans hR)) hK
  have hp' : (Dn m (Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * r))) : ℝ) ≤
      (Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) + ((m : ℝ) - n) := by
    simpa only [Nat.cast_add, Nat.cast_sub hnm] using (Nat.cast_le.mpr hp :
      (Dn m (Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * r))) : ℝ) ≤
        ((Dn n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) + (m - n) : ℕ) : ℝ))
  have hval (k : ℕ) (s : ℝ) (hk : 0 < (k : ℝ)) :
      relativeDist k s * (k : ℝ) = (Dn k (Nat.ceil ((2 : ℝ) ^ ((k : ℝ) * s))) : ℝ) :=
    div_mul_cancel₀ _ hk.ne'
  rw [← hval m r hmpos, ← hval n R hnpos] at hp'
  have hnonneg : 0 ≤ ((m : ℝ) - a * (n : ℝ)) * relativeDist m r :=
    mul_nonneg (sub_nonneg.mpr hlo) (relativeDist_nonneg m r)
  have hcancel : a / (n : ℝ) * (n : ℝ) = a := div_mul_cancel₀ _ hnpos.ne'
  change a * relativeDist m r - (a - 1) - a / (n : ℝ) ≤ relativeDist n R
  apply (mul_le_mul_iff_of_pos_right hnpos).1
  rw [sub_mul, sub_mul, hcancel]
  nlinarith only [hp', hnonneg, hhi]

private lemma ceiling_puncture_ratio {a : ℝ} (ha : 1 < a) (n : ℕ) :
    a * (n : ℝ) ≤ (Nat.ceil (a * (n : ℝ)) : ℝ) ∧
      (Nat.ceil (a * (n : ℝ)) : ℝ) ≤ a * ((n : ℝ) + 1) := by
  have hnonneg : 0 ≤ a * (n : ℝ) := mul_nonneg (zero_lt_one.trans ha).le (Nat.cast_nonneg n)
  exact ⟨Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one hnonneg]⟩

private lemma floor_puncture_ratio {a : ℝ} (ha : 0 < a) (m : ℕ) :
    a * (Nat.floor ((m : ℝ) / a) : ℝ) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ a * ((Nat.floor ((m : ℝ) / a) : ℝ) + 1) := by
  have hnonneg : 0 ≤ (m : ℝ) / a := div_nonneg (Nat.cast_nonneg m) ha.le
  exact ⟨by simpa [mul_comm] using (le_div_iff₀ ha).1 (Nat.floor_le hnonneg),
    by simpa [mul_comm] using ((div_lt_iff₀ ha).1 (Nat.lt_floor_add_one _)).le⟩

private lemma puncture_rounding_loss {n : ℕ} (hn : 0 < n) {a ε : ℝ} (hε : 0 < ε)
    (hN : Nat.ceil (2 * a / ε) ≤ n) : a / (n : ℝ) ≤ ε / 2 := by
  have hh : 2 * a / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
  have hh' := (div_le_iff₀ hε).1 hh
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).2
  linarith only [hh']

/-- Puncturing controls the change of each asymptotic relative distance under an
increase in rate, with the ceiling and floor choices for the two conventions. -/
theorem delta_rate_comparison {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    (R / r) * delta_minus r - (R / r - 1) ≤ delta_minus R ∧
    (R / r) * delta_plus r - (R / r - 1) ≤ delta_plus R := by
  let a := R / r
  have ha : 0 < a := div_pos (hr.trans hR) hr
  have ha1 : 1 < a := (one_lt_div hr).2 hR
  have hRm : 0 < R := hr.trans hR
  have hm_bound (δ : ℝ) (hd : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, δ - ε ≤ relativeDist n r) :
      a * δ - (a - 1) ≤ delta_minus R := by
    refine le_csSup (delta_minus_admissible_bdd hRm) ?_
    intro ε hε
    obtain ⟨N, hN⟩ := hd (ε / (2 * a)) (by positivity)
    refine ⟨max N (max 1 (Nat.ceil (2 * a / ε))), fun n hn => ?_⟩
    let m := Nat.ceil (a * (n : ℝ))
    have hnr : 0 < n := by omega
    obtain ⟨hlo, hhi⟩ := ceiling_puncture_ratio ha1 n
    have hnmR : (n : ℝ) ≤ m := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hnm : n ≤ m := by exact_mod_cast hnmR
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hrnd : Nat.ceil (2 * a / ε) ≤ n := ((le_max_right 1 _).trans (le_max_right N _)).trans hn
    have hdist := hN m (hnN.trans hnm)
    have hp : a * relativeDist m r - (a - 1) - a / (n : ℝ) ≤ relativeDist n R :=
      relativeDist_puncture hr hR hnr hlo hhi
    have he := puncture_rounding_loss hnr hε hrnd
    have hc : a * (ε / (2 * a)) = ε / 2 := by field_simp [ha.ne']
    change a * δ - (a - 1) - ε ≤ relativeDist n R
    nlinarith only [hp, he, mul_le_mul_of_nonneg_left hdist ha.le, hc]
  have hp_bound (δ : ℝ) (hd : ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, δ - ε ≤ relativeDist n r) :
      a * δ - (a - 1) ≤ delta_plus R := by
    refine le_csSup (delta_plus_admissible_bdd hRm) ?_
    intro ε hε N
    let L := max N (max 1 (Nat.ceil (2 * a / ε)))
    obtain ⟨m, hm, hdist⟩ := hd (ε / (2 * a)) (by positivity) (Nat.ceil (a * (L : ℝ)))
    let n := Nat.floor ((m : ℝ) / a)
    have hLm : a * (L : ℝ) ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
    have hLn : L ≤ n := Nat.le_floor ((le_div_iff₀ ha).2 (by simpa [mul_comm] using hLm))
    have hnr : 0 < n := (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)).trans_le
      ((le_max_right N _).trans hLn)
    obtain ⟨hlo, hhi⟩ := floor_puncture_ratio ha m
    have hp : a * relativeDist m r - (a - 1) - a / (n : ℝ) ≤ relativeDist n R :=
      relativeDist_puncture hr hR hnr hlo hhi
    have hrnd : Nat.ceil (2 * a / ε) ≤ n := ((le_max_right 1 _).trans (le_max_right N _)).trans hLn
    have he := puncture_rounding_loss hnr hε hrnd
    have hc : a * (ε / (2 * a)) = ε / 2 := by field_simp [ha.ne']
    refine ⟨n, (le_max_left _ _).trans hLn, ?_⟩
    change a * δ - (a - 1) - ε ≤ relativeDist n R
    nlinarith only [hp, he, mul_le_mul_of_nonneg_left hdist ha.le, hc]
  have hδm : delta_minus r ≤ (delta_minus R + (a - 1)) / a := by
    refine csSup_le ⟨0, zero_mem_delta_minus r⟩ ?_
    intro δ hδ
    rw [le_div_iff₀ ha]
    linarith [hm_bound δ hδ]
  have hδp : delta_plus r ≤ (delta_plus R + (a - 1)) / a := by
    refine csSup_le ⟨0, zero_mem_delta_plus r⟩ ?_
    intro δ hδ
    rw [le_div_iff₀ ha]
    linarith [hp_bound δ hδ]
  constructor <;> change a * _ - (a - 1) ≤ _
  · linarith [(le_div_iff₀ ha).1 hδm]
  · linarith [(le_div_iff₀ ha).1 hδp]

private lemma exponent_le_distance_from_left {E b R : ℝ} (hb : 0 ≤ b) (hR : 0 < R)
    (dist : ℝ → ℝ) (hE : ∀ r, 0 < r → r < R → E ≤ b * dist r)
    (hcomp : ∀ r, 0 < r → r < R → (R / r) * dist r - (R / r - 1) ≤ dist R) :
    E ≤ b * dist R := by
  let f : ℝ → ℝ := fun r => b * (1 + (dist R - 1) * r / R)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hval : f R = b * dist R := by
    dsimp [f]
    field_simp [hR.ne'] <;> ring
  have hl : Tendsto f (𝓝[<] R) (𝓝 (b * dist R)) := by
    rw [← hval]
    exact hc.continuousAt.continuousWithinAt
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hR)]
    with r hrR hr
  have hr' : 0 < r := hr
  have hq : 0 < R / r := div_pos hR hr'
  have h := hcomp r hr' hrR
  have hδ : dist r ≤ (dist R + (R / r - 1)) / (R / r) := by
    rw [le_div_iff₀ hq, mul_comm]
    linarith
  have hre : (dist R + (R / r - 1)) / (R / r) = 1 + (dist R - 1) * r / R := by
    field_simp [hR.ne', hr'.ne'] <;> ring
  rw [hre] at hδ
  exact (hE r hr' hrR).trans (mul_le_mul_of_nonneg_left hδ hb)

/-- Proposition 3, upper half, with the same rate on both sides. -/
theorem distSandwichUpper_of_overlap {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) : DistSandwichUpperInput W := by
  have hb : 0 ≤ bParam (bhatt W) := (neg_pos.mpr (log2_neg_of_lt_one hW.1 hW.2)).le
  constructor
  · intro R hR _
    exact exponent_le_distance_from_left hb hR delta_minus
      (fun _ hr hrR => (error_exponents_le_distance_at_lower_rate W hW hr hrR).1)
      (fun _ hr hrR => (delta_rate_comparison hr hrR).1)
  · intro R hR _
    exact exponent_le_distance_from_left hb hR delta_plus
      (fun _ hr hrR => (error_exponents_le_distance_at_lower_rate W hW hr hrR).2)
      (fun _ hr hrR => (delta_rate_comparison hr hrR).2)

/-- Proposition 3 in both limit conventions. The finite distance converse also
bounds the admissible error exponents used in the lower half. -/
theorem distSandwich_of_overlap {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W)
    {R : ℝ} (hR : 0 < R) (hRC : R < W.capacity) :
    (bParam (bhatt W) * delta_minus R - R ≤ E_minus W R ∧
      E_minus W R ≤ bParam (bhatt W) * delta_minus R) ∧
    (bParam (bhatt W) * delta_plus R - R ≤ E_plus W R ∧
      E_plus W R ≤ bParam (bhatt W) * delta_plus R) := by
  have hr : 0 < R / 2 := by positivity
  have hhalf : R / 2 < R := by linarith
  have hbm : BddAbove {E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E - ε))} :=
    ⟨_, fun _ hE => admissible_minus_le_distance W hW hr hhalf hE⟩
  have hbp : BddAbove {E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E - ε))} :=
    ⟨_, fun _ hE => admissible_plus_le_distance W hW hr hhalf hE⟩
  obtain ⟨hm, hp⟩ := prop3_dist_sandwich_lower W hW hR hbm hbp
  let hUpper := distSandwichUpper_of_overlap W hW
  exact ⟨⟨hm, hUpper.E_minus_le_b_delta R hR hRC⟩, ⟨hp, hUpper.E_plus_le_b_delta R hR hRC⟩⟩

/-- The classical Gilbert–Varshamov lower bound holds in both limit conventions. -/
theorem gv_le_both_distances {R : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1) :
    dGV R ≤ delta_minus R ∧ delta_minus R ≤ delta_plus R := by
  constructor
  · refine le_csSup (delta_minus_admissible_bdd hR₀) ?_
    intro ε hε
    exact ⟨1, fun n hn => (sub_le_self _ hε.le).trans
      (gv_binary_distance hR₀ hR₁ (show 0 < n by omega))⟩
  · unfold delta_minus delta_plus
    refine csSup_le_csSup (delta_plus_admissible_bdd hR₀)
      ⟨0, zero_mem_delta_minus R⟩ ?_
    intro d hd ε hε N
    obtain ⟨M, hM⟩ := hd ε hε
    exact ⟨max M N, le_max_right _ _, hM _ (le_max_left _ _)⟩

private lemma sSup_eventual_eq_liminf (f : ℕ → ℝ)
    (hLo : IsBoundedUnder (· ≥ ·) atTop f) (hHi : IsBoundedUnder (· ≤ ·) atTop f) :
    sSup {a : ℝ | ∀ ε > 0, ∀ᶠ n in atTop, a - ε ≤ f n} = liminf f atTop := by
  suffices h : {a : ℝ | ∀ ε > 0, ∀ᶠ n in atTop, a - ε ≤ f n} = Iic (liminf f atTop) by
    rw [h, csSup_Iic]
  ext a
  change (∀ ε > 0, ∀ᶠ n in atTop, a - ε ≤ f n) ↔ a ≤ liminf f atTop
  rw [le_liminf_iff' hHi.isCoboundedUnder_ge hLo]
  exact ⟨fun h y hy => by simpa only [sub_sub_cancel] using h (a - y) (sub_pos.mpr hy),
    fun h ε hε => h _ (sub_lt_self _ hε)⟩

private lemma sSup_frequent_eq_limsup (f : ℕ → ℝ)
    (hLo : IsBoundedUnder (· ≥ ·) atTop f) (hHi : IsBoundedUnder (· ≤ ·) atTop f) :
    sSup {a : ℝ | ∀ ε > 0, ∃ᶠ n in atTop, a - ε ≤ f n} = limsup f atTop := by
  suffices h : {a : ℝ | ∀ ε > 0, ∃ᶠ n in atTop, a - ε ≤ f n} = Iic (limsup f atTop) by
    rw [h, csSup_Iic]
  ext a
  change (∀ ε > 0, ∃ᶠ n in atTop, a - ε ≤ f n) ↔ a ≤ limsup f atTop
  rw [le_limsup_iff' hLo.isCoboundedUnder_le hHi]
  exact ⟨fun h y hy => by simpa only [sub_sub_cancel] using h (a - y) (sub_pos.mpr hy),
    fun h ε hε => h _ (sub_lt_self _ hε)⟩

/-- The two distance definitions equal the printed normalized distance limits. -/
theorem distance_limit_formulas {R : ℝ} (hR : 0 < R) :
    delta_minus R = liminf (fun n => relativeDist n R) atTop ∧
    delta_plus R = limsup (fun n => relativeDist n R) atTop := by
  let f (n : ℕ) := relativeDist n R
  have hLo : IsBoundedUnder (· ≥ ·) atTop f :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => relativeDist_nonneg n R)
  have hHi : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (eventually_gt_atTop 0 |>.mono fun _ hn => relativeDist_le_one hn hR)
  exact ⟨by simpa only [delta_minus, f, relativeDist, eventually_atTop] using
      sSup_eventual_eq_liminf f hLo hHi,
    by simpa only [delta_plus, f, relativeDist, frequently_atTop] using sSup_frequent_eq_limsup f hLo hHi⟩

private lemma error_le_rpow_iff {p n a : ℝ} (hp : 0 < p) (hn : 0 < n) :
    p ≤ (2 : ℝ) ^ (-n * a) ↔ a ≤ -log2 p / n := by
  constructor
  · intro h
    have ht := log2_le_log2 hp h
    rw [log2_two_rpow] at ht
    exact (le_div_iff₀ hn).2 (by nlinarith only [ht])
  · intro h
    have ht := (le_div_iff₀ hn).1 h
    calc
      p = (2 : ℝ) ^ log2 p := (two_rpow_log2 hp).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith only [ht])

/-- The two reliability definitions equal the printed log-error limits on overlapping rows. -/
theorem reliability_limit_formulas {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) {R : ℝ} (hR : 0 < R) :
    let p (n : ℕ) := dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)))
    let f (n : ℕ) := -log2 (p n) / (n : ℝ)
    E_minus W R = liminf f atTop ∧ E_plus W R = limsup f atTop := by
  intro p f
  let b := bParam (bhatt W)
  have hb : 0 ≤ b := (neg_pos.mpr (log2_neg_of_lt_one hW.1 hW.2)).le
  have hhalf : 0 < R / 2 := by positivity
  have hhalfR : R / 2 < R := by linarith
  have hrates := eventual_distance_error_exp W hW hhalf hhalfR (show 0 < (1 : ℝ) by norm_num)
  have hBounds : ∀ᶠ n : ℕ in atTop, 0 < p n ∧ -R ≤ f n ∧ f n ≤ b + 1 := by
    filter_upwards [hrates, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hbelow : (2 : ℝ) ^ (-(n : ℝ) * (b + 1)) ≤ p n := by
      refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans hn
      have hdist := mul_le_mul_of_nonneg_left (relativeDist_le_one hn0 hhalf) hb
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add_right hdist 1) hnpos.le]
    have hpos : 0 < p n := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hbelow
    have habove : p n ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
      let M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
      have hM : 2 ≤ M := rate_count_two hn0 hR
      let enc : Fin M → Fin n → Bool := fun _ _ => false
      have hu := dmcMinError_le_pairwise_union W hM enc
      have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((n : ℝ) * R))
      calc
        p n ≤ ((M - 1 : ℕ) : ℝ) * bhatt W ^ codeMinDist enc := hu
        _ ≤ ((M - 1 : ℕ) : ℝ) :=
          mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hW.1.le hW.2.le)
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
          rw [Nat.cast_sub (show 1 ≤ M by omega), Nat.cast_one]
          dsimp [M]
          linarith
    refine ⟨hpos, ?_, ?_⟩
    · apply (error_le_rpow_iff hpos hnpos).1
      rw [show -(n : ℝ) * -R = (n : ℝ) * R by ring]
      exact habove
    · have hlog := log2_le_log2 (Real.rpow_pos_of_pos zero_lt_two _) hbelow
      rw [log2_two_rpow] at hlog
      exact (div_le_iff₀ hnpos).2 (by nlinarith only [hlog])
  have hequiv (a : ℝ) : ∀ᶠ n : ℕ in atTop, p n ≤ (2 : ℝ) ^ (-(n : ℝ) * a) ↔ a ≤ f n := by
    filter_upwards [hBounds, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    exact error_le_rpow_iff hn.1 (Nat.cast_pos.mpr hn0)
  have hLo : IsBoundedUnder (· ≥ ·) atTop f :=
    isBoundedUnder_of_eventually_ge (hBounds.mono fun _ h => h.2.1)
  have hHi : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (hBounds.mono fun _ h => h.2.2)
  constructor
  · unfold E_minus reliabilityFunction
    rw [← sSup_eventual_eq_liminf f hLo hHi]
    congr 1
    ext a
    simp only [Set.mem_setOf_eq, ← eventually_atTop]
    exact forall_congr' fun ε => forall_congr' fun _ => eventually_congr (hequiv (a - ε))
  · unfold E_plus
    rw [← sSup_frequent_eq_limsup f hLo hHi]
    congr 1
    ext a
    simp only [Set.mem_setOf_eq, ← frequently_atTop]
    exact forall_congr' fun ε => forall_congr' fun _ => frequently_congr (hequiv (a - ε))

run_cmd do
  for result in #[``minError_ge_distance_power, ``error_exponents_le_distance_at_lower_rate,
    ``delta_rate_comparison, ``distSandwichUpper_of_overlap, ``distSandwich_of_overlap,
    ``gv_le_both_distances, ``distance_limit_formulas, ``reliability_limit_formulas] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
