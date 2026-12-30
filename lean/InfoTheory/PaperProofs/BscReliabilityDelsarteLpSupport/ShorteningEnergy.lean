import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ShorteningTuran
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BinomialEntropyBounds
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EnergyExponentBounds
import Lean.Util.CollectAxioms

/-! # Bhattacharyya energy from the finite shortening–Turán inequality -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset Filter Set
open scoped Topology

private theorem weighted_pairCount_le {n M d : ℕ} {z : ℝ} (hz : 0 ≤ z) (hM : 0 < M)
    (C : Codebook n M) :
    ∑ i ∈ range d, (pairCount C i : ℝ) * z ^ i ≤ (M : ℝ) * Sz z C := by
  classical
  let P := (univ : Finset (Fin M × Fin M)).filter (fun p => p.1 < p.2)
  let distance (p : Fin M × Fin M) := hammingDist (C p.1) (C p.2)
  have hFiber (i : ℕ) :
      (pairCount C i : ℝ) * z ^ i = ∑ p ∈ P.filter (fun p => distance p = i), z ^ i := by
    rw [sum_const, nsmul_eq_mul]
    congr 2
    unfold pairCount P distance
    rw [filter_filter]
  calc
    _ = ∑ p ∈ P.filter (fun p => distance p ∈ range d), z ^ distance p := by
      simp_rw [hFiber]
      exact sum_fiberwise_eq_sum_filter' P (range d) distance (fun i => z ^ i)
    _ ≤ ∑ p ∈ P, z ^ distance p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => pow_nonneg hz _)
    _ = _ := by
      unfold Sz P distance
      have hM' : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
      field_simp [hM']

private theorem shortening_weight_le {n m i : ℕ} {z δ : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hm0 : 0 < m) (hmn : m ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hi : (i : ℝ) < δ * (m : ℝ)) :
    let θ : ℝ := (m : ℝ) / (n : ℝ)
    (Nat.choose (n - i) (n - m) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * phiTheta z θ (xiMax θ δ z)) * z ^ i := by
  intro θ
  have hn : 0 < n := hm0.trans_le hmn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hθ0 : 0 < θ := div_pos hm' hn'
  have hθ1 : θ ≤ 1 := (div_le_one hn').mpr (Nat.cast_le.mpr hmn)
  let x : ℝ := (i : ℝ) / (n : ℝ)
  have hix : x < θ * δ := by
    dsimp [x, θ]
    rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hn']
    linarith
  have him : i < m := by
    exact_mod_cast hi.trans_le (mul_le_of_le_one_left hm'.le (by linarith : δ ≤ 1))
  have hin : i < n := him.trans_le hmn
  have hSub : n - m ≤ n - i := Nat.sub_le_sub_left him.le n
  have hChoose : 0 < (Nat.choose (n - i) (n - m) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hSub)
  have hEnt := log2_choose_upper (Nat.sub_pos_of_lt hin) hSub
  rw [Nat.cast_sub hin.le, Nat.cast_sub hmn] at hEnt
  have hLemma := (psi_maximizer hz0 hz1 hθ0 hθ1 hδ0 hδ1).2.1 x
    ⟨div_nonneg (Nat.cast_nonneg _) hn'.le, hix.le⟩
  have hxCast : (n : ℝ) * x = i := by dsimp [x]; field_simp
  have hNormalize : (1 - θ) / (1 - x) = ((n : ℝ) - m) / ((n : ℝ) - i) := by
    dsimp [θ, x]
    have hni : (i : ℝ) < n := Nat.cast_lt.mpr hin
    field_simp [hn'.ne', sub_ne_zero.mpr hni.ne', (show 1 - (i : ℝ) / n ≠ 0 by
      exact sub_ne_zero.mpr ((div_lt_one hn').mpr hni).ne')]
  have hφ : (n : ℝ) * phiTheta z θ x =
      -(i : ℝ) * log2 z + ((n : ℝ) - i) *
        h2 (((n : ℝ) - m) / ((n : ℝ) - i)) := by
    unfold phiTheta bParam
    rw [hNormalize]
    linear_combination (-log2 z - h2 (((n : ℝ) - m) / ((n : ℝ) - i))) * hxCast
  have hPow : 0 < (2 : ℝ) ^ ((n : ℝ) * phiTheta z θ (xiMax θ δ z)) := by positivity
  have hZ : 0 < z ^ i := pow_pos hz0 _
  by_contra! h
  have hLogs := log2_lt_log2 (mul_pos hPow hZ) h
  rw [log2_mul hPow.ne' hZ.ne', log2_rpow (by norm_num), log2_two, mul_one, log2_pow] at hLogs
  nlinarith only [hLogs, hEnt, hφ, mul_le_mul_of_nonneg_left hLemma hn'.le]

/-- The finite weighted spectral inequality yields an energy lower bound at any
shortening length for which the leading Turán term dominates the linear term. -/
theorem shortening_SzStar_lower {n M m : ℕ} {z δ : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hm0 : 0 < m) (hmn : m ≤ n) (hM : 0 < M)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let d := ⌈δ * (m : ℝ)⌉₊
    let θ : ℝ := (m : ℝ) / (n : ℝ)
    let K := (2 : ℝ) ^ (n - m) * (A2 m d : ℝ)
    2 * K ≤ (M : ℝ) →
    (Nat.choose n m : ℝ) * (M : ℝ) /
      (4 * K * (2 : ℝ) ^ ((n : ℝ) * phiTheta z θ (xiMax θ δ z))) ≤ SzStar z n M := by
  intro d θ K hGap
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hd : 1 ≤ d := Nat.ceil_pos.mpr (mul_pos hδ0 hm')
  have hdm : d ≤ m := Nat.ceil_le.mpr (mul_le_of_le_one_left hm'.le (by linarith : δ ≤ 1))
  have hK : 0 < K := mul_pos (by positivity)
    (Nat.cast_pos.mpr (Nat.succ_le_iff.mp (one_le_A2 m d hd)))
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  let B := (2 : ℝ) ^ ((n : ℝ) * phiTheta z θ (xiMax θ δ z))
  have hB : 0 < B := by dsimp [B]; positivity
  have hCodes : (Set.range (fun C : Codebook n M => Sz z C)).Nonempty :=
    ⟨_, ⟨fun _ _ => false, rfl⟩⟩
  unfold SzStar
  apply le_csInf hCodes
  rintro _ ⟨C, rfl⟩
  have hFin := shortening_turan_finite C hd hdm hmn
  have hDen : (2 : ℝ) ^ (n - m + 1) * (A2 m d : ℝ) = 2 * K := by
    unfold K
    rw [pow_succ]
    ring
  rw [hDen] at hFin
  change (Nat.choose n m : ℝ) * ((M : ℝ) ^ 2 / (2 * K) - (M : ℝ) / 2) ≤ _ at hFin
  have hScaled : (M : ℝ) ^ 2 / (4 * K) ≤ (M : ℝ) ^ 2 / (2 * K) - (M : ℝ) / 2 := by
    rw [le_sub_iff_add_le, show (M : ℝ) ^ 2 / (2 * K) = 2 * ((M : ℝ) ^ 2 / (4 * K)) by ring]
    have h := (le_div_iff₀ (show 0 < 4 * K by positivity)).mpr
      (show (M : ℝ) / 2 * (4 * K) ≤ (M : ℝ) ^ 2 by nlinarith [mul_le_mul_of_nonneg_left hGap hM'.le])
    linarith
  have hUpper :
      ∑ i ∈ range d, (pairCount C i : ℝ) * (Nat.choose (n - i) (n - m) : ℝ) ≤
        B * ((M : ℝ) * Sz z C) := by
    calc
      _ ≤ ∑ i ∈ range d, (pairCount C i : ℝ) * (B * z ^ i) := by
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hiCast : (i : ℝ) < δ * (m : ℝ) := Nat.lt_ceil.mp (mem_range.mp hi)
        exact shortening_weight_le hz0 hz1 hm0 hmn hδ0 hδ1 hiCast
      _ = B * ∑ i ∈ range d, (pairCount C i : ℝ) * z ^ i := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_pairCount_le hz0.le hM C) hB.le
  have hMain := (mul_le_mul_of_nonneg_left hScaled (Nat.cast_nonneg (Nat.choose n m))).trans
    (hFin.trans hUpper)
  apply (div_le_iff₀ (show 0 < 4 * K * B by positivity)).mpr
  have hCancel := mul_le_mul_of_nonneg_left hMain (show 0 ≤ 4 * K by positivity)
  have hMul : 4 * K * ((Nat.choose n m : ℝ) * ((M : ℝ) ^ 2 / (4 * K))) =
      (M : ℝ) * ((Nat.choose n m : ℝ) * (M : ℝ)) := by
    field_simp [hK.ne']
  rw [hMul] at hCancel
  apply (mul_le_mul_iff_of_pos_left hM').mp
  convert hCancel using 1 <;> ring

private theorem A2_le_two_pow {m d : ℕ} (hd : 1 ≤ d) : A2 m d ≤ 2 ^ m := by
  have hNonempty : { M : ℕ | ∃ C : Codebook m M,
      ∀ i j : Fin M, i ≠ j → d ≤ hammingDist (C i) (C j) }.Nonempty :=
    ⟨1, fun _ _ => false, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  unfold A2
  exact csSup_le hNonempty (A2_two_pow_upper m d hd)

private theorem continuousAt_psi_theta {z θ δ u R : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hz0 : 0 < z) (hz1 : z < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ContinuousAt (fun x => Psi z x δ u R) θ := by
  have hXi := (psi_maximizer hz0 hz1 hθ hθ1 hδ0 hδ1).1.2
  have hNonzero : 1 - xiMax θ δ z ≠ 0 := by
    have hBound := mul_le_mul_of_nonneg_right hθ1 hδ0.le
    linarith
  have hMax : Continuous (fun x => xiMax x δ z) := by
    unfold xiMax
    fun_prop
  have hRatio : ContinuousAt (fun x => (1 - x) / (1 - xiMax x δ z)) θ :=
    (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub hMax.continuousAt) hNonzero
  have hWeighted : ContinuousAt (fun x => (1 - xiMax x δ z) * h2 ((1 - x) / (1 - xiMax x δ z))) θ :=
    (continuousAt_const.sub hMax.continuousAt).mul (continuous_h2.continuousAt.comp hRatio)
  have hLinear : ContinuousAt (fun x => bParam z * xiMax x δ z) θ :=
    continuousAt_const.mul hMax.continuousAt
  have hRate : ContinuousAt (fun x : ℝ => x * u) θ := continuousAt_id.mul_const u
  unfold Psi phiTheta
  exact (((((hLinear.add hWeighted).sub continuous_h2.continuousAt).add continuousAt_const).sub
    continuousAt_id).add hRate).sub continuousAt_const

private theorem tendsto_shortening_penalty :
    Tendsto (fun n : ℕ => (log2 ((n : ℝ) + 1) + 2) / (n : ℝ)) atTop (𝓝 0) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSucc := tendsto_atTop_add_const_right atTop (1 : ℝ) hNat
  have hLog := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hSucc).div_const
    (Real.log 2)
  have h := hLog.add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  simpa only [Function.comp_apply, pow_one, one_mul, add_neg_cancel_right, zero_div,
    add_zero, log2, div_right_comm, add_div] using h

/-- The finite shortening bound in normalized log form, at the exact ceiling
code size and ceiling minimum distance. -/
private theorem normalized_shortening_bound {n m : ℕ} {z R δ v : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hR : 0 < R) (hm0 : 0 < m) (hmn : m ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hA : (1 / (m : ℝ)) * log2 (A2 m ⌈δ * (m : ℝ)⌉₊ : ℝ) ≤ v)
    (hGap : 1 - (m : ℝ) / n + ((m : ℝ) / n) * v + 1 / (n : ℝ) ≤ R) :
    -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R)) ≤
      Psi z ((m : ℝ) / n) δ v R + (log2 ((n : ℝ) + 1) + 2) / (n : ℝ) := by
  let a := (m : ℝ) / n
  let d := ⌈δ * (m : ℝ)⌉₊
  let M : ℝ := Mn n R
  let K := (2 : ℝ) ^ (n - m) * (A2 m d : ℝ)
  let B := (2 : ℝ) ^ ((n : ℝ) * phiTheta z a (xiMax a δ z))
  have hn := hm0.trans_le hmn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hd : 1 ≤ d := Nat.ceil_pos.mpr (mul_pos hδ0 hm')
  have hM2 := Mn_ge_two hn hR
  have hM : 0 < M := Nat.cast_pos.mpr (by omega : 0 < Mn n R)
  have hA0 : (0 : ℝ) < A2 m d := Nat.cast_pos.mpr (Nat.succ_le_iff.mp (one_le_A2 m d hd))
  have hK : 0 < K := mul_pos (by positivity) hA0
  have hB : 0 < B := by dsimp [B]; positivity
  have hLogA : log2 (A2 m d : ℝ) ≤ (m : ℝ) * v := by
    change (1 / (m : ℝ)) * log2 (A2 m d : ℝ) ≤ v at hA
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hm', mul_comm v] at hA
    exact hA
  have hna : (n : ℝ) * a = m := by unfold a; field_simp
  have hLogK : log2 K ≤ (n : ℝ) * (1 - a + a * v) := by
    dsimp only [K]
    rw [log2_mul (by positivity) hA0.ne', log2_pow, log2_two, mul_one, Nat.cast_sub hmn]
    nlinarith only [hLogA, hna, congrArg (fun x : ℝ => x * v) hna]
  have hLogM := (log2_Mn_bounds n hR.le).1
  have hMGap : 2 * K ≤ M := by
    by_contra! h
    have hContradiction := log2_lt_log2 hM h
    rw [log2_mul (by norm_num) hK.ne', log2_two] at hContradiction
    change 1 - a + a * v + 1 / (n : ℝ) ≤ R at hGap
    have h := mul_le_mul_of_nonneg_left hGap hn'.le
    have hnInv : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
    nlinarith only [h, hLogK, hLogM, hContradiction, hnInv]
  have hFinite := shortening_SzStar_lower hz0 hz1 hm0 hmn (by omega : 0 < Mn n R) hδ0 hδ1 hMGap
  change (Nat.choose n m : ℝ) * M / (4 * K * B) ≤ SzStar z n (Mn n R) at hFinite
  have hChoice := log2_choose_lower hn hmn
  have hChoose0 : (0 : ℝ) < n.choose m := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have hLog := log2_le_log2 (div_pos (mul_pos hChoose0 hM) (by positivity)) hFinite
  have hFour : log2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log2_pow, log2_two]
    norm_num
  rw [log2_div (mul_pos hChoose0 hM).ne' (by positivity), log2_mul hChoose0.ne' hM.ne',
    log2_mul (by positivity) hB.ne', log2_mul (by norm_num) hK.ne', hFour] at hLog
  dsimp only [B] at hLog
  rw [log2_rpow (by norm_num), log2_two, mul_one] at hLog
  change -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R)) ≤
    Psi z a δ v R + (log2 ((n : ℝ) + 1) + 2) / (n : ℝ)
  rw [show -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R)) =
    -log2 (SzStar z n (Mn n R)) / (n : ℝ) by ring, div_le_iff₀ hn']
  unfold Psi
  field_simp [hn'.ne']
  nlinarith only [hLog, hChoice, hLogM, hLogK]

/-- Both optimal energy exponents obey the shortening bound with any valid
asymptotic rate–distance upper bound at the chosen distance. -/
theorem shortening_turan_asymptotic {z θ δ R u : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hR : 0 < R)
    (hRate : limsup (fun m : ℕ =>
      (1 / (m : ℝ)) * log2 (A2 m ⌈δ * (m : ℝ)⌉₊ : ℝ)) atTop ≤ u)
    (hAdmissible : θ * (1 - u) > 1 - R) :
    F_minus z R ≤ Psi z θ δ u R ∧ F_plus z R ≤ Psi z θ δ u R := by
  let f (n : ℕ) := -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R))
  let q (m : ℕ) := (1 / (m : ℝ)) * log2 (A2 m ⌈δ * (m : ℝ)⌉₊ : ℝ)
  have hFBounds := (eventually_gt_atTop (0 : ℕ)).mono fun _ hn =>
    normalized_SzStar_bounds hz0 hz1.le hR hn
  have hUpper : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (hFBounds.mono fun _ h => h.2)
  have hLower : IsBoundedUnder (· ≥ ·) atTop f :=
    isBoundedUnder_of_eventually_ge (hFBounds.mono fun _ h => h.1)
  have hqUpper : IsBoundedUnder (· ≤ ·) atTop q := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    let d := ⌈δ * (m : ℝ)⌉₊
    have hd : 1 ≤ d := Nat.ceil_pos.mpr (mul_pos hδ0 hm')
    have hA0 : (0 : ℝ) < A2 m d := Nat.cast_pos.mpr (Nat.succ_le_iff.mp (one_le_A2 m d hd))
    have hA : (A2 m d : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast A2_le_two_pow hd
    have hLog := log2_le_log2 hA0 hA
    rw [log2_pow, log2_two, mul_one] at hLog
    change (1 / (m : ℝ)) * log2 (A2 m d : ℝ) ≤ 1
    rw [one_div, inv_mul_eq_div, div_le_one hm']
    exact hLog
  have hLimit : F_plus z R ≤ Psi z θ δ u R := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    let ε := min ((R - (1 - θ + θ * u)) / 2) ((t - Psi z θ δ u R) / 2)
    have hε : 0 < ε := lt_min (by linarith [hAdmissible]) (by linarith)
    have hεL : ε ≤ (R - (1 - θ + θ * u)) / 2 := min_le_left _ _
    have hεR : ε ≤ (t - Psi z θ δ u R) / 2 := min_le_right _ _
    let v := u + ε
    have huv : u < v := by dsimp [v]; linarith
    have hεθ : θ * ε ≤ ε := mul_le_of_le_one_left hε.le hθ1
    have hGap : 1 - θ + θ * v < R := by
      dsimp [v]
      nlinarith only [hεθ, hεL, hAdmissible]
    have hPsi : Psi z θ δ v R < t := by
      have hDifference : Psi z θ δ v R = Psi z θ δ u R + θ * ε := by
        unfold Psi v
        ring
      rw [hDifference]
      linarith only [hεθ, hεR, ht]
    let m (n : ℕ) := ⌊θ * (n : ℝ)⌋₊
    let a (n : ℕ) := (m n : ℝ) / (n : ℝ)
    have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hm := tendsto_nat_floor_mul_atTop θ hθ0
    have ha : Tendsto a atTop (𝓝 θ) := (tendsto_nat_floor_mul_div_atTop hθ0.le).comp hNat
    have hMargin : Tendsto (fun n : ℕ => 1 - a n + a n * v + 1 / (n : ℝ))
        atTop (𝓝 (1 - θ + θ * v)) := by
      simpa only [add_zero] using ((tendsto_const_nhds.sub ha).add
        (ha.mul_const v)).add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    have hPsiLimit : Tendsto (fun n : ℕ => Psi z (a n) δ v R +
        (log2 ((n : ℝ) + 1) + 2) / (n : ℝ)) atTop (𝓝 (Psi z θ δ v R)) := by
      have h := (continuousAt_psi_theta hθ0 hθ1 hz0 hz1 hδ0 hδ1 (u := v) (R := R)).tendsto.comp ha
      simpa only [Function.comp_apply, add_zero] using h.add tendsto_shortening_penalty
    have hRateEv := hm.eventually (eventually_lt_of_limsup_lt (hRate.trans_lt huv) hqUpper)
    change limsup f atTop ≤ t
    apply limsup_le_of_le hLower.isCoboundedUnder_le
    filter_upwards [hRateEv, hMargin.eventually (Iio_mem_nhds hGap),
      hPsiLimit.eventually (Iio_mem_nhds hPsi), hm.eventually (eventually_gt_atTop (0 : ℕ))] with n hA hGap_n
      hConclusion hm0
    have hmn : m n ≤ n := by
      have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      exact Nat.cast_le.mp ((Nat.floor_le (mul_nonneg hθ0.le hn')).trans
        (mul_le_of_le_one_left hn' hθ1))
    change q (m n) < v at hA
    change 1 - a n + a n * v + 1 / (n : ℝ) < R at hGap_n
    change Psi z (a n) δ v R + (log2 ((n : ℝ) + 1) + 2) / (n : ℝ) < t at hConclusion
    exact (normalized_shortening_bound hz0 hz1 hR hm0 hmn hδ0 hδ1 hA.le hGap_n.le).trans
      hConclusion.le
  exact ⟨(Filter.liminf_le_limsup hUpper hLower).trans hLimit, hLimit⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``shortening_SzStar_lower, ``shortening_turan_asymptotic] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
