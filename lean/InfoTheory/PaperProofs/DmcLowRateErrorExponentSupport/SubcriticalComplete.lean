import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.SubcriticalExact
import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.KrawAsymp

/-! The truncated short-pair estimate in bits and its application to subcritical reliability. -/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open InfoTheory Set Filter
open InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter
open scoped BigOperators Topology

private lemma binEntropy_eq_log_two_mul {x : ℝ} (hx : x ∈ Icc 0 1) :
    Real.binEntropy x = Real.log 2 * binaryEntropy x := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hterm (p : ℝ) (hp : 0 ≤ p) : -(p * Real.log p) = Real.log 2 * negPLogP p := by
    rcases hp.eq_or_lt with hz | hp
    · simp [← hz, negPLogP]
    · simp only [negPLogP, hp.not_ge, ite_false, log2]
      field_simp [hlog2]
  rw [CqChannelLowRateReliability.binEntropy_eq']
  unfold binaryEntropy
  rw [mul_add, ← hterm x hx.1, ← hterm (1 - x) (sub_nonneg.mpr hx.2)]
  ring

private lemma symmetric_pair_sum {M : ℕ} (f : Fin M → Fin M → ℝ)
    (hf : ∀ a b, f a b = f b a) :
    ∑ a, ∑ b ∈ Finset.univ.erase a, f a b =
      2 * ∑ a, ∑ b, if a.val < b.val then f a b else 0 := by
  classical
  have hrow (a : Fin M) :
      ∑ b ∈ Finset.univ.erase a, f a b =
        (∑ b, if a.val < b.val then f a b else 0) +
          (∑ b, if b.val < a.val then f a b else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [lt_self_iff_false, ite_false, add_zero, zero_add]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hne : b.val ≠ a.val := fun heq => (Finset.ne_of_mem_erase hb) (Fin.ext heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · simp [hgt, not_lt.mpr hgt.le]
  simp_rw [hrow, Finset.sum_add_distrib]
  have hswap :
      (∑ a, ∑ b, if b.val < a.val then f a b else 0) =
        ∑ a, ∑ b, if a.val < b.val then f a b else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hf b a]
  rw [hswap, two_mul]

/-- Theorem 5(1), transferred from the finite binary Krawtchouk estimate in nats.
The ordered pairs in that estimate contribute twice the sum over unordered pairs. -/
theorem truncatedKrawtchouk_of_overlap {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) :
    TruncatedKrawtchoukInput z := by
  refine ⟨hz₀, hz₁, ?_⟩
  intro w R δ₀ hqw hw hR hδ
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos one_lt_two
  have hw₀ : 0 < w := (div_pos hz₀ (by linarith)).trans hqw
  have ht : tauParam w ∈ Icc 0 1 := by
    have hl : Real.sqrt (w * (1 - w)) ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]
      constructor <;> nlinarith [sq_nonneg (w - 1 / 2)]
    have hn := Real.sqrt_nonneg (w * (1 - w))
    unfold tauParam
    exact ⟨by linarith, by linarith⟩
  let δ₁ := min ((R - binaryEntropy (tauParam w)) / 2) (δ₀ / 4)
  have hδ₁ : 0 < δ₁ := lt_min (by linarith) (by positivity)
  have hweak : binaryEntropy (tauParam w) < R - δ₁ := by
    have hb : δ₁ ≤ (R - binaryEntropy (tauParam w)) / 2 := min_le_left _ _
    linarith
  have hrate : Real.binEntropy (CqChannelLowRateReliability.tauB w) < (R - δ₁) * L := by
    change Real.binEntropy (tauParam w) < (R - δ₁) * L
    rw [binEntropy_eq_log_two_mul ht, mul_comm (Real.log 2)]
    exact mul_lt_mul_of_pos_right hweak hL
  obtain ⟨N, hN⟩ := CqChannelLowRateReliability.kraw_lemma hz₀ hqw hw hrate
    (show 0 < (δ₀ / 4) * L from mul_pos (by positivity) hL)
  let N₀ := max N (Nat.ceil (2 / δ₀))
  refine ⟨δ₁, N₀, hδ₁, ?_⟩
  intro n M enc hn hsize
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hbig : 2 ≤ (n : ℝ) * δ₀ := by
    have hn' : Nat.ceil (2 / δ₀) ≤ n := (le_max_right _ _).trans hn
    exact (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn'))
  have hsize' : Real.exp ((n : ℝ) * ((R - δ₁) * L)) ≤ M := by
    rwa [Real.rpow_def_of_pos zero_lt_two, show Real.log 2 * ((n : ℝ) * (R - δ₁)) =
      (n : ℝ) * ((R - δ₁) * L) by unfold L; ring] at hsize
  have hb : (-Real.log z) = bParam z * L := by
    unfold bParam log2 L
    field_simp [show Real.log 2 ≠ 0 from hL.ne']
  have hexp : (R - δ₁) * L - (-Real.log z) * w - Real.log 2 +
      Real.binEntropy w - (δ₀ / 4) * L =
      L * (R - bParam z * w - 1 + binaryEntropy w - δ₁ - δ₀ / 4) := by
    rw [binEntropy_eq_log_two_mul ⟨hw₀.le, by linarith⟩, hb]
    unfold L
    ring
  have hbase := hN n hnN M enc hsize'
  rw [hexp, show (n : ℝ) * (L * (R - bParam z * w - 1 + binaryEntropy w - δ₁ - δ₀ / 4)) =
      Real.log 2 * ((n : ℝ) * (R - bParam z * w - 1 + binaryEntropy w - δ₁ - δ₀ / 4)) by
        unfold L; ring,
    ← Real.rpow_def_of_pos zero_lt_two] at hbase
  let pair (a b : Fin M) : ℝ :=
    if (hammingDist (enc a) (enc b) : ℝ) ≤ (n : ℝ) * w then z ^ hammingDist (enc a) (enc b) else 0
  have hsym (a b : Fin M) : pair a b = pair b a := by
    have hd : hammingDist (enc a) (enc b) = hammingDist (enc b) (enc a) := by
      unfold hammingDist
      congr 1
      ext t
      simp [ne_comm]
    simp only [pair, hd]
  change (M : ℝ) * (2 : ℝ) ^ ((n : ℝ) *
    (R - bParam z * w - 1 + binaryEntropy w - δ₁ - δ₀ / 4)) ≤
      ∑ a, ∑ b ∈ Finset.univ.erase a, pair a b at hbase
  rw [symmetric_pair_sum pair hsym] at hbase
  have hδ₁_le : δ₁ ≤ δ₀ / 4 := min_le_right _ _
  have hpow : 2 * (2 : ℝ) ^ ((n : ℝ) * (R - bParam z * w - 1 + binaryEntropy w - δ₀)) ≤
      (2 : ℝ) ^ ((n : ℝ) * (R - bParam z * w - 1 + binaryEntropy w - δ₁ - δ₀ / 4)) := by
    conv_lhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add zero_lt_two]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [hbig, mul_le_mul_of_nonneg_left hδ₁_le (Nat.cast_nonneg (α := ℝ) n)]
  have hfinal := (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) M)).trans hbase
  have hsum : (∑ a, ∑ b, if a.val < b.val then pair a b else 0) =
      ∑ a : Fin M, ∑ b : Fin M, if a.val < b.val ∧
        (hammingDist (enc a) (enc b) : ℝ) ≤ (n : ℝ) * w then z ^ hammingDist (enc a) (enc b) else 0 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hlt : a.val < b.val <;> simp [pair, hlt]
  rw [hsum] at hfinal
  linarith

/-- The short-pair lower bound for a sequence of codes whose rates converge to `R`. -/
theorem truncated_krawtchouk_for_sequence {z w R : ℝ}
    (hz₀ : 0 < z) (hz₁ : z < 1) (hqw : qParam z < w) (hw : w < 1 / 2)
    (hR : binaryEntropy (tauParam w) < R) (M : ℕ → ℕ)
    (enc : ∀ n, Fin (M n) → Fin n → Bool)
    (hpositive : ∀ᶠ n in atTop, 0 < M n)
    (hRate : Tendsto (fun n => log2 (M n : ℝ) / (n : ℝ)) atTop (𝓝 R)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) *
      (R - bParam z * w - 1 + binaryEntropy w - ε)) ≤
        (∑ a : Fin (M n), ∑ b : Fin (M n), if a.val < b.val ∧
          (hammingDist (enc n a) (enc n b) : ℝ) ≤ (n : ℝ) * w
          then z ^ hammingDist (enc n a) (enc n b) else 0) / (M n : ℝ) := by
  intro ε hε
  obtain ⟨δ, N, hδ, hK⟩ := (truncatedKrawtchouk_of_overlap hz₀ hz₁).trunc_lb w R ε hqw hw hR hε
  have htail := hRate.eventually (Ioi_mem_nhds (show R - δ < R by linarith))
  filter_upwards [eventually_ge_atTop (max N 1), htail, hpositive] with n hn hrt hM
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : 0 < (M n : ℝ) := Nat.cast_pos.mpr hM
  have hsize : (2 : ℝ) ^ ((n : ℝ) * (R - δ)) ≤ (M n : ℝ) := by
    rw [← two_rpow_log2 hMpos]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hr : R - δ < log2 (M n : ℝ) / n := hrt
    simpa only [mul_comm (n : ℝ)] using ((lt_div_iff₀ hnpos).1 hr).le
  have hsum := hK n (M n) (enc n) ((le_max_left _ _).trans hn) hsize
  exact (le_div_iff₀ hMpos).2 (by simpa only [mul_comm] using hsum)

/-- Theorem 5(2), with the actual truncated pair bound. -/
theorem subcritical_upper_bound {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) (T : AdmissibleTilt W)
    {v R : ℝ} (hvq : qParam (bhatt W) ≤ v) (hv1 : v < 1 / 2)
    (hR_lo : binaryEntropy (tauParam v) ≤ R) (hR_hi : R < W.capacity) :
    E_plus W R ≤ max (Hv (bhatt W) T.D T.B T.L v) (bParam (bhatt W) * v + 1 - binaryEntropy v - R) :=
  thm5_subcritical_upper_bound W hW T (truncatedKrawtchouk_of_overlap hW.1 hW.2) hvq hv1 hR_lo hR_hi

/-- Theorem 5(3), including the linear segment through the critical rate. -/
theorem subcritical_exact_R1 {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) (T : AdmissibleTilt W)
    (hGal : GallagerAchievabilityInput W) (hList : PrefixListConverseInput W)
    (hHq : Hv (bhatt W) T.D T.B T.L (qParam (bhatt W)) ≤ aParam (bhatt W) - R1Param (bhatt W))
    (hR1_lt_Rc : R1Param (bhatt W) < tWStar W)
    {R : ℝ} (hR1R : R1Param (bhatt W) ≤ R) (hRC : R < W.capacity) :
    E_minus W R = randomCodingExponent W R ∧
    E_plus W R = randomCodingExponent W R ∧
    LW W R = randomCodingExponent W R ∧
    (R ≤ tWStar W → E_minus W R = aParam (bhatt W) - R ∧ E_plus W R = aParam (bhatt W) - R) := by
  have hR1₀ := (thm3_sW_lt_Rcrit W hW).1.trans (thm5_R1_gt_sW hW.1 hW.2)
  have hR1C := hR1_lt_Rc.trans (thm3_critical_rate_ordering W hW hGal).1
  obtain ⟨hm, hp, hL⟩ := thm5_subcritical_exact_R1 W hW T hGal hList
    (truncatedKrawtchouk_of_overlap hW.1 hW.2)
    (E_minus_admissible_bdd W hList hR1₀ hR1C) (E_plus_admissible_bdd W hList hR1₀ hR1C)
    hHq hR1_lt_Rc R hR1R hRC
  refine ⟨hm, hp, hL, fun hRRc => ?_⟩
  have hEr := thm3_Er_eq_az_sub_R W hW (hR1₀.le.trans hR1R) hRRc
  exact ⟨hm.trans hEr, hp.trans hEr⟩

run_cmd do
  for result in #[``truncatedKrawtchouk_of_overlap, ``truncated_krawtchouk_for_sequence,
    ``subcritical_upper_bound, ``subcritical_exact_R1] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
