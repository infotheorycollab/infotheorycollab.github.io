import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.BinaryReduction
import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.KrawAsymp

/-!
# Lemma 3 (printed form) and Theorem 2: binary subcritical converse and exact window

* `kraw_lemma_seq`: Lemma 3 as printed (sequences of lists of sizes `M_n = e^{nR + o(n)}`).
* `binary_window`: `E_+(R) ≤ max{κ_bin d₀ v, d₀ v + ln 2 - h(v) - R}` for `v ∈ [q, 1/2)` and
  every `R ≥ h(τ(v))`.
* `binary_exact_window` (given Holevo (2000), eq. (7)): `E_-(R) = E_+(R) = a - R` on
  `[h(τ(q)), a - κ_bin d₀ q]`.
-/

open scoped BigOperators Topology
open Filter

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

/-! ## `τ(w)` -/

lemma tauB_mem {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : 0 ≤ tauB w ∧ tauB w ≤ 1 / 2 := by
  unfold tauB
  constructor
  · have : √(w * (1 - w)) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = √((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (w - 1 / 2)])
    linarith
  · have := Real.sqrt_nonneg (w * (1 - w)); linarith

lemma tauB_pos {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1 / 2) : 0 < tauB w := by
  unfold tauB
  have : √(w * (1 - w)) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = √((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  linarith

lemma tauB_lt {v w : ℝ} (hv0 : 0 ≤ v) (hvw : v < w) (hw : w ≤ 1 / 2) : tauB w < tauB v := by
  unfold tauB
  have : √(v * (1 - v)) < √(w * (1 - w)) := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  linarith

lemma binEntropy_tau_lt {v w : ℝ} (hv0 : 0 ≤ v) (hvw : v < w) (hw : w ≤ 1 / 2) :
    Real.binEntropy (tauB w) < Real.binEntropy (tauB v) := by
  have hw' := tauB_mem (by linarith : 0 ≤ w) (by linarith : w ≤ 1)
  have hv' := tauB_mem hv0 (by linarith : v ≤ 1)
  have e : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  exact Real.binEntropy_strictMonoOn ⟨hw'.1, by rw [e]; exact hw'.2⟩ ⟨hv'.1, by rw [e]; exact hv'.2⟩
    (tauB_lt hv0 hvw hw)

/-! ## Lemma 3, printed form -/

/-- **Lemma 3** (as printed): for `z ∈ (0,1)`, `q = z/(1+z) ≤ v < w < 1/2` and `R ≥ h(τ(v))`,
every sequence of binary lists of sizes `M_n = e^{nR + o(n)}` satisfies
`(1/M_n) ∑_{i<j, d_H ≤ n w} z^{d_H} ≥ e^{n (R - d₀ w - ln 2 + h(w) - o(1))}`. -/
theorem kraw_lemma_seq {z v w R : ℝ} (hz0 : 0 < z) (hqv : z / (1 + z) ≤ v) (hvw : v < w)
    (hw : w < 1 / 2) (hR : Real.binEntropy (tauB v) ≤ R) (M : ℕ → ℕ)
    (C : ∀ n, Fin (M n) → Fin n → Bool)
    (hM : Tendsto (fun n : ℕ => Real.log (M n) / n) atTop (𝓝 R)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (n * (R - (-Real.log z) * w - Real.log 2 + Real.binEntropy w - ε)) ≤
        (1 / (M n : ℝ)) * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (if (hamD (C n i) (C n j) : ℝ) ≤ n * w then z ^ hamD (C n i) (C n j) else 0) := by
  have hq0 : 0 < z / (1 + z) := div_pos hz0 (by linarith)
  have hv0 : 0 < v := lt_of_lt_of_le hq0 hqv
  have hqw : z / (1 + z) < w := lt_of_le_of_lt hqv hvw
  have hhw := binEntropy_tau_lt hv0.le hvw hw.le
  have hτw := tauB_mem (by linarith : 0 ≤ w) (by linarith : w ≤ 1)
  have hh0 : 0 ≤ Real.binEntropy (tauB w) := Real.binEntropy_nonneg hτw.1 (by linarith [hτw.2])
  set η := min (ε / 4) ((R - Real.binEntropy (tauB w)) / 2)
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hη1 : η ≤ ε / 4 := min_le_left _ _
  have hη2 : η ≤ (R - Real.binEntropy (tauB w)) / 2 := min_le_right _ _
  have hRη : Real.binEntropy (tauB w) < R - η := by linarith
  obtain ⟨N, hN⟩ := kraw_lemma hz0 hqw hw hRη (show 0 < ε / 4 by linarith)
  have hev1 : ∀ᶠ n : ℕ in atTop, R - η < Real.log (M n) / n :=
    hM.eventually (lt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ n : ℕ in atTop, Real.log 2 < n * (ε / 2) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith : (0 : ℝ) < ε / 2)).eventually
      (eventually_gt_atTop _)
  filter_upwards [hev1, hev2, eventually_ge_atTop N, eventually_ge_atTop 1] with n h1 h2 hnN hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [lt_div_iff₀ hn0] at h1
  have hMpos : (0 : ℝ) < M n := by
    by_contra hc; push Not at hc
    have : (M n : ℝ) = 0 := le_antisymm hc (Nat.cast_nonneg _)
    rw [this, Real.log_zero] at h1
    nlinarith
  have hMge : Real.exp (n * (R - η)) ≤ M n := by
    rw [← Real.exp_log hMpos]; exact Real.exp_le_exp.mpr (by linarith)
  have hk := hN n hnN (M n) (C n) hMge
  have hsym : (∑ a, ∑ b ∈ Finset.univ.erase a,
      (if (hamD (C n a) (C n b) : ℝ) ≤ n * w then z ^ hamD (C n a) (C n b) else 0)) =
      2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if (hamD (C n i) (C n j) : ℝ) ≤ n * w then z ^ hamD (C n i) (C n j) else 0) :=
    sum_erase_eq_two_mul Finset.univ _ (fun i j => by simp only [hamD_comm])
  rw [hsym] at hk
  set S := ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    (if (hamD (C n i) (C n j) : ℝ) ≤ n * w then z ^ hamD (C n i) (C n j) else 0)
  -- `e^{n(R - Ψ - ε)} ≤ e^{n(R - η - Ψ - ε/4)} / 2 ≤ S / M`
  have hexp : 2 * Real.exp (n * (R - (-Real.log z) * w - Real.log 2 + Real.binEntropy w - ε)) ≤
      Real.exp (n * (R - η - (-Real.log z) * w - Real.log 2 + Real.binEntropy w - ε / 4)) := by
    refine two_mul_exp_le ?_
    have := mul_le_mul_of_nonneg_left hη1 hn0.le
    linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hMpos]
  have := mul_le_mul_of_nonneg_left hexp hMpos.le
  linarith

/-! ## Theorem 2 -/

variable {d : ℕ} (W : CQChannel Bool d)

/-- An equal-weight subcode of size `K` when `(n+1) K ≤ M`. -/
lemma equal_weight_subcode {n M K : ℕ} (C : Code W n M) (hK : 0 < K) (hKM : (n + 1) * K ≤ M) :
    ∃ C' : Code W n K, (∀ i j, hwt (C'.word i) = hwt (C'.word j)) ∧ C'.maxErr ≤ C.maxErr := by
  set f : Fin M → Fin (n + 1) := fun i =>
    ⟨hwt (C.word i), Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
  obtain ⟨y, hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f
    (by simpa [Fintype.card_fin] using hKM)
  obtain ⟨T, hTsub, hTc⟩ := Finset.exists_subset_card_eq hy
  set e : Fin K ↪ Fin M := (T.orderEmbOfFin hTc).toEmbedding
  have hmem : ∀ k, e k ∈ T := fun k => by simpa [e] using Finset.orderEmbOfFin_mem T hTc k
  refine ⟨C.restrict e hK, ?_, C.restrict_maxErr_le e hK⟩
  intro i j
  have hi := (Finset.mem_filter.mp (hTsub (hmem i))).2
  have hj := (Finset.mem_filter.mp (hTsub (hmem j))).2
  have : f (e i) = f (e j) := hi.trans hj.symm
  simpa [f, Code.restrict_word] using congrArg Fin.val this

/-- `(n+1) ⌈e^{nr}⌉ ≤ ⌈e^{nR}⌉` eventually, for `0 < r < R`. -/
lemma msg_split {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ N : ℕ, ∀ n ≥ N, (n + 1) * msgSize r n ≤ msgSize R n := by
  have hδ : 0 < R - r := by linarith
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp ((poly_exp_tendsto 1 hδ).eventually
    (gt_mem_nhds one_pos))
  refine ⟨N2, fun n hn2 => ?_⟩
  have h1 := hN2 n hn2
  have hKr := msgSize_lt r n
  have hMr := le_msgSize R n
  have hexr : (1 : ℝ) ≤ Real.exp (n * r) := Real.one_le_exp (by positivity)
  have hsplit : Real.exp (n * R) = Real.exp (n * r) * Real.exp ((R - r) * n) := by
    rw [← Real.exp_add]; ring_nf
  have hkey : 32 * ((n : ℝ) + 1) ^ 1 * Real.exp (-((R - r) * n)) < 1 := h1
  have hinv : Real.exp (-((R - r) * n)) * Real.exp ((R - r) * n) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos ((R - r) * n)
  have h3 : 2 * ((n : ℝ) + 1) ≤ Real.exp ((R - r) * n) := by
    rw [pow_one] at hkey
    nlinarith
  have : ((n : ℝ) + 1) * msgSize r n ≤ msgSize R n := by
    calc ((n : ℝ) + 1) * msgSize r n ≤ ((n : ℝ) + 1) * (2 * Real.exp (n * r)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith
      _ = 2 * ((n : ℝ) + 1) * Real.exp (n * r) := by ring
      _ ≤ Real.exp ((R - r) * n) * Real.exp (n * r) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (n * R) := by rw [hsplit]; ring
      _ ≤ msgSize R n := hMr
  exact_mod_cast this

section Win

variable (hz0 : 0 < zB W) (hz1 : zB W < 1)
include hz0 hz1

/-- **Theorem 2**, fixed weight `u ∈ [0, 1/2]`: for `v ∈ [q, 1/2)` and every `R ≥ h(τ(v))`,
`E_+(R) ≤ max{κ_u d₀ v, d₀ v + ln 2 - h(v) - R}`. -/
theorem binary_window_u {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) {v R : ℝ}
    (hqv : zB W / (1 + zB W) ≤ v) (hv : v < 1 / 2) (hR : Real.binEntropy (tauB v) ≤ R) :
    Eplus W R ≤ ((max (kappaU W u * d0B W * v)
      (d0B W * v + Real.log 2 - Real.binEntropy v - R) : ℝ) : EReal) := by
  have hq0 : 0 < zB W / (1 + zB W) := div_pos hz0 (by linarith)
  have hv0 : 0 < v := lt_of_lt_of_le hq0 hqv
  by_contra hcon
  push Not at hcon
  obtain ⟨E, hBE, hE⟩ := EReal.lt_iff_exists_real_btwn.mp hcon
  have hBE' := EReal.coe_lt_coe_iff.mp hBE
  have hE1 : kappaU W u * d0B W * v < E := lt_of_le_of_lt (le_max_left _ _) hBE'
  have hE2 : d0B W * v + Real.log 2 - Real.binEntropy v - R < E :=
    lt_of_le_of_lt (le_max_right _ _) hBE'
  -- choice of `w ∈ (v, 1/2)`
  have hev : ∀ᶠ w in 𝓝[>] v, kappaU W u * d0B W * w < E ∧
      d0B W * w + Real.log 2 - Real.binEntropy w - R < E ∧ w < 1 / 2 := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have h1 : ContinuousAt (fun w => kappaU W u * d0B W * w) v := by fun_prop
    have h2 : ContinuousAt (fun w => d0B W * w + Real.log 2 - Real.binEntropy w - R) v := by
      fun_prop
    filter_upwards [h1.eventually (gt_mem_nhds hE1), h2.eventually (gt_mem_nhds hE2),
      gt_mem_nhds hv] with w a b c using ⟨a, b, c⟩
  obtain ⟨w, ⟨hw1, hw2, hw3⟩, hvw⟩ := (hev.and self_mem_nhdsWithin).exists
  have hvw' : v < w := hvw
  have hqw : zB W / (1 + zB W) < w := lt_of_le_of_lt hqv hvw'
  have hhw := binEntropy_tau_lt hv0.le hvw' hw3.le
  have hτw := tauB_mem (by linarith : 0 ≤ w) (by linarith : w ≤ 1)
  have hh0 : 0 ≤ Real.binEntropy (tauB w) := Real.binEntropy_nonneg hτw.1 (by linarith [hτw.2])
  set gap := E - (d0B W * w + Real.log 2 - Real.binEntropy w - R) with hgdef
  have hgap : 0 < gap := by rw [hgdef]; linarith
  set η := min (gap / 4) ((R - Real.binEntropy (tauB w)) / 2)
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hη1 : η ≤ gap / 4 := min_le_left _ _
  have hη2 : η ≤ (R - Real.binEntropy (tauB w)) / 2 := min_le_right _ _
  have hRη : Real.binEntropy (tauB w) < R - η := by linarith
  have hRη0 : 0 < R - η := by linarith
  obtain ⟨NK, hNK⟩ := kraw_lemma hz0 hqw hw3 hRη (show 0 < gap / 4 by linarith)
  obtain ⟨-, N0, hN0⟩ := binary_short_pair_asymp W hz0 hz1 hu0 hu hw1
  obtain ⟨NS, hNS⟩ := msg_split hRη0 (show R - η < R by linarith)
  have hEta := (etaB_tendsto d).eventually (gt_mem_nhds (show (0 : ℝ) < gap / 4 by linarith))
  have hlin : ∀ᶠ n : ℕ in atTop, Real.log 2 < n * (gap / 4) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (show (0 : ℝ) < gap / 4 by linarith)).eventually
      (eventually_gt_atTop _)
  have hfreq : ∃ᶠ n in atTop, (E : EReal) < expo (PeStar W n (msgSize R n)) n :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) hE
  obtain ⟨n, hn, hnK, hn0, hnS, hnη, hnl, hn1⟩ := (hfreq.and_eventually
    ((eventually_ge_atTop NK).and ((eventually_ge_atTop N0).and ((eventually_ge_atTop NS).and
      (hEta.and (hlin.and (eventually_ge_atTop 1))))))).exists
  have hn1' : 0 < n := hn1
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn1'
  have hPe := lt_exp_of_lt_expo hn1' hn
  obtain ⟨C, hC⟩ := exists_code_lt (msgSize_pos R n) hPe
  set K := msgSize (R - η) n
  have hK : 0 < K := msgSize_pos _ n
  obtain ⟨C', hw, hC'⟩ := equal_weight_subcode W C hK (hNS n hnS)
  have hC'E : C'.maxErr ≤ Real.exp (-(n * E)) := hC'.trans hC.le
  have hshort := hN0 n hn0 K C' hw hC'E Finset.univ
  have hkr := hNK n hnK K C'.word (le_msgSize _ n)
  have hsym : (∑ a, ∑ b ∈ Finset.univ.erase a,
      (if (hamD (C'.word a) (C'.word b) : ℝ) ≤ n * w then zB W ^ hamD (C'.word a) (C'.word b)
        else 0)) =
      2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if (hamD (C'.word i) (C'.word j) : ℝ) ≤ n * w then zB W ^ hamD (C'.word i) (C'.word j)
          else 0) :=
    sum_erase_eq_two_mul Finset.univ _ (fun i j => by simp only [hamD_comm])
  rw [hsym] at hkr
  rw [Finset.card_univ, Fintype.card_fin] at hshort
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hm : (K : ℝ) * C'.maxErr * Real.exp (n * etaB d n) ≤
      K * Real.exp (-(n * E)) * Real.exp (n * etaB d n) := by gcongr
  have h1 : (K : ℝ) * Real.exp (n * (R - η - (-Real.log (zB W)) * w - Real.log 2 +
      Real.binEntropy w - gap / 4)) ≤
      K * (2 * (Real.exp (-(n * E)) * Real.exp (n * etaB d n))) := by
    linarith
  have h2 := le_of_mul_le_mul_left h1 hK'
  rw [← Real.exp_add] at h2
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rw [Real.log_exp, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h3
  have hd0n : (n : ℝ) * (d0B W * w) = n * (-Real.log (zB W) * w) := rfl
  have hgn : (n : ℝ) * gap = n * (E - (d0B W * w + Real.log 2 - Real.binEntropy w - R)) := by
    rw [hgdef]
  have hη' := mul_le_mul_of_nonneg_left hη1 hn'.le
  have het := mul_le_mul_of_nonneg_left hnη.le hn'.le
  linarith

/-- **Theorem 2** (bin-converse): for `v ∈ [q, 1/2)` and every `R ≥ h(τ(v))`,
`E_+(R) ≤ max{κ_bin d₀ v, d₀ v + ln 2 - h(v) - R}`. -/
theorem binary_window {v R : ℝ} (hqv : zB W / (1 + zB W) ≤ v) (hv : v < 1 / 2)
    (hR : Real.binEntropy (tauB v) ≤ R) :
    Eplus W R ≤ ((max (kbin W * d0B W * v)
      (d0B W * v + Real.log 2 - Real.binEntropy v - R) : ℝ) : EReal) := by
  have hq0 : 0 < zB W / (1 + zB W) := div_pos hz0 (by linarith)
  have hv0 : 0 < v := lt_of_lt_of_le hq0 hqv
  by_contra hcon
  push Not at hcon
  obtain ⟨E, hBE, hE⟩ := EReal.lt_iff_exists_real_btwn.mp hcon
  have hBE' := EReal.coe_lt_coe_iff.mp hBE
  have hdv : 0 < d0B W * v := mul_pos (d0B_pos W hz0 hz1) hv0
  have hk : kbin W < E / (d0B W * v) := by
    have := lt_of_le_of_lt (le_max_left _ _) hBE'
    rw [lt_div_iff₀ hdv]; linarith
  have : Nonempty (Set.Ioc (0 : ℝ) (1 / 2)) := ⟨⟨1 / 2, by norm_num, le_rfl⟩⟩
  obtain ⟨⟨u, hu0, hu⟩, hu'⟩ := exists_lt_of_ciInf_lt hk
  have hku : kappaU W u * d0B W * v < E := by
    have := hu'; rw [lt_div_iff₀ hdv] at this; linarith
  have hmax : max (kappaU W u * d0B W * v) (d0B W * v + Real.log 2 - Real.binEntropy v - R) < E :=
    max_lt hku (lt_of_le_of_lt (le_max_right _ _) hBE')
  have h1 := hE.trans_le (binary_window_u W hz0 hz1 hu0.le hu hqv hv hR)
  exact absurd (lt_trans h1 (EReal.coe_lt_coe_iff.mpr hmax)) (lt_irrefl _)

/-- `d₀ q + ln 2 - h(q) = a` at `q = z/(1+z)`. -/
lemma q_identity :
    d0B W * (zB W / (1 + zB W)) + Real.log 2 - Real.binEntropy (zB W / (1 + zB W)) = aB W := by
  have hne : (1 + zB W) ≠ 0 := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = zB W / (1 + zB W) := ⟨_, rfl⟩
  rw [← hq]
  have h1q : 1 - q = 1 / (1 + zB W) := by
    rw [hq, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring
  have hlq : Real.log q = Real.log (zB W) - Real.log (1 + zB W) := by
    rw [hq, Real.log_div hz0.ne' hne]
  have hl1q : Real.log (1 - q) = -Real.log (1 + zB W) := by
    rw [h1q, one_div, Real.log_inv]
  unfold d0B aB
  rw [binEntropy_eq', hlq, hl1q, Real.log_div hne two_ne_zero]
  ring

/-- **Theorem 2** (bin-exact, given Holevo (2000), eq. (7)): with `q = z/(1+z)`, if
`h(τ(q)) ≤ R ≤ a - κ_bin d₀ q` then `E_-(R) = E_+(R) = a - R`. -/
theorem binary_exact_window (hH : HolevoSRMBound) {R : ℝ}
    (hR1 : Real.binEntropy (tauB (zB W / (1 + zB W))) ≤ R)
    (hR2 : R ≤ aB W - kbin W * d0B W * (zB W / (1 + zB W))) :
    Eminus W R = ((aB W - R : ℝ) : EReal) ∧ Eplus W R = ((aB W - R : ℝ) : EReal) := by
  have hq0 : 0 < zB W / (1 + zB W) := div_pos hz0 (by linarith)
  have hq1 : zB W / (1 + zB W) < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hτ0 := tauB_pos hq0.le hq1
  have hτ1 := (tauB_mem hq0.le (by linarith)).2
  have hR : 0 < R := lt_of_lt_of_le (Real.binEntropy_pos hτ0 (by linarith)) hR1
  have hzpos := affinity_pos_bool W hz0 hz1
  have hup := binary_window W hz0 hz1 le_rfl hq1 hR1
  have hqi := q_identity W hz0 hz1
  have hmax : max (kbin W * d0B W * (zB W / (1 + zB W)))
      (d0B W * (zB W / (1 + zB W)) + Real.log 2 - Real.binEntropy (zB W / (1 + zB W)) - R) =
      aB W - R := by
    rw [hqi]; exact max_eq_right (by linarith)
  rw [hmax] at hup
  have hlo : ((aB W - R : ℝ) : EReal) ≤ Eminus W R :=
    (Fminus_ge_aB W hz0 hz1 hR).trans (Fminus_le_Eminus W hzpos hH hR)
  have hmp : Eminus W R ≤ Eplus W R := liminf_le_limsup
  exact ⟨le_antisymm (hmp.trans hup) hlo, le_antisymm hup (hlo.trans hmp)⟩

end Win

end InfoTheory.PaperProofs.CqChannelLowRateReliability
