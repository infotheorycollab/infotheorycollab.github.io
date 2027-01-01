import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ConfigModelExpander

/-!
# Theorem 6(c): expanders exist for all large admissible sizes

The finite union bound of `ConfigModelExpander` is turned into the printed existence statement.
For `n₀ = d₂ u`, `m₀ = d₁ u` the sum over set sizes `2 ≤ s ≤ γ n₀` tends to zero:

* sizes `s ≤ ε n₀` are dominated by `2⁻ˢ`, and each fixed size has a term that tends to zero;
* sizes `ε n₀ < s ≤ γ n₀` have terms `≤ (E + 1) exp(-c n₀)`, by compactness of `[ε, γ]` and
  continuity of the exponent, which also absorbs the rounding of `t = ⌊(1 - δ) d₁ s⌋`.

The asymptotic probability `exp(-(d_v - 1)(d_c - 1)/2)` that a random pairing is simple
(Bollobás 1980, McKay 1985) is the cited hypothesis `SimplePairingLimit`.
-/

noncomputable section

open scoped BigOperators Topology
open Real Finset Filter

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ConfigModelLimit

open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ExpanderConvexity
open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.AbelExpanders
open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ConfigModelExpander

/-- Size `t = ⌊(1 - δ) d₁ s⌋` of the forbidden neighbourhood. -/
def tOf (d1 : ℕ) (δ : ℝ) (s : ℕ) : ℕ := Nat.floor ((1 - δ) * (d1 : ℝ) * (s : ℝ))

/-- The term of size `s` in the union bound, at `n₀ = d₂ u`, `m₀ = d₁ u`. -/
def term (d1 d2 : ℕ) (δ : ℝ) (u s : ℕ) : ℝ :=
  (((d2 * u).choose s : ℕ) : ℝ) * (((d1 * u).choose (tOf d1 δ s) : ℕ) : ℝ) *
    (((d2 * tOf d1 δ s).choose (d1 * s) : ℕ) : ℝ) /
      (((d1 * (d2 * u)).choose (d1 * s) : ℕ) : ℝ)

lemma term_nonneg (d1 d2 : ℕ) (δ : ℝ) (u s : ℕ) : 0 ≤ term d1 d2 δ u s := by
  unfold term; positivity

lemma term_eq_zero {d1 d2 : ℕ} {δ : ℝ} {u s : ℕ} (h : d2 * tOf d1 δ s < d1 * s) :
    term d1 d2 δ u s = 0 := by
  unfold term; rw [Nat.choose_eq_zero_of_lt h]; simp

lemma choose_le_exp_mul_pow {N k : ℕ} (hk : 0 < k) :
    ((N.choose k : ℕ) : ℝ) ≤ Real.exp k * ((N : ℝ) / k) ^ k := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : ((N.choose k : ℕ) : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k N
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp k :=
    Real.pow_div_factorial_le_exp _ hk'.le k
  calc ((N.choose k : ℕ) : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) := h1
    _ = (k : ℝ) ^ k / (k.factorial : ℝ) * ((N : ℝ) / k) ^ k := by
        rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

section
variable {d1 d2 : ℕ} {δ : ℝ}

lemma tOf_le (hδ1 : δ ≤ 1) (s : ℕ) : (tOf d1 δ s : ℝ) ≤ (1 - δ) * d1 * s :=
  Nat.floor_le (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

/-- Constant `C = e^{1 + d₁} d₂^{δ d₁}` of the small-size bound. -/
def Csmall (d1 d2 : ℕ) (δ : ℝ) : ℝ := Real.exp (1 + d1) * (d2 : ℝ) ^ (δ * d1)

lemma Csmall_pos (hd2 : 0 < d2) : 0 < Csmall d1 d2 δ := by
  have : (0 : ℝ) < d2 := Nat.cast_pos.mpr hd2
  unfold Csmall; positivity

/-- Small sizes: `P(s) ≤ [C (s/n₀)^{δ d₁ - 1}]^s` for `1 ≤ s ≤ u = n₀ / d₂`. -/
lemma term_small_le (hd1 : 0 < d1) (hd2 : 0 < d2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {u s : ℕ} (hs : 0 < s) (hsu : s ≤ u) :
    term d1 d2 δ u s ≤
      (Csmall d1 d2 δ * ((s : ℝ) / ((d2 * u : ℕ) : ℝ)) ^ (δ * d1 - 1)) ^ s := by
  have hu : 0 < u := hs.trans_le hsu
  have hd1' : (0 : ℝ) < d1 := Nat.cast_pos.mpr hd1
  have hd2' : (0 : ℝ) < d2 := Nat.cast_pos.mpr hd2
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hrhs : 0 ≤ (Csmall d1 d2 δ * ((s : ℝ) / ((d2 * u : ℕ) : ℝ)) ^ (δ * d1 - 1)) ^ s := by
    have := (Csmall_pos (d1 := d1) (δ := δ) hd2).le
    positivity
  rcases lt_or_ge (d2 * tOf d1 δ s) (d1 * s) with hlt | hge
  · rw [term_eq_zero hlt]; exact hrhs
  have ht0 : 0 < tOf d1 δ s := by
    rcases Nat.eq_zero_or_pos (tOf d1 δ s) with h | h
    · rw [h] at hge
      have := Nat.mul_pos hd1 hs
      omega
    · exact h
  have htle := tOf_le (d1 := d1) hδ1 s
  have hslack : 0 < δ * d1 * s := by positivity
  set t := tOf d1 δ s with ht
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht0
  have htds : (t : ℝ) ≤ d1 * s := by nlinarith
  have htdsN : t ≤ d1 * s := by exact_mod_cast htds
  have htm : t ≤ d1 * u := htdsN.trans (Nat.mul_le_mul_left _ hsu)
  have hm' : (0 : ℝ) < ((d1 * u : ℕ) : ℝ) := by push_cast; positivity
  have hn' : (0 : ℝ) < ((d2 * u : ℕ) : ℝ) := by push_cast; positivity
  have hcc := choose_div_choose_le_pow (k := d1 * s) (m := d2 * t) (E := d1 * (d2 * u)) hge
    (by calc d2 * t ≤ d2 * (d1 * u) := Nat.mul_le_mul_left _ htm
          _ = d1 * (d2 * u) := by ring) (by positivity)
  have hrat : ((d2 * t : ℕ) : ℝ) / ((d1 * (d2 * u) : ℕ) : ℝ) = (t : ℝ) / ((d1 * u : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [hrat] at hcc
  have hb1 := choose_le_exp_mul_pow (N := d2 * u) hs
  have hb2 := choose_le_exp_mul_pow (N := d1 * u) ht0
  have hmain : term d1 d2 δ u s ≤
      Real.exp ((s : ℝ) + t) * (((d2 * u : ℕ) : ℝ) / s) ^ (s : ℝ) *
        ((t : ℝ) / ((d1 * u : ℕ) : ℝ)) ^ ((d1 : ℝ) * s - t) := by
    have hsplit : term d1 d2 δ u s =
        (((d2 * u).choose s : ℕ) : ℝ) * (((d1 * u).choose t : ℕ) : ℝ) *
          ((((d2 * t).choose (d1 * s) : ℕ) : ℝ) /
            (((d1 * (d2 * u)).choose (d1 * s) : ℕ) : ℝ)) := by
      unfold term; rw [← ht]; ring
    rw [hsplit]
    refine (mul_le_mul (mul_le_mul hb1 hb2 (by positivity) (by positivity)) hcc
      (by positivity) (by positivity)).trans_eq ?_
    have hpos : 0 < (t : ℝ) / ((d1 * u : ℕ) : ℝ) := div_pos ht' hm'
    have he : ((t : ℝ) / ((d1 * u : ℕ) : ℝ)) ^ ((d1 : ℝ) * s - t) =
        ((t : ℝ) / ((d1 * u : ℕ) : ℝ)) ^ (d1 * s) * (((d1 * u : ℕ) : ℝ) / t) ^ t := by
      rw [Real.rpow_sub hpos, Real.rpow_natCast, div_eq_mul_inv, ← inv_pow, inv_div]
      congr 1
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [he, Real.rpow_natCast, Real.exp_add]; ring
  refine hmain.trans ?_
  have hE : ((t : ℝ) / ((d1 * u : ℕ) : ℝ)) ≤ (d2 : ℝ) * s / ((d2 * u : ℕ) : ℝ) := by
    have h1 : (d2 : ℝ) * s / ((d2 * u : ℕ) : ℝ) = (d1 * s) / ((d1 * u : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [h1]; exact div_le_div_of_nonneg_right htds hm'.le
  have hle1 : (d2 : ℝ) * s / ((d2 * u : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hn']; push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsu) hd2'.le
  have h := config_model_small_size_bound (n0 := ((d2 * u : ℕ) : ℝ)) (m0 := ((d1 * u : ℕ) : ℝ))
    (s := s) (t := t) (dv := d1) (dc := d2) (δA := δ) hn' hm' hs' ht' hd1' hd2' hδ0 htds
    (by nlinarith) hE hle1
  rw [Real.rpow_natCast (Real.exp (1 + (d1 : ℝ)) * (d2 : ℝ) ^ (δ * d1) * _)] at h
  exact h

/-- Each fixed size has a term that tends to zero. -/
lemma tendsto_term_fixed (hd1 : 0 < d1) (hd2 : 0 < d2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδd : 1 < δ * d1) {s : ℕ} (hs : 0 < s) :
    Tendsto (fun u => term d1 d2 δ u s) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℕ => (s : ℝ) / ((d2 * u : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' hd2))
  have h2 : Tendsto (fun u : ℕ => ((s : ℝ) / ((d2 * u : ℕ) : ℝ)) ^ (δ * d1 - 1)) atTop (𝓝 0) := by
    have := h1.rpow_const (p := δ * d1 - 1) (Or.inr (by linarith))
    rwa [Real.zero_rpow (by linarith)] at this
  have h3 := (h2.const_mul (Csmall d1 d2 δ)).pow s
  rw [mul_zero, zero_pow hs.ne'] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun u => term_nonneg ..) ?_
  filter_upwards [eventually_ge_atTop s] with u hu
  exact term_small_le hd1 hd2 hδ0 hδ1 hs hu

/-- Cutoff `ε ≤ 1/d₂` with `C ε^{δ d₁ - 1} ≤ 1/2`. -/
lemma exists_eps (hd2 : 0 < d2) (hδd : 1 < δ * d1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / d2 ∧ Csmall d1 d2 δ * ε ^ (δ * d1 - 1) ≤ 1 / 2 := by
  have h0 : Tendsto (fun x : ℝ => Csmall d1 d2 δ * x ^ (δ * d1 - 1)) (𝓝 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (δ * d1 - 1) (Or.inr (by linarith))).tendsto).const_mul
      (Csmall d1 d2 δ)
    rwa [Real.zero_rpow (by linarith), mul_zero] at this
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), Csmall d1 d2 δ * x ^ (δ * d1 - 1) < 1 / 2 :=
    h0.eventually (gt_mem_nhds (by norm_num))
  have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), x < 1 / (d2 : ℝ) := by
    have h : (0 : ℝ) < d2 := Nat.cast_pos.mpr hd2
    exact gt_mem_nhds (by positivity)
  obtain ⟨ε, hε, hpos⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨ε, hpos, hε.2.le, hε.1.le⟩

lemma term_le_half_pow (hd1 : 0 < d1) (hd2 : 0 < d2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδd : 1 < δ * d1) {ε : ℝ} (hε2 : ε ≤ 1 / d2)
    (hε3 : Csmall d1 d2 δ * ε ^ (δ * d1 - 1) ≤ 1 / 2) {u s : ℕ} (hu : 0 < u) (hs : 0 < s)
    (hsn : (s : ℝ) ≤ ε * ((d2 * u : ℕ) : ℝ)) :
    term d1 d2 δ u s ≤ (1 / 2 : ℝ) ^ s := by
  have hd2' : (0 : ℝ) < d2 := Nat.cast_pos.mpr hd2
  have hn' : (0 : ℝ) < ((d2 * u : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd2 hu)
  have hsu : s ≤ u := by
    have : (s : ℝ) ≤ u := by
      refine hsn.trans ((mul_le_mul_of_nonneg_right hε2 hn'.le).trans_eq ?_)
      push_cast; field_simp
    exact_mod_cast this
  refine (term_small_le hd1 hd2 hδ0 hδ1 hs hsu).trans ?_
  have hC := (Csmall_pos (d1 := d1) (δ := δ) hd2).le
  refine pow_le_pow_left₀ (by positivity) (le_trans (mul_le_mul_of_nonneg_left ?_ hC) hε3) s
  exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hn').mpr hsn) (by linarith)

lemma continuous_hnat : Continuous hnat := by
  have h : hnat = fun x => Real.negMulLog x + Real.negMulLog (1 - x) := by
    funext x; unfold hnat Real.negMulLog; ring
  rw [h]
  exact Real.continuous_negMulLog.add
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))

lemma hnat_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ hnat x := by
  have h : hnat x = Real.negMulLog x + Real.negMulLog (1 - x) := by
    unfold hnat Real.negMulLog; ring
  rw [h]
  exact add_nonneg (Real.negMulLog_nonneg h0 h1)
    (Real.negMulLog_nonneg (by linarith) (by linarith))

/-- The exponent is negative at `γ` only if `y(γ) < 1`. -/
lemma y_lt_one {γ : ℝ} (hδd2 : 1 ≤ (1 - δ) * d2) (hγ0 : 0 < γ) (hy : (1 - δ) * d2 * γ ≤ 1)
    (hf : fExp d1 d2 δ γ < 0) : (1 - δ) * d2 * γ < 1 := by
  refine lt_of_le_of_ne hy fun h => ?_
  have hγ1 : γ ≤ 1 := by nlinarith
  have h1 : hnat 1 = 0 := by unfold hnat; simp
  have : fExp d1 d2 δ γ = hnat γ := by
    unfold fExp; simp only [h, h1, div_one]; ring
  rw [this] at hf
  exact absurd (hnat_nonneg hγ0.le hγ1) (not_le.mpr hf)

/-- Linear sizes: one rate `c > 0` for all `ε n₀ < s ≤ γ n₀` and all large `u`. -/
lemma exists_linear_rate (hd1 : 0 < d1) (hd2 : 0 < d2)
    {ε γ : ℝ} (hε : 0 < ε) (hγ0 : 0 < γ)
    (hδd2 : 1 ≤ (1 - δ) * d2) (hy : (1 - δ) * d2 * γ ≤ 1)
    (hf : ∀ α : ℝ, 0 < α → α ≤ γ → fExp d1 d2 δ α < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ u : ℕ in atTop, ∀ s : ℕ,
      ε * ((d2 * u : ℕ) : ℝ) < s → (s : ℝ) ≤ γ * ((d2 * u : ℕ) : ℝ) →
      term d1 d2 δ u s ≤
        (((d1 * (d2 * u) : ℕ) : ℝ) + 1) * Real.exp (-c * ((d2 * u : ℕ) : ℝ)) := by
  have hd1' : (0 : ℝ) < d1 := Nat.cast_pos.mpr hd1
  have hd2' : (0 : ℝ) < d2 := Nat.cast_pos.mpr hd2
  have hyγ := y_lt_one (d1 := d1) hδd2 hγ0 hy (hf γ hγ0 le_rfl)
  have hγ1 : γ < 1 := by nlinarith
  rcases lt_or_ge γ ε with hγε | hεγ
  · refine ⟨1, one_pos, Eventually.of_forall fun u s h1 h2 => ?_⟩
    have : ε * ((d2 * u : ℕ) : ℝ) < γ * ((d2 * u : ℕ) : ℝ) := h1.trans_le h2
    exact absurd (mul_le_mul_of_nonneg_right hγε.le (Nat.cast_nonneg (d2 * u))) (not_le.mpr this)
  let g : ℝ × ℝ → ℝ := fun z => gExp d1 d2 z.2 ((1 - δ) * d2 * z.2 - z.1)
  have hgc : ∀ α : ℝ, 0 < α → ContinuousAt g (0, α) := by
    intro α hα
    have hne : (1 - δ) * d2 * α - 0 ≠ 0 := by
      have : 0 < (1 - δ) * d2 * α := by positivity
      linarith [this] |> fun (h : 0 < (1 - δ) * d2 * α - 0) => h.ne'
    have hY : ContinuousAt (fun z : ℝ × ℝ => (1 - δ) * d2 * z.2 - z.1) (0, α) := by fun_prop
    have hA : ContinuousAt (fun z : ℝ × ℝ => z.2) (0, α) := by fun_prop
    have hH : ∀ {φ : ℝ × ℝ → ℝ}, ContinuousAt φ (0, α) →
        ContinuousAt (fun z => hnat (φ z)) (0, α) :=
      fun h => continuous_hnat.continuousAt.comp h
    have h3 : ContinuousAt (fun z : ℝ × ℝ => z.2 / ((1 - δ) * d2 * z.2 - z.1)) (0, α) :=
      hA.div hY hne
    exact (((hH hA).add ((hH hY).const_mul _)).add ((hY.const_mul _).mul (hH h3))).sub
      ((hH hA).const_mul _)
  have hg0 : ∀ α : ℝ, g (0, α) = fExp d1 d2 δ α := by
    intro α; simp only [g, sub_zero]; exact gExp_eq_fExp ..
  have hcf : ContinuousOn (fun α => g (0, α)) (Set.Icc ε γ) := fun α hα =>
    ((hgc α (hε.trans_le hα.1)).comp (f := fun a : ℝ => ((0 : ℝ), a))
      (by fun_prop)).continuousWithinAt
  obtain ⟨α0, hα0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hεγ) hcf
  have hneg : g (0, α0) < 0 := by rw [hg0]; exact hf α0 (hε.trans_le hα0.1) hα0.2
  set c := -(g (0, α0)) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hunif : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ α ∈ Set.Icc ε γ, g (h, α) < -c := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually (P := fun h α => g (h, α) < -c)
      fun α hα => ?_
    have h1 : g (0, α) < -c := lt_of_le_of_lt (hmax hα) (by rw [hc]; linarith)
    exact (hgc α (hε.trans_le hα.1)).eventually (gt_mem_nhds h1)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hunif
  refine ⟨c, hc0, ?_⟩
  have hlarge : ∀ᶠ u : ℕ in atTop, 1 / ((d1 * u : ℕ) : ℝ) < r := by
    have : Tendsto (fun u : ℕ => 1 / ((d1 * u : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' hd1))
    exact this.eventually (gt_mem_nhds hr)
  filter_upwards [hlarge, eventually_gt_atTop 0] with u hur hu s hs1 hs2
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hm' : (0 : ℝ) < ((d1 * u : ℕ) : ℝ) := by push_cast; positivity
  have hn' : (0 : ℝ) < ((d2 * u : ℕ) : ℝ) := by push_cast; positivity
  have hs0' : (0 : ℝ) < s := lt_trans (by positivity) hs1
  have hs0 : 0 < s := Nat.cast_pos.mp hs0'
  have hδ1 : δ ≤ 1 := by
    by_contra h
    have : (1 - δ) * d2 < 0 := mul_neg_of_neg_of_pos (by linarith) hd2'
    linarith
  rcases lt_or_ge (d2 * tOf d1 δ s) (d1 * s) with hlt | hge
  · rw [term_eq_zero hlt]; positivity
  have ht0 : 0 < tOf d1 δ s := by
    rcases Nat.eq_zero_or_pos (tOf d1 δ s) with h | h
    · rw [h] at hge
      have := Nat.mul_pos hd1 hs0
      omega
    · exact h
  have hαeq : (1 - δ) * d2 * ((s : ℝ) / ((d2 * u : ℕ) : ℝ)) =
      (1 - δ) * d1 * s / ((d1 * u : ℕ) : ℝ) := by
    push_cast; field_simp
  have hα1 : ε ≤ (s : ℝ) / ((d2 * u : ℕ) : ℝ) := ((lt_div_iff₀ hn').mpr hs1).le
  have hα2 : (s : ℝ) / ((d2 * u : ℕ) : ℝ) ≤ γ := (div_le_iff₀ hn').mpr hs2
  have hfl1 := tOf_le (d1 := d1) hδ1 s
  have hfl2 : (1 - δ) * d1 * s < (tOf d1 δ s : ℝ) + 1 := Nat.lt_floor_add_one _
  have htm : tOf d1 δ s < d1 * u := by
    have h1 : (tOf d1 δ s : ℝ) / ((d1 * u : ℕ) : ℝ) < 1 := by
      calc (tOf d1 δ s : ℝ) / ((d1 * u : ℕ) : ℝ)
          ≤ (1 - δ) * d1 * s / ((d1 * u : ℕ) : ℝ) := div_le_div_of_nonneg_right hfl1 hm'.le
        _ = (1 - δ) * d2 * ((s : ℝ) / ((d2 * u : ℕ) : ℝ)) := hαeq.symm
        _ ≤ (1 - δ) * d2 * γ := mul_le_mul_of_nonneg_left hα2 (by linarith)
        _ < 1 := hyγ
    exact_mod_cast (div_lt_one hm').mp h1
  have hsn : s < d2 * u := by
    have : (s : ℝ) < ((d2 * u : ℕ) : ℝ) := hs2.trans_lt (by nlinarith)
    exact_mod_cast this
  have hlin := config_model_linear_size_term_le (dv := d1) (dc := d2) (n0 := d2 * u)
    (m0 := d1 * u) (E := d1 * (d2 * u)) hd1 hd2 rfl (by ring) hs0 hsn ht0 htm hge
  refine hlin.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  set h : ℝ := (1 - δ) * d2 * ((s : ℝ) / ((d2 * u : ℕ) : ℝ)) -
    (tOf d1 δ s : ℝ) / ((d1 * u : ℕ) : ℝ) with hh
  have hh0 : 0 ≤ h := by
    rw [hh, hαeq, ← sub_div]; exact div_nonneg (by linarith) hm'.le
  have hh1 : h < r := by
    refine lt_of_le_of_lt ?_ hur
    rw [hh, hαeq, ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hm'.le
  have hgh := hball (y := h) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hh0]; exact hh1)
    _ ⟨hα1, hα2⟩
  have hgeq : g (h, (s : ℝ) / ((d2 * u : ℕ) : ℝ)) =
      gExp d1 d2 ((s : ℝ) / ((d2 * u : ℕ) : ℝ)) ((tOf d1 δ s : ℝ) / ((d1 * u : ℕ) : ℝ)) := by
    simp only [g, hh]; congr 1; ring
  rw [hgeq] at hgh
  nlinarith

/-- **Theorem 6(c), limit of the union bound:** the probability bound for sizes
`2 ≤ s ≤ γ n₀` tends to zero along `n₀ = d₂ u`, `m₀ = d₁ u`. -/
theorem tendsto_union_bound (hd1 : 0 < d1) (hd2 : 0 < d2) {γ : ℝ} (hγ0 : 0 < γ)
    (hδd : 1 < δ * d1) (hδd2 : 1 ≤ (1 - δ) * d2) (hy : (1 - δ) * d2 * γ ≤ 1)
    (hf : ∀ α : ℝ, 0 < α → α ≤ γ → fExp d1 d2 δ α < 0) :
    Tendsto (fun u : ℕ => ∑ s ∈ Finset.Icc 2 (Nat.floor (γ * ((d2 * u : ℕ) : ℝ))),
      term d1 d2 δ u s) atTop (𝓝 0) := by
  have hd1' : (0 : ℝ) < d1 := Nat.cast_pos.mpr hd1
  have hd2' : (0 : ℝ) < d2 := Nat.cast_pos.mpr hd2
  have hδ0 : 0 < δ := by
    by_contra h
    have : δ * d1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hd1'.le
    linarith
  have hδ1 : δ ≤ 1 := by
    by_contra h
    have : (1 - δ) * d2 < 0 := mul_neg_of_neg_of_pos (by linarith) hd2'
    linarith
  have hγ1 : γ ≤ 1 := by nlinarith
  obtain ⟨ε, hε0, hε2, hε3⟩ := exists_eps (d1 := d1) (d2 := d2) (δ := δ) hd2 hδd
  obtain ⟨c, hc0, hlin⟩ := exists_linear_rate hd1 hd2 hε0 hγ0 hδd2 hy hf
  classical
  let f : ℕ → ℕ → ℝ := fun u s =>
    if 0 < s ∧ (s : ℝ) ≤ ε * ((d2 * u : ℕ) : ℝ) then term d1 d2 δ u s else 0
  have hf0 : ∀ u s, 0 ≤ f u s := by
    intro u s; simp only [f]; split_ifs
    · exact term_nonneg ..
    · exact le_rfl
  have hfb : ∀ᶠ u : ℕ in atTop, ∀ s, ‖f u s‖ ≤ (1 / 2 : ℝ) ^ s := by
    filter_upwards [eventually_gt_atTop 0] with u hu s
    rw [Real.norm_of_nonneg (hf0 u s)]
    simp only [f]; split_ifs with h
    · exact term_le_half_pow hd1 hd2 hδ0 hδ1 hδd hε2 hε3 hu h.1 h.2
    · positivity
  have hsummable : Summable fun s : ℕ => (1 / 2 : ℝ) ^ s :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hT1 : Tendsto (fun u => ∑' s, f u s) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ : ℕ => (0 : ℝ)) hsummable
      (fun s => ?_) hfb
    · simpa using this
    · rcases Nat.eq_zero_or_pos s with rfl | hs
      · simp [f]
      · refine squeeze_zero (fun u => hf0 u s) (fun u => ?_)
          (tendsto_term_fixed (d2 := d2) hd1 hd2 hδ0 hδ1 hδd hs)
        simp only [f]; split_ifs
        · exact le_rfl
        · exact term_nonneg ..
  have hT2 : Tendsto (fun u : ℕ => (((d2 * u : ℕ) : ℝ) + 1) *
      ((((d1 * (d2 * u) : ℕ) : ℝ) + 1) * Real.exp (-c * ((d2 * u : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have hpoly : ∀ k : ℕ, Tendsto (fun x : ℝ => x ^ k * Real.exp (-c * x)) atTop (𝓝 0) := by
      intro k
      have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) c hc0
      simpa [Real.rpow_natCast] using this
    have hcomb : Tendsto (fun x : ℝ => d1 * (x ^ 2 * Real.exp (-c * x)) +
        (d1 + 1) * (x ^ 1 * Real.exp (-c * x)) + x ^ 0 * Real.exp (-c * x)) atTop (𝓝 0) := by
      have := (((hpoly 2).const_mul (d1 : ℝ)).add ((hpoly 1).const_mul ((d1 : ℝ) + 1))).add (hpoly 0)
      simpa using this
    have hsub : Tendsto (fun u : ℕ => ((d2 * u : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' hd2)
    refine (hcomb.comp hsub).congr fun u => ?_
    simp only [Function.comp]
    push_cast; ring
  have hT := hT1.add hT2
  rw [add_zero] at hT
  refine squeeze_zero' (Eventually.of_forall fun u => Finset.sum_nonneg fun s _ => term_nonneg ..)
    ?_ hT
  filter_upwards [hlin, hfb, eventually_gt_atTop 0] with u hlinu hfbu hu
  set N := Nat.floor (γ * ((d2 * u : ℕ) : ℝ))
  set R : ℝ := (((d1 * (d2 * u) : ℕ) : ℝ) + 1) * Real.exp (-c * ((d2 * u : ℕ) : ℝ)) with hR
  have hR0 : 0 ≤ R := by positivity
  have hNle : (N : ℝ) ≤ γ * ((d2 * u : ℕ) : ℝ) := Nat.floor_le (by positivity)
  have hpt : ∀ s ∈ Finset.Icc 2 N, term d1 d2 δ u s ≤ f u s + R := by
    intro s hs
    obtain ⟨h2, hN⟩ := Finset.mem_Icc.mp hs
    have hsγ : (s : ℝ) ≤ γ * ((d2 * u : ℕ) : ℝ) := le_trans (by exact_mod_cast hN) hNle
    by_cases hsε : (s : ℝ) ≤ ε * ((d2 * u : ℕ) : ℝ)
    · have : f u s = term d1 d2 δ u s := by
        simp only [f]; exact ite_eq_left ⟨by omega, hsε⟩
      rw [this]; linarith
    · have := hlinu s (not_le.mp hsε) hsγ
      linarith [hf0 u s]
  have hsumf : Summable (f u) := Summable.of_norm_bounded hsummable hfbu
  calc ∑ s ∈ Finset.Icc 2 N, term d1 d2 δ u s
      ≤ ∑ s ∈ Finset.Icc 2 N, (f u s + R) := Finset.sum_le_sum hpt
    _ = ∑ s ∈ Finset.Icc 2 N, f u s + ((Finset.Icc 2 N).card : ℝ) * R := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑' s, f u s + (((d2 * u : ℕ) : ℝ) + 1) * R := by
        refine add_le_add (hsumf.sum_le_tsum _ fun s _ => hf0 u s)
          (mul_le_mul_of_nonneg_right ?_ hR0)
        have h1 : ((Finset.Icc 2 N).card : ℝ) ≤ (N : ℝ) + 1 := by
          rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - 2 ≤ N + 1)
        have h2 : (N : ℝ) ≤ ((d2 * u : ℕ) : ℝ) :=
          hNle.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (d2 * u)])
        linarith

end

/-- **Cited (Bollobás 1980; McKay 1985).** Along `n₀ = d_c u`, `m₀ = d_v u`, a uniform pairing of
the stubs of the `(d_v, d_c)`-biregular configuration model is simple with asymptotic probability
`exp(-(d_v - 1)(d_c - 1)/2)`. -/
def SimplePairingLimit (dv dc : ℕ) : Prop :=
  open Classical in
  Tendsto (fun u : ℕ =>
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin (dv * (dc * u))) =>
      IsSimplePairing (dv := dv) (dc := dc) (n0 := dc * u) (m0 := dv * u) rfl
        (Nat.mul_left_comm dc dv u) σ).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin (dv * (dc * u)))) : ℝ))
    atTop (𝓝 (Real.exp (-(((dv : ℝ) - 1) * ((dc : ℝ) - 1)) / 2)))

/-- **Theorem 6(c).** Let `δ_A d_v > 1`, `δ_B d_c > 1`, and let both exponents be negative on
`(0, γ_A]` and `(0, γ_B]`, where all entropy arguments are in `[0, 1]` (the four domain
hypotheses). Given the cited simplicity limit, for all large `u` there is a simple
`(d_v, d_c)`-biregular two-sided `(γ_A, δ_A, γ_B, δ_B)`-expander with `n₀ = d_c u` and
`m₀ = d_v u`, and its hypergraph product has `(d_v² + d_c²) u²` qubits. -/
theorem thm6c_expanders_exist {dv dc : ℕ} (hdv : 0 < dv) (hdc : 0 < dc) {γA δA γB δB : ℝ}
    (hγA : 0 < γA) (hγB : 0 < γB) (hA : 1 < δA * dv) (hB : 1 < δB * dc)
    (hdomA : 1 ≤ (1 - δA) * dc) (hdomA' : (1 - δA) * dc * γA ≤ 1)
    (hdomB : 1 ≤ (1 - δB) * dv) (hdomB' : (1 - δB) * dv * γB ≤ 1)
    (hfA : ∀ α : ℝ, 0 < α → α ≤ γA → fExp dv dc δA α < 0)
    (hfB : ∀ α : ℝ, 0 < α → α ≤ γB → fExp dc dv δB α < 0)
    (hBM : SimplePairingLimit dv dc) :
    ∀ᶠ u : ℕ in atTop,
      (∃ G : HgpAbelConfinement.BipartiteExpander (Fin (dc * u)) (Fin (dv * u)),
        G.dv = dv ∧ G.dc = dc ∧ G.γA = γA ∧ G.δA = δA ∧ G.γB = γB ∧ G.δB = δB) ∧
      Fintype.card ((Fin (dc * u) × Fin (dc * u)) ⊕ (Fin (dv * u) × Fin (dv * u))) =
        (dv ^ 2 + dc ^ 2) * u ^ 2 := by
  classical
  have hdv' : (0 : ℝ) < dv := Nat.cast_pos.mpr hdv
  have hdc' : (0 : ℝ) < dc := Nat.cast_pos.mpr hdc
  have hsA := tendsto_union_bound hdv hdc hγA hA hdomA hdomA' hfA
  have hsB := tendsto_union_bound hdc hdv hγB hB hdomB hdomB' hfB
  have hsum := hsA.add hsB
  rw [add_zero] at hsum
  have hlt := hsum.eventually_lt hBM (Real.exp_pos _)
  filter_upwards [hlt] with u hu
  refine ⟨?_, by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring⟩
  have hEB : dc * (dv * u) = dv * (dc * u) := Nat.mul_left_comm dc dv u
  have hbA := config_model_bad_A_prob_le (dv := dv) (dc := dc) (n0 := dc * u) (m0 := dv * u)
    (E := dv * (dc * u)) (kMax := Nat.floor (γA * ((dc * u : ℕ) : ℝ))) (δA := δA) hdv hdc rfl hEB
  have hbB := config_model_bad_A_prob_le (dv := dc) (dc := dv) (n0 := dv * u) (m0 := dc * u)
    (E := dv * (dc * u)) (kMax := Nat.floor (γB * ((dv * u : ℕ) : ℝ))) (δA := δB) hdc hdv hEB rfl
  dsimp only at hbA hbB
  set BadA := Finset.univ.filter fun σ : Equiv.Perm (Fin (dv * (dc * u))) =>
    ∃ s ∈ Finset.Icc 2 (Nat.floor (γA * ((dc * u : ℕ) : ℝ))),
      ∃ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (dc * u))),
        ∃ T ∈ Finset.powersetCard (Nat.floor ((1 - δA) * (dv : ℝ) * (s : ℝ)))
            (Finset.univ : Finset (Fin (dv * u))),
          ∀ e ∈ stubs (d := dv) (n0 := dc * u) rfl S, σ e ∈ stubs hEB T with hBadA
  set BadB0 := Finset.univ.filter fun σ : Equiv.Perm (Fin (dv * (dc * u))) =>
    ∃ s ∈ Finset.Icc 2 (Nat.floor (γB * ((dv * u : ℕ) : ℝ))),
      ∃ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (dv * u))),
        ∃ T ∈ Finset.powersetCard (Nat.floor ((1 - δB) * (dc : ℝ) * (s : ℝ)))
            (Finset.univ : Finset (Fin (dc * u))),
          ∀ e ∈ stubs hEB S, σ e ∈ stubs (d := dv) (n0 := dc * u) rfl T with hBadB0
  let BadB : Finset (Equiv.Perm (Fin (dv * (dc * u)))) :=
    Finset.univ.filter fun σ => σ⁻¹ ∈ BadB0
  have hcardB : BadB.card = BadB0.card := by
    refine Finset.card_bij (fun σ _ => σ⁻¹) (fun σ hσ => (Finset.mem_filter.mp hσ).2)
      (fun _ _ _ _ h => inv_injective h) fun σ hσ =>
        ⟨σ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [inv_inv]⟩, inv_inv σ⟩
  have hsumB : ∑ s ∈ Finset.Icc 2 (Nat.floor (γB * ((dv * u : ℕ) : ℝ))), term dc dv δB u s =
      ∑ s ∈ Finset.Icc 2 (Nat.floor (γB * ((dv * u : ℕ) : ℝ))),
        (((dv * u).choose s : ℕ) : ℝ) *
          (((dc * u).choose (Nat.floor ((1 - δB) * (dc : ℝ) * (s : ℝ))) : ℕ) : ℝ) *
          (((dv * Nat.floor ((1 - δB) * (dc : ℝ) * (s : ℝ))).choose (dc * s) : ℕ) : ℝ) /
            (((dv * (dc * u)).choose (dc * s) : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun s _ => by unfold term tOf; rw [hEB]
  obtain ⟨σ, hsimp, hnA, hnB⟩ := exists_simple_good_pairing _ BadA BadB
    (lt_of_le_of_lt (add_le_add hbA (by rw [hcardB]; exact hbB.trans_eq hsumB.symm)) hu)
  have hδA0 : 0 ≤ δA := by
    by_contra h
    have : δA * dv ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le hdv'.le
    linarith
  have hδB0 : 0 ≤ δB := by
    by_contra h
    have : δB * dc ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le hdc'.le
    linarith
  have hfloor : ∀ {a b : ℕ} {γ δ : ℝ}, 0 < a → 1 ≤ (1 - δ) * b → (1 - δ) * b * γ ≤ 1 → ∀ s : ℕ,
      (s : ℝ) ≤ γ * ((b * u : ℕ) : ℝ) → Nat.floor ((1 - δ) * (a : ℝ) * (s : ℝ)) ≤ a * u := by
    intro a b γ δ ha h1 h2 s hs
    have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hδ : 0 ≤ 1 - δ := by
      by_contra h
      have : (1 - δ) * b ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (Nat.cast_nonneg _)
      linarith
    refine Nat.floor_le_of_le ?_
    calc (1 - δ) * (a : ℝ) * s ≤ (1 - δ) * a * (γ * ((b * u : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = ((1 - δ) * b * γ) * (a * u) := by push_cast; ring
      _ ≤ 1 * (a * u) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ((a * u : ℕ) : ℝ) := by push_cast; ring
  refine ⟨simplePairingToExpander (γA := γA) (δA := δA) (γB := γB) (δB := δB) hdv hdc rfl hEB
    hδA0 hδB0 (hfloor hdv hdomA hdomA') (hfloor hdc hdomB hdomB') σ
    (Finset.mem_filter.mp hsimp).2 ?_ ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro s hs2 hsγ S hS T hT hall
    exact hnA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s,
      Finset.mem_Icc.mpr ⟨hs2, Nat.le_floor hsγ⟩, S, hS, T, hT, hall⟩)
  · intro s hs2 hsγ T hT S hS hall
    exact hnB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, s, Finset.mem_Icc.mpr ⟨hs2, Nat.le_floor hsγ⟩, T, hT, S, hS, hall⟩⟩)

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ConfigModelLimit
