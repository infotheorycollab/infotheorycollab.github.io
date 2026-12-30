/-
# Lemma 5 (Gain–Loss Bounds) and Theorem 2 for Antitone Density-Quantiles

This module proves Lemma 5 (`lem:gain-loss`) of *The Sharp Constant in the Reverse Entropy
Power Inequality for Log-Concave Random Variables on the Line* and derives the normalized
Gini–entropy inequality with stability term (`G ≤ 1 - x²/9`, with `G = 1` iff `p(u) = 1 - u`)
for any concave, positive, antitone density-quantile function `p` on `(0, 1)` with `∫ log p = -1`.
-/

import Mathlib.Analysis.Complex.ExponentialBounds
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.GiniProfile

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

/-! ### Elementary Helpers -/

/-- For all `t ≥ 0`, `exp t - 1 - t ≤ (t / 2) * (exp t - 1)`. -/
lemma exp_sub_one_sub_le {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t - 1 - t ≤ (t / 2) * (Real.exp t - 1) := by
  set g : ℝ → ℝ := fun s => (s / 2) * (Real.exp s - 1) - (Real.exp s - 1 - s)
  have hderiv : ∀ s : ℝ, HasDerivAt g ((1 + (s - 1) * Real.exp s) / 2) s := fun s => by
    have h1 : HasDerivAt (fun s => s / 2) (1 / 2) s :=
      ((hasDerivAt_id s).div_const 2).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun s => Real.exp s - 1) (Real.exp s) s :=
      ((Real.hasDerivAt_exp s).sub (hasDerivAt_const s 1)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s => Real.exp s - 1 - s) (Real.exp s - 1) s :=
      h2.sub (hasDerivAt_id s)
    exact ((h1.mul h2).sub h3).congr_deriv (by ring)
  have hnn : ∀ s : ℝ, 0 ≤ (1 + (s - 1) * Real.exp s) / 2 := fun s => by
    have h1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos s).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos s).ne'] at h2
    linarith
  have hmono : Monotone g := monotone_of_deriv_nonneg (fun s => (hderiv s).differentiableAt)
    (fun s => by rw [(hderiv s).deriv]; exact hnn s)
  have hg0 : g 0 = 0 := by dsimp only [g]; norm_num
  have hge := hmono ht
  rw [hg0] at hge
  dsimp only [g] at hge
  linarith

/-- Structure of a downward-closed subset of `(0, q)` defined by `{u ∈ Ioo 0 q | t < ℓ u}`
for a continuous antitone function `ℓ`. -/
lemma superlevel_Ioo_sandwich {ℓ : ℝ → ℝ} {q t : ℝ}
    (hant : AntitoneOn ℓ (Ioo (0 : ℝ) 1)) (hq : q ∈ Ioo (0 : ℝ) 1) :
    let S := {u ∈ Ioo (0 : ℝ) q | t < ℓ u}
    let z := volume.real S
    Ioo 0 z ⊆ S ∧ S ⊆ Ioc 0 z ∧ 0 ≤ z ∧ z ≤ q := by
  intro S z
  have hS_sub : S ⊆ Ioo 0 q := fun u hu => hu.1
  have hz_nn : 0 ≤ z := ENNReal.toReal_nonneg
  have hz_le : z ≤ q := by
    dsimp only [z]
    have h1 : volume S ≤ volume (Ioo (0 : ℝ) q) := measure_mono hS_sub
    have h2 : volume.real S ≤ volume.real (Ioo (0 : ℝ) q) :=
      ENNReal.toReal_mono measure_Ioo_lt_top.ne h1
    unfold Measure.real at h2
    rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hq.1.le] at h2
    exact h2
  -- `S` is downward-closed inside `(0, q)`: if `u ∈ S` and `0 < v ≤ u`, then `v ∈ S`.
  have hdown : ∀ u ∈ S, ∀ v : ℝ, 0 < v → v ≤ u → v ∈ S := fun u hu v hv0 hvu => by
    refine ⟨⟨hv0, lt_of_le_of_lt hvu hu.1.2⟩, ?_⟩
    have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv0, lt_trans (lt_of_le_of_lt hvu hu.1.2) hq.2⟩
    have hu01 : u ∈ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hq.2.le hu.1
    exact lt_of_lt_of_le hu.2 (hant hv01 hu01 hvu)
  -- `S ⊆ Ioc 0 z`: if `u ∈ S`, then `Ioo 0 u ⊆ S`, so `u = volume.real (Ioo 0 u) ≤ volume.real S = z`.
  have hsub_Ioc : S ⊆ Ioc 0 z := fun u hu => by
    refine ⟨hu.1.1, ?_⟩
    have h1 : Ioo 0 u ⊆ S := fun v hv => hdown u hu v hv.1 hv.2.le
    have h2 : volume (Ioo 0 u) ≤ volume S := measure_mono h1
    have h3 : volume.real (Ioo 0 u) ≤ volume.real S :=
      ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono hS_sub) measure_Ioo_lt_top).ne h2
    unfold Measure.real at h3
    rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hu.1.1.le] at h3
    exact h3
  -- `Ioo 0 z ⊆ S`: if `0 < u < z` and `u ∉ S`, then `S ⊆ Ioo 0 u` (by downward closure), so `z ≤ u`, contradiction.
  have hIoo_sub : Ioo 0 z ⊆ S := fun u hu => by
    by_contra hnot
    have hsub : S ⊆ Ioo 0 u := fun v hv => by
      refine ⟨hv.1.1, ?_⟩
      by_contra hge
      exact hnot (hdown v hv u hu.1 (not_lt.mp hge))
    have h2 : volume S ≤ volume (Ioo 0 u) := measure_mono hsub
    have h3 : volume.real S ≤ volume.real (Ioo 0 u) := ENNReal.toReal_mono measure_Ioo_lt_top.ne h2
    unfold Measure.real at h3
    rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hu.1.le] at h3
    dsimp only [z, Measure.real] at hu; linarith [hu.2]
  exact ⟨hIoo_sub, hsub_Ioc, hz_nn, hz_le⟩

/-- Structure of an upward-closed subset of `(q, 1)` defined by `{u ∈ Ioo q 1 | ℓ u < -t}`
for a continuous antitone function `ℓ`. -/
lemma sublevel_Ioo_sandwich {ℓ : ℝ → ℝ} {q t : ℝ}
    (hant : AntitoneOn ℓ (Ioo (0 : ℝ) 1)) (hq : q ∈ Ioo (0 : ℝ) 1) :
    let S := {u ∈ Ioo q (1 : ℝ) | ℓ u < -t}
    let w := volume.real S
    Ioo (1 - w) 1 ⊆ S ∧ S ⊆ Ico (1 - w) 1 ∧ 0 ≤ w ∧ w ≤ 1 - q := by
  intro S w
  have hS_sub : S ⊆ Ioo q 1 := fun u hu => hu.1
  have hw_nn : 0 ≤ w := ENNReal.toReal_nonneg
  have hw_le : w ≤ 1 - q := by
    dsimp only [w]
    have h1 : volume S ≤ volume (Ioo q 1) := measure_mono hS_sub
    have h2 : volume.real S ≤ volume.real (Ioo q 1) :=
      ENNReal.toReal_mono measure_Ioo_lt_top.ne h1
    unfold Measure.real at h2
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hq.2])] at h2
    exact h2
  have hup : ∀ u ∈ S, ∀ v : ℝ, u ≤ v → v < 1 → v ∈ S := fun u hu v huv hv1 => by
    refine ⟨⟨lt_of_lt_of_le hu.1.1 huv, hv1⟩, ?_⟩
    have hu01 : u ∈ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left hq.1.le hu.1
    have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hq.1 (lt_of_lt_of_le hu.1.1 huv), hv1⟩
    exact lt_of_le_of_lt (hant hu01 hv01 huv) hu.2
  have hsub_Ico : S ⊆ Ico (1 - w) 1 := fun u hu => by
    refine ⟨?_, hu.1.2⟩
    have h1 : Ioo u 1 ⊆ S := fun v hv => hup u hu v hv.1.le hv.2
    have h2 : volume (Ioo u 1) ≤ volume S := measure_mono h1
    have h3 : volume.real (Ioo u 1) ≤ volume.real S :=
      ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono hS_sub) measure_Ioo_lt_top).ne h2
    unfold Measure.real at h3
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hu.1.2])] at h3
    dsimp only [w, Measure.real]; linarith
  have hIoo_sub : Ioo (1 - w) 1 ⊆ S := fun u hu => by
    by_contra hnot
    have hsub : S ⊆ Ioo u 1 := fun v hv => by
      refine ⟨?_, hv.1.2⟩
      by_contra hle
      exact hnot (hup v hv u (not_lt.mp hle) hu.2)
    have h2 : volume S ≤ volume (Ioo u 1) := measure_mono hsub
    have h3 : volume.real S ≤ volume.real (Ioo u 1) := ENNReal.toReal_mono measure_Ioo_lt_top.ne h2
    unfold Measure.real at h3
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hu.2])] at h3
    dsimp only [w, Measure.real] at hu; linarith [hu.1]
  exact ⟨hIoo_sub, hsub_Ico, hw_nn, hw_le⟩

/-! ### Section 1: Lemma 5 (Gain Bound) -/

/-- **Lemma 5 (Gain bound):**
Under the hypotheses of Lemma 4, `gain = ∫_0^1 2 u (exp(ℓ_+(u)) - 1) du` satisfies
`gain ≤ q * A + A² / 2 - J / 2`. -/
theorem profile_gain_le {ℓ : ℝ → ℝ} {q : ℝ}
    (hcont : ContinuousOn ℓ (Ioo (0 : ℝ) 1))
    (hant : AntitoneOn ℓ (Ioo (0 : ℝ) 1))
    (hinc : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ →
      Real.log ((1 - u₂) / (1 - u₁)) ≤ ℓ u₂ - ℓ u₁ ∧ ℓ u₂ - ℓ u₁ ≤ 0)
    (hint : IntegrableOn ℓ (Ioo (0 : ℝ) 1) volume)
    (hle1 : ∀ u ∈ Ioo (0 : ℝ) 1, ℓ u ≤ 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hq0 : ℓ q = 0)
    (hA_le_1mq : (∫ u in Ioo (0 : ℝ) 1, max (ℓ u) 0) ≤ 1 - q) :
    let ℓp := fun u => max (ℓ u) 0
    let A := ∫ u in Ioo (0 : ℝ) 1, ℓp u
    let P := ∫ u in Ioo (0 : ℝ) 1, 2 * u * ℓp u
    let J := q * A - P
    let gain := ∫ u in Ioo (0 : ℝ) 1, 2 * u * (Real.exp (ℓp u) - 1)
    gain ≤ q * A + A ^ 2 / 2 - J / 2 := by
  intro ℓp A P J gain
  set z : ℝ → ℝ := fun t => volume.real {u ∈ Ioo (0 : ℝ) q | t < ℓ u}
  have hz_sand : ∀ t : ℝ, Ioo 0 (z t) ⊆ {u ∈ Ioo (0 : ℝ) q | t < ℓ u} ∧
      {u ∈ Ioo (0 : ℝ) q | t < ℓ u} ⊆ Ioc 0 (z t) ∧ 0 ≤ z t ∧ z t ≤ q :=
    fun t => superlevel_Ioo_sandwich hant hq
  have hz_ant : Antitone z := fun s t hst => by
    dsimp only [z]
    refine ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono (fun u (hu : u ∈ {u ∈ Ioo (0 : ℝ) q | s < ℓ u}) => hu.1)) measure_Ioo_lt_top).ne ?_
    exact measure_mono fun u hu => ⟨hu.1, lt_of_le_of_lt hst hu.2⟩
  have hz_int : IntegrableOn z (Ioo (0 : ℝ) 1) volume := by
    refine (integrableOn_const (C := q) (hs := measure_Ioo_lt_top.ne)).mono'
      hz_ant.measurable.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (hz_sand t).2.2.1]; exact (hz_sand t).2.2.2
  have hz2_int : IntegrableOn (fun t => z t ^ 2) (Ioo (0 : ℝ) 1) volume := by
    refine (integrableOn_const (C := q ^ 2) (hs := measure_Ioo_lt_top.ne)).mono'
      (hz_ant.measurable.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hz_sand t).2.2.1 (hz_sand t).2.2.2 2
  -- Openness (hence measurability) of `{u ∈ Ioo 0 q | t < ℓ u}` and `{(u, t) | u ∈ Ioo 0 q ∧ t < ℓ u}`:
  have hS_open : ∀ t : ℝ, IsOpen {u ∈ Ioo (0 : ℝ) q | t < ℓ u} := fun t => by
    have hcont_q : ContinuousOn ℓ (Ioo (0 : ℝ) q) := hcont.mono (Ioo_subset_Ioo_right hq.2.le)
    exact hcont_q.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  have hprod_open : IsOpen {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) q ∧ p.2 < ℓ p.1} := by
    have hcont_p : ContinuousOn (fun p : ℝ × ℝ => ℓ p.1 - p.2) (Ioo (0 : ℝ) q ×ˢ univ) :=
      (hcont.mono (Ioo_subset_Ioo_right hq.2.le)).comp continuous_fst.continuousOn (fun p (hp : p ∈ Ioo (0 : ℝ) q ×ˢ univ) => hp.1) |>.sub
        continuous_snd.continuousOn
    have hopen := hcont_p.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) (isOpen_Ioi (a := (0 : ℝ)))
    convert hopen using 1
    ext ⟨u, t⟩; simp [sub_pos]
  -- Helper: `∫⁻ u in Ioo 0 q, (if t < ℓ u then ENNReal.ofReal (2 * u) else 0) = ENNReal.ofReal (z t ^ 2)`.
  have hslice_2u : ∀ t : ℝ, ∫⁻ u in Ioo (0 : ℝ) q,
      (if t < ℓ u then ENNReal.ofReal (2 * u) else 0) = ENNReal.ofReal (z t ^ 2) := fun t => by
    have hS := hz_sand t
    have hae : ({u ∈ Ioo (0 : ℝ) q | t < ℓ u} : Set ℝ) =ᵐ[volume] Ioo 0 (z t) := by
      rw [ae_eq_set]
      refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr hS.1, measure_empty]⟩
      have hsub : {u ∈ Ioo (0 : ℝ) q | t < ℓ u} \ Ioo 0 (z t) ⊆ {z t} := fun u ⟨hu1, hu2⟩ => by
        have h1 := hS.2.1 hu1
        simp only [mem_Ioo, not_and, not_lt] at hu2
        exact le_antisymm h1.2 (hu2 h1.1)
      exact measure_mono_null hsub Real.volume_singleton
    have hind : (∫⁻ u in Ioo (0 : ℝ) q, if t < ℓ u then ENNReal.ofReal (2 * u) else 0) =
        ∫⁻ u in {u ∈ Ioo (0 : ℝ) q | t < ℓ u}, ENNReal.ofReal (2 * u) := by
      rw [← lintegral_indicator (hS_open t).measurableSet, ← lintegral_indicator measurableSet_Ioo]
      congr 1; funext u
      by_cases hu : u ∈ Ioo (0 : ℝ) q
      · by_cases ht : t < ℓ u
        · rw [Set.indicator_of_mem hu, ite_eq_left ht,
            Set.indicator_of_mem (show u ∈ {u ∈ Ioo (0 : ℝ) q | t < ℓ u} from ⟨hu, ht⟩)]
        · rw [Set.indicator_of_mem hu, ite_eq_right ht,
            Set.indicator_of_notMem (show u ∉ {u ∈ Ioo (0 : ℝ) q | t < ℓ u} from fun h => ht h.2)]
      · rw [Set.indicator_of_notMem hu,
          Set.indicator_of_notMem (show u ∉ {u ∈ Ioo (0 : ℝ) q | t < ℓ u} from fun h => hu h.1)]
    rw [hind, setLIntegral_congr hae]
    have h2u_int : IntegrableOn (fun u : ℝ => 2 * u) (Ioo 0 (z t)) volume :=
      (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal h2u_int (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; change 0 ≤ 2 * u; linarith [hu.1])]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hS.2.2.1]
    have hd : ∀ u ∈ Set.uIcc 0 (z t), HasDerivAt (fun u => u ^ 2) (2 * u) u := fun u _ =>
      (hasDerivAt_pow 2 u).congr_deriv (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
    ring
  -- Helper: `∫⁻ u in Ioo 0 q, (if t < ℓ u then 1 else 0) = ENNReal.ofReal (z t)`.
  have hslice_1 : ∀ t : ℝ, ∫⁻ u in Ioo (0 : ℝ) q,
      (if t < ℓ u then (1 : ℝ≥0∞) else 0) = ENNReal.ofReal (z t) := fun t => by
    have hind : (∫⁻ u in Ioo (0 : ℝ) q, if t < ℓ u then (1 : ℝ≥0∞) else 0) =
        ∫⁻ u in {u ∈ Ioo (0 : ℝ) q | t < ℓ u}, (1 : ℝ≥0∞) := by
      rw [← lintegral_indicator (hS_open t).measurableSet, ← lintegral_indicator measurableSet_Ioo]
      congr 1; funext u
      by_cases hu : u ∈ Ioo (0 : ℝ) q
      · by_cases ht : t < ℓ u
        · rw [Set.indicator_of_mem hu, ite_eq_left ht,
            Set.indicator_of_mem (show u ∈ {u ∈ Ioo (0 : ℝ) q | t < ℓ u} from ⟨hu, ht⟩)]
        · rw [Set.indicator_of_mem hu, ite_eq_right ht,
            Set.indicator_of_notMem (show u ∉ {u ∈ Ioo (0 : ℝ) q | t < ℓ u} from fun h => ht h.2)]
      · rw [Set.indicator_of_notMem hu,
          Set.indicator_of_notMem (show u ∉ {u ∈ Ioo (0 : ℝ) q | t < ℓ u} from fun h => hu h.1)]
    rw [hind, setLIntegral_one]
    have hfin : volume {u ∈ Ioo (0 : ℝ) q | t < ℓ u} ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (fun u (hu : u ∈ {u ∈ Ioo (0 : ℝ) q | t < ℓ u}) => hu.1)) measure_Ioo_lt_top).ne
    dsimp only [z, Measure.real]
    rw [ENNReal.ofReal_toReal hfin]
  -- Split `(0, 1) = (0, q) ∪ (q, 1)` a.e. (and `ℓp = 0` on `(q, 1)`):
  have hae_split : (Ioo (0 : ℝ) q ∪ Ioo q 1 : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) 1 := by
    have hsub : Ioo (0 : ℝ) q ∪ Ioo q 1 ⊆ Ioo 0 1 := union_subset
      (Ioo_subset_Ioo_right hq.2.le) (Ioo_subset_Ioo_left hq.1.le)
    rw [ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], ?_⟩
    have hdiff : Ioo (0 : ℝ) 1 \ (Ioo 0 q ∪ Ioo q 1) = {q} := by
      ext u; simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff, not_or]
      constructor
      · rintro ⟨⟨h0, h1⟩, hL, hR⟩
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hL ⟨h0, hlt⟩
        · exact hR ⟨hgt, h1⟩
      · rintro rfl; exact ⟨hq, fun h => lt_irrefl _ h.2, fun h => lt_irrefl _ h.1⟩
    rw [hdiff, Real.volume_singleton]
  have hdisj : Disjoint (Ioo (0 : ℝ) q) (Ioo q 1) :=
    Set.disjoint_left.mpr fun u hL hR => not_lt.mpr hL.2.le hR.1
  have hℓp_zero_R : ∀ u ∈ Ioo q 1, ℓp u = 0 := fun u hu =>
    max_eq_right (by have := hant hq (Ioo_subset_Ioo_left hq.1.le hu) hu.1.le; linarith)
  have hℓp_eq_L : ∀ u ∈ Ioo 0 q, ℓp u = ℓ u := fun u hu =>
    max_eq_left (by have := hant (Ioo_subset_Ioo_right hq.2.le hu) hq hu.2.le; linarith)
  -- General Tonelli layer-cake swap on `(Ioo 0 q) × (Ioo 0 1)`:
  have hswap_cake : ∀ (g w : ℝ → ℝ≥0∞), Measurable g → Measurable w →
      (∀ u, g u ≠ ⊤) → (∀ t, w t ≠ ⊤) →
      (∫⁻ t in Ioo (0 : ℝ) 1, w t * ∫⁻ u in Ioo (0 : ℝ) q, if t < ℓ u then g u else 0) =
      ∫⁻ u in Ioo (0 : ℝ) q, g u * ∫⁻ t in Ioo (0 : ℝ) 1, if t < ℓ u then w t else 0 := by
    intro g w hg hw hgtop hwtop
    have hmeas_F : Measurable (fun p : ℝ × ℝ =>
        ({p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) q ∧ p.2 < ℓ p.1}).indicator (fun p => g p.1 * w p.2) p) :=
      (hg.comp measurable_fst |>.mul (hw.comp measurable_snd)).indicator hprod_open.measurableSet
    have hswap := MeasureTheory.lintegral_lintegral_swap
      (μ := volume.restrict (Ioo (0 : ℝ) 1)) (ν := volume.restrict (Ioo (0 : ℝ) q))
      (f := fun t u => ({p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) q ∧ p.2 < ℓ p.1}).indicator (fun p => g p.1 * w p.2) (u, t))
      (hmeas_F.comp measurable_swap).aemeasurable
    have hlhs : (∫⁻ t in Ioo (0 : ℝ) 1, w t * ∫⁻ u in Ioo (0 : ℝ) q, if t < ℓ u then g u else 0) =
        ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) q,
          ({p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) q ∧ p.2 < ℓ p.1}).indicator (fun p => g p.1 * w p.2) (u, t) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      rw [← lintegral_const_mul' (w t) _ (hwtop t)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      by_cases ht : t < ℓ u
      · rw [ite_eq_left ht, Set.indicator_of_mem (show (u, t) ∈ {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) q ∧ p.2 < ℓ p.1} from ⟨hu, ht⟩), mul_comm]
      · rw [ite_eq_right ht, mul_zero, Set.indicator_of_notMem (show (u, t) ∉ {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) q ∧ p.2 < ℓ p.1} from fun h => ht h.2)]
    have hrhs : (∫⁻ u in Ioo (0 : ℝ) q, g u * ∫⁻ t in Ioo (0 : ℝ) 1, if t < ℓ u then w t else 0) =
        ∫⁻ u in Ioo (0 : ℝ) q, ∫⁻ t in Ioo (0 : ℝ) 1,
          ({p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) q ∧ p.2 < ℓ p.1}).indicator (fun p => g p.1 * w p.2) (u, t) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      rw [← lintegral_const_mul' (g u) _ (hgtop u)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      by_cases ht : t < ℓ u
      · rw [ite_eq_left ht, Set.indicator_of_mem (show (u, t) ∈ {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) q ∧ p.2 < ℓ p.1} from ⟨hu, ht⟩)]
      · rw [ite_eq_right ht, mul_zero, Set.indicator_of_notMem (show (u, t) ∉ {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) q ∧ p.2 < ℓ p.1} from fun h => ht h.2)]
    rw [hlhs, hrhs]; exact hswap
  -- Inner `t`-integrals for `u ∈ (0, q)` (where `0 ≤ ℓ u ≤ 1`):
  have ht_int_1 : ∀ u ∈ Ioo (0 : ℝ) q, (∫⁻ t in Ioo (0 : ℝ) 1, if t < ℓ u then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (ℓ u) := fun u hu => by
    have hnn : 0 ≤ ℓ u := by have := hant (Ioo_subset_Ioo_right hq.2.le hu) hq hu.2.le; linarith
    have hle : ℓ u ≤ 1 := hle1 u (Ioo_subset_Ioo_right hq.2.le hu)
    have hset : (fun t => (Ioo (0 : ℝ) 1).indicator (fun t => if t < ℓ u then (1 : ℝ≥0∞) else 0) t) =
        (Ioo 0 (ℓ u)).indicator (fun _ => 1) := by
      funext t
      by_cases ht1 : t ∈ Ioo (0 : ℝ) 1
      · by_cases ht2 : t < ℓ u
        · simp [Set.indicator_of_mem ht1, Set.indicator_of_mem (show t ∈ Ioo 0 (ℓ u) from ⟨ht1.1, ht2⟩), ht2]
        · simp [Set.indicator_of_mem ht1, Set.indicator_of_notMem (show t ∉ Ioo 0 (ℓ u) from fun h => ht2 h.2), ht2]
      · simp [Set.indicator_of_notMem ht1, Set.indicator_of_notMem (show t ∉ Ioo 0 (ℓ u) from fun h => ht1 ⟨h.1, lt_of_lt_of_le h.2 hle⟩)]
    rw [← lintegral_indicator measurableSet_Ioo, hset, lintegral_indicator measurableSet_Ioo,
      setLIntegral_one, Real.volume_Ioo, sub_zero]
  have ht_int_exp : ∀ u ∈ Ioo (0 : ℝ) q, (∫⁻ t in Ioo (0 : ℝ) 1, if t < ℓ u then ENNReal.ofReal (Real.exp t) else 0) =
      ENNReal.ofReal (Real.exp (ℓ u) - 1) := fun u hu => by
    have hnn : 0 ≤ ℓ u := by have := hant (Ioo_subset_Ioo_right hq.2.le hu) hq hu.2.le; linarith
    have hle : ℓ u ≤ 1 := hle1 u (Ioo_subset_Ioo_right hq.2.le hu)
    have hset : (fun t => (Ioo (0 : ℝ) 1).indicator (fun t => if t < ℓ u then ENNReal.ofReal (Real.exp t) else 0) t) =
        (Ioo 0 (ℓ u)).indicator (fun t => ENNReal.ofReal (Real.exp t)) := by
      funext t
      by_cases ht1 : t ∈ Ioo (0 : ℝ) 1
      · by_cases ht2 : t < ℓ u
        · simp [Set.indicator_of_mem ht1, Set.indicator_of_mem (show t ∈ Ioo 0 (ℓ u) from ⟨ht1.1, ht2⟩), ht2]
        · simp [Set.indicator_of_mem ht1, Set.indicator_of_notMem (show t ∉ Ioo 0 (ℓ u) from fun h => ht2 h.2), ht2]
      · simp [Set.indicator_of_notMem ht1, Set.indicator_of_notMem (show t ∉ Ioo 0 (ℓ u) from fun h => ht1 ⟨h.1, lt_of_lt_of_le h.2 hle⟩)]
    rw [← lintegral_indicator measurableSet_Ioo, hset, lintegral_indicator measurableSet_Ioo]
    have hexp_int : IntegrableOn Real.exp (Ioo 0 (ℓ u)) volume :=
      Real.continuous_exp.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hexp_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hnn, integral_exp, Real.exp_zero]
  -- (1) `∫ t in Ioo 0 1, z t = A`
  have hℓp_int : IntegrableOn ℓp (Ioo (0 : ℝ) 1) volume := hint.pos_part
  have hA_eq : ∫ t in Ioo (0 : ℝ) 1, z t = A := by
    have hA_L : A = ∫ u in Ioo 0 q, ℓp u := by
      dsimp only [A]
      rw [← setIntegral_congr_set hae_split,
        setIntegral_union hdisj measurableSet_Ioo (hℓp_int.mono_set (Ioo_subset_Ioo_right hq.2.le))
          (hℓp_int.mono_set (Ioo_subset_Ioo_left hq.1.le)),
        setIntegral_eq_zero_of_forall_eq_zero hℓp_zero_R, add_zero]
    have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo fun _ _ => le_max_right _ _
    have hz_nn_int : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, z t :=
      setIntegral_nonneg measurableSet_Ioo fun t _ => (hz_sand t).2.2.1
    rw [← ENNReal.ofReal_eq_ofReal_iff hz_nn_int hA_nn,
      ofReal_integral_eq_lintegral_ofReal hz_int (Eventually.of_forall fun t => (hz_sand t).2.2.1),
      hA_L, ofReal_integral_eq_lintegral_ofReal (hℓp_int.mono_set (Ioo_subset_Ioo_right hq.2.le))
        (Eventually.of_forall fun _ => le_max_right _ _)]
    have hsw := hswap_cake (fun _ => 1) (fun _ => 1) measurable_const measurable_const
      (fun _ => ENNReal.one_ne_top) (fun _ => ENNReal.one_ne_top)
    simp only [one_mul] at hsw
    calc ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (z t)
        = ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) q, if t < ℓ u then (1 : ℝ≥0∞) else 0 :=
            setLIntegral_congr_fun measurableSet_Ioo fun t _ => (hslice_1 t).symm
      _ = ∫⁻ u in Ioo (0 : ℝ) q, ∫⁻ t in Ioo (0 : ℝ) 1, if t < ℓ u then (1 : ℝ≥0∞) else 0 := hsw
      _ = ∫⁻ u in Ioo (0 : ℝ) q, ENNReal.ofReal (ℓp u) :=
            setLIntegral_congr_fun measurableSet_Ioo fun u hu => by rw [ht_int_1 u hu, hℓp_eq_L u hu]
  -- (2) `∫ t in Ioo 0 1, z t ^ 2 = P`
  have h2u_ℓp_int : IntegrableOn (fun u => 2 * u * ℓp u) (Ioo (0 : ℝ) 1) volume := by
    refine (hint.pos_part.norm.const_mul 2).mono'
      ((continuous_const.mul continuous_id).aestronglyMeasurable.mul hint.pos_part.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_pos (by linarith [hu.1] : 0 < 2 * u)]
    nlinarith [abs_nonneg (ℓp u), hu.2]
  have hP_eq : ∫ t in Ioo (0 : ℝ) 1, z t ^ 2 = P := by
    have hP_L : P = ∫ u in Ioo 0 q, 2 * u * ℓp u := by
      dsimp only [P]
      have hR0 : ∫ u in Ioo q 1, 2 * u * ℓp u = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u hu => by rw [hℓp_zero_R u hu, mul_zero]
      rw [← setIntegral_congr_set hae_split,
        setIntegral_union hdisj measurableSet_Ioo (h2u_ℓp_int.mono_set (Ioo_subset_Ioo_right hq.2.le))
          (h2u_ℓp_int.mono_set (Ioo_subset_Ioo_left hq.1.le)), hR0, add_zero]
    have hP_nn : 0 ≤ P := setIntegral_nonneg measurableSet_Ioo fun u hu => mul_nonneg (by linarith [hu.1]) (le_max_right _ _)
    have hz2_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, z t ^ 2 := setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _
    rw [← ENNReal.ofReal_eq_ofReal_iff hz2_nn hP_nn,
      ofReal_integral_eq_lintegral_ofReal hz2_int (Eventually.of_forall fun _ => sq_nonneg _),
      hP_L, ofReal_integral_eq_lintegral_ofReal (h2u_ℓp_int.mono_set (Ioo_subset_Ioo_right hq.2.le))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact mul_nonneg (by linarith [hu.1]) (le_max_right _ _))]
    have hsw := hswap_cake (fun u => ENNReal.ofReal (2 * u)) (fun _ => 1)
      (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)) measurable_const
      (fun _ => ENNReal.ofReal_ne_top) (fun _ => ENNReal.one_ne_top)
    simp only [one_mul] at hsw
    calc ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (z t ^ 2)
        = ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) q, if t < ℓ u then ENNReal.ofReal (2 * u) else 0 :=
            setLIntegral_congr_fun measurableSet_Ioo fun t _ => (hslice_2u t).symm
      _ = ∫⁻ u in Ioo (0 : ℝ) q, ENNReal.ofReal (2 * u) * ∫⁻ t in Ioo (0 : ℝ) 1, if t < ℓ u then (1 : ℝ≥0∞) else 0 := hsw
      _ = ∫⁻ u in Ioo (0 : ℝ) q, ENNReal.ofReal (2 * u * ℓp u) :=
            setLIntegral_congr_fun measurableSet_Ioo fun u hu => by
              rw [ht_int_1 u hu, hℓp_eq_L u hu, ← ENNReal.ofReal_mul (by linarith [hu.1])]
  -- (3) `∫ t in Ioo 0 1, Real.exp t * z t ^ 2 = gain`
  have hgain_int : IntegrableOn (fun u => 2 * u * (Real.exp (ℓp u) - 1)) (Ioo (0 : ℝ) 1) volume := by
    refine (integrableOn_const (C := 2 * (Real.exp 1 - 1)) (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
    · exact ((continuous_const.mul continuous_id).aestronglyMeasurable).mul
        (((Real.continuous_exp.comp_continuousOn (hcont.sup continuousOn_const)).sub continuousOn_const).aestronglyMeasurable measurableSet_Ioo)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hnn : 0 ≤ Real.exp (ℓp u) - 1 := sub_nonneg.mpr (Real.one_le_exp (le_max_right _ _))
      have hle : Real.exp (ℓp u) - 1 ≤ Real.exp 1 - 1 :=
        sub_le_sub_right (Real.exp_le_exp.mpr (max_le (hle1 u hu) zero_le_one)) 1
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hu.1]) hnn)]
      exact mul_le_mul (by linarith [hu.2]) hle hnn (by norm_num)
  have hexp_z2_int : IntegrableOn (fun t => Real.exp t * z t ^ 2) (Ioo (0 : ℝ) 1) volume := by
    refine (integrableOn_const (C := Real.exp 1 * q ^ 2) (hs := measure_Ioo_lt_top.ne)).mono'
      (Real.continuous_exp.aestronglyMeasurable.mul (hz_ant.measurable.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul (Real.exp_le_exp.mpr ht.2.le)
      (pow_le_pow_left₀ (hz_sand t).2.2.1 (hz_sand t).2.2.2 2) (sq_nonneg _) (Real.exp_pos _).le
  have hgain_eq : ∫ t in Ioo (0 : ℝ) 1, Real.exp t * z t ^ 2 = gain := by
    have hgain_L : gain = ∫ u in Ioo 0 q, 2 * u * (Real.exp (ℓp u) - 1) := by
      dsimp only [gain]
      have hR0 : ∫ u in Ioo q 1, 2 * u * (Real.exp (ℓp u) - 1) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u hu => by rw [hℓp_zero_R u hu, Real.exp_zero, sub_self, mul_zero]
      rw [← setIntegral_congr_set hae_split,
        setIntegral_union hdisj measurableSet_Ioo (hgain_int.mono_set (Ioo_subset_Ioo_right hq.2.le))
          (hgain_int.mono_set (Ioo_subset_Ioo_left hq.1.le)), hR0, add_zero]
    have hgain_nn : 0 ≤ gain := setIntegral_nonneg measurableSet_Ioo fun u hu =>
      mul_nonneg (by linarith [hu.1]) (sub_nonneg.mpr (Real.one_le_exp (le_max_right _ _)))
    have hlhs_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, Real.exp t * z t ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    rw [← ENNReal.ofReal_eq_ofReal_iff hlhs_nn hgain_nn,
      ofReal_integral_eq_lintegral_ofReal hexp_z2_int (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      hgain_L, ofReal_integral_eq_lintegral_ofReal (hgain_int.mono_set (Ioo_subset_Ioo_right hq.2.le))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact mul_nonneg (by linarith [hu.1]) (sub_nonneg.mpr (Real.one_le_exp (le_max_right _ _))))]
    have hsw := hswap_cake (fun u => ENNReal.ofReal (2 * u)) (fun t => ENNReal.ofReal (Real.exp t))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id))
      (ENNReal.measurable_ofReal.comp Real.measurable_exp)
      (fun _ => ENNReal.ofReal_ne_top) (fun _ => ENNReal.ofReal_ne_top)
    calc ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.exp t * z t ^ 2)
        = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.exp t) *
            ∫⁻ u in Ioo (0 : ℝ) q, if t < ℓ u then ENNReal.ofReal (2 * u) else 0 :=
            setLIntegral_congr_fun measurableSet_Ioo fun t _ => by
              rw [hslice_2u t, ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ = ∫⁻ u in Ioo (0 : ℝ) q, ENNReal.ofReal (2 * u) *
            ∫⁻ t in Ioo (0 : ℝ) 1, if t < ℓ u then ENNReal.ofReal (Real.exp t) else 0 := hsw
      _ = ∫⁻ u in Ioo (0 : ℝ) q, ENNReal.ofReal (2 * u * (Real.exp (ℓp u) - 1)) :=
            setLIntegral_congr_fun measurableSet_Ioo fun u hu => by
              rw [ht_int_exp u hu, hℓp_eq_L u hu, ← ENNReal.ofReal_mul (by linarith [hu.1])]
  -- (4) `K t = ∫ s in Ioo 0 t, z s` satisfies `∫ t in Ioo 0 1, K t * z t = A ^ 2 / 2` (by Fubini symmetry!):
  set K : ℝ → ℝ := fun t => ∫ s in Ioo 0 t, z s
  have hK_mono : MonotoneOn K (Ioo (0 : ℝ) 1) := by
    intro s hs t ht hst
    exact setIntegral_mono_set (hz_int.mono_set (Ioo_subset_Ioo_right ht.2.le))
      (Eventually.of_forall fun _ => (hz_sand _).2.2.1) (Eventually.of_forall (Ioo_subset_Ioo_right hst))
  have hK_le_A : ∀ t ∈ Ioo (0 : ℝ) 1, K t ≤ A := fun t ht => by
    rw [← hA_eq]
    exact setIntegral_mono_set hz_int (Eventually.of_forall fun _ => (hz_sand _).2.2.1)
      (Eventually.of_forall (Ioo_subset_Ioo_right ht.2.le))
  have hK_nn : ∀ t, 0 ≤ K t := fun t => setIntegral_nonneg measurableSet_Ioo fun _ _ => (hz_sand _).2.2.1
  have hK_aemeas : AEStronglyMeasurable K (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hmono_cl : Monotone (fun t => if t ≤ 0 then 0 else if t < 1 then K t else A) := by
      intro s t hst
      dsimp only
      split_ifs with hs0 ht0 ht1 hs1 ht0' ht1'
      · exact le_rfl
      · exact hK_nn t
      · exact setIntegral_nonneg measurableSet_Ioo fun _ _ => le_max_right _ _
      · linarith
      · exact hK_mono ⟨lt_of_not_ge hs0, hs1⟩ ⟨lt_of_not_ge ht0', ht1'⟩ hst
      · exact hK_le_A s ⟨lt_of_not_ge hs0, hs1⟩
      · linarith
      · linarith
      · exact le_rfl
    exact hmono_cl.measurable.aestronglyMeasurable.restrict.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [ite_eq_right (not_le.mpr ht.1), ite_eq_left ht.2])
  have hKz_int : IntegrableOn (fun t => K t * z t) (Ioo (0 : ℝ) 1) volume := by
    refine (integrableOn_const (C := A * q) (hs := measure_Ioo_lt_top.ne)).mono'
      (hK_aemeas.mul hz_ant.measurable.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (hK_nn t) (hz_sand t).2.2.1)]
    exact mul_le_mul (hK_le_A t ht) (hz_sand t).2.2.2 (hz_sand t).2.2.1 (hK_nn t |>.trans (hK_le_A t ht))
  have hKz_eq : ∫ t in Ioo (0 : ℝ) 1, K t * z t = A ^ 2 / 2 := by
    set μ := volume.restrict (Ioo (0 : ℝ) 1)
    have hprod_int : Integrable (fun p : ℝ × ℝ => z p.1 * z p.2) (μ.prod μ) := hz_int.mul_prod hz_int
    have hdiag_zero : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        (isClosed_eq continuous_fst continuous_snd).measurableSet
      rw [Measure.prod_apply hdiag_meas]
      have hslice0 : ∀ x : ℝ, μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x => by
        have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
        rw [this]
        dsimp only [μ]; rw [Measure.restrict_apply (measurableSet_singleton x)]
        exact measure_mono_null inter_subset_left Real.volume_singleton
      simp [hslice0]
    have hlt_int : Integrable (fun p : ℝ × ℝ => if p.1 < p.2 then z p.1 * z p.2 else 0) (μ.prod μ) :=
      hprod_int.indicator (measurableSet_lt measurable_fst measurable_snd) |> fun h =>
        h.congr (Eventually.of_forall fun p => by by_cases hp : p.1 < p.2 <;> simp [hp])
    have hgt_int : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then z p.1 * z p.2 else 0) (μ.prod μ) :=
      hprod_int.indicator (measurableSet_lt measurable_snd measurable_fst) |> fun h =>
        h.congr (Eventually.of_forall fun p => by by_cases hp : p.2 < p.1 <;> simp [hp])
    have hsum_ae : (fun p : ℝ × ℝ => (if p.1 < p.2 then z p.1 * z p.2 else 0) +
        (if p.2 < p.1 then z p.1 * z p.2 else 0)) =ᵐ[μ.prod μ] fun p => z p.1 * z p.2 := by
      have hae : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by rw [ae_iff]; simpa using hdiag_zero
      filter_upwards [hae] with p hp
      rcases lt_or_gt_of_ne hp with h1 | h2
      · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr h1.le), add_zero]
      · rw [ite_eq_right (not_lt.mpr h2.le), ite_eq_left h2, zero_add]
    have hswap_lt : ∫ p : ℝ × ℝ, (if p.2 < p.1 then z p.1 * z p.2 else 0) ∂(μ.prod μ) =
        ∫ p : ℝ × ℝ, (if p.1 < p.2 then z p.1 * z p.2 else 0) ∂(μ.prod μ) := by
      have h := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integral_comp
        (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
        (fun p : ℝ × ℝ => if p.1 < p.2 then z p.1 * z p.2 else 0)
      rw [← h]; congr 1; funext p
      change (if p.2 < p.1 then z p.1 * z p.2 else 0) = if p.2 < p.1 then z p.2 * z p.1 else 0
      by_cases hp : p.2 < p.1 <;> simp [hp, mul_comm]
    have htot : ∫ p : ℝ × ℝ, z p.1 * z p.2 ∂(μ.prod μ) = A ^ 2 := by
      rw [integral_prod_mul z z, hA_eq, sq]
    have hlt_eq : ∫ p : ℝ × ℝ, (if p.1 < p.2 then z p.1 * z p.2 else 0) ∂(μ.prod μ) =
        ∫ t in Ioo (0 : ℝ) 1, K t * z t := by
      rw [MeasureTheory.integral_prod_symm _ hlt_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      dsimp only [K]
      rw [← integral_mul_const]
      have hset_eq : (fun s => (Ioo (0 : ℝ) 1).indicator (fun s => if s < t then z s * z t else 0) s) =
          (Ioo 0 t).indicator (fun s => z s * z t) := by
        funext s
        by_cases hs1 : s ∈ Ioo (0 : ℝ) 1
        · by_cases hst : s < t
          · simp [Set.indicator_of_mem hs1, Set.indicator_of_mem (show s ∈ Ioo 0 t from ⟨hs1.1, hst⟩), hst]
          · simp [Set.indicator_of_mem hs1, Set.indicator_of_notMem (show s ∉ Ioo 0 t from fun h => hst h.2), hst]
        · simp [Set.indicator_of_notMem hs1, Set.indicator_of_notMem (show s ∉ Ioo 0 t from fun h => hs1 ⟨h.1, lt_trans h.2 ht.2⟩)]
      rw [← integral_indicator measurableSet_Ioo, hset_eq, integral_indicator measurableSet_Ioo]
    have hadd := integral_add hlt_int hgt_int
    rw [integral_congr_ae hsum_ae, htot, hswap_lt, hlt_eq] at hadd
    linarith
  -- (5) Pointwise bound on `t ∈ (0, 1)`: `exp t * z t ^ 2 ≤ ((q + z t) / 2 + K t) * z t`!
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, Real.exp t * z t ^ 2 ≤ ((q + z t) / 2 + K t) * z t := by
    intro t ht
    have hS := hz_sand t
    rcases eq_or_lt_of_le hS.2.2.1 with hz0 | hz_pos
    · rw [← hz0]; simp
    · -- Since `ℓ q = 0 < t` and `ℓ` is continuous at `q`, `z t < q` and `ℓ (z t) = t`:
      have hzt_lt_q : z t < q := by
        by_contra hge
        have hz_eq_q : z t = q := le_antisymm hS.2.2.2 (not_lt.mp hge)
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont q hq) (t / 2) (half_pos ht.1)
        set u₀ := max (q / 2) (q - δ / 2)
        have hu₀_Ioo : u₀ ∈ Ioo 0 (z t) := ⟨lt_of_lt_of_le (half_pos hq.1) (le_max_left _ _),
          by rw [hz_eq_q]; exact max_lt (half_lt_self hq.1) (by linarith)⟩
        have hlt_t : t < ℓ u₀ := (hS.1 hu₀_Ioo).2
        have hu₀_01 : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_Ioo.1, lt_trans (hz_eq_q ▸ hu₀_Ioo.2) hq.2⟩
        have hdist : dist u₀ q < δ := by
          rw [Real.dist_eq, abs_of_neg (by linarith [hz_eq_q ▸ hu₀_Ioo.2])]
          linarith [le_max_right (q / 2) (q - δ / 2)]
        have hval := hball hu₀_01 hdist
        rw [hq0, Real.dist_eq, sub_zero, abs_lt] at hval
        linarith
      have hzt_01 : z t ∈ Ioo (0 : ℝ) 1 := ⟨hz_pos, lt_trans hzt_lt_q hq.2⟩
      have hℓ_zt : ℓ (z t) = t := by
        -- `ℓ(u) > t` for `u < z t` and `ℓ(u) ≤ t` for `u > z t` in `(0, q)`:
        have hge : t ≤ ℓ (z t) := by
          by_contra hlt; push Not at hlt
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont (z t) hzt_01) ((t - ℓ (z t)) / 2) (by linarith)
          set u₀ := max (z t / 2) (z t - δ / 2)
          have hu₀ : u₀ ∈ Ioo 0 (z t) := ⟨lt_of_lt_of_le (half_pos hz_pos) (le_max_left _ _),
            max_lt (half_lt_self hz_pos) (by linarith)⟩
          have h1 : t < ℓ u₀ := (hS.1 hu₀).2
          have h2 := hball ⟨hu₀.1, lt_trans hu₀.2 hzt_01.2⟩ (by
            rw [Real.dist_eq, abs_of_neg (by linarith [hu₀.2])]; linarith [le_max_right (z t / 2) (z t - δ / 2)])
          rw [Real.dist_eq, abs_lt] at h2; linarith
        have hle : ℓ (z t) ≤ t := by
          by_contra hgt; push Not at hgt
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont (z t) hzt_01) ((ℓ (z t) - t) / 2) (by linarith)
          set u₀ := min ((z t + q) / 2) (z t + δ / 2)
          have hu₀_gt : z t < u₀ := lt_min (by linarith) (by linarith)
          have hu₀_lt : u₀ < q := lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have h2 := hball ⟨lt_trans hz_pos hu₀_gt, lt_trans hu₀_lt hq.2⟩ (by
            rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_right ((z t + q) / 2) (z t + δ / 2)])
          rw [Real.dist_eq, abs_lt] at h2
          have hmem : u₀ ∈ {u ∈ Ioo (0 : ℝ) q | t < ℓ u} := ⟨⟨lt_trans hz_pos hu₀_gt, hu₀_lt⟩, by linarith⟩
          linarith [(hS.2.1 hmem).2]
        exact le_antisymm hle hge
      -- Apply `hinc` between `z t` and `q`: `(1 - q) * exp t ≤ 1 - z t`, i.e., `(1 - q) * (exp t - 1) ≤ q - z t`:
      have hinc_bd := (hinc (z t) hzt_01 q hq hzt_lt_q).1
      rw [hq0, hℓ_zt, zero_sub] at hinc_bd
      have h1mq_exp : (1 - q) * Real.exp t ≤ 1 - z t := by
        have h1 : Real.exp (Real.log ((1 - q) / (1 - z t))) ≤ Real.exp (-t) := Real.exp_le_exp.mpr hinc_bd
        rw [Real.exp_log (div_pos (by linarith [hq.2]) (by linarith [hzt_01.2])), Real.exp_neg] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
        rw [inv_mul_cancel₀ (Real.exp_pos t).ne'] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 (by linarith [hzt_01.2] : 0 ≤ 1 - z t)
        have hl : (1 - z t) * ((1 - q) / (1 - z t) * Real.exp t) = (1 - q) * Real.exp t := by
          field_simp [(by linarith [hzt_01.2] : 1 - z t ≠ 0)]
        linarith
      have hq_sub_z : (1 - q) * (Real.exp t - 1) ≤ q - z t := by linarith
      -- Since `z` is antitone, `t * z t ≤ K t ≤ A ≤ 1 - q`:
      have htz_le_K : t * z t ≤ K t := by
        dsimp only [K]
        have h1 : t * z t = ∫ _s in Ioo 0 t, z t := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht.1.le, smul_eq_mul]
        rw [h1]
        exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          (hz_int.mono_set (Ioo_subset_Ioo_right ht.2.le)) measurableSet_Ioo fun s hs => hz_ant hs.2.le
      have htz_le_1mq : t * z t ≤ 1 - q := htz_le_K.trans ((hK_le_A t ht).trans hA_le_1mq)
      have hchord := exp_sub_one_sub_le ht.1.le
      have hexp_z : Real.exp t * z t ≤ (q + z t) / 2 + K t := by
        have h1 : z t * (Real.exp t - 1 - t) ≤ (1 / 2) * (t * z t) * (Real.exp t - 1) := by
          have := mul_le_mul_of_nonneg_left hchord hz_pos.le
          linarith
        have h2 : (1 / 2) * (t * z t) * (Real.exp t - 1) ≤ (1 / 2) * (1 - q) * (Real.exp t - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htz_le_1mq (by norm_num))
            (sub_nonneg.mpr (Real.one_le_exp ht.1.le))
        linarith
      have hmul := mul_le_mul_of_nonneg_right hexp_z hz_pos.le
      linarith [show Real.exp t * z t ^ 2 = (Real.exp t * z t) * z t by ring]
  -- (6) Integrate `hpt` over `t ∈ (0, 1)`:
  have hrhs_int : IntegrableOn (fun t => ((q + z t) / 2 + K t) * z t) (Ioo (0 : ℝ) 1) volume := by
    have h1 : IntegrableOn (fun t => (q / 2) * z t + (1 / 2) * z t ^ 2 + K t * z t) (Ioo (0 : ℝ) 1) volume :=
      ((hz_int.const_mul (q / 2)).add (hz2_int.const_mul (1 / 2))).add hKz_int
    exact h1.congr_fun (fun t _ => by change (q / 2) * z t + (1 / 2) * z t ^ 2 + K t * z t = ((q + z t) / 2 + K t) * z t; ring) measurableSet_Ioo
  have hrhs_eval : ∫ t in Ioo (0 : ℝ) 1, ((q + z t) / 2 + K t) * z t = q * A + A ^ 2 / 2 - J / 2 := by
    have hcongr : ∀ t ∈ Ioo (0 : ℝ) 1, ((q + z t) / 2 + K t) * z t =
        (q / 2) * z t + (1 / 2) * z t ^ 2 + K t * z t := fun t _ => by ring
    have hsum12 : IntegrableOn (fun t => (q / 2) * z t + (1 / 2) * z t ^ 2) (Ioo (0 : ℝ) 1) volume :=
      (hz_int.const_mul (q / 2)).add (hz2_int.const_mul (1 / 2))
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      integral_add hsum12 hKz_int,
      integral_add (hz_int.const_mul (q / 2)) (hz2_int.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul, hA_eq, hP_eq, hKz_eq]
    dsimp only [J]; ring
  calc gain = ∫ t in Ioo (0 : ℝ) 1, Real.exp t * z t ^ 2 := hgain_eq.symm
    _ ≤ ∫ t in Ioo (0 : ℝ) 1, ((q + z t) / 2 + K t) * z t :=
        setIntegral_mono_on hexp_z2_int hrhs_int measurableSet_Ioo hpt
    _ = q * A + A ^ 2 / 2 - J / 2 := hrhs_eval

/-! ### Section 2: Lemma 5 (Loss Bounds) -/

set_option maxHeartbeats 800000 in
/-- **Lemma 5 (Loss bounds):**
Under the hypotheses of Lemma 4, `loss = ∫_0^1 2 u (1 - exp(-ℓ_-(u))) du` satisfies
`A / 2 ≤ loss`, and if `1 / 4 ≤ q`, then `A - A² / 3 ≤ loss`. -/
theorem profile_loss_ge {ℓ : ℝ → ℝ} {q : ℝ}
    (hcont : ContinuousOn ℓ (Ioo (0 : ℝ) 1))
    (hant : AntitoneOn ℓ (Ioo (0 : ℝ) 1))
    (hinc : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ →
      Real.log ((1 - u₂) / (1 - u₁)) ≤ ℓ u₂ - ℓ u₁ ∧ ℓ u₂ - ℓ u₁ ≤ 0)
    (hint : IntegrableOn ℓ (Ioo (0 : ℝ) 1) volume)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hq0 : ℓ q = 0)
    (hℓm_eq_A : (∫ u in Ioo (0 : ℝ) 1, max (-ℓ u) 0) = ∫ u in Ioo (0 : ℝ) 1, max (ℓ u) 0) :
    let ℓm := fun u => max (-ℓ u) 0
    let A := ∫ u in Ioo (0 : ℝ) 1, max (ℓ u) 0
    let loss := ∫ u in Ioo (0 : ℝ) 1, 2 * u * (1 - Real.exp (-ℓm u))
    A / 2 ≤ loss ∧ (1 / 4 ≤ q → A - A ^ 2 / 3 ≤ loss) := by
  intro ℓm A loss
  set w : ℝ → ℝ := fun t => volume.real {u ∈ Ioo q (1 : ℝ) | ℓ u < -t}
  have hw_sand : ∀ t : ℝ, Ioo (1 - w t) 1 ⊆ {u ∈ Ioo q (1 : ℝ) | ℓ u < -t} ∧
      {u ∈ Ioo q (1 : ℝ) | ℓ u < -t} ⊆ Ico (1 - w t) 1 ∧ 0 ≤ w t ∧ w t ≤ 1 - q :=
    fun t => sublevel_Ioo_sandwich hant hq
  have hw_ant : Antitone w := fun s t hst => by
    dsimp only [w]
    refine ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono (fun u (hu : u ∈ {u ∈ Ioo q (1 : ℝ) | ℓ u < -s}) => hu.1)) measure_Ioo_lt_top).ne ?_
    exact measure_mono fun u hu => ⟨hu.1, lt_of_lt_of_le hu.2 (by linarith)⟩
  -- Openness of `{u ∈ Ioo q 1 | ℓ u < -t}` and `{(u, t) | u ∈ Ioo q 1 ∧ ℓ u < -t}`:
  have hS_open : ∀ t : ℝ, IsOpen {u ∈ Ioo q (1 : ℝ) | ℓ u < -t} := fun t => by
    have hcont_q : ContinuousOn ℓ (Ioo q (1 : ℝ)) := hcont.mono (Ioo_subset_Ioo_left hq.1.le)
    exact hcont_q.isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  have hprod_open : IsOpen {p : ℝ × ℝ | p.1 ∈ Ioo q (1 : ℝ) ∧ ℓ p.1 < -p.2} := by
    have hcont_p : ContinuousOn (fun p : ℝ × ℝ => ℓ p.1 + p.2) (Ioo q (1 : ℝ) ×ˢ univ) :=
      (hcont.mono (Ioo_subset_Ioo_left hq.1.le)).comp continuous_fst.continuousOn (fun p (hp : p ∈ Ioo q (1 : ℝ) ×ˢ univ) => hp.1) |>.add
        continuous_snd.continuousOn
    have hopen := hcont_p.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) (isOpen_Iio (a := (0 : ℝ)))
    convert hopen using 1
    ext ⟨u, t⟩; simp [lt_neg_iff_add_neg]
  -- Key exponential decay: for `t ≥ 0, v > 0`, `w (t + v) ≤ exp (-v) * w t`:
  have hw_decay : ∀ t v : ℝ, 0 ≤ t → 0 < v → w (t + v) ≤ Real.exp (-v) * w t := by
    intro t v ht hv
    have hSt := hw_sand t
    have hStv := hw_sand (t + v)
    rcases eq_or_lt_of_le hStv.2.2.1 with h0 | hpos
    · rw [← h0]; exact mul_nonneg (Real.exp_pos _).le hSt.2.2.1
    · -- `1 - w (t + v) ∈ (q, 1)` and `ℓ (1 - w (t + v)) = -(t + v)`:
      have hgt_q : q < 1 - w (t + v) := by
        by_contra hle
        have heq_q : 1 - w (t + v) = q := le_antisymm (not_lt.mp hle) (by linarith [hStv.2.2.2])
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont q hq) ((t + v) / 2) (by linarith)
        set u₀ := min ((q + 1) / 2) (q + δ / 2)
        have hu₀_Ioo : u₀ ∈ Ioo (1 - w (t + v)) 1 := by
          rw [heq_q]; exact ⟨lt_min (by linarith [hq.2]) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith [hq.2])⟩
        have hlt_tv : ℓ u₀ < -(t + v) := (hStv.1 hu₀_Ioo).2
        have hdist : dist u₀ q < δ := by
          rw [Real.dist_eq, abs_of_pos (by linarith [heq_q ▸ hu₀_Ioo.1])]
          linarith [min_le_right ((q + 1) / 2) (q + δ / 2)]
        have hval := hball ⟨lt_trans hq.1 (heq_q ▸ hu₀_Ioo.1), hu₀_Ioo.2⟩ hdist
        rw [hq0, Real.dist_eq, sub_zero, abs_lt] at hval; linarith
      have hu2_01 : 1 - w (t + v) ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hq.1 hgt_q, by linarith⟩
      have hℓ_u2 : ℓ (1 - w (t + v)) = -(t + v) := by
        have hle : ℓ (1 - w (t + v)) ≤ -(t + v) := by
          by_contra hgt; push Not at hgt
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont _ hu2_01)
            ((ℓ (1 - w (t + v)) + (t + v)) / 2) (by linarith)
          set u₀ := min (1 - w (t + v) / 2) (1 - w (t + v) + δ / 2)
          have hu₀ : u₀ ∈ Ioo (1 - w (t + v)) 1 := ⟨lt_min (by linarith) (by linarith),
            lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
          have h1 : ℓ u₀ < -(t + v) := (hStv.1 hu₀).2
          have h2 := hball ⟨lt_trans hu2_01.1 hu₀.1, hu₀.2⟩ (by
            rw [Real.dist_eq, abs_of_pos (by linarith [hu₀.1])]; linarith [min_le_right (1 - w (t + v) / 2) (1 - w (t + v) + δ / 2)])
          rw [Real.dist_eq, abs_lt] at h2; linarith
        have hge : -(t + v) ≤ ℓ (1 - w (t + v)) := by
          by_contra hlt; push Not at hlt
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont _ hu2_01)
            ((-(t + v) - ℓ (1 - w (t + v))) / 2) (by linarith)
          set u₀ := max ((q + (1 - w (t + v))) / 2) (1 - w (t + v) - δ / 2)
          have hu₀_gt : q < u₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
          have hu₀_lt : u₀ < 1 - w (t + v) := max_lt (by linarith) (by linarith)
          have h2 := hball ⟨lt_trans hq.1 hu₀_gt, lt_trans hu₀_lt hu2_01.2⟩ (by
            rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [le_max_right ((q + (1 - w (t + v))) / 2) (1 - w (t + v) - δ / 2)])
          rw [Real.dist_eq, abs_lt] at h2
          have hmem : u₀ ∈ {u ∈ Ioo q (1 : ℝ) | ℓ u < -(t + v)} := ⟨⟨hu₀_gt, lt_trans hu₀_lt hu2_01.2⟩, by linarith⟩
          linarith [(hStv.2.1 hmem).1]
        exact le_antisymm hle hge
      -- `1 - w t ∈ [q, 1 - w (t + v))` and `ℓ (1 - w t) ≥ -t`:
      have hu1_01 : 1 - w t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq.1, hSt.2.2.2], by linarith [hw_ant (by linarith : t ≤ t + v)]⟩
      have hℓ_u1 : -t ≤ ℓ (1 - w t) := by
        rcases eq_or_lt_of_le hSt.2.2.2 with hwt_eq | hwt_lt
        · have heq : 1 - w t = q := by linarith
          rw [heq, hq0]; linarith
        · by_contra hlt; push Not at hlt
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont _ hu1_01)
            ((-t - ℓ (1 - w t)) / 2) (by linarith)
          set u₀ := max ((q + (1 - w t)) / 2) (1 - w t - δ / 2)
          have hu₀_gt : q < u₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
          have hu₀_lt : u₀ < 1 - w t := max_lt (by linarith) (by linarith)
          have h2 := hball ⟨lt_trans hq.1 hu₀_gt, lt_trans hu₀_lt hu1_01.2⟩ (by
            rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [le_max_right ((q + (1 - w t)) / 2) (1 - w t - δ / 2)])
          rw [Real.dist_eq, abs_lt] at h2
          have hmem : u₀ ∈ {u ∈ Ioo q (1 : ℝ) | ℓ u < -t} := ⟨⟨hu₀_gt, lt_trans hu₀_lt hu1_01.2⟩, by linarith⟩
          linarith [(hSt.2.1 hmem).1]
      -- Since `ℓ (1 - w (t + v)) = -(t + v) < -t ≤ ℓ (1 - w t)` and `ℓ` is antitone, `1 - w t < 1 - w (t + v)`:
      have hu1_lt_u2 : 1 - w t < 1 - w (t + v) := by
        by_contra hge
        have := hant hu2_01 hu1_01 (not_lt.mp hge); linarith
      have hinc_bd := (hinc (1 - w t) hu1_01 (1 - w (t + v)) hu2_01 hu1_lt_u2).1
      rw [hℓ_u2] at hinc_bd
      have hwt_pos : 0 < w t := lt_of_lt_of_le hpos (hw_ant (by linarith : t ≤ t + v))
      have hlog_le : Real.log (w (t + v) / w t) ≤ -v := by
        have heq1 : (1 - (1 - w (t + v))) / (1 - (1 - w t)) = w (t + v) / w t := by ring
        rw [heq1] at hinc_bd; linarith
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (div_pos hpos hwt_pos)] at hexp
      exact (div_le_iff₀ hwt_pos).mp hexp
  -- Consequently `w t ≤ (1 - q) * exp (-t)` for all `t ≥ 0`, so `w` is integrable on `(0, ∞)`!
  have hw_exp_bd : ∀ t : ℝ, 0 ≤ t → w t ≤ (1 - q) * Real.exp (-t) := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simpa using (hw_sand 0).2.2.2
    · have h1 := hw_decay 0 t le_rfl hpos
      rw [zero_add] at h1
      calc w t ≤ Real.exp (-t) * w 0 := h1
        _ ≤ Real.exp (-t) * (1 - q) := mul_le_mul_of_nonneg_left (hw_sand 0).2.2.2 (Real.exp_pos _).le
        _ = (1 - q) * Real.exp (-t) := mul_comm _ _
  have hexp_neg_Ioi : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)).congr_fun
      (fun t _ => by simp) measurableSet_Ioi
  have hw_int : IntegrableOn w (Ioi (0 : ℝ)) volume := by
    have hexp_int : IntegrableOn (fun t : ℝ => (1 - q) * Real.exp (-t)) (Ioi (0 : ℝ)) volume :=
      hexp_neg_Ioi.const_mul (1 - q)
    refine hexp_int.mono' hw_ant.measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hw_sand t).2.2.1]; exact hw_exp_bd t (show 0 < t from ht).le
  -- Define `B t = ∫ s in Ioi t, w s` for `t ≥ 0`, and prove `B t ≤ w t`!
  set B : ℝ → ℝ := fun t => ∫ s in Ioi t, w s
  have hB_nn : ∀ t, 0 ≤ B t := fun t => setIntegral_nonneg measurableSet_Ioi fun _ _ => (hw_sand _).2.2.1
  have hB_le_w : ∀ t : ℝ, 0 ≤ t → B t ≤ w t := fun t ht => by
    dsimp only [B]
    have hmp := measurePreserving_add_left (volume : Measure ℝ) t
    have hpre : (fun v : ℝ => t + v) ⁻¹' Ioi t = Ioi (0 : ℝ) := by
      ext v; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
    have hshift : ∫ s in Ioi t, w s = ∫ v in Ioi (0 : ℝ), w (t + v) := by
      have hcomp := hmp.setIntegral_preimage_emb (MeasurableEquiv.addLeft t).measurableEmbedding w (Ioi t)
      rw [hpre] at hcomp; exact hcomp.symm
    rw [hshift]
    have hw_shift_int : IntegrableOn (fun v => w (t + v)) (Ioi (0 : ℝ)) volume := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.addLeft t).measurableEmbedding).mpr
        (hw_int.mono_set (Ioi_subset_Ioi ht))
    have hexp_int : IntegrableOn (fun v : ℝ => Real.exp (-v) * w t) (Ioi (0 : ℝ)) volume :=
      hexp_neg_Ioi.mul_const (w t)
    calc ∫ v in Ioi (0 : ℝ), w (t + v)
        ≤ ∫ v in Ioi (0 : ℝ), Real.exp (-v) * w t :=
          setIntegral_mono_on hw_shift_int hexp_int measurableSet_Ioi fun v hv => hw_decay t v ht hv
      _ = (∫ v in Ioi (0 : ℝ), Real.exp (-v)) * w t := integral_mul_const _ _
      _ = 1 * w t := by
          congr 1
          exact integral_exp_neg_Ioi_zero
      _ = w t := one_mul _
  -- Slice integrals on `(q, 1)`:
  have hslice_1 : ∀ t : ℝ, ∫⁻ u in Ioo q (1 : ℝ), (if ℓ u < -t then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (w t) := fun t => by
    have hind : (∫⁻ u in Ioo q (1 : ℝ), if ℓ u < -t then (1 : ℝ≥0∞) else 0) =
        ∫⁻ u in {u ∈ Ioo q (1 : ℝ) | ℓ u < -t}, (1 : ℝ≥0∞) := by
      rw [← lintegral_indicator (hS_open t).measurableSet, ← lintegral_indicator measurableSet_Ioo]
      congr 1; funext u
      by_cases hu : u ∈ Ioo q (1 : ℝ)
      · by_cases ht : ℓ u < -t
        · rw [Set.indicator_of_mem hu, ite_eq_left ht,
            Set.indicator_of_mem (show u ∈ {u ∈ Ioo q (1 : ℝ) | ℓ u < -t} from ⟨hu, ht⟩)]
        · rw [Set.indicator_of_mem hu, ite_eq_right ht,
            Set.indicator_of_notMem (show u ∉ {u ∈ Ioo q (1 : ℝ) | ℓ u < -t} from fun h => ht h.2)]
      · rw [Set.indicator_of_notMem hu,
          Set.indicator_of_notMem (show u ∉ {u ∈ Ioo q (1 : ℝ) | ℓ u < -t} from fun h => hu h.1)]
    rw [hind, setLIntegral_one]
    have hfin : volume {u ∈ Ioo q (1 : ℝ) | ℓ u < -t} ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (fun u (hu : u ∈ {u ∈ Ioo q (1 : ℝ) | ℓ u < -t}) => hu.1)) measure_Ioo_lt_top).ne
    dsimp only [w, Measure.real]; rw [ENNReal.ofReal_toReal hfin]
  have hslice_2u : ∀ t : ℝ, ∫⁻ u in Ioo q (1 : ℝ), (if ℓ u < -t then ENNReal.ofReal (2 * u) else 0) =
      ENNReal.ofReal (2 * w t - w t ^ 2) := fun t => by
    have hS := hw_sand t
    have hae : ({u ∈ Ioo q (1 : ℝ) | ℓ u < -t} : Set ℝ) =ᵐ[volume] Ioo (1 - w t) 1 := by
      rw [ae_eq_set]
      refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr hS.1, measure_empty]⟩
      have hsub : {u ∈ Ioo q (1 : ℝ) | ℓ u < -t} \ Ioo (1 - w t) 1 ⊆ {1 - w t} := fun u ⟨hu1, hu2⟩ => by
        have h1 := hS.2.1 hu1
        simp only [mem_Ioo, not_and, not_lt] at hu2
        have hle : u ≤ 1 - w t := by
          by_contra hgt; exact not_lt.mpr (hu2 (not_le.mp hgt)) h1.2
        exact le_antisymm hle h1.1
      exact measure_mono_null hsub Real.volume_singleton
    have hind : (∫⁻ u in Ioo q (1 : ℝ), if ℓ u < -t then ENNReal.ofReal (2 * u) else 0) =
        ∫⁻ u in {u ∈ Ioo q (1 : ℝ) | ℓ u < -t}, ENNReal.ofReal (2 * u) := by
      rw [← lintegral_indicator (hS_open t).measurableSet, ← lintegral_indicator measurableSet_Ioo]
      congr 1; funext u
      by_cases hu : u ∈ Ioo q (1 : ℝ)
      · by_cases ht : ℓ u < -t
        · rw [Set.indicator_of_mem hu, ite_eq_left ht,
            Set.indicator_of_mem (show u ∈ {u ∈ Ioo q (1 : ℝ) | ℓ u < -t} from ⟨hu, ht⟩)]
        · rw [Set.indicator_of_mem hu, ite_eq_right ht,
            Set.indicator_of_notMem (show u ∉ {u ∈ Ioo q (1 : ℝ) | ℓ u < -t} from fun h => ht h.2)]
      · rw [Set.indicator_of_notMem hu,
          Set.indicator_of_notMem (show u ∉ {u ∈ Ioo q (1 : ℝ) | ℓ u < -t} from fun h => hu h.1)]
    rw [hind, setLIntegral_congr hae]
    have h2u_int : IntegrableOn (fun u : ℝ => 2 * u) (Ioo (1 - w t) 1) volume :=
      (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal h2u_int (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; change 0 ≤ 2 * u; linarith [hq.1, hS.2.2.2, hu.1])]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [hS.2.2.1])]
    have hd : ∀ u ∈ Set.uIcc (1 - w t) 1, HasDerivAt (fun u => u ^ 2) (2 * u) u := fun u _ =>
      (hasDerivAt_pow 2 u).congr_deriv (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
    ring
  -- General Tonelli swap on `(Ioo q 1) × (Ioi 0)`:
  have hswap_loss : ∀ (g k : ℝ → ℝ≥0∞), Measurable g → Measurable k →
      (∀ u, g u ≠ ⊤) → (∀ t, k t ≠ ⊤) →
      (∫⁻ t in Ioi (0 : ℝ), k t * ∫⁻ u in Ioo q (1 : ℝ), if ℓ u < -t then g u else 0) =
      ∫⁻ u in Ioo q (1 : ℝ), g u * ∫⁻ t in Ioi (0 : ℝ), if ℓ u < -t then k t else 0 := by
    intro g k hg hk hgtop hktop
    have hmeas_F : Measurable (fun p : ℝ × ℝ =>
        ({p : ℝ × ℝ | p.1 ∈ Ioo q (1 : ℝ) ∧ ℓ p.1 < -p.2}).indicator (fun p => g p.1 * k p.2) p) :=
      (hg.comp measurable_fst |>.mul (hk.comp measurable_snd)).indicator hprod_open.measurableSet
    have hswap := MeasureTheory.lintegral_lintegral_swap
      (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Ioo q (1 : ℝ)))
      (f := fun t u => ({p : ℝ × ℝ | p.1 ∈ Ioo q (1 : ℝ) ∧ ℓ p.1 < -p.2}).indicator (fun p => g p.1 * k p.2) (u, t))
      (hmeas_F.comp measurable_swap).aemeasurable
    have hlhs : (∫⁻ t in Ioi (0 : ℝ), k t * ∫⁻ u in Ioo q (1 : ℝ), if ℓ u < -t then g u else 0) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioo q (1 : ℝ),
          ({p : ℝ × ℝ | p.1 ∈ Ioo q (1 : ℝ) ∧ ℓ p.1 < -p.2}).indicator (fun p => g p.1 * k p.2) (u, t) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [← lintegral_const_mul' (k t) _ (hktop t)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      by_cases ht : ℓ u < -t
      · rw [ite_eq_left ht, Set.indicator_of_mem (show (u, t) ∈ {p : ℝ × ℝ | p.1 ∈ Ioo q (1 : ℝ) ∧ ℓ p.1 < -p.2} from ⟨hu, ht⟩), mul_comm]
      · rw [ite_eq_right ht, mul_zero, Set.indicator_of_notMem (show (u, t) ∉ {p : ℝ × ℝ | p.1 ∈ Ioo q (1 : ℝ) ∧ ℓ p.1 < -p.2} from fun h => ht h.2)]
    have hrhs : (∫⁻ u in Ioo q (1 : ℝ), g u * ∫⁻ t in Ioi (0 : ℝ), if ℓ u < -t then k t else 0) =
        ∫⁻ u in Ioo q (1 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
          ({p : ℝ × ℝ | p.1 ∈ Ioo q (1 : ℝ) ∧ ℓ p.1 < -p.2}).indicator (fun p => g p.1 * k p.2) (u, t) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      rw [← lintegral_const_mul' (g u) _ (hgtop u)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      by_cases ht : ℓ u < -t
      · rw [ite_eq_left ht, Set.indicator_of_mem (show (u, t) ∈ {p : ℝ × ℝ | p.1 ∈ Ioo q (1 : ℝ) ∧ ℓ p.1 < -p.2} from ⟨hu, ht⟩)]
      · rw [ite_eq_right ht, mul_zero, Set.indicator_of_notMem (show (u, t) ∉ {p : ℝ × ℝ | p.1 ∈ Ioo q (1 : ℝ) ∧ ℓ p.1 < -p.2} from fun h => ht h.2)]
    rw [hlhs, hrhs]; exact hswap
  -- Split `(0, 1) = (0, q) ∪ (q, 1)` a.e.:
  have hae_split : (Ioo (0 : ℝ) q ∪ Ioo q 1 : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) 1 := by
    have hsub : Ioo (0 : ℝ) q ∪ Ioo q 1 ⊆ Ioo 0 1 := union_subset
      (Ioo_subset_Ioo_right hq.2.le) (Ioo_subset_Ioo_left hq.1.le)
    rw [ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], ?_⟩
    have hdiff : Ioo (0 : ℝ) 1 \ (Ioo 0 q ∪ Ioo q 1) = {q} := by
      ext u; simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff, not_or]
      constructor
      · rintro ⟨⟨h0, h1⟩, hL, hR⟩
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hL ⟨h0, hlt⟩
        · exact hR ⟨hgt, h1⟩
      · rintro rfl; exact ⟨hq, fun h => lt_irrefl _ h.2, fun h => lt_irrefl _ h.1⟩
    rw [hdiff, Real.volume_singleton]
  have hdisj : Disjoint (Ioo (0 : ℝ) q) (Ioo q 1) :=
    Set.disjoint_left.mpr fun u hL hR => not_lt.mpr hL.2.le hR.1
  have hℓm_zero_L : ∀ u ∈ Ioo 0 q, ℓm u = 0 := fun u hu =>
    max_eq_right (by have := hant (Ioo_subset_Ioo_right hq.2.le hu) hq hu.2.le; linarith)
  have hℓm_eq_R : ∀ u ∈ Ioo q 1, ℓm u = -ℓ u := fun u hu =>
    max_eq_left (by have := hant hq (Ioo_subset_Ioo_left hq.1.le hu) hu.1.le; linarith)
  have hℓm_int : IntegrableOn ℓm (Ioo (0 : ℝ) 1) volume := hint.neg.pos_part
  -- (1) `∫ t in Ioi 0, w t = A`
  have hA_eq_w : ∫ t in Ioi (0 : ℝ), w t = A := by
    have hA_R : A = ∫ u in Ioo q 1, ℓm u := by
      have h1 : ∫ u in Ioo (0 : ℝ) 1, ℓm u = ∫ u in Ioo q 1, ℓm u := by
        rw [← setIntegral_congr_set hae_split,
          setIntegral_union hdisj measurableSet_Ioo (hℓm_int.mono_set (Ioo_subset_Ioo_right hq.2.le))
            (hℓm_int.mono_set (Ioo_subset_Ioo_left hq.1.le)),
          setIntegral_eq_zero_of_forall_eq_zero hℓm_zero_L, zero_add]
      exact hℓm_eq_A.symm.trans h1
    have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo fun _ _ => le_max_right _ _
    have hw_nn_int : 0 ≤ ∫ t in Ioi (0 : ℝ), w t := setIntegral_nonneg measurableSet_Ioi fun t _ => (hw_sand t).2.2.1
    rw [← ENNReal.ofReal_eq_ofReal_iff hw_nn_int hA_nn,
      ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall fun t => (hw_sand t).2.2.1),
      hA_R, ofReal_integral_eq_lintegral_ofReal (hℓm_int.mono_set (Ioo_subset_Ioo_left hq.1.le))
        (Eventually.of_forall fun _ => le_max_right _ _)]
    have hsw := hswap_loss (fun _ => 1) (fun _ => 1) measurable_const measurable_const
      (fun _ => ENNReal.one_ne_top) (fun _ => ENNReal.one_ne_top)
    simp only [one_mul] at hsw
    calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (w t)
        = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioo q (1 : ℝ), if ℓ u < -t then (1 : ℝ≥0∞) else 0 :=
            setLIntegral_congr_fun measurableSet_Ioi fun t _ => (hslice_1 t).symm
      _ = ∫⁻ u in Ioo q (1 : ℝ), ∫⁻ t in Ioi (0 : ℝ), if ℓ u < -t then (1 : ℝ≥0∞) else 0 := hsw
      _ = ∫⁻ u in Ioo q (1 : ℝ), ENNReal.ofReal (ℓm u) :=
            setLIntegral_congr_fun measurableSet_Ioo fun u hu => by
              rw [hℓm_eq_R u hu]
              have hnn : 0 ≤ -ℓ u := by have := hant hq (Ioo_subset_Ioo_left hq.1.le hu) hu.1.le; linarith
              have hset : (fun t => (Ioi (0 : ℝ)).indicator (fun t => if ℓ u < -t then (1 : ℝ≥0∞) else 0) t) =
                  (Ioo 0 (-ℓ u)).indicator (fun _ => 1) := by
                funext t; by_cases ht0 : 0 < t
                · by_cases ht2 : t < -ℓ u
                  · have ht2' : ℓ u < -t := by linarith
                    simp [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
                      Set.indicator_of_mem (show t ∈ Ioo 0 (-ℓ u) from ⟨ht0, ht2⟩), ht2']
                  · have ht2' : ¬ (ℓ u < -t) := by linarith
                    simp [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
                      Set.indicator_of_notMem (show t ∉ Ioo 0 (-ℓ u) from fun h => ht2 h.2), ht2']
                · simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
                    Set.indicator_of_notMem (show t ∉ Ioo 0 (-ℓ u) from fun h => ht0 h.1)]
              rw [← lintegral_indicator measurableSet_Ioi, hset, lintegral_indicator measurableSet_Ioo,
                setLIntegral_one, Real.volume_Ioo, sub_zero]
  -- (2) `∫ t in Ioi 0, Real.exp (-t) * (2 * w t - w t ^ 2) = loss`
  have hloss_int : IntegrableOn (fun u => 2 * u * (1 - Real.exp (-ℓm u))) (Ioo (0 : ℝ) 1) volume := by
    refine (integrableOn_const (C := 2) (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
    · exact ((continuous_const.mul continuous_id).aestronglyMeasurable).mul
        ((continuousOn_const.sub (Real.continuous_exp.comp_continuousOn (hcont.neg.sup continuousOn_const).neg)).aestronglyMeasurable measurableSet_Ioo)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have h1 : 0 ≤ 1 - Real.exp (-ℓm u) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [le_max_right (-ℓ u) 0]))
      have h2 : 1 - Real.exp (-ℓm u) ≤ 1 := by linarith [Real.exp_pos (-ℓm u)]
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hu.1]) h1)]
      nlinarith [hu.2]
  have hloss_t_int : IntegrableOn (fun t => Real.exp (-t) * (2 * w t - w t ^ 2)) (Ioi (0 : ℝ)) volume := by
    have hexp_int : IntegrableOn (fun t : ℝ => 2 * Real.exp (-t)) (Ioi (0 : ℝ)) volume :=
      hexp_neg_Ioi.const_mul 2
    refine hexp_int.mono' (Real.continuous_exp.comp continuous_neg |>.aestronglyMeasurable |>.mul
      ((measurable_const.mul hw_ant.measurable).sub (hw_ant.measurable.pow_const 2)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hS := hw_sand t
    have hnn : 0 ≤ 2 * w t - w t ^ 2 := by nlinarith [hS.2.2.1, hS.2.2.2, hq.1]
    have hle : 2 * w t - w t ^ 2 ≤ 2 := by nlinarith [hS.2.2.1, hS.2.2.2, hq.1]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
    nlinarith [Real.exp_pos (-t)]
  have hloss_eq : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (2 * w t - w t ^ 2) = loss := by
    have hloss_R : loss = ∫ u in Ioo q 1, 2 * u * (1 - Real.exp (-ℓm u)) := by
      dsimp only [loss]
      have hL0 : ∫ u in Ioo 0 q, 2 * u * (1 - Real.exp (-ℓm u)) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u hu => by rw [hℓm_zero_L u hu, neg_zero, Real.exp_zero, sub_self, mul_zero]
      rw [← setIntegral_congr_set hae_split,
        setIntegral_union hdisj measurableSet_Ioo (hloss_int.mono_set (Ioo_subset_Ioo_right hq.2.le))
          (hloss_int.mono_set (Ioo_subset_Ioo_left hq.1.le)), hL0, zero_add]
    have hloss_nn : 0 ≤ loss := setIntegral_nonneg measurableSet_Ioo fun u hu =>
      mul_nonneg (by linarith [hu.1]) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [le_max_right (-ℓ u) 0])))
    have hlhs_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (2 * w t - w t ^ 2) :=
      setIntegral_nonneg measurableSet_Ioi fun t _ =>
        mul_nonneg (Real.exp_pos _).le (by nlinarith [(hw_sand t).2.2.1, (hw_sand t).2.2.2, hq.1])
    rw [← ENNReal.ofReal_eq_ofReal_iff hlhs_nn hloss_nn,
      ofReal_integral_eq_lintegral_ofReal hloss_t_int (Eventually.of_forall fun t =>
        mul_nonneg (Real.exp_pos _).le (by nlinarith [(hw_sand t).2.2.1, (hw_sand t).2.2.2, hq.1])),
      hloss_R, ofReal_integral_eq_lintegral_ofReal (hloss_int.mono_set (Ioo_subset_Ioo_left hq.1.le))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            exact mul_nonneg (by linarith [hq.1, hu.1]) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [le_max_right (-ℓ u) 0]))))]
    have hsw := hswap_loss (fun u => ENNReal.ofReal (2 * u)) (fun t => ENNReal.ofReal (Real.exp (-t)))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg))
      (fun _ => ENNReal.ofReal_ne_top) (fun _ => ENNReal.ofReal_ne_top)
    calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) * (2 * w t - w t ^ 2))
        = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
            ∫⁻ u in Ioo q (1 : ℝ), if ℓ u < -t then ENNReal.ofReal (2 * u) else 0 :=
            setLIntegral_congr_fun measurableSet_Ioi fun t _ => by
              rw [hslice_2u t, ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ = ∫⁻ u in Ioo q (1 : ℝ), ENNReal.ofReal (2 * u) *
            ∫⁻ t in Ioi (0 : ℝ), if ℓ u < -t then ENNReal.ofReal (Real.exp (-t)) else 0 := hsw
      _ = ∫⁻ u in Ioo q (1 : ℝ), ENNReal.ofReal (2 * u * (1 - Real.exp (-ℓm u))) :=
            setLIntegral_congr_fun measurableSet_Ioo fun u hu => by
              rw [hℓm_eq_R u hu]
              refine Eq.trans ?_ (ENNReal.ofReal_mul (show 0 ≤ 2 * u by linarith [hq.1, hu.1])).symm
              congr 1
              have hnn : 0 ≤ -ℓ u := by have := hant hq (Ioo_subset_Ioo_left hq.1.le hu) hu.1.le; linarith
              have hset : (fun t => (Ioi (0 : ℝ)).indicator (fun t => if ℓ u < -t then ENNReal.ofReal (Real.exp (-t)) else 0) t) =
                  (Ioo 0 (-ℓ u)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) := by
                funext t; by_cases ht0 : 0 < t
                · by_cases ht2 : t < -ℓ u
                  · have ht2' : ℓ u < -t := by linarith
                    simp [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
                      Set.indicator_of_mem (show t ∈ Ioo 0 (-ℓ u) from ⟨ht0, ht2⟩), ht2']
                  · have ht2' : ¬ (ℓ u < -t) := by linarith
                    simp [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
                      Set.indicator_of_notMem (show t ∉ Ioo 0 (-ℓ u) from fun h => ht2 h.2), ht2']
                · simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
                    Set.indicator_of_notMem (show t ∉ Ioo 0 (-ℓ u) from fun h => ht0 h.1)]
              rw [← lintegral_indicator measurableSet_Ioi, hset, lintegral_indicator measurableSet_Ioo]
              have hexp_int : IntegrableOn (fun t => Real.exp (-t)) (Ioo 0 (-ℓ u)) volume :=
                (Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
              rw [← ofReal_integral_eq_lintegral_ofReal hexp_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
              congr 1
              rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hnn]
              have hd : ∀ t ∈ Set.uIcc 0 (-ℓ u), HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-t)) t := fun t _ =>
                ((hasDerivAt_id t).neg.exp).neg.congr_deriv (by change -(Real.exp (-t) * -1) = Real.exp (-t); ring)
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
                ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
              simp [Real.exp_zero]; ring
  -- (3) Tonelli identity 1: `∫ t in Ioi 0, Real.exp (-t) * (B t + w t) = A`!
  have hB_ant : AntitoneOn B (Ici (0 : ℝ)) := fun s hs t ht hst =>
    setIntegral_mono_set (hw_int.mono_set (Ioi_subset_Ioi hs))
      (Eventually.of_forall fun _ => (hw_sand _).2.2.1) (Eventually.of_forall (Ioi_subset_Ioi hst))
  have hB_meas : Measurable (fun t => (Ioi (0 : ℝ)).indicator B t) := by
    have h1 : Antitone (fun t => if 0 ≤ t then B t else B 0) := by
      intro s t hst
      dsimp only
      split_ifs with ht hs hs'
      · exact hB_ant hs ht hst
      · exact hB_ant self_mem_Ici ht (by linarith)
      · linarith
      · exact le_rfl
    have h2 : (Ioi (0 : ℝ)).indicator B = (Ioi (0 : ℝ)).indicator (fun t => if 0 ≤ t then B t else B 0) := by
      funext t; by_cases ht : 0 < t
      · simp [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht), ite_eq_left ht.le]
      · simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
    rw [h2]; exact h1.measurable.indicator measurableSet_Ioi
  have hB_aemeas : AEStronglyMeasurable B (volume.restrict (Ioi (0 : ℝ))) :=
    (hB_meas.aestronglyMeasurable.restrict).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Set.indicator_of_mem ht B)
  have hexp_w_int : IntegrableOn (fun t => Real.exp (-t) * w t) (Ioi (0 : ℝ)) volume := by
    refine hw_int.mono' ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul hw_ant.measurable.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hw_sand t).2.2.1)]
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [show 0 < t from ht])
    nlinarith [(hw_sand t).2.2.1]
  have hexp_B_int : IntegrableOn (fun t => Real.exp (-t) * B t) (Ioi (0 : ℝ)) volume := by
    refine hexp_w_int.mono' ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul hB_aemeas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hB_nn t))]
    exact mul_le_mul_of_nonneg_left (hB_le_w t (show 0 < t from ht).le) (Real.exp_pos _).le
  have hIBP1 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (B t + w t) = A := by
    have hsplit : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (B t + w t) =
        (∫ t in Ioi (0 : ℝ), Real.exp (-t) * B t) + ∫ t in Ioi (0 : ℝ), Real.exp (-t) * w t := by
      rw [← integral_add hexp_B_int hexp_w_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    -- Compute `∫ t in Ioi 0, exp (-t) * B t = A - ∫ s in Ioi 0, exp (-s) * w s` by Fubini!
    have hFub1 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * B t = A - ∫ s in Ioi (0 : ℝ), Real.exp (-s) * w s := by
      set μ := volume.restrict (Ioi (0 : ℝ))
      have hprod_int : Integrable (fun p : ℝ × ℝ => if p.1 < p.2 then Real.exp (-p.1) * w p.2 else 0) (μ.prod μ) := by
        have h1 : Integrable (fun p : ℝ × ℝ => Real.exp (-p.1) * w p.2) (μ.prod μ) :=
          hexp_neg_Ioi.mul_prod hw_int
        exact (h1.indicator (measurableSet_lt measurable_fst measurable_snd)).congr
          (Eventually.of_forall fun p => by by_cases hp : p.1 < p.2 <;> simp [hp])
      have hsw := MeasureTheory.integral_prod_symm _ hprod_int
      have hlhs : ∫ p : ℝ × ℝ, (if p.1 < p.2 then Real.exp (-p.1) * w p.2 else 0) ∂(μ.prod μ) =
          ∫ t in Ioi (0 : ℝ), Real.exp (-t) * B t := by
        rw [MeasureTheory.integral_prod _ hprod_int]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        dsimp only [B]; rw [← integral_const_mul]
        have hset : (fun s => (Ioi (0 : ℝ)).indicator (fun s => if t < s then Real.exp (-t) * w s else 0) s) =
            (Ioi t).indicator (fun s => Real.exp (-t) * w s) := by
          funext s; by_cases hs : t < s
          · simp [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from lt_trans (show 0 < t from ht) hs), hs]
          · by_cases hs0 : 0 < s
            · simp [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs0), hs]
            · simp [Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs0),
                Set.indicator_of_notMem (show s ∉ Ioi t from hs)]
        rw [← integral_indicator measurableSet_Ioi, hset, integral_indicator measurableSet_Ioi]
      have hrhs : ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), (if t < s then Real.exp (-t) * w s else 0) =
          A - ∫ s in Ioi (0 : ℝ), Real.exp (-s) * w s := by
        have hinner : ∀ s ∈ Ioi (0 : ℝ), (∫ t in Ioi (0 : ℝ), if t < s then Real.exp (-t) * w s else 0) =
            (1 - Real.exp (-s)) * w s := fun s hs => by
          have hset : (fun t => (Ioi (0 : ℝ)).indicator (fun t => if t < s then Real.exp (-t) * w s else 0) t) =
              (Ioo 0 s).indicator (fun t => Real.exp (-t) * w s) := by
            funext t; by_cases ht0 : 0 < t
            · by_cases hts : t < s
              · simp [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
                  Set.indicator_of_mem (show t ∈ Ioo 0 s from ⟨ht0, hts⟩), hts]
              · simp [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0), hts]
            · simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
                Set.indicator_of_notMem (show t ∉ Ioo 0 s from fun h => ht0 h.1)]
          rw [← integral_indicator measurableSet_Ioi, hset, integral_indicator measurableSet_Ioo,
            integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (show 0 < s from hs).le]
          congr 1
          have hd : ∀ t ∈ Set.uIcc 0 s, HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-t)) t := fun t _ =>
            ((hasDerivAt_id t).neg.exp).neg.congr_deriv (by change -(Real.exp (-t) * -1) = Real.exp (-t); ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
          simp [Real.exp_zero]; ring
        rw [setIntegral_congr_fun measurableSet_Ioi hinner]
        have hcongr : ∀ s ∈ Ioi (0 : ℝ), (1 - Real.exp (-s)) * w s = w s - Real.exp (-s) * w s := fun s _ => by ring
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hw_int hexp_w_int, hA_eq_w]
      rw [← hlhs, hsw, hrhs]
    linarith
  -- First loss bound: `A / 2 ≤ loss`!
  have hloss1 : A / 2 ≤ loss := by
    have hhalf_int : IntegrableOn (fun t => Real.exp (-t) * (B t + w t) / 2) (Ioi (0 : ℝ)) volume := by
      have h1 : IntegrableOn (fun t => Real.exp (-t) * (B t + w t)) (Ioi (0 : ℝ)) volume :=
        (hexp_B_int.add hexp_w_int).congr_fun (fun t _ => by change Real.exp (-t) * B t + Real.exp (-t) * w t = Real.exp (-t) * (B t + w t); ring) measurableSet_Ioi
      exact h1.div_const 2
    rw [← hloss_eq, ← hIBP1, ← integral_div]
    refine setIntegral_mono_on hhalf_int hloss_t_int measurableSet_Ioi fun t ht => ?_
    have hS := hw_sand t
    have hBw := hB_le_w t ht.le
    have h1 : (B t + w t) / 2 ≤ 2 * w t - w t ^ 2 := by nlinarith [hS.2.2.1, hS.2.2.2, hq.1]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-t)).le
    linarith
  refine ⟨hloss1, fun hq4 => ?_⟩
  -- (4) Tonelli identity 2: `∫ t in Ioi 0, exp (-t) * (B t ^ 2 + 2 * w t * B t) = A ^ 2`!
  have hexp_B2_int : IntegrableOn (fun t => Real.exp (-t) * B t ^ 2) (Ioi (0 : ℝ)) volume := by
    refine hexp_w_int.mono' ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
      (hB_aemeas.pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hBw := hB_le_w t ht.le
    have hw1 : w t ≤ 1 := (hw_sand t).2.2.2.trans (by linarith [hq.1])
    have : B t ^ 2 ≤ w t := by nlinarith [hB_nn t, (hw_sand t).2.2.1]
    exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  have hexp_wB_int : IntegrableOn (fun t => Real.exp (-t) * (2 * w t * B t)) (Ioi (0 : ℝ)) volume := by
    refine (hexp_w_int.const_mul 2).mono' ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
      ((measurable_const.mul hw_ant.measurable).aestronglyMeasurable.mul hB_aemeas)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg zero_le_two (hw_sand t).2.2.1) (hB_nn t)))]
    have hBw := hB_le_w t ht.le
    have hw1 : w t ≤ 1 := (hw_sand t).2.2.2.trans (by linarith [hq.1])
    have : 2 * w t * B t ≤ 2 * w t := by nlinarith [hB_nn t, (hw_sand t).2.2.1]
    have h2 := mul_le_mul_of_nonneg_left this (Real.exp_pos (-t)).le
    linarith
  have hIBP2 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (B t ^ 2 + 2 * w t * B t) = A ^ 2 := by
    set μ := volume.restrict (Ioi (0 : ℝ))
    -- Fubini on `(t, (s₁, s₂))` with `t < min s₁ s₂`:
    have hexp_Ioi : Integrable (fun t : ℝ => Real.exp (-t)) μ := hexp_neg_Ioi
    have hprod3_base : Integrable (fun q : ℝ × (ℝ × ℝ) => Real.exp (-q.1) * (w q.2.1 * w q.2.2))
        (μ.prod (μ.prod μ)) :=
      hexp_Ioi.mul_prod (hw_int.mul_prod hw_int)
    have hset_min : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 < q.2.1 ∧ q.1 < q.2.2} :=
      (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd))
    have hprod3_int : Integrable (fun q : ℝ × (ℝ × ℝ) =>
        if q.1 < q.2.1 ∧ q.1 < q.2.2 then Real.exp (-q.1) * (w q.2.1 * w q.2.2) else 0)
        (μ.prod (μ.prod μ)) :=
      (hprod3_base.indicator hset_min).congr (Eventually.of_forall fun q => by by_cases h : q.1 < q.2.1 ∧ q.1 < q.2.2 <;> simp [h])
    have hFub2 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * B t ^ 2 =
        A ^ 2 - ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (2 * w t * B t) := by
      have hlhs : ∫ q : ℝ × (ℝ × ℝ), (if q.1 < q.2.1 ∧ q.1 < q.2.2 then Real.exp (-q.1) * (w q.2.1 * w q.2.2) else 0) ∂(μ.prod (μ.prod μ)) =
          ∫ t in Ioi (0 : ℝ), Real.exp (-t) * B t ^ 2 := by
        rw [MeasureTheory.integral_prod _ hprod3_int]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have hinner : ∫ p : ℝ × ℝ, (if t < p.1 ∧ t < p.2 then Real.exp (-t) * (w p.1 * w p.2) else 0) ∂(μ.prod μ) =
            ∫ p : ℝ × ℝ, Real.exp (-t) * ((if t < p.1 then w p.1 else 0) * (if t < p.2 then w p.2 else 0)) ∂(μ.prod μ) := by
          congr 1; funext p; by_cases h1 : t < p.1 <;> by_cases h2 : t < p.2 <;> simp [h1, h2]
        rw [hinner, integral_const_mul, integral_prod_mul (fun s => if t < s then w s else 0) (fun s => if t < s then w s else 0), sq]
        have heq_B : (∫ s in Ioi (0 : ℝ), if t < s then w s else 0) = B t := by
          have hset_s : (fun s => (Ioi (0 : ℝ)).indicator (fun s => if t < s then w s else 0) s) = (Ioi t).indicator w := by
            funext s; by_cases hs : t < s
            · simp [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from lt_trans (show 0 < t from ht) hs), hs]
            · by_cases hs0 : 0 < s
              · simp [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs0), hs]
              · simp [Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs0),
                  Set.indicator_of_notMem (show s ∉ Ioi t from hs)]
          rw [← integral_indicator measurableSet_Ioi, hset_s, integral_indicator measurableSet_Ioi]
        rw [heq_B]
      have hrhs : ∫ p : ℝ × ℝ, (∫ t in Ioi (0 : ℝ),
          if t < p.1 ∧ t < p.2 then Real.exp (-t) * (w p.1 * w p.2) else 0) ∂(μ.prod μ) =
          A ^ 2 - ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (2 * w t * B t) := by
        -- Inner `t`-integral is `(1 - exp (-min p.1 p.2)) * (w p.1 * w p.2)`:
        have hinner_p : ∀ᵐ p ∂(μ.prod μ), (∫ t in Ioi (0 : ℝ),
            if t < p.1 ∧ t < p.2 then Real.exp (-t) * (w p.1 * w p.2) else 0) =
            (1 - Real.exp (-min p.1 p.2)) * (w p.1 * w p.2) := by
          have hae1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 < p.1 ∧ 0 < p.2 := by
            have h1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Ioi (0 : ℝ) :=
              Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
            have h2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.2 ∈ Ioi (0 : ℝ) :=
              Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
            exact h1.and h2
          filter_upwards [hae1] with p ⟨hp1, hp2⟩
          have hmpos : 0 < min p.1 p.2 := lt_min hp1 hp2
          have hset : (fun t => (Ioi (0 : ℝ)).indicator (fun t => if t < p.1 ∧ t < p.2 then Real.exp (-t) * (w p.1 * w p.2) else 0) t) =
              (Ioo 0 (min p.1 p.2)).indicator (fun t => Real.exp (-t) * (w p.1 * w p.2)) := by
            funext t; by_cases ht0 : 0 < t
            · by_cases htm : t < min p.1 p.2
              · have hboth : t < p.1 ∧ t < p.2 := lt_min_iff.mp htm
                simp [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0),
                  Set.indicator_of_mem (show t ∈ Ioo 0 (min p.1 p.2) from ⟨ht0, htm⟩), hboth]
              · have hnot : ¬(t < p.1 ∧ t < p.2) := fun h => htm (lt_min h.1 h.2)
                simp [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht0), hnot]
            · simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
                Set.indicator_of_notMem (show t ∉ Ioo 0 (min p.1 p.2) from fun h => ht0 h.1)]
          rw [← integral_indicator measurableSet_Ioi, hset, integral_indicator measurableSet_Ioo,
            integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hmpos.le]
          congr 1
          have hd : ∀ t ∈ Set.uIcc 0 (min p.1 p.2), HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-t)) t := fun t _ =>
            ((hasDerivAt_id t).neg.exp).neg.congr_deriv (by change -(Real.exp (-t) * -1) = Real.exp (-t); ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
          simp [Real.exp_zero]; ring
        rw [integral_congr_ae hinner_p]
        have hww_int : Integrable (fun p : ℝ × ℝ => w p.1 * w p.2) (μ.prod μ) := hw_int.mul_prod hw_int
        have hemin_int : Integrable (fun p : ℝ × ℝ => Real.exp (-min p.1 p.2) * (w p.1 * w p.2)) (μ.prod μ) := by
          refine hww_int.mono' ((Real.continuous_exp.comp (continuous_fst.min continuous_snd).neg).aestronglyMeasurable.mul
            hww_int.aestronglyMeasurable) ?_
          have h1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 < p.1 :=
            Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
          have h2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 < p.2 :=
            Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
          filter_upwards [h1.and h2] with p ⟨hp1, hp2⟩
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hw_sand _).2.2.1 (hw_sand _).2.2.1))]
          have hm : Real.exp (-min p.1 p.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [lt_min hp1 hp2])
          nlinarith [mul_nonneg (hw_sand p.1).2.2.1 (hw_sand p.2).2.2.1]
        have hsub_eq : (fun p : ℝ × ℝ => (1 - Real.exp (-min p.1 p.2)) * (w p.1 * w p.2)) =
            fun p : ℝ × ℝ => w p.1 * w p.2 - Real.exp (-min p.1 p.2) * (w p.1 * w p.2) := by funext p; ring
        rw [hsub_eq, integral_sub hww_int hemin_int, integral_prod_mul w w, hA_eq_w, sq]
        congr 1
        -- Split `∫∫ exp (-min p.1 p.2) w(p.1) w(p.2)` into `p.1 < p.2` and `p.2 < p.1` (equal by symmetry):
        have hdiag0 : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
          rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
          have hslice0 : ∀ x : ℝ, μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x => by
            have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
            rw [this]; dsimp only [μ]; rw [Measure.restrict_apply (measurableSet_singleton x)]
            exact measure_mono_null inter_subset_left Real.volume_singleton
          simp
        have hlt_int : Integrable (fun p : ℝ × ℝ => if p.1 < p.2 then Real.exp (-p.1) * (w p.1 * w p.2) else 0) (μ.prod μ) :=
          (hemin_int.indicator (measurableSet_lt measurable_fst measurable_snd)).congr (Eventually.of_forall fun p => by
            by_cases hp : p.1 < p.2
            · simp [hp, min_eq_left hp.le]
            · simp [hp])
        have hgt_int : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then Real.exp (-p.2) * (w p.1 * w p.2) else 0) (μ.prod μ) :=
          (hemin_int.indicator (measurableSet_lt measurable_snd measurable_fst)).congr (Eventually.of_forall fun p => by
            by_cases hp : p.2 < p.1
            · simp [hp, min_eq_right hp.le]
            · simp [hp])
        have hsum_ae : (fun p : ℝ × ℝ => (if p.1 < p.2 then Real.exp (-p.1) * (w p.1 * w p.2) else 0) +
            (if p.2 < p.1 then Real.exp (-p.2) * (w p.1 * w p.2) else 0)) =ᵐ[μ.prod μ]
            fun p => Real.exp (-min p.1 p.2) * (w p.1 * w p.2) := by
          have hae : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by rw [ae_iff]; simpa using hdiag0
          filter_upwards [hae] with p hp
          rcases lt_or_gt_of_ne hp with h1 | h2
          · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr h1.le), add_zero, min_eq_left h1.le]
          · rw [ite_eq_right (not_lt.mpr h2.le), ite_eq_left h2, zero_add, min_eq_right h2.le]
        have hswap_e : ∫ p : ℝ × ℝ, (if p.2 < p.1 then Real.exp (-p.2) * (w p.1 * w p.2) else 0) ∂(μ.prod μ) =
            ∫ p : ℝ × ℝ, (if p.1 < p.2 then Real.exp (-p.1) * (w p.1 * w p.2) else 0) ∂(μ.prod μ) := by
          have h := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integral_comp
            (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
            (fun p : ℝ × ℝ => if p.1 < p.2 then Real.exp (-p.1) * (w p.1 * w p.2) else 0)
          rw [← h]; congr 1; funext p
          change (if p.2 < p.1 then Real.exp (-p.2) * (w p.1 * w p.2) else 0) =
            if p.2 < p.1 then Real.exp (-p.2) * (w p.2 * w p.1) else 0
          by_cases hp : p.2 < p.1 <;> simp [hp, mul_comm]
        have hlt_eval : ∫ p : ℝ × ℝ, (if p.1 < p.2 then Real.exp (-p.1) * (w p.1 * w p.2) else 0) ∂(μ.prod μ) =
            ∫ t in Ioi (0 : ℝ), Real.exp (-t) * w t * B t := by
          rw [MeasureTheory.integral_prod _ hlt_int]
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          dsimp only [B]; rw [← integral_const_mul]
          have hset : (fun s => (Ioi (0 : ℝ)).indicator (fun s => if t < s then Real.exp (-t) * (w t * w s) else 0) s) =
              (Ioi t).indicator (fun s => Real.exp (-t) * w t * w s) := by
            funext s; by_cases hs : t < s
            · simp [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from lt_trans (show 0 < t from ht) hs), hs, mul_assoc]
            · by_cases hs0 : 0 < s
              · simp [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs0), hs]
              · simp [Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs0),
                  Set.indicator_of_notMem (show s ∉ Ioi t from hs)]
          rw [← integral_indicator measurableSet_Ioi, hset, integral_indicator measurableSet_Ioi]
        rw [← integral_congr_ae hsum_ae, integral_add hlt_int hgt_int, hswap_e, hlt_eval]
        have h2eq : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * (2 * w t * B t)) =
            2 * ∫ t in Ioi (0 : ℝ), Real.exp (-t) * w t * B t := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
        linarith
      rw [← hlhs, MeasureTheory.integral_prod_symm _ hprod3_int, hrhs]
    have hsplit : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (B t ^ 2 + 2 * w t * B t) =
        (∫ t in Ioi (0 : ℝ), Real.exp (-t) * B t ^ 2) + ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (2 * w t * B t) := by
      rw [← integral_add hexp_B2_int hexp_wB_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    linarith
  -- Second loss bound when `1 / 4 ≤ q` (`w t ≤ 1 - q ≤ 3 / 4`):
  -- `(2 w - w²) - ((B + w) - (B² + 2 w B)/3) = (w - B) * (1 - w - B/3) ≥ 0`!
  have hcomb_int : IntegrableOn (fun t => Real.exp (-t) * (B t + w t) - Real.exp (-t) * (B t ^ 2 + 2 * w t * B t) / 3)
      (Ioi (0 : ℝ)) volume :=
    ((hexp_B_int.add hexp_w_int).congr_fun (fun t _ => by change Real.exp (-t) * B t + Real.exp (-t) * w t = Real.exp (-t) * (B t + w t); ring) measurableSet_Ioi).sub
      (((hexp_B2_int.add hexp_wB_int).congr_fun (fun t _ => by change Real.exp (-t) * B t ^ 2 + Real.exp (-t) * (2 * w t * B t) = Real.exp (-t) * (B t ^ 2 + 2 * w t * B t); ring) measurableSet_Ioi).div_const 3)
  have hcomb_eval : ∫ t in Ioi (0 : ℝ), (Real.exp (-t) * (B t + w t) - Real.exp (-t) * (B t ^ 2 + 2 * w t * B t) / 3) =
      A - A ^ 2 / 3 := by
    rw [integral_sub
      ((hexp_B_int.add hexp_w_int).congr_fun (fun t _ => by change Real.exp (-t) * B t + Real.exp (-t) * w t = Real.exp (-t) * (B t + w t); ring) measurableSet_Ioi)
      (((hexp_B2_int.add hexp_wB_int).congr_fun (fun t _ => by change Real.exp (-t) * B t ^ 2 + Real.exp (-t) * (2 * w t * B t) = Real.exp (-t) * (B t ^ 2 + 2 * w t * B t); ring) measurableSet_Ioi).div_const 3),
      integral_div, hIBP1, hIBP2]
  rw [← hloss_eq, ← hcomb_eval]
  refine setIntegral_mono_on hcomb_int hloss_t_int measurableSet_Ioi fun t ht => ?_
  have hS := hw_sand t
  have hBw := hB_le_w t ht.le
  have hw34 : w t ≤ 3 / 4 := hS.2.2.2.trans (by linarith)
  have hdiff : (2 * w t - w t ^ 2) - ((B t + w t) - (B t ^ 2 + 2 * w t * B t) / 3) =
      (w t - B t) * (1 - w t - B t / 3) := by ring
  have hnn : 0 ≤ (w t - B t) * (1 - w t - B t / 3) := mul_nonneg (by linarith) (by linarith)
  have hpt_le : (B t + w t) - (B t ^ 2 + 2 * w t * B t) / 3 ≤ 2 * w t - w t ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hpt_le (Real.exp_pos (-t)).le
  linarith

/-! ### Section 3: Theorem 2 for Antitone Density-Quantile (Normalized `h(Z) = 1`) -/

/-- **Theorem 2 (Normalized antitone density-quantile case):**
Let `p : ℝ → ℝ` be concave, positive, and antitone on `(0, 1)` with `∫_0^1 log p(u) du = -1`
(`s = 1`), `G = 2 ∫_0^1 u(1-u)/p(u) du`, `T = 2 ∫_0^1 p(u) du`, and `x = max(1 - T, 0)`.
Then `0 ≤ x ≤ 1 - 2/e`, `G ≤ 1 - x² / 9`, and `G = 1` iff `p u = 1 - u` for all `u ∈ (0, 1)`. -/
theorem gini_entropy_antitone_normalized {p : ℝ → ℝ}
    (hp_conc : ConcaveOn ℝ (Ioo (0 : ℝ) 1) p)
    (hp_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < p u)
    (hp_ant : AntitoneOn p (Ioo (0 : ℝ) 1))
    (hp_log_int : IntegrableOn (fun u => Real.log (p u)) (Ioo (0 : ℝ) 1) volume)
    (hp_ent : ∫ u in Ioo (0 : ℝ) 1, Real.log (p u) = -1)
    (hp_int : IntegrableOn p (Ioo (0 : ℝ) 1) volume)
    (hG_int : IntegrableOn (fun u => u * (1 - u) / p u) (Ioo (0 : ℝ) 1) volume) :
    let G := 2 * ∫ u in Ioo (0 : ℝ) 1, u * (1 - u) / p u
    let T := 2 * ∫ u in Ioo (0 : ℝ) 1, p u
    let x := max (1 - T) 0
    (0 ≤ x ∧ x ≤ 1 - 2 / Real.exp 1) ∧
    G ≤ collisionFactor x ∧
    (G = 1 ↔ ∀ u ∈ Ioo (0 : ℝ) 1, p u = 1 - u) := by
  intro G T x
  -- First, `T ≥ 2 / e` by Jensen on `(0, 1)`:
  have hT_ge : 2 / Real.exp 1 ≤ T := by
    have hprob : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
    have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) hp_log_int
      (hp_int.congr_fun (fun u hu => (Real.exp_log (hp_pos u hu)).symm) measurableSet_Ioo)
    rw [setIntegral_congr_fun measurableSet_Ioo (fun u hu => Real.exp_log (hp_pos u hu)), hp_ent] at hj
    dsimp only [T]
    rw [Real.exp_neg] at hj
    rw [div_eq_mul_inv]
    linarith
  have hx_bounds : 0 ≤ x ∧ x ≤ 1 - 2 / Real.exp 1 :=
    ⟨le_max_right _ _, max_le (by linarith) (by
      have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hdiv : 2 / Real.exp 1 < 1 := (div_lt_one (Real.exp_pos 1)).mpr he
      linarith)⟩
  have hx_cut : x ≤ certificateCutoff := hx_bounds.2.trans (by
    unfold certificateCutoff
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2e : (73 / 100 : ℝ) < 2 / Real.exp 1 := by
      rw [lt_div_iff₀ (Real.exp_pos 1)]; linarith
    linarith)
  set ℓ := giniProfile p
  obtain ⟨hcont, hant, hinc, hint, hmean, hle1⟩ := profile_properties hp_conc hp_pos hp_ant hp_log_int hp_ent
  -- Express `G = ∫ 2 u exp (ℓ u)` and `T = ∫ 2 (1 - u) exp (-ℓ u)`:
  have hG_ell : G = ∫ u in Ioo (0 : ℝ) 1, 2 * u * Real.exp (ℓ u) := by
    dsimp only [G]; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    dsimp only [ℓ, giniProfile]
    rw [Real.exp_log (div_pos (by linarith [hu.2]) (hp_pos u hu))]; ring
  have hT_ell : T = ∫ u in Ioo (0 : ℝ) 1, 2 * (1 - u) * Real.exp (-ℓ u) := by
    dsimp only [T]; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    dsimp only [ℓ, giniProfile]
    rw [Real.exp_neg, Real.exp_log (div_pos (by linarith [hu.2]) (hp_pos u hu))]
    field_simp [(by linarith [hu.2] : 1 - u ≠ 0), (hp_pos u hu).ne']
  have hT_ell_int : IntegrableOn (fun u => 2 * (1 - u) * Real.exp (-ℓ u)) (Ioo (0 : ℝ) 1) volume := by
    have hp2_int : IntegrableOn (fun u => 2 * p u) (Ioo (0 : ℝ) 1) volume := hp_int.const_mul 2
    exact hp2_int.congr_fun (fun u hu => by
      dsimp only [ℓ, giniProfile]
      rw [Real.exp_neg, Real.exp_log (div_pos (by linarith [hu.2]) (hp_pos u hu))]
      field_simp [(by linarith [hu.2] : 1 - u ≠ 0), (hp_pos u hu).ne']) measurableSet_Ioo
  by_cases hzero : ∀ u ∈ Ioo (0 : ℝ) 1, ℓ u = 0
  · -- `ℓ ≡ 0` ⇒ `p u = 1 - u` on `(0, 1)` and `G = 1, T = 1, x = 0`:
    have hp_eq : ∀ u ∈ Ioo (0 : ℝ) 1, p u = 1 - u := fun u hu => by
      have h0 := hzero u hu
      dsimp only [ℓ, giniProfile] at h0
      have h1 : (1 - u) / p u = 1 := by
        rw [← Real.exp_log (div_pos (by linarith [hu.2]) (hp_pos u hu)), h0, Real.exp_zero]
      exact ((div_eq_one_iff_eq (hp_pos u hu).ne').mp h1).symm
    have hG1 : G = 1 := by
      rw [hG_ell, setIntegral_congr_fun measurableSet_Ioo (fun u hu => by rw [hzero u hu, Real.exp_zero, mul_one]),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u => u ^ 2) (2 * u) u := fun u _ =>
        (hasDerivAt_pow 2 u).congr_deriv (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
      norm_num
    have hT1 : T = 1 := by
      rw [hT_ell, setIntegral_congr_fun measurableSet_Ioo (fun u hu => by rw [hzero u hu, neg_zero, Real.exp_zero, mul_one]),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u => 2 * u - u ^ 2) (2 * (1 - u)) u := fun u _ =>
        (((hasDerivAt_id u).const_mul 2).sub (hasDerivAt_pow 2 u)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
      norm_num
    have hx0 : x = 0 := by dsimp only [x]; rw [hT1]; norm_num
    refine ⟨hx_bounds, ?_, ⟨fun _ => hp_eq, fun _ => hG1⟩⟩
    rw [hG1, hx0]; unfold collisionFactor; norm_num
  · -- `ℓ ≢ 0`: apply Lemmas 4, 5, and `gini_gap_of_gain_loss`!
    push Not at hzero
    obtain ⟨q, hq, hq0, hℓm_eq_A, hA_pos, hAq, hAq', hJ, hD0, hDhalf, hD, hD', hxD_fn⟩ :=
      profile_bookkeeping hcont hant hinc hint hmean hle1 hzero
    have hxD : x ≤ -∫ u in Ioo (0 : ℝ) 1, 2 * u * ℓ u := hxD_fn T hT_ell.symm hT_ell_int
    have hgain := profile_gain_le hcont hant hinc hint hle1 hq hq0 hAq'
    obtain ⟨hloss, hloss'⟩ := profile_loss_ge hcont hant hinc hint hq hq0 hℓm_eq_A
    -- `1 - G = loss - gain`:
    have hgap : 1 - G = (∫ u in Ioo (0 : ℝ) 1, 2 * u * (1 - Real.exp (-max (-ℓ u) 0))) -
        (∫ u in Ioo (0 : ℝ) 1, 2 * u * (Real.exp (max (ℓ u) 0) - 1)) := by
      have h2u_int : IntegrableOn (fun u : ℝ => 2 * u) (Ioo (0 : ℝ) 1) volume :=
        (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have h2u_val : ∫ u in Ioo (0 : ℝ) 1, (2 * u : ℝ) = 1 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u => u ^ 2) (2 * u) u := fun u _ =>
          (hasDerivAt_pow 2 u).congr_deriv (by norm_num)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
        norm_num
      have hgain_int : IntegrableOn (fun u => 2 * u * (Real.exp (max (ℓ u) 0) - 1)) (Ioo (0 : ℝ) 1) volume := by
        refine (integrableOn_const (C := 2 * (Real.exp 1 - 1)) (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
        · exact ((continuous_const.mul continuous_id).aestronglyMeasurable).mul
            (((Real.continuous_exp.comp_continuousOn (hcont.sup continuousOn_const)).sub continuousOn_const).aestronglyMeasurable measurableSet_Ioo)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have hnn : 0 ≤ Real.exp (max (ℓ u) 0) - 1 := sub_nonneg.mpr (Real.one_le_exp (le_max_right _ _))
          have hle : Real.exp (max (ℓ u) 0) - 1 ≤ Real.exp 1 - 1 :=
            sub_le_sub_right (Real.exp_le_exp.mpr (max_le (hle1 u hu) zero_le_one)) 1
          rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hu.1]) hnn)]
          exact mul_le_mul (by linarith [hu.2]) hle hnn (by norm_num)
      have hloss_int : IntegrableOn (fun u => 2 * u * (1 - Real.exp (-max (-ℓ u) 0))) (Ioo (0 : ℝ) 1) volume := by
        refine (integrableOn_const (C := 2) (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
        · exact ((continuous_const.mul continuous_id).aestronglyMeasurable).mul
            ((continuousOn_const.sub (Real.continuous_exp.comp_continuousOn (hcont.neg.sup continuousOn_const).neg)).aestronglyMeasurable measurableSet_Ioo)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have h1 : 0 ≤ 1 - Real.exp (-max (-ℓ u) 0) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [le_max_right (-ℓ u) 0]))
          have h2 : 1 - Real.exp (-max (-ℓ u) 0) ≤ 1 := by linarith [Real.exp_pos (-max (-ℓ u) 0)]
          rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hu.1]) h1)]
          nlinarith [hu.2]
      have hG_ell_int : IntegrableOn (fun u => 2 * u * Real.exp (ℓ u)) (Ioo (0 : ℝ) 1) volume := by
        have hG2_int : IntegrableOn (fun u => 2 * (u * (1 - u) / p u)) (Ioo (0 : ℝ) 1) volume := hG_int.const_mul 2
        exact hG2_int.congr_fun (fun u hu => by
          dsimp only [ℓ, giniProfile]
          rw [Real.exp_log (div_pos (by linarith [hu.2]) (hp_pos u hu))]; ring) measurableSet_Ioo
      calc 1 - G = (∫ u in Ioo (0 : ℝ) 1, (2 * u : ℝ)) - ∫ u in Ioo (0 : ℝ) 1, 2 * u * Real.exp (ℓ u) := by
            rw [h2u_val, hG_ell]
        _ = ∫ u in Ioo (0 : ℝ) 1, (2 * u - 2 * u * Real.exp (ℓ u)) := (integral_sub h2u_int hG_ell_int).symm
        _ = ∫ u in Ioo (0 : ℝ) 1, (2 * u * (1 - Real.exp (-max (-ℓ u) 0)) - 2 * u * (Real.exp (max (ℓ u) 0) - 1)) := by
            refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
            rcases le_total 0 (ℓ u) with h | h
            · rw [max_eq_left h, max_eq_right (by linarith), neg_zero, Real.exp_zero]; ring
            · rw [max_eq_right h, max_eq_left (by linarith), neg_neg, Real.exp_zero]; ring
        _ = (∫ u in Ioo (0 : ℝ) 1, 2 * u * (1 - Real.exp (-max (-ℓ u) 0))) -
            ∫ u in Ioo (0 : ℝ) 1, 2 * u * (Real.exp (max (ℓ u) 0) - 1) := integral_sub hloss_int hgain_int
    obtain ⟨hG_le, hG_lt⟩ := gini_gap_of_gain_loss hA_pos hAq hAq' hJ hD0 hDhalf hD hD'
      hx_bounds.1 hxD hx_cut hgain hloss hloss' hgap
    refine ⟨hx_bounds, hG_le, ⟨fun hG1 => False.elim (hG_lt.ne hG1), fun hall => ?_⟩⟩
    obtain ⟨u, hu, hne⟩ := hzero
    exfalso; apply hne
    dsimp only [ℓ, giniProfile]
    rw [hall u hu, div_self (by linarith [hu.2]), Real.log_one]

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant
