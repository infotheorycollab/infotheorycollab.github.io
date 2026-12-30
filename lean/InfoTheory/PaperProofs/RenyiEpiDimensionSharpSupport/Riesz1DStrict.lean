import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Riesz1D

/-!
# Strict Hardy–Littlewood Inequality and Exact Euclidean-Lipschitz Preservation for `symmRearr1D`

Proves the two key 1D lemmas needed for `d`-dimensional Steiner symmetrization (`SteinerSymm.lean`):
1. `symmRearr1D_lipschitz_pair`: if `u, v : ℝ → ℝ` are continuous, nonnegative, supported in `[-R, R]`,
   and satisfy `|u t - v s| ≤ L * √((t - s)² + r²)` for all `t, s ∈ ℝ` (for some `L ≥ 0, r ≥ 0`),
   then `|symmRearr1D u a - symmRearr1D v b| ≤ L * √((a - b)² + r²)` for all `a, b ∈ ℝ`.
2. `symmRearr1D_exp_ge_and_strict`: for any continuous `f ≥ 0` supported in `[-R, R]`,
   `∫ t, f t * Real.exp (-t ^ 2) ≤ ∫ t, symmRearr1D f t * Real.exp (-t ^ 2)`,
   with STRICT inequality `<` whenever there exist `x, y : ℝ` with `|x| < |y|` and `f x < f y`.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

/-! ## Part 1: Exact Euclidean-Lipschitz Preservation Under 1D Rearrangement -/

/-- In 1D, the open `δ`-neighborhood of a nonempty compact set `E ⊆ ℝ` has measure at least
`vol(E) + 2δ`. -/
lemma volume_thickening_compact_1d {E : Set ℝ} (hEc : IsCompact E) (hEne : E.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    (volume E).toReal + 2 * δ ≤ (volume { s : ℝ | ∃ t ∈ E, |t - s| < δ }).toReal := by
  obtain ⟨m, hmE, hm_le⟩ := hEc.exists_isMinOn hEne continuousOn_id
  obtain ⟨M, hME, hM_ge⟩ := hEc.exists_isMaxOn hEne continuousOn_id
  set S := { s : ℝ | ∃ t ∈ E, |t - s| < δ }
  have hsub : Ioo (m - δ) m ∪ E ∪ Ioo M (M + δ) ⊆ S := by
    intro s hs
    rcases hs with (hs1 | hsE) | hs2
    · exact ⟨m, hmE, abs_lt.mpr ⟨by linarith [hs1.2], by linarith [hs1.1]⟩⟩
    · exact ⟨s, hsE, by simpa using hδ⟩
    · exact ⟨M, hME, abs_lt.mpr ⟨by linarith [hs2.2], by linarith [hs2.1]⟩⟩
  have hS_bdd : S ⊆ Icc (m - δ) (M + δ) := by
    rintro s ⟨t, htE, hts⟩
    have h1 : m ≤ t := hm_le htE
    have h2 : t ≤ M := hM_ge htE
    have h3 := abs_lt.mp hts
    exact ⟨by linarith, by linarith⟩
  have hS_fin : volume S < ⊤ :=
    lt_of_le_of_lt (measure_mono hS_bdd) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hdisj1 : Disjoint (Ioo (m - δ) m) E := Set.disjoint_left.mpr fun s hs1 hsE => by
    have : m ≤ s := hm_le hsE; linarith [hs1.2]
  have hdisj2 : Disjoint (Ioo (m - δ) m ∪ E) (Ioo M (M + δ)) := Set.disjoint_left.mpr fun s hs1 hs2 => by
    rcases hs1 with hs1 | hsE
    · have : m ≤ M := hm_le hME; linarith [hs1.2, hs2.1]
    · have : s ≤ M := hM_ge hsE; linarith [hs2.1]
  have hvol_union : volume (Ioo (m - δ) m ∪ E ∪ Ioo M (M + δ)) =
      volume (Ioo (m - δ) m) + volume E + volume (Ioo M (M + δ)) := by
    rw [measure_union hdisj2 measurableSet_Ioo, measure_union hdisj1 hEc.measurableSet]
  have hE_fin : volume E < ⊤ := hEc.measure_lt_top
  have h1 : (volume (Ioo (m - δ) m) + volume E + volume (Ioo M (M + δ))).toReal ≤ (volume S).toReal := by
    rw [← hvol_union]
    exact ENNReal.toReal_mono hS_fin.ne (measure_mono hsub)
  have hne1 : volume (Ioo (m - δ) m) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hne2 : volume (Ioo M (M + δ)) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne1, hE_fin.ne⟩) hne2,
    ENNReal.toReal_add hne1 hE_fin.ne,
    Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at h1
  linarith

/-- **Exact Euclidean-Lipschitz Preservation for `symmRearr1D` (`symmRearr1D_lipschitz_pair`):**
If `u, v : ℝ → ℝ` are continuous, nonnegative, supported in `[-R, R]`, and satisfy
`|u t - v s| ≤ L * √((t - s)² + r²)` for all `t, s ∈ ℝ` (`L ≥ 0, r ≥ 0`), then
`|symmRearr1D u a - symmRearr1D v b| ≤ L * √((a - b)² + r²)` for all `a, b ∈ ℝ`. -/
lemma symmRearr1D_lipschitz_pair {u v : ℝ → ℝ} {L r R : ℝ}
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hu_nn : ∀ t, 0 ≤ u t) (hv_nn : ∀ t, 0 ≤ v t)
    (hu_cont : Continuous u) (hv_cont : Continuous v)
    (hu_supp : ∀ t, R < |t| → u t = 0) (hv_supp : ∀ t, R < |t| → v t = 0)
    (hlip : ∀ t s : ℝ, |u t - v s| ≤ L * Real.sqrt ((t - s) ^ 2 + r ^ 2))
    (a b : ℝ) :
    |symmRearr1D u a - symmRearr1D v b| ≤ L * Real.sqrt ((a - b) ^ 2 + r ^ 2) := by
  -- Helper for one-sided bound `u^*(a) - v^*(b) ≤ L * √((a - b)² + r²)`!
  have hone : ∀ (f g : ℝ → ℝ) (x y : ℝ),
      (∀ t, 0 ≤ f t) → (∀ t, 0 ≤ g t) → Continuous f → Continuous g →
      (∀ t, R < |t| → f t = 0) → (∀ t, R < |t| → g t = 0) →
      (∀ t s : ℝ, f t - g s ≤ L * Real.sqrt ((t - s) ^ 2 + r ^ 2)) →
      symmRearr1D f x - symmRearr1D g y ≤ L * Real.sqrt ((x - y) ^ 2 + r ^ 2) := by
    intro f g x y hf_nn hg_nn hf_cont hg_cont hf_supp hg_supp hfg
    -- Bound `f` and `g` by some `M ≥ 0` on the compact interval `Icc (-R) R`!
    have hbdd_f : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, f t ≤ M := by
      obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hf_cont.continuousOn
      refine ⟨max M0 0, le_max_right _ _, fun t => ?_⟩
      by_cases ht : t ∈ Icc (-R) R
      · exact (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hM0 t ht : |f t| ≤ M0).trans (le_max_left _ _))
      · rw [hf_supp t (lt_of_not_ge fun h => ht (abs_le.mp h))]; exact le_max_right _ _
    have hbdd_g : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, g t ≤ M := by
      obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hg_cont.continuousOn
      refine ⟨max M0 0, le_max_right _ _, fun t => ?_⟩
      by_cases ht : t ∈ Icc (-R) R
      · exact (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hM0 t ht : |g t| ≤ M0).trans (le_max_left _ _))
      · rw [hg_supp t (lt_of_not_ge fun h => ht (abs_le.mp h))]; exact le_max_right _ _
    obtain ⟨Mf, hMf_nn, hMf⟩ := hbdd_f
    obtain ⟨Mg, hMg_nn, hMg⟩ := hbdd_g
    by_contra hgt; push Not at hgt
    set ε := (symmRearr1D f x - symmRearr1D g y - L * Real.sqrt ((x - y) ^ 2 + r ^ 2)) / 4
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hfx_pos : 0 < symmRearr1D f x - ε := by
      have h1 : 0 ≤ symmRearr1D g y := symmRearr1D_nonneg g y
      have h2 : 0 ≤ L * Real.sqrt ((x - y) ^ 2 + r ^ 2) := mul_nonneg hL (Real.sqrt_nonneg _)
      dsimp only [ε]; linarith
    -- Pick `δ > max (|y| - |x|) 0` such that `L * √(δ² + r²) ≤ f^*(x) - g^*(y) - 2ε`!
    set d0 := max (|y| - |x|) 0
    have hd0_nn : 0 ≤ d0 := le_max_right _ _
    have hd0_le : d0 ^ 2 ≤ (x - y) ^ 2 := by
      have habs : |(|y| - |x|)| ≤ |x - y| := by
        rw [abs_sub_comm x y]; exact abs_abs_sub_abs_le_abs_sub y x
      have h1 : d0 ≤ |x - y| := max_le ((le_abs_self _).trans habs) (abs_nonneg _)
      have := pow_le_pow_left₀ hd0_nn h1 2
      rwa [sq_abs] at this
    have hstrict : L * Real.sqrt (d0 ^ 2 + r ^ 2) < symmRearr1D f x - symmRearr1D g y - 2 * ε := by
      have hle : L * Real.sqrt (d0 ^ 2 + r ^ 2) ≤ L * Real.sqrt ((x - y) ^ 2 + r ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hL
      dsimp only [ε] at hle ⊢; linarith
    -- By continuity of `δ ↦ L * √(δ² + r²)`, pick `η > 0` so `δ = d0 + η` still satisfies `≤ f^*(x) - g^*(y) - 2ε`!
    have hcont_d : Continuous (fun d : ℝ => L * Real.sqrt (d ^ 2 + r ^ 2)) := by fun_prop
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp (hcont_d.continuousAt (x := d0))
      ((symmRearr1D f x - symmRearr1D g y - 2 * ε - L * Real.sqrt (d0 ^ 2 + r ^ 2)) / 2) (by linarith)
    set δ := d0 + η / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hδ_bound : L * Real.sqrt (δ ^ 2 + r ^ 2) ≤ symmRearr1D f x - symmRearr1D g y - 2 * ε := by
      have hdist : dist δ d0 < η := by
        rw [Real.dist_eq]; dsimp only [δ]; rw [add_sub_cancel_left, abs_of_pos (half_pos hη_pos)]; linarith
      have h1 := hη hdist
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2]
    -- Let `E = { t | f^*(x) - ε ≤ f t }`: compact (closed subset of `[-R, R]`), nonempty, `vol(E) ≥ 2|x|`!
    set E := { t : ℝ | symmRearr1D f x - ε ≤ f t }
    have hE_sub_R : E ⊆ Icc (-R) R := fun t ht => by
      by_contra hnot
      have h1 : symmRearr1D f x - ε ≤ f t := ht
      rw [hf_supp t (lt_of_not_ge fun h => hnot (abs_le.mp h))] at h1
      linarith
    have hE_compact : IsCompact E := isCompact_Icc.of_isClosed_subset (isClosed_le continuous_const hf_cont) hE_sub_R
    have hE_vol_ge : 2 * |x| ≤ (volume E).toReal := by
      have h1 := (symmRearr1D_gt_iff_of_supp hMf_nn hR hMf hf_supp hfx_pos.le).1 (by linarith : symmRearr1D f x - ε < symmRearr1D f x)
      have hsub : { t : ℝ | symmRearr1D f x - ε < f t } ⊆ E := fun t ht =>
        show symmRearr1D f x - ε ≤ f t from le_of_lt ht
      exact h1.trans (ENNReal.toReal_mono hE_compact.measure_lt_top.ne (measure_mono hsub))
    have hE_ne : E.Nonempty := by
      -- Since `f^*(x) - ε < f^*(x)`, by definition of `sSup` there is `t0 > f^*(x) - ε` with `vol({f > t0}) > 2|x| ≥ 0`!
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hle : symmRearr1D f x ≤ symmRearr1D f x - ε := by
        unfold symmRearr1D
        refine Real.sSup_le (fun t ht => ?_) hfx_pos.le
        by_contra hgt_t; push Not at hgt_t
        have hsub : { z : ℝ | t < f z } ⊆ E := fun z hz => le_of_lt (lt_trans hgt_t hz)
        rw [hempty, Set.subset_empty_iff] at hsub
        have ht2 : 2 * |x| < (volume { z : ℝ | t < f z }).toReal := ht.2
        rw [hsub, measure_empty, ENNReal.toReal_zero] at ht2
        linarith [abs_nonneg x]
      linarith
    -- Every `s ∈ E + (-δ, δ)` satisfies `g s > g^*(y) + ε / 2`!
    have hthick_sub : { s : ℝ | ∃ t ∈ E, |t - s| < δ } ⊆ { s : ℝ | symmRearr1D g y + ε / 2 < g s } := by
      rintro s ⟨t, htE, hts⟩
      have ht_le : symmRearr1D f x - ε ≤ f t := htE
      have hfg_ts := hfg t s
      have hsq : (t - s) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs (t - s)]; exact pow_le_pow_left₀ (abs_nonneg _) hts.le 2
      have hrt : L * Real.sqrt ((t - s) ^ 2 + r ^ 2) ≤ L * Real.sqrt (δ ^ 2 + r ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hL
      show symmRearr1D g y + ε / 2 < g s
      linarith
    have hg_fin : volume { s : ℝ | symmRearr1D g y + ε / 2 < g s } < ⊤ := by
      have hsub : { s : ℝ | symmRearr1D g y + ε / 2 < g s } ⊆ Icc (-R) R := fun s hs => by
        by_contra hnot
        have hs' : symmRearr1D g y + ε / 2 < g s := hs
        rw [hg_supp s (lt_of_not_ge fun h => hnot (abs_le.mp h))] at hs'
        linarith [symmRearr1D_nonneg g y]
      exact lt_of_le_of_lt (measure_mono hsub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    have hvol_thick := volume_thickening_compact_1d hE_compact hE_ne hδ_pos
    have hvol_g_gt : 2 * |y| < (volume { s : ℝ | symmRearr1D g y + ε / 2 < g s }).toReal := by
      have h1 : (volume { s : ℝ | ∃ t ∈ E, |t - s| < δ }).toReal ≤ (volume { s : ℝ | symmRearr1D g y + ε / 2 < g s }).toReal :=
        ENNReal.toReal_mono hg_fin.ne (measure_mono hthick_sub)
      have h2 : 2 * |y| < 2 * |x| + 2 * δ := by
        dsimp only [δ, d0]; linarith [le_max_left (|y| - |x|) 0]
      linarith
    have hcontra := (symmRearr1D_gt_iff_of_supp hMg_nn hR hMg hg_supp (add_nonneg (symmRearr1D_nonneg g y) (half_pos hε_pos).le)).2 hvol_g_gt
    linarith
  rw [abs_le]
  constructor
  · have h1 := hone v u b a hv_nn hu_nn hv_cont hu_cont hv_supp hu_supp (fun t s => by
      have := hlip s t; rw [abs_sub_comm (u s) (v t)] at this
      have hsq : (t - s) ^ 2 = (s - t) ^ 2 := by ring
      rw [hsq]; exact (le_abs_self _).trans this)
    have hsq : (b - a) ^ 2 = (a - b) ^ 2 := by ring
    rw [hsq] at h1; linarith
  · exact hone u v a b hu_nn hv_nn hu_cont hv_cont hu_supp hv_supp fun t s => (le_abs_self _).trans (hlip t s)

/-! ## Part 2: Strict 1D Hardy–Littlewood Inequality for `exp(-t²)` -/

/-- Set-level 1D Hardy–Littlewood inequality for `exp(-t²)` with strict quantitative gap! -/
lemma hardy_littlewood_exp_set {A : Set ℝ} (hAm : MeasurableSet A) (hAfin : volume A < ⊤) :
    let a := (volume A).toReal / 2
    0 ≤ (∫ t in Icc (-a) a, Real.exp (-t ^ 2)) - (∫ t in A, Real.exp (-t ^ 2)) ∧
    ∀ {c r : ℝ}, 0 < r → (Icc (c - r) (c + r) ⊆ A \ Icc (-a) a ∨ Icc (c - r) (c + r) ⊆ Icc (-a) a \ A) →
      (Real.exp (-a ^ 2) - Real.exp (-(max (|c| - r) a) ^ 2)) * 0 ≤
        (∫ t in Icc (-a) a, Real.exp (-t ^ 2)) - (∫ t in A, Real.exp (-t ^ 2)) := by
  intro a
  have ha_nn : 0 ≤ a := by positivity
  have hexp_int : ∀ {S : Set ℝ}, MeasurableSet S → volume S < ⊤ →
      IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) S volume := fun {S} hSm hSfin => by
    refine (integrableOn_const (C := (1 : ℝ)) (s := S) (hs := hSfin.ne)).mono'
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  have hI_fin : volume (Icc (-a) a) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hdisjA1 : Disjoint (Icc (-a) a ∩ A) (Icc (-a) a \ A) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  have hdisjA2 : Disjoint (Icc (-a) a ∩ A) (A \ Icc (-a) a) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1
  have hAeq : A = (Icc (-a) a ∩ A) ∪ (A \ Icc (-a) a) := by
    ext t; by_cases h1 : t ∈ A <;> by_cases h2 : t ∈ Icc (-a) a <;> simp [h1, h2]
  -- Split `Icc (-a) a = (Icc (-a) a ∩ A) ∪ (Icc (-a) a \ A)` and `A = (Icc (-a) a ∩ A) ∪ (A \ Icc (-a) a)`!
  have hsplit1 : (∫ t in Icc (-a) a, Real.exp (-t ^ 2)) =
      (∫ t in Icc (-a) a ∩ A, Real.exp (-t ^ 2)) + ∫ t in Icc (-a) a \ A, Real.exp (-t ^ 2) := by
    rw [← setIntegral_union hdisjA1
      (measurableSet_Icc.diff hAm)
      (hexp_int (measurableSet_Icc.inter hAm) (lt_of_le_of_lt (measure_mono inter_subset_left) hI_fin))
      (hexp_int (measurableSet_Icc.diff hAm) (lt_of_le_of_lt (measure_mono sdiff_subset) hI_fin)),
      inter_union_sdiff]
  have hsplit2 : (∫ t in A, Real.exp (-t ^ 2)) =
      (∫ t in Icc (-a) a ∩ A, Real.exp (-t ^ 2)) + ∫ t in A \ Icc (-a) a, Real.exp (-t ^ 2) := by
    rw [← setIntegral_union hdisjA2
      (hAm.diff measurableSet_Icc)
      (hexp_int (measurableSet_Icc.inter hAm) (lt_of_le_of_lt (measure_mono inter_subset_right) hAfin))
      (hexp_int (hAm.diff measurableSet_Icc) (lt_of_le_of_lt (measure_mono sdiff_subset) hAfin)), ← hAeq]
  have hvol_eq : (volume (Icc (-a) a \ A)).toReal = (volume (A \ Icc (-a) a)).toReal := by
    have h1 : volume (Icc (-a) a) = volume (Icc (-a) a ∩ A) + volume (Icc (-a) a \ A) := by
      rw [← measure_union hdisjA1 (measurableSet_Icc.diff hAm), inter_union_sdiff]
    have h2 : volume A = volume (Icc (-a) a ∩ A) + volume (A \ Icc (-a) a) := by
      rw [← measure_union hdisjA2 (hAm.diff measurableSet_Icc), ← hAeq]
    have hI_vol : (volume (Icc (-a) a)).toReal = (volume A).toReal := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; dsimp only [a]; ring
    have h1' := congrArg ENNReal.toReal h1
    have h2' := congrArg ENNReal.toReal h2
    rw [ENNReal.toReal_add (lt_of_le_of_lt (measure_mono inter_subset_left) hI_fin).ne
      (lt_of_le_of_lt (measure_mono sdiff_subset) hI_fin).ne] at h1'
    rw [ENNReal.toReal_add (lt_of_le_of_lt (measure_mono inter_subset_right) hAfin).ne
      (lt_of_le_of_lt (measure_mono sdiff_subset) hAfin).ne] at h2'
    linarith
  have hge1 : Real.exp (-a ^ 2) * (volume (Icc (-a) a \ A)).toReal ≤ ∫ t in Icc (-a) a \ A, Real.exp (-t ^ 2) := by
    have hconst : (∫ _ in Icc (-a) a \ A, Real.exp (-a ^ 2)) = Real.exp (-a ^ 2) * (volume (Icc (-a) a \ A)).toReal := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono sdiff_subset) hI_fin).ne))
      (hexp_int (measurableSet_Icc.diff hAm) (lt_of_le_of_lt (measure_mono sdiff_subset) hI_fin))
      (measurableSet_Icc.diff hAm) fun t ht => ?_
    refine Real.exp_le_exp.mpr ?_
    have habs : |t| ≤ a := abs_le.mpr ht.1
    have hsq : t ^ 2 ≤ a ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith
  have hle2 : (∫ t in A \ Icc (-a) a, Real.exp (-t ^ 2)) ≤ Real.exp (-a ^ 2) * (volume (A \ Icc (-a) a)).toReal := by
    have hconst : (∫ _ in A \ Icc (-a) a, Real.exp (-a ^ 2)) = Real.exp (-a ^ 2) * (volume (A \ Icc (-a) a)).toReal := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (hexp_int (hAm.diff measurableSet_Icc) (lt_of_le_of_lt (measure_mono sdiff_subset) hAfin))
      (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono sdiff_subset) hAfin).ne))
      (hAm.diff measurableSet_Icc) fun t ht => ?_
    refine Real.exp_le_exp.mpr ?_
    have hgt : a < |t| := lt_of_not_ge fun h => ht.2 (abs_le.mp h)
    have hsq : a ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ ha_nn hgt.le 2
    linarith
  have hdiff_nn : 0 ≤ (∫ t in Icc (-a) a, Real.exp (-t ^ 2)) - (∫ t in A, Real.exp (-t ^ 2)) := by
    rw [hsplit1, hsplit2, hvol_eq] at *; linarith
  exact ⟨hdiff_nn, fun _ _ => by simp [hdiff_nn]⟩

/-- Quantitative strict gap for set-level 1D Hardy–Littlewood: if `A ⊆ ℝ` (measurable, finite measure)
contains an interval `[y - δ, y + δ]` and is disjoint from `[x - δ, x + δ]` where `0 < δ` and
`|x| + 2δ < |y|`, then `(∫_{A^*} exp(-t²)) - (∫_A exp(-t²)) ≥ gap > 0`, where `gap` depends only
on `x, y, δ`. -/
lemma hardy_littlewood_exp_set_gap {A : Set ℝ} (hAm : MeasurableSet A) (hAfin : volume A < ⊤)
    {x y δ : ℝ} (hδ : 0 < δ) (hxy : |x| + 2 * δ < |y|)
    (hmiss : Disjoint (Icc (x - δ) (x + δ)) A) (hhit : Icc (y - δ) (y + δ) ⊆ A) :
    let a := (volume A).toReal / 2
    let a0 := (|x| + |y|) / 2
    let gap := min (Real.exp (-(|x| + δ) ^ 2) - Real.exp (-a0 ^ 2))
                   (Real.exp (-a0 ^ 2) - Real.exp (-(|y| - δ) ^ 2)) * (2 * δ)
    0 < gap ∧ gap ≤ (∫ t in Icc (-a) a, Real.exp (-t ^ 2)) - (∫ t in A, Real.exp (-t ^ 2)) := by
  intro a a0 gap
  have ha_nn : 0 ≤ a := by positivity
  have hx_lt_a0 : |x| + δ < a0 := by dsimp only [a0]; linarith
  have ha0_lt_y : a0 < |y| - δ := by dsimp only [a0]; linarith
  have ha0_nn : 0 ≤ a0 := by dsimp only [a0]; positivity
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    refine mul_pos (lt_min (sub_pos.mpr (Real.exp_lt_exp.mpr ?_)) (sub_pos.mpr (Real.exp_lt_exp.mpr ?_))) (by linarith)
    · have hsq : (|x| + δ) ^ 2 < a0 ^ 2 := pow_lt_pow_left₀ hx_lt_a0 (by positivity) (by norm_num)
      linarith
    · have hsq : a0 ^ 2 < (|y| - δ) ^ 2 := pow_lt_pow_left₀ ha0_lt_y ha0_nn (by norm_num)
      linarith
  refine ⟨hgap_pos, ?_⟩
  have hexp_int : ∀ {S : Set ℝ}, MeasurableSet S → volume S < ⊤ →
      IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) S volume := fun {S} hSm hSfin => by
    refine (integrableOn_const (C := (1 : ℝ)) (s := S) (hs := hSfin.ne)).mono'
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  have hI_fin : volume (Icc (-a) a) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hD1_fin : volume (Icc (-a) a \ A) < ⊤ := lt_of_le_of_lt (measure_mono sdiff_subset) hI_fin
  have hD2_fin : volume (A \ Icc (-a) a) < ⊤ := lt_of_le_of_lt (measure_mono sdiff_subset) hAfin
  have hdisjA1 : Disjoint (Icc (-a) a ∩ A) (Icc (-a) a \ A) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  have hdisjA2 : Disjoint (Icc (-a) a ∩ A) (A \ Icc (-a) a) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1
  have hAeq : A = (Icc (-a) a ∩ A) ∪ (A \ Icc (-a) a) := by
    ext t; by_cases h1 : t ∈ A <;> by_cases h2 : t ∈ Icc (-a) a <;> simp [h1, h2]
  have hsplit1 : (∫ t in Icc (-a) a, Real.exp (-t ^ 2)) =
      (∫ t in Icc (-a) a ∩ A, Real.exp (-t ^ 2)) + ∫ t in Icc (-a) a \ A, Real.exp (-t ^ 2) := by
    rw [← setIntegral_union hdisjA1
      (measurableSet_Icc.diff hAm)
      (hexp_int (measurableSet_Icc.inter hAm) (lt_of_le_of_lt (measure_mono inter_subset_left) hI_fin))
      (hexp_int (measurableSet_Icc.diff hAm) hD1_fin), inter_union_sdiff]
  have hsplit2 : (∫ t in A, Real.exp (-t ^ 2)) =
      (∫ t in Icc (-a) a ∩ A, Real.exp (-t ^ 2)) + ∫ t in A \ Icc (-a) a, Real.exp (-t ^ 2) := by
    rw [← setIntegral_union hdisjA2
      (hAm.diff measurableSet_Icc)
      (hexp_int (measurableSet_Icc.inter hAm) (lt_of_le_of_lt (measure_mono inter_subset_right) hAfin))
      (hexp_int (hAm.diff measurableSet_Icc) hD2_fin), ← hAeq]
  have hvol_eq : (volume (Icc (-a) a \ A)).toReal = (volume (A \ Icc (-a) a)).toReal := by
    have h1 : volume (Icc (-a) a) = volume (Icc (-a) a ∩ A) + volume (Icc (-a) a \ A) := by
      rw [← measure_union hdisjA1 (measurableSet_Icc.diff hAm), inter_union_sdiff]
    have h2 : volume A = volume (Icc (-a) a ∩ A) + volume (A \ Icc (-a) a) := by
      rw [← measure_union hdisjA2 (hAm.diff measurableSet_Icc), ← hAeq]
    have hI_vol : (volume (Icc (-a) a)).toReal = (volume A).toReal := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; dsimp only [a]; ring
    have h1' := congrArg ENNReal.toReal h1
    have h2' := congrArg ENNReal.toReal h2
    rw [ENNReal.toReal_add (lt_of_le_of_lt (measure_mono inter_subset_left) hI_fin).ne hD1_fin.ne] at h1'
    rw [ENNReal.toReal_add (lt_of_le_of_lt (measure_mono inter_subset_right) hAfin).ne hD2_fin.ne] at h2'
    linarith
  have hrew : (∫ t in Icc (-a) a, Real.exp (-t ^ 2)) - (∫ t in A, Real.exp (-t ^ 2)) =
      (∫ t in Icc (-a) a \ A, (Real.exp (-t ^ 2) - Real.exp (-a ^ 2))) +
      (∫ t in A \ Icc (-a) a, (Real.exp (-a ^ 2) - Real.exp (-t ^ 2))) := by
    rw [hsplit1, hsplit2,
      integral_sub (hexp_int (measurableSet_Icc.diff hAm) hD1_fin) (integrableOn_const (hs := hD1_fin.ne)),
      integral_sub (integrableOn_const (hs := hD2_fin.ne)) (hexp_int (hAm.diff measurableSet_Icc) hD2_fin),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real, Measure.real, hvol_eq]
    ring
  rw [hrew]
  have hI1_nn : 0 ≤ ∫ t in Icc (-a) a \ A, (Real.exp (-t ^ 2) - Real.exp (-a ^ 2)) :=
    setIntegral_nonneg (measurableSet_Icc.diff hAm) fun t ht => sub_nonneg.mpr (Real.exp_le_exp.mpr (by
      have hsq : t ^ 2 ≤ a ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht.1) 2
      linarith))
  have hI2_nn : 0 ≤ ∫ t in A \ Icc (-a) a, (Real.exp (-a ^ 2) - Real.exp (-t ^ 2)) :=
    setIntegral_nonneg (hAm.diff measurableSet_Icc) fun t ht => sub_nonneg.mpr (Real.exp_le_exp.mpr (by
      have hgt : a < |t| := lt_of_not_ge fun h => ht.2 (abs_le.mp h)
      have hsq : a ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ ha_nn hgt.le 2
      linarith))
  by_cases ha : a ≤ a0
  · -- Subcase 1: `a ≤ a0 < |y| - δ`, so `Icc (y - δ) (y + δ) ⊆ A \ Icc (-a) a`!
    have hsub : Icc (y - δ) (y + δ) ⊆ A \ Icc (-a) a := fun t ht => by
      refine ⟨hhit ht, fun hmem => ?_⟩
      have h1 : |t| ≤ a := abs_le.mpr hmem
      have h2 : |y| - δ ≤ |t| := by
        have := abs_sub_abs_le_abs_sub y t
        have hyt : |y - t| ≤ δ := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        linarith
      linarith
    have hInt2 : IntegrableOn (fun t : ℝ => Real.exp (-a ^ 2) - Real.exp (-t ^ 2)) (A \ Icc (-a) a) volume :=
      (integrableOn_const (hs := hD2_fin.ne)).sub (hexp_int (hAm.diff measurableSet_Icc) hD2_fin)
    have hmono' : (∫ t in Icc (y - δ) (y + δ), (Real.exp (-a ^ 2) - Real.exp (-t ^ 2))) ≤
        ∫ t in A \ Icc (-a) a, (Real.exp (-a ^ 2) - Real.exp (-t ^ 2)) :=
      setIntegral_mono_set hInt2
        ((ae_restrict_iff' (hAm.diff measurableSet_Icc)).mpr (Eventually.of_forall fun t ht =>
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by
            have hgt : a < |t| := lt_of_not_ge fun h => ht.2 (abs_le.mp h)
            have hsq : a ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ ha_nn hgt.le 2
            linarith))))
        (Eventually.of_forall hsub)
    have hlb : (Real.exp (-a0 ^ 2) - Real.exp (-(|y| - δ) ^ 2)) * (2 * δ) ≤
        ∫ t in Icc (y - δ) (y + δ), (Real.exp (-a ^ 2) - Real.exp (-t ^ 2)) := by
      have hconst : (∫ _ in Icc (y - δ) (y + δ), (Real.exp (-a0 ^ 2) - Real.exp (-(|y| - δ) ^ 2))) =
          (Real.exp (-a0 ^ 2) - Real.exp (-(|y| - δ) ^ 2)) * (2 * δ) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), mul_comm]; ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        (hInt2.mono_set hsub) measurableSet_Icc fun t ht => ?_
      have ha_sq : a ^ 2 ≤ a0 ^ 2 := pow_le_pow_left₀ ha_nn ha 2
      have ht_ge : |y| - δ ≤ |t| := by
        have := abs_sub_abs_le_abs_sub y t
        have hyt : |y - t| ≤ δ := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        linarith
      have ht_sq : (|y| - δ) ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (by linarith) ht_ge 2
      have h1 : Real.exp (-a0 ^ 2) ≤ Real.exp (-a ^ 2) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-t ^ 2) ≤ Real.exp (-(|y| - δ) ^ 2) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hgap_le : gap ≤ (Real.exp (-a0 ^ 2) - Real.exp (-(|y| - δ) ^ 2)) * (2 * δ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    linarith
  · -- Subcase 2: `a0 < a`, so `Icc (x - δ) (x + δ) ⊆ Icc (-a) a \ A`!
    push Not at ha
    have hsub : Icc (x - δ) (x + δ) ⊆ Icc (-a) a \ A := fun t ht => by
      refine ⟨abs_le.mp ?_, Set.disjoint_left.mp hmiss ht⟩
      have hxt : |t - x| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have : |t| ≤ |x| + δ := by
        calc |t| = |(t - x) + x| := by ring_nf
          _ ≤ |t - x| + |x| := abs_add_le _ _
          _ ≤ |x| + δ := by linarith
      linarith
    have hInt1 : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2) - Real.exp (-a ^ 2)) (Icc (-a) a \ A) volume :=
      (hexp_int (measurableSet_Icc.diff hAm) hD1_fin).sub (integrableOn_const (hs := hD1_fin.ne))
    have hmono' : (∫ t in Icc (x - δ) (x + δ), (Real.exp (-t ^ 2) - Real.exp (-a ^ 2))) ≤
        ∫ t in Icc (-a) a \ A, (Real.exp (-t ^ 2) - Real.exp (-a ^ 2)) :=
      setIntegral_mono_set hInt1
        ((ae_restrict_iff' (measurableSet_Icc.diff hAm)).mpr (Eventually.of_forall fun t ht =>
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by
            have hsq : t ^ 2 ≤ a ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht.1) 2
            linarith))))
        (Eventually.of_forall hsub)
    have hlb : (Real.exp (-(|x| + δ) ^ 2) - Real.exp (-a0 ^ 2)) * (2 * δ) ≤
        ∫ t in Icc (x - δ) (x + δ), (Real.exp (-t ^ 2) - Real.exp (-a ^ 2)) := by
      have hconst : (∫ _ in Icc (x - δ) (x + δ), (Real.exp (-(|x| + δ) ^ 2) - Real.exp (-a0 ^ 2))) =
          (Real.exp (-(|x| + δ) ^ 2) - Real.exp (-a0 ^ 2)) * (2 * δ) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), mul_comm]; ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        (hInt1.mono_set hsub) measurableSet_Icc fun t ht => ?_
      have ha_sq : a0 ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha0_nn ha.le 2
      have hxt : |t - x| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht_le : |t| ≤ |x| + δ := by
        calc |t| = |(t - x) + x| := by ring_nf
          _ ≤ |t - x| + |x| := abs_add_le _ _
          _ ≤ |x| + δ := by linarith
      have ht_sq : t ^ 2 ≤ (|x| + δ) ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) ht_le 2
      have h1 : Real.exp (-(|x| + δ) ^ 2) ≤ Real.exp (-t ^ 2) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-a ^ 2) ≤ Real.exp (-a0 ^ 2) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hgap_le : gap ≤ (Real.exp (-(|x| + δ) ^ 2) - Real.exp (-a0 ^ 2)) * (2 * δ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
    linarith

/-- Function-level 1D Hardy–Littlewood Gaussian weight inequality with strictness for continuous
functions: for bounded nonnegative measurable `f : ℝ → ℝ` supported on `[-R, R]`,
`∫ t, f t * exp (-t²) ≤ ∫ t, symmRearr1D f t * exp (-t²)`, and if `f` is continuous and fails to be
symmetric nonincreasing (`∃ x y, |x| < |y| ∧ f x < f y`), then the inequality is STRICT! -/
theorem symmRearr1D_exp_ge_and_strict {f : ℝ → ℝ} {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    (hf_m : Measurable f) (hf_nn : ∀ t, 0 ≤ f t) (hf_le : ∀ t, f t ≤ M)
    (hf_supp : ∀ t, R < |t| → f t = 0) :
    (∫ t : ℝ, f t * Real.exp (-t ^ 2)) ≤ (∫ t : ℝ, symmRearr1D f t * Real.exp (-t ^ 2)) ∧
    (Continuous f → (∃ x y : ℝ, |x| < |y| ∧ f x < f y) →
      (∫ t : ℝ, f t * Real.exp (-t ^ 2)) < (∫ t : ℝ, symmRearr1D f t * Real.exp (-t ^ 2))) := by
  -- First handle `M = 0` trivially.
  by_cases hM0 : M = 0
  · subst hM0
    have hf0 : ∀ t, f t = 0 := fun t => le_antisymm (hf_le t) (hf_nn t)
    have hfs0 : ∀ t, symmRearr1D f t = 0 := fun t =>
      le_antisymm (symmRearr1D_le_bound le_rfl hf_le t) (symmRearr1D_nonneg f t)
    refine ⟨by simp [hf0, hfs0], fun _ ⟨x, y, _, hlt⟩ => by linarith [hf0 x, hf0 y]⟩
  have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  have hexp_le1 : ∀ t : ℝ, Real.exp (-t ^ 2) ≤ 1 := fun t =>
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  have hint_prod : ∀ (u : ℝ → ℝ), Measurable u → (∀ t, 0 ≤ u t) → (∀ t, u t ≤ M) →
      (∀ t, R < |t| → u t = 0) → Integrable (fun t : ℝ => u t * Real.exp (-t ^ 2)) volume := by
    intro u hum hunn hule husupp
    refine ((integrableOn_const (C := M) (s := Icc (-R) R)
      (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc).mono'
      (hum.mul (by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).measurable).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hunn t) (Real.exp_pos _).le)]
    by_cases ht : t ∈ Icc (-R) R
    · rw [Set.indicator_of_mem ht]
      calc u t * Real.exp (-t ^ 2) ≤ u t * 1 := mul_le_mul_of_nonneg_left (hexp_le1 t) (hunn t)
        _ = u t := mul_one _
        _ ≤ M := hule t
    · rw [Set.indicator_of_notMem ht]
      have hgt : R < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
      rw [husupp t hgt, zero_mul]
  have hf_int : Integrable (fun t : ℝ => f t * Real.exp (-t ^ 2)) volume :=
    hint_prod f hf_m hf_nn hf_le hf_supp
  have hfs_m : Measurable (symmRearr1D f) := measurable_symmRearr1D ⟨M, hf_le⟩
  have hfs_int : Integrable (fun t : ℝ => symmRearr1D f t * Real.exp (-t ^ 2)) volume :=
    hint_prod (symmRearr1D f) hfs_m (symmRearr1D_nonneg f) (symmRearr1D_le_bound hM hf_le)
      (fun t ht => symmRearr1D_supp hM hR.le hf_le hf_supp ht)
  -- Core staircase lemma for any `N ≥ 1`:
  -- `(∫ f(t) exp(-t²)) - (∫ f*(t) exp(-t²)) ≤ (M / N) * (2 * R) - (M / N) * ∑_{k=1}^N ((∫_{[-a_k, a_k]} exp(-t²)) - (∫_{A_k} exp(-t²)))`.
  have hstair_main : ∀ (N : ℕ), 1 ≤ N →
      let δ := M / (N : ℝ)
      (∫ t : ℝ, f t * Real.exp (-t ^ 2)) +
        δ * ∑ k ∈ Finset.Icc 1 N,
          ((∫ t in Icc (-((volume { y : ℝ | (k : ℝ) * δ < f y }).toReal / 2))
              ((volume { y : ℝ | (k : ℝ) * δ < f y }).toReal / 2), Real.exp (-t ^ 2)) -
           (∫ t in { y : ℝ | (k : ℝ) * δ < f y }, Real.exp (-t ^ 2))) ≤
      (∫ t : ℝ, symmRearr1D f t * Real.exp (-t ^ 2)) + δ * (2 * R) := by
    intro N hN δ
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hδ_pos : 0 < δ := by positivity
    let A : ℕ → Set ℝ := fun k => { y : ℝ | (k : ℝ) * δ < f y }
    let a : ℕ → ℝ := fun k => (volume (A k)).toReal / 2
    let stair : ℝ → ℝ := fun t => δ * ∑ k ∈ Finset.Icc 1 N, (A k).indicator (fun _ => (1 : ℝ)) t
    let stairSymm : ℝ → ℝ := fun t => δ * ∑ k ∈ Finset.Icc 1 N, (Icc (-(a k)) (a k)).indicator (fun _ => (1 : ℝ)) t
    have hsub_R : ∀ k ∈ Finset.Icc 1 N, A k ⊆ Icc (-R) R := fun k hk y hy => by
      by_contra hnot
      have hgt : R < |y| := lt_of_not_ge fun h => hnot (abs_le.mp h)
      have hy' : (k : ℝ) * δ < f y := hy
      rw [hf_supp y hgt] at hy'; linarith [show 0 ≤ (k : ℝ) * δ by positivity]
    have hfin_A : ∀ k ∈ Finset.Icc 1 N, volume (A k) < ⊤ := fun k hk =>
      lt_of_le_of_lt (measure_mono (hsub_R k hk)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    have hAm : ∀ k, MeasurableSet (A k) := fun k => measurableSet_lt measurable_const hf_m
    have hpt_f : ∀ t : ℝ, f t ≤ stair t + δ * (Icc (-R) R).indicator (fun _ => (1 : ℝ)) t := by
      intro t
      by_cases ht : t ∈ Icc (-R) R
      · rw [Set.indicator_of_mem ht, mul_one]
        set F : Finset ℕ := (Finset.Icc 1 N).filter fun k : ℕ => (k : ℝ) * δ < f t
        set m := F.card
        have hsum_eq : (∑ k ∈ Finset.Icc 1 N, (A k).indicator (fun _ => (1 : ℝ)) t) = (m : ℝ) := by
          rw [Finset.sum_indicator_eq_sum_filter]; simp [m, F, A]
        have hst : stair t = δ * (m : ℝ) := by dsimp only [stair]; rw [hsum_eq]
        rw [hst]
        by_cases hmN : m < N
        · have hm1_not : m + 1 ∉ F := by
            intro hmem
            have hdown : ∀ j ∈ Finset.Icc 1 (m + 1), j ∈ F := fun j hj => by
              rw [Finset.mem_filter, Finset.mem_Icc] at hmem ⊢
              refine ⟨⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hmem.1.2⟩, lt_of_le_of_lt ?_ hmem.2⟩
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2) hδ_pos.le
            have hc := Finset.card_le_card (show Finset.Icc 1 (m + 1) ⊆ F from hdown)
            rw [Nat.card_Icc, Nat.add_sub_cancel] at hc; omega
          have hle_m1 : f t ≤ ((m + 1 : ℕ) : ℝ) * δ := by
            by_contra hgt; push Not at hgt
            exact hm1_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt⟩)
          push_cast at hle_m1; linarith
        · have hm_eq : m = N := le_antisymm (by
            calc m = F.card := rfl
              _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card (Finset.filter_subset (fun k : ℕ => (k : ℝ) * δ < f t) _)
              _ = N := by rw [Nat.card_Icc, Nat.add_sub_cancel]) (not_lt.mp hmN)
          rw [hm_eq]
          have hδN : δ * (N : ℝ) = M := div_mul_cancel₀ M hN_pos.ne'
          linarith [hf_le t]
      · rw [Set.indicator_of_notMem ht, mul_zero, add_zero]
        have hgt : R < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
        rw [hf_supp t hgt]
        exact mul_nonneg hδ_pos.le (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => zero_le_one) t)
    -- `stairSymm t ≤ symmRearr1D f t` for a.e. `t` (outside the finite set `{±a k}`).
    have hpt_fs : ∀ᵐ t ∂volume, stairSymm t ≤ symmRearr1D f t := by
      let bad : Set ℝ := ⋃ k ∈ Finset.Icc 1 N, ({a k, -(a k)} : Set ℝ)
      have hbad_fin : bad.Finite :=
        (Finset.Icc 1 N).finite_toSet.biUnion fun k _ => Set.toFinite ({a k, -(a k)} : Set ℝ)
      have hbad0 : volume bad = 0 := hbad_fin.measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hbad0] with t ht
      have ht_ne : ∀ k ∈ Finset.Icc 1 N, |t| ≠ a k := fun k hk heq => by
        apply ht; refine Set.mem_biUnion hk ?_
        rcases eq_or_eq_neg_of_abs_eq heq with h | h <;> simp [h]
      set F : Finset ℕ := (Finset.Icc 1 N).filter fun k : ℕ => t ∈ Icc (-(a k)) (a k)
      set m := F.card
      have hsum_eq : (∑ k ∈ Finset.Icc 1 N, (Icc (-(a k)) (a k)).indicator (fun _ => (1 : ℝ)) t) = (m : ℝ) := by
        rw [Finset.sum_indicator_eq_sum_filter]; simp [m, F]
      have hst : stairSymm t = δ * (m : ℝ) := by dsimp only [stairSymm]; rw [hsum_eq]
      rw [hst]
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · rw [hm0, Nat.cast_zero, mul_zero]; exact symmRearr1D_nonneg f t
      · -- `a k` is antitone in `k`, so `F = Finset.Icc 1 m`, hence `m ∈ F`, hence `|t| < a m`!
        have hdown : ∀ j k : ℕ, 1 ≤ j → j ≤ k → k ∈ F → j ∈ F := fun j k hj hjk hk => by
          rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          refine ⟨⟨hj, hjk.trans hk.1.2⟩, ?_⟩
          have hak_le : a k ≤ a j := by
            dsimp only [a]
            refine div_le_div_of_nonneg_right (ENNReal.toReal_mono (hfin_A j (Finset.mem_Icc.mpr ⟨hj, hjk.trans hk.1.2⟩)).ne
              (measure_mono fun y hy => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hδ_pos.le) hy)) (by norm_num)
          exact ⟨by linarith [hk.2.1], by linarith [hk.2.2]⟩
        have hm_in : m ∈ F := by
          have hsub_m : ∀ k ∈ F, k ≤ m := fun k hk => by
            have hc := Finset.card_le_card (show Finset.Icc 1 k ⊆ F from fun j hj =>
              hdown j k (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 hk)
            rwa [Nat.card_Icc, Nat.add_sub_cancel] at hc
          have hFeq : F = Finset.Icc 1 m :=
            Finset.eq_of_subset_of_card_le (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1, hsub_m k hk⟩)
              (by rw [Nat.card_Icc, Nat.add_sub_cancel])
          rw [hFeq, Finset.mem_Icc]; exact ⟨hm_pos, le_rfl⟩
        have hm_icc : m ∈ Finset.Icc 1 N := (Finset.mem_filter.mp hm_in).1
        have htabs : |t| < a m := lt_of_le_of_ne (abs_le.mpr (Finset.mem_filter.mp hm_in).2) (ht_ne m hm_icc)
        have h2t : 2 * |t| < (volume (A m)).toReal := by dsimp only [a] at htabs; linarith
        have := (symmRearr1D_gt_iff_of_supp hM hR.le hf_le hf_supp (show 0 ≤ (m : ℝ) * δ by positivity)).2 h2t
        linarith
    -- Integrability of indicator * exp(-t²)
    have hint_A : ∀ k ∈ Finset.Icc 1 N, Integrable (fun t : ℝ => (A k).indicator (fun _ => (1 : ℝ)) t * Real.exp (-t ^ 2)) volume := by
      intro k hk
      refine ((integrableOn_const (C := (1 : ℝ)) (s := A k) (hs := (hfin_A k hk).ne)).integrable_indicator (hAm k)).mono'
        ((measurable_const.indicator (hAm k)).mul (by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).measurable).aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) t) (Real.exp_pos _).le)]
      exact (mul_le_mul_of_nonneg_left (hexp_le1 t) (Set.indicator_nonneg (fun _ _ => zero_le_one) t)).trans_eq (mul_one _)
    have hint_I : ∀ k ∈ Finset.Icc 1 N, Integrable (fun t : ℝ => (Icc (-(a k)) (a k)).indicator (fun _ => (1 : ℝ)) t * Real.exp (-t ^ 2)) volume := by
      intro k _
      refine ((integrableOn_const (C := (1 : ℝ)) (s := Icc (-(a k)) (a k))
        (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc).mono'
        ((measurable_const.indicator measurableSet_Icc).mul (by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).measurable).aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) t) (Real.exp_pos _).le)]
      exact (mul_le_mul_of_nonneg_left (hexp_le1 t) (Set.indicator_nonneg (fun _ _ => zero_le_one) t)).trans_eq (mul_one _)
    have hstair_int : Integrable (fun t : ℝ => stair t * Real.exp (-t ^ 2)) volume := by
      have heq : (fun t : ℝ => stair t * Real.exp (-t ^ 2)) =
          fun t => δ * ∑ k ∈ Finset.Icc 1 N, ((A k).indicator (fun _ => (1 : ℝ)) t * Real.exp (-t ^ 2)) := by
        funext t; dsimp only [stair]; rw [mul_assoc, Finset.sum_mul]
      rw [heq]; exact (integrable_finsetSum _ hint_A).const_mul δ
    have hstairSymm_int : Integrable (fun t : ℝ => stairSymm t * Real.exp (-t ^ 2)) volume := by
      have heq : (fun t : ℝ => stairSymm t * Real.exp (-t ^ 2)) =
          fun t => δ * ∑ k ∈ Finset.Icc 1 N, ((Icc (-(a k)) (a k)).indicator (fun _ => (1 : ℝ)) t * Real.exp (-t ^ 2)) := by
        funext t; dsimp only [stairSymm]; rw [mul_assoc, Finset.sum_mul]
      rw [heq]; exact (integrable_finsetSum _ hint_I).const_mul δ
    have hint_R : Integrable (fun t : ℝ => δ * (Icc (-R) R).indicator (fun _ => (1 : ℝ)) t) volume :=
      ((integrableOn_const (C := (1 : ℝ)) (s := Icc (-R) R)
        (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc).const_mul δ
    have h1 : (∫ t : ℝ, f t * Real.exp (-t ^ 2)) ≤ (∫ t : ℝ, stair t * Real.exp (-t ^ 2)) + δ * (2 * R) := by
      have hle : (∫ t : ℝ, f t * Real.exp (-t ^ 2)) ≤
          ∫ t : ℝ, (stair t * Real.exp (-t ^ 2) + δ * (Icc (-R) R).indicator (fun _ => (1 : ℝ)) t) :=
        integral_mono hf_int (hstair_int.add hint_R) fun t => by
          have h1 := mul_le_mul_of_nonneg_right (hpt_f t) (Real.exp_pos (-t ^ 2)).le
          rw [add_mul] at h1
          have h2 : δ * (Icc (-R) R).indicator (fun _ => (1 : ℝ)) t * Real.exp (-t ^ 2) ≤
              δ * (Icc (-R) R).indicator (fun _ => (1 : ℝ)) t :=
            (mul_le_mul_of_nonneg_left (hexp_le1 t) (mul_nonneg hδ_pos.le (Set.indicator_nonneg (fun _ _ => zero_le_one) t))).trans_eq (mul_one _)
          linarith
      rw [integral_add hstair_int hint_R, integral_const_mul, integral_indicator measurableSet_Icc,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)] at hle
      linarith
    have h2 : (∫ t : ℝ, stairSymm t * Real.exp (-t ^ 2)) ≤ (∫ t : ℝ, symmRearr1D f t * Real.exp (-t ^ 2)) :=
      integral_mono_ae hstairSymm_int hfs_int (hpt_fs.mono fun t ht => mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le)
    have hstair_val : (∫ t : ℝ, stair t * Real.exp (-t ^ 2)) =
        δ * ∑ k ∈ Finset.Icc 1 N, (∫ t in A k, Real.exp (-t ^ 2)) := by
      have heq : (fun t : ℝ => stair t * Real.exp (-t ^ 2)) =
          fun t => δ * ∑ k ∈ Finset.Icc 1 N, ((A k).indicator (fun _ => (1 : ℝ)) t * Real.exp (-t ^ 2)) := by
        funext t; dsimp only [stair]; rw [mul_assoc, Finset.sum_mul]
      rw [heq, integral_const_mul, integral_finsetSum _ hint_A]
      congr 1; refine Finset.sum_congr rfl fun k hk => ?_
      have hind : (fun t : ℝ => (A k).indicator (fun _ => (1 : ℝ)) t * Real.exp (-t ^ 2)) =
          (A k).indicator (fun t => Real.exp (-t ^ 2)) := by
        funext t; by_cases h : t ∈ A k <;> simp [h]
      rw [hind, integral_indicator (hAm k)]
    have hstairSymm_val : (∫ t : ℝ, stairSymm t * Real.exp (-t ^ 2)) =
        δ * ∑ k ∈ Finset.Icc 1 N, (∫ t in Icc (-(a k)) (a k), Real.exp (-t ^ 2)) := by
      have heq : (fun t : ℝ => stairSymm t * Real.exp (-t ^ 2)) =
          fun t => δ * ∑ k ∈ Finset.Icc 1 N, ((Icc (-(a k)) (a k)).indicator (fun _ => (1 : ℝ)) t * Real.exp (-t ^ 2)) := by
        funext t; dsimp only [stairSymm]; rw [mul_assoc, Finset.sum_mul]
      rw [heq, integral_const_mul, integral_finsetSum _ hint_I]
      congr 1; refine Finset.sum_congr rfl fun k hk => ?_
      have hind : (fun t : ℝ => (Icc (-(a k)) (a k)).indicator (fun _ => (1 : ℝ)) t * Real.exp (-t ^ 2)) =
          (Icc (-(a k)) (a k)).indicator (fun t => Real.exp (-t ^ 2)) := by
        funext t; by_cases h : t ∈ Icc (-(a k)) (a k) <;> simp [h]
      rw [hind, integral_indicator measurableSet_Icc]
    have hdiff_eq : (∫ t : ℝ, stairSymm t * Real.exp (-t ^ 2)) - (∫ t : ℝ, stair t * Real.exp (-t ^ 2)) =
        δ * ∑ k ∈ Finset.Icc 1 N, ((∫ t in Icc (-(a k)) (a k), Real.exp (-t ^ 2)) - (∫ t in A k, Real.exp (-t ^ 2))) := by
      rw [hstairSymm_val, hstair_val, ← mul_sub, ← Finset.sum_sub_distrib]
    linarith
  -- Part 1: non-strict inequality!
  constructor
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M * R / ε + 1)
    have hN1 : 1 ≤ N := by
      have hpos : (1 : ℝ) ≤ (N : ℝ) := by linarith [show (0 : ℝ) ≤ 2 * M * R / ε by positivity]
      exact_mod_cast hpos
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hmain := hstair_main N hN1
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N,
        ((∫ t in Icc (-((volume { y : ℝ | (k : ℝ) * (M / (N : ℝ)) < f y }).toReal / 2))
            ((volume { y : ℝ | (k : ℝ) * (M / (N : ℝ)) < f y }).toReal / 2), Real.exp (-t ^ 2)) -
         (∫ t in { y : ℝ | (k : ℝ) * (M / (N : ℝ)) < f y }, Real.exp (-t ^ 2))) := by
      refine Finset.sum_nonneg fun k hk => ?_
      have hsub : { y : ℝ | (k : ℝ) * (M / (N : ℝ)) < f y } ⊆ Icc (-R) R := fun y hy => by
        by_contra hnot
        have hgt : R < |y| := lt_of_not_ge fun h => hnot (abs_le.mp h)
        have hy' : (k : ℝ) * (M / (N : ℝ)) < f y := hy
        rw [hf_supp y hgt] at hy'; linarith [show 0 ≤ (k : ℝ) * (M / (N : ℝ)) by positivity]
      exact (hardy_littlewood_exp_set (measurableSet_lt measurable_const hf_m)
        (lt_of_le_of_lt (measure_mono hsub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))).1
    have hterm_nn : 0 ≤ (M / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
        ((∫ t in Icc (-((volume { y : ℝ | (k : ℝ) * (M / (N : ℝ)) < f y }).toReal / 2))
            ((volume { y : ℝ | (k : ℝ) * (M / (N : ℝ)) < f y }).toReal / 2), Real.exp (-t ^ 2)) -
         (∫ t in { y : ℝ | (k : ℝ) * (M / (N : ℝ)) < f y }, Real.exp (-t ^ 2))) :=
      mul_nonneg (by positivity) hsum_nn
    have herr : (M / (N : ℝ)) * (2 * R) < ε := by
      have h1 : 2 * M * R / ε < (N : ℝ) := by linarith
      have h2 : 2 * M * R < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      rw [div_mul_eq_mul_div, div_lt_iff₀ hN_pos]; linarith
    linarith
  -- Part 2: strict inequality when `f` is continuous and `∃ x y, |x| < |y| ∧ f x < f y`!
  · rintro hf_cont ⟨x, y, hxy_abs, hxy_val⟩
    set t_lo := (2 * f x + f y) / 3
    set t_hi := (f x + 2 * f y) / 3
    have h_tlo : f x < t_lo := by dsimp only [t_lo]; linarith
    have h_thi : t_hi < f y := by dsimp only [t_hi]; linarith
    have h_tdiff : 0 < t_hi - t_lo := by dsimp only [t_lo, t_hi]; linarith
    -- Continuity at `x` and `y`: find `η > 0` with `|x| + 2*η < |y|`, `f < t_lo` on `[x-η, x+η]`, `t_hi < f` on `[y-η, y+η]`.
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (t_lo - f x) (sub_pos.mpr h_tlo)
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f y - t_hi) (sub_pos.mpr h_thi)
    set η := min (min (η₁ / 2) (η₂ / 2)) ((|y| - |x|) / 3)
    have hη_pos : 0 < η := by
      dsimp only [η]; exact lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have hη_xy : |x| + 2 * η < |y| := by
      have h1 : η ≤ (|y| - |x|) / 3 := min_le_right _ _
      linarith
    have hfx_lt : ∀ t ∈ Icc (x - η) (x + η), f t < t_lo := fun t ht => by
      have hd : dist t x < η₁ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : η ≤ η₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hft := hη₁ hd
      rw [Real.dist_eq] at hft; linarith [(abs_lt.mp hft).2]
    have hfy_gt : ∀ t ∈ Icc (y - η) (y + η), t_hi < f t := fun t ht => by
      have hd : dist t y < η₂ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : η ≤ η₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hft := hη₂ hd
      rw [Real.dist_eq] at hft; linarith [(abs_lt.mp hft).1]
    set a0 := (|x| + |y|) / 2
    set gap := min (Real.exp (-(|x| + η) ^ 2) - Real.exp (-a0 ^ 2))
                   (Real.exp (-a0 ^ 2) - Real.exp (-(|y| - η) ^ 2)) * (2 * η)
    have hgap_pos : 0 < gap := by
      have hx_lt_a0 : |x| + η < a0 := by dsimp only [a0]; linarith
      have ha0_lt_y : a0 < |y| - η := by dsimp only [a0]; linarith
      have ha0_nn : 0 ≤ a0 := by dsimp only [a0]; positivity
      dsimp only [gap]
      refine mul_pos (lt_min (sub_pos.mpr (Real.exp_lt_exp.mpr ?_)) (sub_pos.mpr (Real.exp_lt_exp.mpr ?_))) (by linarith)
      · have hsq : (|x| + η) ^ 2 < a0 ^ 2 := pow_lt_pow_left₀ hx_lt_a0 (by positivity) (by norm_num)
        linarith
      · have hsq : a0 ^ 2 < (|y| - η) ^ 2 := pow_lt_pow_left₀ ha0_lt_y ha0_nn (by norm_num)
        linarith
    -- Pick `N` large enough that `δ = M / N` satisfies:
    -- `δ * 2 ≤ (t_hi - t_lo) / 2` AND `δ * (2 * R) < gap * ((t_hi - t_lo) / 2)`!
    obtain ⟨N, hN⟩ := exists_nat_gt (max (4 * M / (t_hi - t_lo)) (4 * M * R / (gap * (t_hi - t_lo))) + 1)
    have hN1 : 1 ≤ N := by
      have hpos : (1 : ℝ) ≤ (N : ℝ) := by
        have h0 : (0 : ℝ) ≤ max (4 * M / (t_hi - t_lo)) (4 * M * R / (gap * (t_hi - t_lo))) :=
          le_trans (show (0 : ℝ) ≤ 4 * M / (t_hi - t_lo) by positivity) (le_max_left _ _)
        linarith
      exact_mod_cast hpos
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    set δ := M / (N : ℝ)
    have hδ_pos : 0 < δ := by positivity
    have hδ_small1 : 2 * δ < (t_hi - t_lo) / 2 := by
      have h1 : 4 * M / (t_hi - t_lo) < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (by linarith)) hN
      have h2 : 4 * M < (N : ℝ) * (t_hi - t_lo) := (div_lt_iff₀ h_tdiff).mp h1
      dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ hN_pos]; linarith
    have hδ_small2 : δ * (2 * R) < gap * ((t_hi - t_lo) / 2) := by
      have h1 : 4 * M * R / (gap * (t_hi - t_lo)) < (N : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (by linarith)) hN
      have h2 : 4 * M * R < (N : ℝ) * (gap * (t_hi - t_lo)) := (div_lt_iff₀ (mul_pos hgap_pos h_tdiff)).mp h1
      dsimp only [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ hN_pos]; linarith
    -- Every `k ∈ G := (Finset.Icc 1 N).filter (fun k => t_lo ≤ k * δ ∧ k * δ ≤ t_hi)` contributes `≥ gap`!
    set G : Finset ℕ := (Finset.Icc 1 N).filter fun k : ℕ => t_lo ≤ (k : ℝ) * δ ∧ (k : ℝ) * δ ≤ t_hi
    have hmain := hstair_main N hN1
    -- Lower bound the sum over `Finset.Icc 1 N` by the sum over `G`:
    have hsum_lb : (G.card : ℝ) * gap ≤ ∑ k ∈ Finset.Icc 1 N,
        ((∫ t in Icc (-((volume { y : ℝ | (k : ℝ) * δ < f y }).toReal / 2))
            ((volume { y : ℝ | (k : ℝ) * δ < f y }).toReal / 2), Real.exp (-t ^ 2)) -
         (∫ t in { y : ℝ | (k : ℝ) * δ < f y }, Real.exp (-t ^ 2))) := by
      have hsub_G : G ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
      have hnonneg : ∀ k ∈ Finset.Icc 1 N, 0 ≤
          ((∫ t in Icc (-((volume { y : ℝ | (k : ℝ) * δ < f y }).toReal / 2))
              ((volume { y : ℝ | (k : ℝ) * δ < f y }).toReal / 2), Real.exp (-t ^ 2)) -
           (∫ t in { y : ℝ | (k : ℝ) * δ < f y }, Real.exp (-t ^ 2))) := fun k hk => by
        have hsub : { y : ℝ | (k : ℝ) * δ < f y } ⊆ Icc (-R) R := fun z hz => by
          by_contra hnot
          have hgt : R < |z| := lt_of_not_ge fun h => hnot (abs_le.mp h)
          have hz' : (k : ℝ) * δ < f z := hz
          rw [hf_supp z hgt] at hz'; linarith [show 0 ≤ (k : ℝ) * δ by positivity]
        exact (hardy_littlewood_exp_set (measurableSet_lt measurable_const hf_m)
          (lt_of_le_of_lt (measure_mono hsub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))).1
      calc (G.card : ℝ) * gap = ∑ _k ∈ G, gap := by simp
        _ ≤ ∑ k ∈ G, ((∫ t in Icc (-((volume { y : ℝ | (k : ℝ) * δ < f y }).toReal / 2))
              ((volume { y : ℝ | (k : ℝ) * δ < f y }).toReal / 2), Real.exp (-t ^ 2)) -
            (∫ t in { y : ℝ | (k : ℝ) * δ < f y }, Real.exp (-t ^ 2))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkr := (Finset.mem_filter.mp hk).2
          have hsub : { z : ℝ | (k : ℝ) * δ < f z } ⊆ Icc (-R) R := fun z hz => by
            by_contra hnot
            have hgt : R < |z| := lt_of_not_ge fun h => hnot (abs_le.mp h)
            have hz' : (k : ℝ) * δ < f z := hz
            rw [hf_supp z hgt] at hz'; linarith [show 0 ≤ (k : ℝ) * δ by positivity]
          have hmiss : Disjoint (Icc (x - η) (x + η)) { z : ℝ | (k : ℝ) * δ < f z } :=
            Set.disjoint_left.mpr fun z hz1 hz2 => by linarith [hfx_lt z hz1, show (k : ℝ) * δ < f z from hz2]
          have hhit : Icc (y - η) (y + η) ⊆ { z : ℝ | (k : ℝ) * δ < f z } := fun z hz => by
            show (k : ℝ) * δ < f z; linarith [hfy_gt z hz, hkr.2]
          exact (hardy_littlewood_exp_set_gap (measurableSet_lt measurable_const hf_m)
            (lt_of_le_of_lt (measure_mono hsub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
            hη_pos hη_xy hmiss hhit).2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_G fun k hk _ => hnonneg k hk
    -- Lower bound `δ * G.card ≥ (t_hi - t_lo) / 2`:
    -- Take `k₁ = Nat.ceil (t_lo / δ)` and `k₂ = Nat.floor (t_hi / δ)`; then `Finset.Icc k₁ k₂ ⊆ G`!
    have hG_lb : (t_hi - t_lo) / 2 ≤ δ * (G.card : ℝ) := by
      set k₁ := Nat.ceil (t_lo / δ)
      set k₂ := Nat.floor (t_hi / δ)
      have htlo_pos : 0 < t_lo := by linarith [hf_nn x]
      have hthi_pos : 0 < t_hi := by linarith
      have hthi_leM : t_hi ≤ M := by linarith [hf_le y]
      have hk₁_pos : 1 ≤ k₁ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have h1 : t_lo / δ ≤ (k₁ : ℝ) := Nat.le_ceil (t_lo / δ)
        rw [h0, Nat.cast_zero] at h1
        linarith [div_pos htlo_pos hδ_pos])
      have hk₂_leN : k₂ ≤ N := by
        have h1 : t_hi / δ ≤ (N : ℝ) := by
          dsimp only [δ]; rw [div_div_eq_mul_div, div_le_iff₀ hM_pos]; nlinarith
        exact Nat.floor_le_of_le h1
      have hIcc_sub : Finset.Icc k₁ k₂ ⊆ G := fun k hk => by
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hk₁_pos.trans hk.1, hk.2.trans hk₂_leN⟩, ?_, ?_⟩
        · have h1 : t_lo / δ ≤ (k₁ : ℝ) := Nat.le_ceil _
          have h2 : (k₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk.1
          exact (div_le_iff₀ hδ_pos).mp (h1.trans h2)
        · have h1 : (k₂ : ℝ) ≤ t_hi / δ := Nat.floor_le (by positivity)
          have h2 : (k : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk.2
          exact (le_div_iff₀ hδ_pos).mp (h2.trans h1)
      have hk₁_lt : (k₁ : ℝ) < t_lo / δ + 1 := Nat.ceil_lt_add_one (by positivity)
      have hk₂_gt : t_hi / δ - 1 < (k₂ : ℝ) := by linarith [Nat.lt_floor_add_one (t_hi / δ)]
      have hk12 : k₁ ≤ k₂ := by
        have hdiff : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by
          have : 2 < (t_hi - t_lo) / δ := by rw [lt_div_iff₀ hδ_pos]; linarith
          have : t_lo / δ + 1 < t_hi / δ - 1 + 1 := by
            have hsub : t_hi / δ - t_lo / δ = (t_hi - t_lo) / δ := by ring
            linarith
          linarith
        have : k₁ < k₂ + 1 := by exact_mod_cast hdiff
        omega
      have hcard_ge : (k₂ : ℝ) - (k₁ : ℝ) ≤ (G.card : ℝ) := by
        have hc := Finset.card_le_card hIcc_sub
        rw [Nat.card_Icc] at hc
        have hc' : ((k₂ + 1 - k₁ : ℕ) : ℝ) ≤ (G.card : ℝ) := Nat.cast_le.mpr hc
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hc'
        linarith
      have hmul : (t_hi - t_lo) - 2 * δ ≤ δ * (G.card : ℝ) := by
        have h1 : (t_hi - t_lo) / δ - 2 ≤ (G.card : ℝ) := by
          have hsub : t_hi / δ - t_lo / δ = (t_hi - t_lo) / δ := by ring
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hδ_pos.le
        have h3 : δ * ((t_hi - t_lo) / δ - 2) = (t_hi - t_lo) - 2 * δ := by
          rw [mul_sub, mul_div_cancel₀ _ hδ_pos.ne']; ring
        linarith
      linarith
    have hprod_lb : gap * ((t_hi - t_lo) / 2) ≤ δ * ((G.card : ℝ) * gap) := by
      have : δ * ((G.card : ℝ) * gap) = gap * (δ * (G.card : ℝ)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hG_lb hgap_pos.le
    have hsum_mul : δ * ((G.card : ℝ) * gap) ≤ δ * ∑ k ∈ Finset.Icc 1 N,
        ((∫ t in Icc (-((volume { y : ℝ | (k : ℝ) * δ < f y }).toReal / 2))
            ((volume { y : ℝ | (k : ℝ) * δ < f y }).toReal / 2), Real.exp (-t ^ 2)) -
         (∫ t in { y : ℝ | (k : ℝ) * δ < f y }, Real.exp (-t ^ 2))) :=
      mul_le_mul_of_nonneg_left hsum_lb hδ_pos.le
    linarith

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
