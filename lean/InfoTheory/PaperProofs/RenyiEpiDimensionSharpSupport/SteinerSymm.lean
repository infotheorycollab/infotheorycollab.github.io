import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Riesz1DStrict
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.RadialConv

/-!
# `d`-Dimensional Steiner Symmetrization and Radial Reduction for Lipschitz Densities

Proves `exists_radial_from_goodLip`: for any `d ≥ 1`, `α > 1`, and bounded compactly supported
Lipschitz nonnegative functions `f₀, g₀ : (Fin d → ℝ) → ℝ`, there exist bounded compactly
supported Lipschitz **radially symmetric nonincreasing** functions `f_rad, g_rad` with the same
`L¹` and `L^α` norms and `∫ (f₀ * g₀)^α ≤ ∫ (f_rad * g_rad)^α`.

The proof uses zero external Riesz-Sobolev black boxes:
1. Coordinate-0 Steiner symmetrization `steiner0` preserves `L¹`/`L^α` norms (`symmRearr1D_integral_rpow`),
   preserves the **exact** Euclidean Lipschitz constant `L` (`symmRearr1D_lipschitz_pair`), preserves
   support in `B_2^d(R)`, increases `∫ (f * g)^α` via duality + 1D Riesz (`riesz_1d_bdd_supp`) + Hölder,
   and increases the Gaussian weight `J(f) = ∫ f(x) exp(-‖x‖²)` strictly whenever `f` is not
   symmetric nonincreasing along coordinate 0 (`symmRearr1D_exp_ge_and_strict`).
2. Conjugating by volume-preserving Euclidean isometries `T` (`exists_measurePreserving_norm_to_axis`)
   yields `steinerT T`.
3. Maximizing `J(f) + J(g)` over the compact class of `IsGoodLip L M R` pairs with fixed `L¹`/`L^α`
   norms and `∫ (f * g)^α ≥ ∫ (f₀ * g₀)^α` (via diagonal extraction on `ℚ^d`) produces a maximizer
   `(f_rad, g_rad)` that must be `IsRadialNoninc`!
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

/-! ## Basic Function Classes and Gaussian Weight -/

/-- Nonnegative measurable function bounded by `M` and supported in the Euclidean ball `B_2(R)`. -/
structure IsBddSupp {d : ℕ} (M R : ℝ) (f : (Fin d → ℝ) → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le_bound : ∀ x, f x ≤ M
  supp : ∀ x, R < euclidNorm x → f x = 0

/-- Bounded compactly supported nonnegative function with Euclidean Lipschitz constant `L`. -/
structure IsGoodLip {d : ℕ} (L M R : ℝ) (f : (Fin d → ℝ) → ℝ) : Prop extends IsBddSupp M R f where
  lip : ∀ x y, |f x - f y| ≤ L * euclidNorm (x - y)

lemma euclidNorm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    euclidNorm (x + y) ≤ euclidNorm x + euclidNorm y := by
  rw [← norm_toLp_eq_euclidNorm, ← norm_toLp_eq_euclidNorm, ← norm_toLp_eq_euclidNorm]
  exact norm_add_le ((WithLp.equiv 2 (Fin d → ℝ)).symm x) ((WithLp.equiv 2 (Fin d → ℝ)).symm y)

lemma continuous_of_euclidLip {d : ℕ} {L : ℝ} (hL : 0 ≤ L) {f : (Fin d → ℝ) → ℝ}
    (hlip : ∀ x y, |f x - f y| ≤ L * euclidNorm (x - y)) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ?_
  have hnorm_cont : Continuous (fun y : Fin d → ℝ => euclidNorm (y - x)) := by
    unfold euclidNorm euclidNormSq; fun_prop
  have h0 : euclidNorm (x - x) = 0 := by simp [euclidNorm, euclidNormSq]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hnorm_cont.continuousAt (x := x))
    (ε / (L + 1)) (by positivity)
  refine ⟨δ, hδ_pos, fun y hy => ?_⟩
  have h1 := hδ hy
  rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (euclidNorm_nonneg _)] at h1
  rw [Real.dist_eq]
  calc |f y - f x| ≤ L * euclidNorm (y - x) := hlip y x
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left h1.le hL
    _ < (L + 1) * (ε / (L + 1)) := by
      have : 0 < ε / (L + 1) := by positivity
      nlinarith
    _ = ε := mul_div_cancel₀ ε (by linarith)

lemma IsGoodLip.continuous {d : ℕ} {L M R : ℝ} {f : (Fin d → ℝ) → ℝ} (hL : 0 ≤ L)
    (hf : IsGoodLip L M R f) : Continuous f :=
  continuous_of_euclidLip hL hf.lip

/-- Integrability of any bounded measurable function supported in `B_2(R)`. -/
lemma integrable_of_bddSupp {d : ℕ} {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    {f : (Fin d → ℝ) → ℝ} (hf : IsBddSupp M R f) : Integrable f volume := by
  let cube : Set (Fin d → ℝ) := Set.univ.pi fun _ => Icc (-R) R
  have hcube_m : MeasurableSet cube := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcube_fin : volume cube < ⊤ := by
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  refine ((integrableOn_const (C := M) (s := cube) (hs := hcube_fin.ne)).integrable_indicator hcube_m).mono'
    hf.meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg x)]
  by_cases hx : x ∈ cube
  · rw [Set.indicator_of_mem hx]; exact hf.le_bound x
  · rw [Set.indicator_of_notMem hx]
    have hgt : R < euclidNorm x := by
      rw [Set.mem_univ_pi] at hx; push Not at hx
      obtain ⟨i, hi⟩ := hx
      have habs : R < |x i| := by
        rw [Set.mem_Icc] at hi; push Not at hi
        by_cases h1 : -R ≤ x i
        · have := hi h1; exact lt_of_lt_of_le this (le_abs_self _)
        · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
      have hsq : (x i) ^ 2 ≤ euclidNormSq x := by
        unfold euclidNormSq
        exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      have hle : |x i| ≤ euclidNorm x := by
        unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
      linarith
    rw [hf.supp x hgt]

/-- Gaussian weight functional `J(f) = ∫ x, f x * exp(-‖x‖₂²)`. -/
noncomputable def gaussWeight {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x : Fin d → ℝ, f x * Real.exp (-euclidNormSq x)

lemma integrable_gaussWeight_of_bddSupp {d : ℕ} {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    {f : (Fin d → ℝ) → ℝ} (hf : IsBddSupp M R f) :
    Integrable (fun x : Fin d → ℝ => f x * Real.exp (-euclidNormSq x)) volume := by
  have hexp_cont : Continuous (fun x : Fin d → ℝ => Real.exp (-euclidNormSq x)) := by
    unfold euclidNormSq; fun_prop
  refine (integrable_of_bddSupp hM hR hf).mono' (hf.meas.mul hexp_cont.measurable).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.nonneg x) (Real.exp_pos _).le)]
  have hexp_le1 : Real.exp (-euclidNormSq x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [euclidNormSq_nonneg x])
  exact (mul_le_mul_of_nonneg_left hexp_le1 (hf.nonneg x)).trans_eq (mul_one _)

/-! ## Part 1: Coordinate-0 Steiner Symmetrization `steiner0` -/

/-- Coordinate-0 Steiner symmetrization on `ℝ^{n+1}`. -/
noncomputable def steiner0 {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  symmRearr1D
    (fun t : ℝ => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, fun k => x k.succ)))
    (x 0)

lemma euclidNormSq_piFinSuccAbove_symm {n : ℕ} (t : ℝ) (x' : Fin n → ℝ) :
    euclidNormSq ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, x')) =
      t ^ 2 + euclidNormSq x' := by
  unfold euclidNormSq
  rw [Fin.sum_univ_succ]
  simp [MeasurableEquiv.piFinSuccAbove]

lemma euclidNormSq_split {n : ℕ} (x : Fin (n + 1) → ℝ) :
    euclidNormSq x = (x 0) ^ 2 + euclidNormSq (fun k : Fin n => x k.succ) := by
  unfold euclidNormSq; exact Fin.sum_univ_succ _

lemma steiner0_eq_on_split {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) (t : ℝ) (x' : Fin n → ℝ) :
    steiner0 f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, x')) =
      symmRearr1D (fun s : ℝ => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (s, x'))) t := by
  unfold steiner0
  have h0 : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, x')) 0 = t := by
    simp [MeasurableEquiv.piFinSuccAbove]
  have hS : (fun k : Fin n => ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, x')) k.succ) = x' := by
    funext k; simp [MeasurableEquiv.piFinSuccAbove]
  rw [h0, hS]

lemma steiner0_goodLip {n : ℕ} {L M R : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hR : 0 ≤ R)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : IsGoodLip L M R f) :
    IsGoodLip L M R (steiner0 f) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hcont_f : Continuous f := hf.continuous hL
  have hslice_cont : ∀ x' : Fin n → ℝ, Continuous fun t : ℝ => f (e.symm (t, x')) := fun x' => by
    have hmap : Continuous fun t : ℝ => e.symm (t, x') := by
      refine continuous_pi fun i => Fin.cases ?_ ?_ i
      · simpa [e, MeasurableEquiv.piFinSuccAbove] using continuous_id'
      · intro k; simpa [e, MeasurableEquiv.piFinSuccAbove] using continuous_const
    exact hcont_f.comp hmap
  have hslice_supp : ∀ x' : Fin n → ℝ, ∀ t : ℝ, R < |t| → f (e.symm (t, x')) = 0 := fun x' t ht => by
    refine hf.supp _ ?_
    have h1 : t ^ 2 ≤ euclidNormSq (e.symm (t, x')) := by
      rw [euclidNormSq_piFinSuccAbove_symm]; linarith [euclidNormSq_nonneg x']
    have h2 : |t| ≤ euclidNorm (e.symm (t, x')) := by
      unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
    linarith
  have hlip : ∀ x y : Fin (n + 1) → ℝ, |steiner0 f x - steiner0 f y| ≤ L * euclidNorm (x - y) := fun x y => by
    let x' : Fin n → ℝ := fun k => x k.succ
    let y' : Fin n → ℝ := fun k => y k.succ
    have hdiff_eq : ∀ t s : ℝ, euclidNorm (e.symm (t, x') - e.symm (s, y')) =
        Real.sqrt ((t - s) ^ 2 + (euclidNorm (x' - y')) ^ 2) := fun t s => by
      have hsub : e.symm (t, x') - e.symm (s, y') = e.symm (t - s, x' - y') := by
        funext i; refine Fin.cases ?_ ?_ i <;> simp [e, MeasurableEquiv.piFinSuccAbove]
      rw [hsub]; unfold euclidNorm
      rw [euclidNormSq_piFinSuccAbove_symm, Real.sq_sqrt (euclidNormSq_nonneg _)]
    have hpair := symmRearr1D_lipschitz_pair hL (euclidNorm_nonneg (x' - y')) hR
      (fun t => hf.nonneg _) (fun s => hf.nonneg _)
      (hslice_cont x') (hslice_cont y') (hslice_supp x') (hslice_supp y')
      (fun t s => by rw [← hdiff_eq t s]; exact hf.lip _ _) (x 0) (y 0)
    have hnorm_xy : Real.sqrt ((x 0 - y 0) ^ 2 + (euclidNorm (x' - y')) ^ 2) = euclidNorm (x - y) := by
      unfold euclidNorm
      rw [Real.sq_sqrt (euclidNormSq_nonneg _), euclidNormSq_split (x - y)]
      rfl
    simpa [steiner0, e, x', y', hnorm_xy] using hpair
  have hsupp : ∀ x : Fin (n + 1) → ℝ, R < euclidNorm x → steiner0 f x = 0 := fun x hx => by
    let x' : Fin n → ℝ := fun k => x k.succ
    by_cases hx' : R < euclidNorm x'
    · -- Slice is identically `0`!
      have hzero : ∀ t : ℝ, f (e.symm (t, x')) = 0 := fun t => by
        refine hf.supp _ ?_
        have h1 : euclidNormSq x' ≤ euclidNormSq (e.symm (t, x')) := by
          rw [euclidNormSq_piFinSuccAbove_symm]; linarith [sq_nonneg t]
        have h2 : euclidNorm x' ≤ euclidNorm (e.symm (t, x')) := Real.sqrt_le_sqrt h1
        linarith
      exact le_antisymm (symmRearr1D_le_bound le_rfl (fun t => by rw [hzero t]) (x 0)) (symmRearr1D_nonneg _ _)
    · push Not at hx'
      set R' := Real.sqrt (R ^ 2 - euclidNormSq x')
      have hR'_nn : 0 ≤ R' := Real.sqrt_nonneg _
      have hR'_sq : R' ^ 2 = R ^ 2 - euclidNormSq x' := by
        refine Real.sq_sqrt ?_
        have h1 : (euclidNorm x') ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (euclidNorm_nonneg _) hx' 2
        rw [euclidNorm, Real.sq_sqrt (euclidNormSq_nonneg _)] at h1; linarith
      have hx0_gt : R' < |x 0| := by
        have h1 : R ^ 2 < (euclidNorm x) ^ 2 := pow_lt_pow_left₀ hx hR (by norm_num)
        rw [euclidNorm, Real.sq_sqrt (euclidNormSq_nonneg _), euclidNormSq_split x] at h1
        have h2 : R' ^ 2 < |x 0| ^ 2 := by rw [sq_abs, hR'_sq]; linarith
        nlinarith [abs_nonneg (x 0)]
      refine symmRearr1D_supp hM hR'_nn (fun t => hf.le_bound _) (fun t ht => ?_) hx0_gt
      refine hf.supp _ ?_
      have h1 : R' ^ 2 < |t| ^ 2 := pow_lt_pow_left₀ ht hR'_nn (by norm_num)
      rw [sq_abs, hR'_sq] at h1
      have h2 : R ^ 2 < euclidNormSq (e.symm (t, x')) := by rw [euclidNormSq_piFinSuccAbove_symm]; linarith
      unfold euclidNorm
      calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR).symm
        _ < Real.sqrt (euclidNormSq (e.symm (t, x'))) := Real.sqrt_lt_sqrt (sq_nonneg R) h2
  exact {
    meas := (continuous_of_euclidLip hL hlip).measurable
    nonneg := fun x => symmRearr1D_nonneg _ _
    le_bound := fun x => symmRearr1D_le_bound hM (fun t => hf.le_bound _) _
    supp := hsupp
    lip := hlip
  }

/-- Measurability of `steiner0 f` for any bounded compactly supported measurable `f` (`IsBddSupp`). -/
lemma steiner0_bddSupp {n : ℕ} {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : IsBddSupp M R f) :
    IsBddSupp M R (steiner0 f) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hslice_supp : ∀ x' : Fin n → ℝ, ∀ t : ℝ, R < |t| → f (e.symm (t, x')) = 0 := fun x' t ht => by
    refine hf.supp _ ?_
    have h1 : t ^ 2 ≤ euclidNormSq (e.symm (t, x')) := by
      rw [euclidNormSq_piFinSuccAbove_symm]; linarith [euclidNormSq_nonneg x']
    have h2 : |t| ≤ euclidNorm (e.symm (t, x')) := by
      unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
    linarith
  have hsupp : ∀ x : Fin (n + 1) → ℝ, R < euclidNorm x → steiner0 f x = 0 := fun x hx => by
    let x' : Fin n → ℝ := fun k => x k.succ
    by_cases hx' : R < euclidNorm x'
    · have hzero : ∀ t : ℝ, f (e.symm (t, x')) = 0 := fun t => by
        refine hf.supp _ ?_
        have h1 : euclidNormSq x' ≤ euclidNormSq (e.symm (t, x')) := by
          rw [euclidNormSq_piFinSuccAbove_symm]; linarith [sq_nonneg t]
        have h2 : euclidNorm x' ≤ euclidNorm (e.symm (t, x')) := Real.sqrt_le_sqrt h1
        linarith
      exact le_antisymm (symmRearr1D_le_bound le_rfl (fun t => by rw [hzero t]) (x 0)) (symmRearr1D_nonneg _ _)
    · push Not at hx'
      set R' := Real.sqrt (R ^ 2 - euclidNormSq x')
      have hR'_nn : 0 ≤ R' := Real.sqrt_nonneg _
      have hR'_sq : R' ^ 2 = R ^ 2 - euclidNormSq x' := by
        refine Real.sq_sqrt ?_
        have h1 : (euclidNorm x') ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (euclidNorm_nonneg _) hx' 2
        rw [euclidNorm, Real.sq_sqrt (euclidNormSq_nonneg _)] at h1; linarith
      have hx0_gt : R' < |x 0| := by
        have h1 : R ^ 2 < (euclidNorm x) ^ 2 := pow_lt_pow_left₀ hx hR (by norm_num)
        rw [euclidNorm, Real.sq_sqrt (euclidNormSq_nonneg _), euclidNormSq_split x] at h1
        have h2 : R' ^ 2 < |x 0| ^ 2 := by rw [sq_abs, hR'_sq]; linarith
        nlinarith [abs_nonneg (x 0)]
      refine symmRearr1D_supp hM hR'_nn (fun t => hf.le_bound _) (fun t ht => ?_) hx0_gt
      refine hf.supp _ ?_
      have h1 : R' ^ 2 < |t| ^ 2 := pow_lt_pow_left₀ ht hR'_nn (by norm_num)
      rw [sq_abs, hR'_sq] at h1
      have h2 : R ^ 2 < euclidNormSq (e.symm (t, x')) := by rw [euclidNormSq_piFinSuccAbove_symm]; linarith
      unfold euclidNorm
      calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR).symm
        _ < Real.sqrt (euclidNormSq (e.symm (t, x'))) := Real.sqrt_lt_sqrt (sq_nonneg R) h2
  -- Joint measurability of `steiner0 f`: for every `s : ℝ`, `{x | s < steiner0 f x}` is measurable!
  -- Because for `s < 0` it is `univ`, and for `s ≥ 0`:
  -- `s < steiner0 f x ↔ ∃ q : ℚ, s < q ∧ 2 * |x 0| < (volume {t | q < f (e.symm (t, x'))}).toReal`!
  have hmeas : Measurable (steiner0 f) := by
    refine measurable_of_Ioi fun s => ?_
    by_cases hs : s < 0
    · have huniv : (steiner0 f) ⁻¹' Ioi s = Set.univ := by
        ext x; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
        exact lt_of_lt_of_le hs (symmRearr1D_nonneg _ _)
      rw [huniv]; exact MeasurableSet.univ
    · push Not at hs
      have hchar : (steiner0 f) ⁻¹' Ioi s =
          ⋃ (q : ℚ) (_ : s < (q : ℝ)),
            { x : Fin (n + 1) → ℝ | 2 * |x 0| < (volume { t : ℝ | (q : ℝ) < f (e.symm (t, fun k => x k.succ)) }).toReal } := by
        ext x; simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_setOf_eq]
        constructor
        · intro hlt
          obtain ⟨q, hsq, hqf⟩ := exists_rat_btwn hlt
          refine ⟨q, hsq, ?_⟩
          -- Since `q < steiner0 f x`, there is `r ∈ {r ≥ 0 | 2|x 0| < vol({r < f_x'})}` with `q < r`!
          have hq_nn : 0 ≤ (q : ℝ) := le_trans hs hsq.le
          by_contra hle; push Not at hle
          have hsup_le : steiner0 f x ≤ (q : ℝ) := by
            unfold steiner0 symmRearr1D
            refine Real.sSup_le (fun r hr => ?_) hq_nn
            by_contra hrq; push Not at hrq
            have hfin : volume { t : ℝ | (q : ℝ) < f (e.symm (t, fun k => x k.succ)) } < ⊤ :=
              lt_of_le_of_lt (measure_mono (t := Icc (-R) R) fun t ht => by
                by_contra hnot
                have hgt : R < |t| := lt_of_not_ge fun h => hnot (abs_le.mp h)
                have ht' : (q : ℝ) < f (e.symm (t, fun k => x k.succ)) := ht
                rw [hslice_supp _ t hgt] at ht'; linarith) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
            have hmono := ENNReal.toReal_mono hfin.ne
              (measure_mono (s := { t : ℝ | r < f (e.symm (t, fun k => x k.succ)) }) fun t ht => lt_trans hrq ht)
            linarith [hr.2]
          linarith
        · rintro ⟨q, hsq, hvol⟩
          have hq_nn : 0 ≤ (q : ℝ) := le_trans hs hsq.le
          have hle := (symmRearr1D_gt_iff_of_supp hM hR (fun t => hf.le_bound _) (hslice_supp _) hq_nn).2 hvol
          exact lt_of_lt_of_le hsq hle
      rw [hchar]
      refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => ?_
      -- `x ↦ (volume {t | q < f (e.symm (t, x'))}).toReal` is measurable by Tonelli (`Measurable.lintegral_prod_left'`)!
      have hvol_meas : Measurable fun x : Fin (n + 1) → ℝ =>
          (volume { t : ℝ | (q : ℝ) < f (e.symm (t, fun k => x k.succ)) }).toReal := by
        have hind_m : Measurable fun p : ℝ × (Fin n → ℝ) =>
            ({ p : ℝ × (Fin n → ℝ) | (q : ℝ) < f (e.symm p) }).indicator (fun _ => (1 : ℝ≥0∞)) p :=
          measurable_const.indicator (measurableSet_lt measurable_const (hf.meas.comp e.symm.measurable))
        have hlint_m : Measurable fun x' : Fin n → ℝ =>
            ∫⁻ t : ℝ, ({ p : ℝ × (Fin n → ℝ) | (q : ℝ) < f (e.symm p) }).indicator (fun _ => (1 : ℝ≥0∞)) (t, x') ∂volume :=
          hind_m.lintegral_prod_left'
        have hproj : Measurable fun x : Fin (n + 1) → ℝ => (fun k : Fin n => x k.succ) :=
          Measurable.of_eval fun k : Fin n => measurable_pi_apply k.succ
        have heq : (fun x : Fin (n + 1) → ℝ => (volume { t : ℝ | (q : ℝ) < f (e.symm (t, fun k => x k.succ)) }).toReal) =
            fun x => (∫⁻ t : ℝ, ({ p : ℝ × (Fin n → ℝ) | (q : ℝ) < f (e.symm p) }).indicator (fun _ => (1 : ℝ≥0∞)) (t, fun k => x k.succ) ∂volume).toReal := by
          funext x; congr 1
          have hset : (fun t : ℝ => ({ p : ℝ × (Fin n → ℝ) | (q : ℝ) < f (e.symm p) }).indicator (fun _ => (1 : ℝ≥0∞)) (t, fun k => x k.succ)) =
              ({ t : ℝ | (q : ℝ) < f (e.symm (t, fun k => x k.succ)) }).indicator (1 : ℝ → ℝ≥0∞) := by
            funext t; by_cases h : (q : ℝ) < f (e.symm (t, fun k => x k.succ)) <;> simp [h]
          rw [hset]
          exact (lintegral_indicator_one (measurableSet_lt measurable_const
            (hf.meas.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))))).symm
        rw [heq]
        exact ENNReal.measurable_toReal.comp (hlint_m.comp hproj)
      exact measurableSet_lt (measurable_const.mul (continuous_abs.measurable.comp (measurable_pi_apply 0))) hvol_meas
  exact {
    meas := hmeas
    nonneg := fun x => symmRearr1D_nonneg _ _
    le_bound := fun x => symmRearr1D_le_bound hM (fun t => hf.le_bound _) _
    supp := hsupp
  }

/-- `steiner0` preserves `∫ f^p` for all `p > 0`. -/
lemma steiner0_integral_rpow {n : ℕ} {M R p : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hp : 0 < p)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : IsBddSupp M R f) :
    (∫ x : Fin (n + 1) → ℝ, (steiner0 f x) ^ p) = ∫ x : Fin (n + 1) → ℝ, (f x) ^ p := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hpow_bdd : ∀ (u : (Fin (n + 1) → ℝ) → ℝ), IsBddSupp M R u → IsBddSupp (M ^ p) R (fun x => (u x) ^ p) :=
    fun u hu => {
      meas := hu.meas.pow_const p
      nonneg := fun x => Real.rpow_nonneg (hu.nonneg x) p
      le_bound := fun x => Real.rpow_le_rpow (hu.nonneg x) (hu.le_bound x) hp.le
      supp := fun x hx => by rw [hu.supp x hx, Real.zero_rpow hp.ne']
    }
  have hf_int : Integrable (fun q : ℝ × (Fin n → ℝ) => (f (e.symm q)) ^ p) (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (integrable_of_bddSupp (Real.rpow_nonneg hM p) hR (hpow_bdd f hf))
  have hfs_int : Integrable (fun q : ℝ × (Fin n → ℝ) => (steiner0 f (e.symm q)) ^ p) (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (integrable_of_bddSupp (Real.rpow_nonneg hM p) hR (hpow_bdd (steiner0 f) (steiner0_bddSupp hM hR hf)))
  rw [← hmp.symm.integral_comp' (g := fun x => (steiner0 f x) ^ p),
    ← hmp.symm.integral_comp' (g := fun x => (f x) ^ p),
    MeasureTheory.integral_prod_symm _ hfs_int, MeasureTheory.integral_prod_symm _ hf_int]
  refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
  dsimp only [e]; simp_rw [steiner0_eq_on_split]
  have hslice_m : Measurable fun t : ℝ => f (e.symm (t, x')) :=
    hf.meas.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hslice_supp : ∀ t : ℝ, R < |t| → f (e.symm (t, x')) = 0 := fun t ht => by
    refine hf.supp _ ?_
    have h1 : t ^ 2 ≤ euclidNormSq (e.symm (t, x')) := by
      rw [euclidNormSq_piFinSuccAbove_symm]; linarith [euclidNormSq_nonneg x']
    have h2 : |t| ≤ euclidNorm (e.symm (t, x')) := by
      unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
    linarith
  exact symmRearr1D_integral_rpow hM hR hp (fun t => hf.nonneg _) hslice_m (fun t => hf.le_bound _) hslice_supp

private lemma steiner0_triple_rew {n : ℕ} {M R : ℝ} (hM : 0 < M) (hR : 0 < R)
    {u v w : (Fin (n + 1) → ℝ) → ℝ}
    (hu : IsBddSupp M R u) (hv : IsBddSupp M R v) (hw : IsBddSupp M R w) :
    (∫ x : Fin (n + 1) → ℝ, ∫ y : Fin (n + 1) → ℝ, u x * v y * w (x - y)) =
      ∫ x' : Fin n → ℝ, ∫ y' : Fin n → ℝ, ∫ t : ℝ, ∫ s : ℝ,
        u ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, x')) *
        v ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (s, y')) *
        w ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t - s, x' - y')) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hI : Integrable (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => u p.1 * v p.2 * w (p.1 - p.2))
      (volume.prod volume) := by
    have hbase := (integrable_of_bddSupp hM.le hR.le hu).mul_prod (integrable_of_bddSupp hM.le hR.le hv)
    refine (hbase.const_mul M).mono'
      (((hu.meas.comp measurable_fst).mul (hv.meas.comp measurable_snd)).mul
        (hw.meas.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hu.nonneg _) (hv.nonneg _)) (hw.nonneg _))]
    calc u p.1 * v p.2 * w (p.1 - p.2) ≤ u p.1 * v p.2 * M :=
          mul_le_mul_of_nonneg_left (hw.le_bound _) (mul_nonneg (hu.nonneg _) (hv.nonneg _))
      _ = M * (u p.1 * v p.2) := by ring
  have hsub_e : ∀ (t s : ℝ) (x' y' : Fin n → ℝ),
      e.symm (t, x') - e.symm (s, y') = e.symm (t - s, x' - y') := fun t s x' y' => by
    funext i; refine Fin.cases ?_ ?_ i <;> simp [e, MeasurableEquiv.piFinSuccAbove]
  have hstepA : (∫ x : Fin (n + 1) → ℝ, ∫ y : Fin (n + 1) → ℝ, u x * v y * w (x - y)) =
      ∫ x' : Fin n → ℝ, ∫ t : ℝ, ∫ y' : Fin n → ℝ, ∫ s : ℝ,
        u (e.symm (t, x')) * v (e.symm (s, y')) * w (e.symm (t - s, x' - y')) := by
    have h1 : (∫ x : Fin (n + 1) → ℝ, ∫ y : Fin (n + 1) → ℝ, u x * v y * w (x - y)) =
        ∫ q1 : ℝ × (Fin n → ℝ), (∫ y : Fin (n + 1) → ℝ, u (e.symm q1) * v y * w (e.symm q1 - y)) ∂(volume.prod volume) :=
      (hmp.symm.integral_comp' (g := fun x => ∫ y, u x * v y * w (x - y))).symm
    rw [h1]
    have hI1 : Integrable (fun q1 : ℝ × (Fin n → ℝ) => ∫ y : Fin (n + 1) → ℝ, u (e.symm q1) * v y * w (e.symm q1 - y))
        (volume.prod volume) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hI.integral_prod_left
    rw [MeasureTheory.integral_prod_symm _ hI1]
    refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have h2 : (∫ y : Fin (n + 1) → ℝ, u (e.symm (t, x')) * v y * w (e.symm (t, x') - y)) =
        ∫ q2 : ℝ × (Fin n → ℝ), (u (e.symm (t, x')) * v (e.symm q2) * w (e.symm (t, x') - e.symm q2)) ∂(volume.prod volume) :=
      (hmp.symm.integral_comp' (g := fun y => u (e.symm (t, x')) * v y * w (e.symm (t, x') - y))).symm
    rw [h2]
    have hI2_y : Integrable (fun y : Fin (n + 1) → ℝ => u (e.symm (t, x')) * v y * w (e.symm (t, x') - y)) volume := by
      refine ((integrable_of_bddSupp hM.le hR.le hv).const_mul (M * M)).mono'
        ((measurable_const.mul hv.meas).mul (hw.meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hu.nonneg _) (hv.nonneg _)) (hw.nonneg _))]
      have h1 := hu.le_bound (e.symm (t, x'))
      have h3 := hw.le_bound (e.symm (t, x') - y)
      calc u (e.symm (t, x')) * v y * w (e.symm (t, x') - y)
          ≤ M * v y * M := mul_le_mul (mul_le_mul_of_nonneg_right h1 (hv.nonneg y)) h3 (hw.nonneg _) (mul_nonneg hM.le (hv.nonneg y))
        _ = M * M * v y := by ring
    have hI2 : Integrable (fun q2 : ℝ × (Fin n → ℝ) => u (e.symm (t, x')) * v (e.symm q2) * w (e.symm (t, x') - e.symm q2))
        (volume.prod volume) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hI2_y
    rw [MeasureTheory.integral_prod_symm _ hI2]
    refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only; rw [hsub_e]
  rw [hstepA]
  refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
  let cubeN : Set (Fin n → ℝ) := Set.univ.pi fun _ => Icc (-R) R
  have hcubeN_m : MeasurableSet cubeN := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcubeN_fin : volume cubeN < ⊤ := by
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hswap_int : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      ∫ s : ℝ, u (e.symm (p.1, x')) * v (e.symm (s, p.2)) * w (e.symm (p.1 - s, x' - p.2)))
      (volume.prod volume) := by
    have hsm : StronglyMeasurable fun p : ℝ × (Fin n → ℝ) =>
        ∫ s : ℝ, u (e.symm (p.1, x')) * v (e.symm (s, p.2)) * w (e.symm (p.1 - s, x' - p.2)) := by
      have hm1 : StronglyMeasurable fun q : (ℝ × (Fin n → ℝ)) × ℝ =>
          u (e.symm (q.1.1, x')) * v (e.symm (q.2, q.1.2)) * w (e.symm (q.1.1 - q.2, x' - q.1.2)) :=
        ((((hu.meas.comp (e.symm.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_const))).mul
          (hv.meas.comp (e.symm.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))).mul
          (hw.meas.comp (e.symm.measurable.comp (((measurable_fst.comp measurable_fst).sub measurable_snd).prodMk
            (measurable_const.sub (measurable_snd.comp measurable_fst))))))).stronglyMeasurable
      exact hm1.integral_prod_right
    have hbase : Integrable (fun p : ℝ × (Fin n → ℝ) =>
        (M ^ 3 * (2 * R)) * ((Icc (-R) R).indicator (fun _ => (1 : ℝ)) p.1 * cubeN.indicator (fun _ => (1 : ℝ)) p.2))
        (volume.prod volume) :=
      (((integrableOn_const (C := (1 : ℝ)) (s := Icc (-R) R)
        (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc).mul_prod
        ((integrableOn_const (C := (1 : ℝ)) (s := cubeN) (hs := hcubeN_fin.ne)).integrable_indicator hcubeN_m)).const_mul
          (M ^ 3 * (2 * R))
    refine hbase.mono' hsm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun s => mul_nonneg (mul_nonneg (hu.nonneg _) (hv.nonneg _)) (hw.nonneg _))]
    by_cases ht : p.1 ∈ Icc (-R) R
    · by_cases hy' : p.2 ∈ cubeN
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem hy', mul_one, mul_one]
        have hle : (∫ s : ℝ, u (e.symm (p.1, x')) * v (e.symm (s, p.2)) * w (e.symm (p.1 - s, x' - p.2))) ≤
            ∫ s : ℝ, M ^ 3 * (Icc (-R) R).indicator (fun _ => (1 : ℝ)) s := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun s => mul_nonneg (mul_nonneg (hu.nonneg _) (hv.nonneg _)) (hw.nonneg _))
            (((integrableOn_const (C := (1 : ℝ)) (s := Icc (-R) R)
              (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc).const_mul (M ^ 3))
            (Eventually.of_forall fun s => ?_)
          by_cases hs : s ∈ Icc (-R) R
          · dsimp only; rw [Set.indicator_of_mem hs, mul_one]
            calc u (e.symm (p.1, x')) * v (e.symm (s, p.2)) * w (e.symm (p.1 - s, x' - p.2))
                ≤ M * M * M := mul_le_mul (mul_le_mul (hu.le_bound _) (hv.le_bound _) (hv.nonneg _) hM.le)
                    (hw.le_bound _) (hw.nonneg _) (mul_nonneg hM.le hM.le)
              _ = M ^ 3 := by ring
          · dsimp only; rw [Set.indicator_of_notMem hs, mul_zero]
            have hgt : R < |s| := lt_of_not_ge fun h => hs (abs_le.mp h)
            have hv0 : v (e.symm (s, p.2)) = 0 := hv.supp _ (by
              have : |s| ≤ euclidNorm (e.symm (s, p.2)) := by
                unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]
                exact Real.sqrt_le_sqrt (by rw [euclidNormSq_piFinSuccAbove_symm]; linarith [euclidNormSq_nonneg p.2])
              linarith)
            rw [hv0, mul_zero, zero_mul]
        rw [integral_const_mul, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle
        linarith
      · rw [Set.indicator_of_notMem hy', mul_zero, mul_zero]
        have hv0 : ∀ s : ℝ, v (e.symm (s, p.2)) = 0 := fun s => hv.supp _ (by
          rw [Set.mem_univ_pi] at hy'; push Not at hy'; obtain ⟨k, hk⟩ := hy'
          have habs : R < |p.2 k| := by
            rw [Set.mem_Icc] at hk; push Not at hk
            by_cases h1 : -R ≤ p.2 k
            · exact lt_of_lt_of_le (hk h1) (le_abs_self _)
            · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
          have hle : |p.2 k| ≤ euclidNorm (e.symm (s, p.2)) := by
            unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
            rw [euclidNormSq_piFinSuccAbove_symm]
            have := Finset.single_le_sum (fun j _ => sq_nonneg (p.2 j)) (Finset.mem_univ k)
            unfold euclidNormSq; linarith [sq_nonneg s]
          linarith)
        simp [hv0]
    · rw [Set.indicator_of_notMem ht, zero_mul, mul_zero]
      have hgt : R < |p.1| := lt_of_not_ge fun h => ht (abs_le.mp h)
      have hu0 : u (e.symm (p.1, x')) = 0 := hu.supp _ (by
        have : |p.1| ≤ euclidNorm (e.symm (p.1, x')) := by
          unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by rw [euclidNormSq_piFinSuccAbove_symm]; linarith [euclidNormSq_nonneg x'])
        linarith)
      simp [hu0]
  exact MeasureTheory.integral_integral_swap hswap_int

private lemma steiner0_triple_fiber_int {n : ℕ} {M R : ℝ} (hM : 0 < M) (hR : 0 < R)
    {u v w : (Fin (n + 1) → ℝ) → ℝ}
    (hu : IsBddSupp M R u) (hv : IsBddSupp M R v) (hw : IsBddSupp M R w) :
    Integrable (fun x' : Fin n → ℝ => ∫ y' : Fin n → ℝ, ∫ t : ℝ, ∫ s : ℝ,
      u ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, x')) *
      v ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (s, y')) *
      w ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t - s, x' - y'))) volume ∧
    ∀ x' : Fin n → ℝ, Integrable (fun y' : Fin n → ℝ => ∫ t : ℝ, ∫ s : ℝ,
      u ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, x')) *
      v ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (s, y')) *
      w ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t - s, x' - y'))) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let cubeN : Set (Fin n → ℝ) := Set.univ.pi fun _ => Icc (-R) R
  have hcubeN_m : MeasurableSet cubeN := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcubeN_fin : volume cubeN < ⊤ := by
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hinner_bound : ∀ x' y' : Fin n → ℝ,
      0 ≤ (∫ t : ℝ, ∫ s : ℝ, u (e.symm (t, x')) * v (e.symm (s, y')) * w (e.symm (t - s, x' - y'))) ∧
      (∫ t : ℝ, ∫ s : ℝ, u (e.symm (t, x')) * v (e.symm (s, y')) * w (e.symm (t - s, x' - y'))) ≤
        M ^ 3 * (2 * R) ^ 2 * cubeN.indicator (fun _ => (1 : ℝ)) x' * cubeN.indicator (fun _ => (1 : ℝ)) y' := by
    intro x' y'
    have hnn : 0 ≤ ∫ t : ℝ, ∫ s : ℝ, u (e.symm (t, x')) * v (e.symm (s, y')) * w (e.symm (t - s, x' - y')) :=
      integral_nonneg fun t => integral_nonneg fun s => mul_nonneg (mul_nonneg (hu.nonneg _) (hv.nonneg _)) (hw.nonneg _)
    refine ⟨hnn, ?_⟩
    by_cases hx' : x' ∈ cubeN
    · by_cases hy' : y' ∈ cubeN
      · rw [Set.indicator_of_mem hx', Set.indicator_of_mem hy', mul_one, mul_one]
        have h1 : ∀ t : ℝ, (∫ s : ℝ, u (e.symm (t, x')) * v (e.symm (s, y')) * w (e.symm (t - s, x' - y'))) ≤
            M ^ 3 * (2 * R) * (Icc (-R) R).indicator (fun _ => (1 : ℝ)) t := fun t => by
          by_cases ht : t ∈ Icc (-R) R
          · rw [Set.indicator_of_mem ht, mul_one]
            have hle : (∫ s : ℝ, u (e.symm (t, x')) * v (e.symm (s, y')) * w (e.symm (t - s, x' - y'))) ≤
                ∫ s : ℝ, M ^ 3 * (Icc (-R) R).indicator (fun _ => (1 : ℝ)) s := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun s => mul_nonneg (mul_nonneg (hu.nonneg _) (hv.nonneg _)) (hw.nonneg _))
                (((integrableOn_const (C := (1 : ℝ)) (s := Icc (-R) R)
                  (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc).const_mul (M ^ 3))
                (Eventually.of_forall fun s => ?_)
              by_cases hs : s ∈ Icc (-R) R
              · dsimp only; rw [Set.indicator_of_mem hs, mul_one]
                calc u (e.symm (t, x')) * v (e.symm (s, y')) * w (e.symm (t - s, x' - y'))
                    ≤ M * M * M := mul_le_mul (mul_le_mul (hu.le_bound _) (hv.le_bound _) (hv.nonneg _) hM.le)
                        (hw.le_bound _) (hw.nonneg _) (mul_nonneg hM.le hM.le)
                  _ = M ^ 3 := by ring
              · dsimp only; rw [Set.indicator_of_notMem hs, mul_zero]
                have hgt : R < |s| := lt_of_not_ge fun h => hs (abs_le.mp h)
                have hv0 : v (e.symm (s, y')) = 0 := hv.supp _ (by
                  have : |s| ≤ euclidNorm (e.symm (s, y')) := by
                    unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]
                    exact Real.sqrt_le_sqrt (by rw [euclidNormSq_piFinSuccAbove_symm]; linarith [euclidNormSq_nonneg y'])
                  linarith)
                rw [hv0, mul_zero, zero_mul]
            rw [integral_const_mul, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
              Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle
            linarith
          · rw [Set.indicator_of_notMem ht, mul_zero]
            have hgt : R < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
            have hu0 : u (e.symm (t, x')) = 0 := hu.supp _ (by
              have : |t| ≤ euclidNorm (e.symm (t, x')) := by
                unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]
                exact Real.sqrt_le_sqrt (by rw [euclidNormSq_piFinSuccAbove_symm]; linarith [euclidNormSq_nonneg x'])
              linarith)
            simp [hu0]
        have h2 := integral_mono_of_nonneg (Eventually.of_forall fun t => integral_nonneg fun s =>
            mul_nonneg (mul_nonneg (hu.nonneg _) (hv.nonneg _)) (hw.nonneg _))
          (((integrableOn_const (C := (1 : ℝ)) (s := Icc (-R) R)
            (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc).const_mul (M ^ 3 * (2 * R)))
          (Eventually.of_forall h1)
        rw [integral_const_mul, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h2
        linarith
      · rw [Set.indicator_of_notMem hy', mul_zero]
        have hv0 : ∀ s : ℝ, v (e.symm (s, y')) = 0 := fun s => hv.supp _ (by
          rw [Set.mem_univ_pi] at hy'; push Not at hy'; obtain ⟨k, hk⟩ := hy'
          have habs : R < |y' k| := by
            rw [Set.mem_Icc] at hk; push Not at hk
            by_cases h1 : -R ≤ y' k
            · exact lt_of_lt_of_le (hk h1) (le_abs_self _)
            · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
          have hle : |y' k| ≤ euclidNorm (e.symm (s, y')) := by
            unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
            rw [euclidNormSq_piFinSuccAbove_symm]
            have := Finset.single_le_sum (fun j _ => sq_nonneg (y' j)) (Finset.mem_univ k)
            unfold euclidNormSq; linarith [sq_nonneg s]
          linarith)
        simp [hv0]
    · rw [Set.indicator_of_notMem hx', mul_zero, zero_mul]
      have hu0 : ∀ t : ℝ, u (e.symm (t, x')) = 0 := fun t => hu.supp _ (by
        rw [Set.mem_univ_pi] at hx'; push Not at hx'; obtain ⟨k, hk⟩ := hx'
        have habs : R < |x' k| := by
          rw [Set.mem_Icc] at hk; push Not at hk
          by_cases h1 : -R ≤ x' k
          · exact lt_of_lt_of_le (hk h1) (le_abs_self _)
          · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
        have hle : |x' k| ≤ euclidNorm (e.symm (t, x')) := by
          unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
          rw [euclidNormSq_piFinSuccAbove_symm]
          have := Finset.single_le_sum (fun j _ => sq_nonneg (x' j)) (Finset.mem_univ k)
          unfold euclidNormSq; linarith [sq_nonneg t]
        linarith)
      simp [hu0]
  have hsm : StronglyMeasurable fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∫ t : ℝ, ∫ s : ℝ, u (e.symm (t, p.1)) * v (e.symm (s, p.2)) * w (e.symm (t - s, p.1 - p.2)) := by
    have hm1 : StronglyMeasurable fun q : (((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) × ℝ =>
        u (e.symm (q.1.2, q.1.1.1)) * v (e.symm (q.2, q.1.1.2)) * w (e.symm (q.1.2 - q.2, q.1.1.1 - q.1.1.2)) :=
      ((((hu.meas.comp (e.symm.measurable.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp (measurable_fst.comp measurable_fst))))).mul
        (hv.meas.comp (e.symm.measurable.comp (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)))))).mul
        (hw.meas.comp (e.symm.measurable.comp (((measurable_snd.comp measurable_fst).sub measurable_snd).prodMk
          ((measurable_fst.comp (measurable_fst.comp measurable_fst)).sub (measurable_snd.comp (measurable_fst.comp measurable_fst)))))))).stronglyMeasurable
    exact hm1.integral_prod_right.integral_prod_right
  have hint_y : ∀ x' : Fin n → ℝ, Integrable (fun y' : Fin n → ℝ => ∫ t : ℝ, ∫ s : ℝ,
      u (e.symm (t, x')) * v (e.symm (s, y')) * w (e.symm (t - s, x' - y'))) volume := fun x' => by
    refine (((integrableOn_const (C := (1 : ℝ)) (s := cubeN) (hs := hcubeN_fin.ne)).integrable_indicator hcubeN_m).const_mul
      (M ^ 3 * (2 * R) ^ 2 * cubeN.indicator (fun _ => (1 : ℝ)) x')).mono'
      (hsm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun y' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hinner_bound x' y').1]
    exact (hinner_bound x' y').2
  refine ⟨?_, hint_y⟩
  refine (((integrableOn_const (C := (1 : ℝ)) (s := cubeN) (hs := hcubeN_fin.ne)).integrable_indicator hcubeN_m).const_mul
    (M ^ 3 * (2 * R) ^ 2 * (volume cubeN).toReal)).mono'
    hsm.integral_prod_right.aestronglyMeasurable (Eventually.of_forall fun x' => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y' => (hinner_bound x' y').1)]
  have hle := integral_mono (hint_y x')
    (((integrableOn_const (C := (1 : ℝ)) (s := cubeN) (hs := hcubeN_fin.ne)).integrable_indicator hcubeN_m).const_mul
      (M ^ 3 * (2 * R) ^ 2 * cubeN.indicator (fun _ => (1 : ℝ)) x'))
    fun y' => (hinner_bound x' y').2
  rw [integral_const_mul, integral_indicator hcubeN_m, setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hle
  calc _ ≤ M ^ 3 * (2 * R) ^ 2 * cubeN.indicator (fun _ => (1 : ℝ)) x' * (volume cubeN).toReal := hle
    _ = M ^ 3 * (2 * R) ^ 2 * (volume cubeN).toReal * cubeN.indicator (fun _ => (1 : ℝ)) x' := by ring

/-- `steiner0` increases the triple integral `∫ x, ∫ y, f x * g y * h (x - y)`. -/
lemma steiner0_triple_le {n : ℕ} {M R : ℝ} (hM : 0 < M) (hR : 0 < R)
    {f g h : (Fin (n + 1) → ℝ) → ℝ}
    (hf : IsBddSupp M R f) (hg : IsBddSupp M R g) (hh : IsBddSupp M R h) :
    (∫ x : Fin (n + 1) → ℝ, ∫ y : Fin (n + 1) → ℝ, f x * g y * h (x - y)) ≤
      ∫ x : Fin (n + 1) → ℝ, ∫ y : Fin (n + 1) → ℝ, steiner0 f x * steiner0 g y * steiner0 h (x - y) := by
  have hfs := steiner0_bddSupp hM.le hR.le hf
  have hgs := steiner0_bddSupp hM.le hR.le hg
  have hhs := steiner0_bddSupp hM.le hR.le hh
  rw [steiner0_triple_rew hM hR hf hg hh, steiner0_triple_rew hM hR hfs hgs hhs]
  refine integral_mono (steiner0_triple_fiber_int hM hR hf hg hh).1
    (steiner0_triple_fiber_int hM hR hfs hgs hhs).1 fun x' => ?_
  refine integral_mono ((steiner0_triple_fiber_int hM hR hf hg hh).2 x')
    ((steiner0_triple_fiber_int hM hR hfs hgs hhs).2 x') fun y' => ?_
  have hslice_m : ∀ (a : (Fin (n + 1) → ℝ) → ℝ) (z' : Fin n → ℝ), IsBddSupp M R a →
      Measurable fun t : ℝ => a ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, z')) :=
    fun a z' ha => ha.meas.comp ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurable.comp
      (measurable_id.prodMk measurable_const))
  have hslice_supp : ∀ (a : (Fin (n + 1) → ℝ) → ℝ) (z' : Fin n → ℝ), IsBddSupp M R a →
      ∀ t : ℝ, R < |t| → a ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, z')) = 0 :=
    fun a z' ha t ht => ha.supp _ (by
      have : |t| ≤ euclidNorm ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, z')) := by
        unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by rw [euclidNormSq_piFinSuccAbove_symm]; linarith [euclidNormSq_nonneg z'])
      linarith)
  have h1d := riesz_1d_bdd_supp hM hR
    (fun t => hf.nonneg _) (fun s => hg.nonneg _) (fun u => hh.nonneg _)
    (hslice_m f x' hf) (hslice_m g y' hg) (hslice_m h (x' - y') hh)
    (fun t => hf.le_bound _) (fun s => hg.le_bound _) (fun u => hh.le_bound _)
    (hslice_supp f x' hf) (hslice_supp g y' hg) (hslice_supp h (x' - y') hh)
  have heqR : (∫ t : ℝ, ∫ s : ℝ,
      symmRearr1D (fun u => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (u, x'))) t *
      symmRearr1D (fun u => g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (u, y'))) s *
      symmRearr1D (fun u => h ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (u, x' - y'))) (t - s)) =
      ∫ t : ℝ, ∫ s : ℝ,
        steiner0 f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t, x')) *
        steiner0 g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (s, y')) *
        steiner0 h ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (t - s, x' - y')) := by
    refine integral_congr_ae (Eventually.of_forall fun t => integral_congr_ae (Eventually.of_forall fun s => ?_))
    dsimp only; rw [steiner0_eq_on_split, steiner0_eq_on_split, steiner0_eq_on_split]
  exact h1d.trans_eq heqR

/-- `steiner0` increases `∫ (f * g)^α` for any `α > 1` and bounded compactly supported `f, g`!
Proof by duality (`h = (f * g)^{α-1}`), `steiner0_triple_le`, and Hölder's inequality! -/
lemma steiner0_conv_rpow_le {n : ℕ} {M R α : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (hα : 1 < α)
    {f g : (Fin (n + 1) → ℝ) → ℝ} (hf : IsBddSupp M R f) (hg : IsBddSupp M R g) :
    (∫ z : Fin (n + 1) → ℝ, (∫ y : Fin (n + 1) → ℝ, f y * g (z - y)) ^ α) ≤
      ∫ z : Fin (n + 1) → ℝ, (∫ y : Fin (n + 1) → ℝ, steiner0 f y * steiner0 g (z - y)) ^ α := by
  let H : (Fin (n + 1) → ℝ) → ℝ := fun z => ∫ y : Fin (n + 1) → ℝ, f y * g (z - y)
  let Hs : (Fin (n + 1) → ℝ) → ℝ := fun z => ∫ y : Fin (n + 1) → ℝ, steiner0 f y * steiner0 g (z - y)
  have hfs := steiner0_bddSupp hM hR.le hf
  have hgs := steiner0_bddSupp hM hR.le hg
  -- Bound on `H` and `Hs`: both are `IsBddSupp B (2*R)` where `B = M^2 * (2R)^{n+1}`!
  let cube : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun _ => Icc (-R) R
  have hcube_m : MeasurableSet cube := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcube_fin : volume cube < ⊤ := by
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  set B := M ^ 2 * (volume cube).toReal
  have hB_nn : 0 ≤ B := by positivity
  have hconv_bdd : ∀ (u v : (Fin (n + 1) → ℝ) → ℝ), IsBddSupp M R u → IsBddSupp M R v →
      IsBddSupp B (2 * R) (fun z => ∫ y : Fin (n + 1) → ℝ, u y * v (z - y)) := fun u v hu hv => {
    meas := ((((hu.meas.comp measurable_snd).mul (hv.meas.comp (measurable_fst.sub measurable_snd)))).stronglyMeasurable.integral_prod_right).measurable
    nonneg := fun z => integral_nonneg fun y => mul_nonneg (hu.nonneg y) (hv.nonneg (z - y))
    le_bound := fun z => by
      have hle : (∫ y : Fin (n + 1) → ℝ, u y * v (z - y)) ≤
          ∫ y : Fin (n + 1) → ℝ, M ^ 2 * cube.indicator (fun _ => (1 : ℝ)) y := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (hu.nonneg y) (hv.nonneg (z - y)))
          (((integrableOn_const (C := (1 : ℝ)) (s := cube) (hs := hcube_fin.ne)).integrable_indicator hcube_m).const_mul (M ^ 2))
          (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ cube
        · dsimp only; rw [Set.indicator_of_mem hy, mul_one]
          nlinarith [hu.le_bound y, hv.le_bound (z - y), hu.nonneg y, hv.nonneg (z - y)]
        · dsimp only; rw [Set.indicator_of_notMem hy, mul_zero]
          have hu0 : u y = 0 := hu.supp y (by
            rw [Set.mem_univ_pi] at hy; push Not at hy; obtain ⟨i, hi⟩ := hy
            have habs : R < |y i| := by
              rw [Set.mem_Icc] at hi; push Not at hi
              by_cases h1 : -R ≤ y i
              · exact lt_of_lt_of_le (hi h1) (le_abs_self _)
              · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
            have hle : |y i| ≤ euclidNorm y := by
              unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
              unfold euclidNormSq; exact Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
            linarith)
          rw [hu0, zero_mul]
      rw [integral_const_mul, integral_indicator hcube_m, setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hle
      exact hle
    supp := fun z hz => by
      have hzero : ∀ y : Fin (n + 1) → ℝ, u y * v (z - y) = 0 := fun y => by
        by_cases hy : R < euclidNorm y
        · rw [hu.supp y hy, zero_mul]
        · push Not at hy
          have hzy : R < euclidNorm (z - y) := by
            have htri := euclidNorm_add_le (z - y) y
            have heq : (z - y) + y = z := sub_add_cancel z y
            rw [heq] at htri; linarith
          rw [hv.supp (z - y) hzy, mul_zero]
      simp [hzero]
  }
  have hH_bdd : IsBddSupp B (2 * R) H := hconv_bdd f g hf hg
  have hHs_bdd : IsBddSupp B (2 * R) Hs := hconv_bdd (steiner0 f) (steiner0 g) hfs hgs
  -- Handle `∫ H^α = 0` trivially.
  set I_H := ∫ z : Fin (n + 1) → ℝ, (H z) ^ α
  set I_Hs := ∫ z : Fin (n + 1) → ℝ, (Hs z) ^ α
  have hIH_nn : 0 ≤ I_H := integral_nonneg fun z => Real.rpow_nonneg (hH_bdd.nonneg z) α
  have hIHs_nn : 0 ≤ I_Hs := integral_nonneg fun z => Real.rpow_nonneg (hHs_bdd.nonneg z) α
  by_cases hIH0 : I_H = 0
  · rw [hIH0]; exact hIHs_nn
  have hIH_pos : 0 < I_H := lt_of_le_of_ne hIH_nn (Ne.symm hIH0)
  -- Dual function `h(z) = (H z)^(α - 1)`:
  let h : (Fin (n + 1) → ℝ) → ℝ := fun z => (H z) ^ (α - 1)
  have hα1 : 0 < α - 1 := by linarith
  have hh_bdd : IsBddSupp (B ^ (α - 1)) (2 * R) h := {
    meas := hH_bdd.meas.pow_const (α - 1)
    nonneg := fun z => Real.rpow_nonneg (hH_bdd.nonneg z) (α - 1)
    le_bound := fun z => Real.rpow_le_rpow (hH_bdd.nonneg z) (hH_bdd.le_bound z) hα1.le
    supp := fun z hz => by dsimp only [h]; rw [hH_bdd.supp z hz, Real.zero_rpow hα1.ne']
  }
  set M' := max M (max (B ^ (α - 1)) 1)
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have hf' : IsBddSupp M' (2 * R) f := {
    meas := hf.meas, nonneg := hf.nonneg
    le_bound := fun x => (hf.le_bound x).trans (le_max_left _ _)
    supp := fun x hx => hf.supp x (by linarith) }
  have hg' : IsBddSupp M' (2 * R) g := {
    meas := hg.meas, nonneg := hg.nonneg
    le_bound := fun x => (hg.le_bound x).trans (le_max_left _ _)
    supp := fun x hx => hg.supp x (by linarith) }
  have hh' : IsBddSupp M' (2 * R) h := {
    meas := hh_bdd.meas, nonneg := hh_bdd.nonneg
    le_bound := fun x => (hh_bdd.le_bound x).trans ((le_max_left _ _).trans (le_max_right _ _))
    supp := hh_bdd.supp }
  -- Step 1: `I_H = ∫ z, ∫ y, h z * f y * g (z - y)`!
  have hstep1 : I_H = ∫ z : Fin (n + 1) → ℝ, ∫ y : Fin (n + 1) → ℝ, h z * f y * g (z - y) := by
    dsimp only [I_H, h, H]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have hmul : (∫ y : Fin (n + 1) → ℝ, f y * g (z - y)) ^ α =
        (∫ y : Fin (n + 1) → ℝ, f y * g (z - y)) ^ (α - 1) * (∫ y : Fin (n + 1) → ℝ, f y * g (z - y)) := by
      have hnn : 0 ≤ ∫ y : Fin (n + 1) → ℝ, f y * g (z - y) := integral_nonneg fun y => mul_nonneg (hf.nonneg y) (hg.nonneg _)
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
      · rw [← Real.rpow_add_one hpos.ne']; ring_nf
    rw [hmul, ← integral_const_mul]
    congr 1; funext y; ring
  -- Step 2: `∫ z, ∫ y, h z * f y * g (z - y) ≤ ∫ z, ∫ y, steiner0 h z * steiner0 f y * steiner0 g (z - y) = ∫ z, steiner0 h z * Hs z`!
  have hstep2 : I_H ≤ ∫ z : Fin (n + 1) → ℝ, steiner0 h z * Hs z := by
    rw [hstep1]
    have htr := steiner0_triple_le hM'_pos (by linarith : 0 < 2 * R) hh' hf' hg'
    refine htr.trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [Hs]; rw [← integral_const_mul]
    congr 1; funext y; ring
  -- Step 3: Hölder's inequality with `p = α` and `q = α / (α - 1)`!
  set q := α / (α - 1)
  have hq_pos : 0 < q := by positivity
  have hpq : α.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hα, ?_⟩
    dsimp only [q]; field_simp [hα1.ne', (show (0 : ℝ) < α by linarith).ne']; ring
  have hhs' := steiner0_bddSupp hM'_pos.le (by linarith : 0 ≤ 2 * R) hh'
  have hmemLp_of : ∀ {r : ℝ} (hr : 0 < r) {w : (Fin (n + 1) → ℝ) → ℝ},
      Measurable w → (∀ x, 0 ≤ w x) → Integrable (fun x => (w x) ^ r) volume →
      MemLp w (ENNReal.ofReal r) volume := by
    intro r hr w hw_m hw_nn hw_int
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top hw_m.aestronglyMeasurable]
    rw [ENNReal.toReal_ofReal hr.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have heq : (∫⁻ x, ‖w x‖ₑ ^ r) = ∫⁻ x, ENNReal.ofReal ((w x) ^ r) := by
      refine lintegral_congr fun x => ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hw_nn x), ENNReal.ofReal_rpow_of_nonneg (hw_nn x) hr.le]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall fun x => Real.rpow_nonneg (hw_nn x) r)]
    exact ENNReal.ofReal_ne_top
  have hhs_memLp : MemLp (steiner0 h) (ENNReal.ofReal q) volume :=
    hmemLp_of hq_pos hhs'.meas hhs'.nonneg
      (integrable_of_bddSupp (Real.rpow_nonneg hM'_pos.le q) (by linarith : 0 ≤ 2 * R) {
        meas := hhs'.meas.pow_const q
        nonneg := fun z => Real.rpow_nonneg (hhs'.nonneg z) q
        le_bound := fun z => Real.rpow_le_rpow (hhs'.nonneg z) (hhs'.le_bound z) hq_pos.le
        supp := fun z hz => by rw [hhs'.supp z hz, Real.zero_rpow hq_pos.ne'] })
  have hHs_memLp : MemLp Hs (ENNReal.ofReal α) volume :=
    hmemLp_of (by linarith) hHs_bdd.meas hHs_bdd.nonneg
      (integrable_of_bddSupp (Real.rpow_nonneg hB_nn α) (by linarith : 0 ≤ 2 * R) {
        meas := hHs_bdd.meas.pow_const α
        nonneg := fun z => Real.rpow_nonneg (hHs_bdd.nonneg z) α
        le_bound := fun z => Real.rpow_le_rpow (hHs_bdd.nonneg z) (hHs_bdd.le_bound z) (by linarith)
        supp := fun z hz => by rw [hHs_bdd.supp z hz, Real.zero_rpow (by linarith)] })
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
    (Eventually.of_forall hhs'.nonneg) (Eventually.of_forall hHs_bdd.nonneg) hhs_memLp hHs_memLp
  -- `∫ (steiner0 h)^q = ∫ h^q = ∫ H^α = I_H`!
  have hhs_q : (∫ z : Fin (n + 1) → ℝ, (steiner0 h z) ^ q) = I_H := by
    rw [steiner0_integral_rpow hM'_pos.le (by linarith) hq_pos hh']
    dsimp only [I_H, h]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← Real.rpow_mul (hH_bdd.nonneg z)]
    have hexp : (α - 1) * q = α := by dsimp only [q]; exact mul_div_cancel₀ α hα1.ne'
    rw [hexp]
  rw [hhs_q] at hholder
  have hle_prod : I_H ≤ I_H ^ (1 / q) * I_Hs ^ (1 / α) := hstep2.trans hholder
  -- Divide by `I_H^(1/q)` and raise to power `α`:
  have hpow_div : I_H ^ (1 / α) ≤ I_Hs ^ (1 / α) := by
    have hsum1 : 1 / q + 1 / α = 1 := by
      have := hpq.inv_add_inv_eq_one; simp only [one_div]; linarith
    have hmul_eq : I_H = I_H ^ (1 / q) * I_H ^ (1 / α) := by
      rw [← Real.rpow_add hIH_pos, hsum1, Real.rpow_one]
    have hpos_q : 0 < I_H ^ (1 / q) := Real.rpow_pos_of_pos hIH_pos _
    nlinarith
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hIH_nn _) hpow_div (by linarith : 0 ≤ α)
  rw [← Real.rpow_mul hIH_nn, ← Real.rpow_mul hIHs_nn, one_div_mul_cancel (by linarith), Real.rpow_one, Real.rpow_one] at hfinal
  exact hfinal

/-- `steiner0` increases `gaussWeight`, and STRICTLY increases it if `f` is continuous and fails
to be symmetric nonincreasing along coordinate 0 at some point! -/
lemma steiner0_gauss_ge_and_strict {n : ℕ} {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : IsBddSupp M R f) :
    gaussWeight f ≤ gaussWeight (steiner0 f) ∧
    (Continuous f →
      (∃ x y : Fin (n + 1) → ℝ, (∀ k : Fin n, x k.succ = y k.succ) ∧ |x 0| < |y 0| ∧ f x < f y) →
      gaussWeight f < gaussWeight (steiner0 f)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hfs := steiner0_bddSupp hM hR.le hf
  have hrew : ∀ (u : (Fin (n + 1) → ℝ) → ℝ), IsBddSupp M R u →
      gaussWeight u = ∫ x' : Fin n → ℝ, Real.exp (-euclidNormSq x') *
        (∫ t : ℝ, u (e.symm (t, x')) * Real.exp (-t ^ 2)) := by
    intro u hu
    unfold gaussWeight
    have hI : Integrable (fun q : ℝ × (Fin n → ℝ) => u (e.symm q) * Real.exp (-euclidNormSq (e.symm q)))
        (volume.prod volume) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_gaussWeight_of_bddSupp hM hR.le hu)
    rw [← hmp.symm.integral_comp' (g := fun x => u x * Real.exp (-euclidNormSq x)),
      MeasureTheory.integral_prod_symm _ hI]
    refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
    dsimp only
    rw [← integral_const_mul]
    congr 1; funext t
    rw [euclidNormSq_piFinSuccAbove_symm, neg_add, Real.exp_add]; ring
  have hfiber_le : ∀ x' : Fin n → ℝ,
      Real.exp (-euclidNormSq x') * (∫ t : ℝ, f (e.symm (t, x')) * Real.exp (-t ^ 2)) ≤
      Real.exp (-euclidNormSq x') * (∫ t : ℝ, steiner0 f (e.symm (t, x')) * Real.exp (-t ^ 2)) := fun x' => by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    dsimp only [e]; simp_rw [steiner0_eq_on_split]
    have hslice_m : Measurable fun t : ℝ => f (e.symm (t, x')) :=
      hf.meas.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
    have hslice_supp : ∀ t : ℝ, R < |t| → f (e.symm (t, x')) = 0 := fun t ht => hf.supp _ (by
      have : |t| ≤ euclidNorm (e.symm (t, x')) := by
        unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by rw [euclidNormSq_piFinSuccAbove_symm]; linarith [euclidNormSq_nonneg x'])
      linarith)
    exact (symmRearr1D_exp_ge_and_strict hM hR hslice_m (fun t => hf.nonneg _) (fun t => hf.le_bound _) hslice_supp).1
  have houter_int : ∀ (u : (Fin (n + 1) → ℝ) → ℝ), IsBddSupp M R u →
      Integrable (fun x' : Fin n → ℝ => Real.exp (-euclidNormSq x') *
        (∫ t : ℝ, u (e.symm (t, x')) * Real.exp (-t ^ 2))) volume := fun u hu => by
    have hI : Integrable (fun q : ℝ × (Fin n → ℝ) => u (e.symm q) * Real.exp (-euclidNormSq (e.symm q)))
        (volume.prod volume) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_gaussWeight_of_bddSupp hM hR.le hu)
    have hprod := hI.integral_prod_right
    refine hprod.congr (Eventually.of_forall fun x' => ?_)
    dsimp only
    rw [← integral_const_mul]
    congr 1; funext t
    rw [euclidNormSq_piFinSuccAbove_symm, neg_add, Real.exp_add]; ring
  constructor
  · rw [hrew f hf, hrew (steiner0 f) hfs]
    exact integral_mono (houter_int f hf) (houter_int (steiner0 f) hfs) hfiber_le
  · rintro hf_cont ⟨x, y, hxy_succ, hxy_abs, hxy_val⟩
    rw [hrew f hf, hrew (steiner0 f) hfs]
    -- Let `F(x') := exp(-‖x'‖²) * ((∫ steiner0 f(t, x') exp(-t²)) - (∫ f(t, x') exp(-t²))) ≥ 0`.
    let F : (Fin n → ℝ) → ℝ := fun x' =>
      Real.exp (-euclidNormSq x') * (∫ t : ℝ, steiner0 f (e.symm (t, x')) * Real.exp (-t ^ 2)) -
      Real.exp (-euclidNormSq x') * (∫ t : ℝ, f (e.symm (t, x')) * Real.exp (-t ^ 2))
    have hF_int : Integrable F volume := (houter_int (steiner0 f) hfs).sub (houter_int f hf)
    have hF_nn : ∀ x', 0 ≤ F x' := fun x' => sub_nonneg.mpr (hfiber_le x')
    suffices hpos : 0 < ∫ x' : Fin n → ℝ, F x' by
      rw [integral_sub (houter_int (steiner0 f) hfs) (houter_int f hf)] at hpos; linarith
    -- By continuity of `f` at `x` and `y`, on a small box `B = {x' | ∀ k, |x' k - x k.succ| < δ}`,
    -- `f (e.symm (x 0, x')) < f (e.symm (y 0, x'))`, so `F x' > 0` for all `x' ∈ B`!
    let x0' : Fin n → ℝ := fun k => x k.succ
    have hx_eq : e.symm (x 0, x0') = x := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp [e, x0', MeasurableEquiv.piFinSuccAbove]
    have hy_eq : e.symm (y 0, x0') = y := by
      funext i; refine Fin.cases ?_ ?_ i
      · simp [e, MeasurableEquiv.piFinSuccAbove]
      · intro k; simp [e, x0', MeasurableEquiv.piFinSuccAbove, hxy_succ k]
    have hmap_cont : ∀ t : ℝ, Continuous fun z' : Fin n → ℝ => f (e.symm (t, z')) := fun t => by
      refine hf_cont.comp (continuous_pi fun i => Fin.cases ?_ ?_ i)
      · simpa [e, MeasurableEquiv.piFinSuccAbove] using continuous_const
      · intro k; simpa [e, MeasurableEquiv.piFinSuccAbove] using continuous_apply k
    have hdiff_cont : Continuous fun z' : Fin n → ℝ => f (e.symm (y 0, z')) - f (e.symm (x 0, z')) :=
      (hmap_cont (y 0)).sub (hmap_cont (x 0))
    have hdiff_pos : 0 < f (e.symm (y 0, x0')) - f (e.symm (x 0, x0')) := by
      rw [hx_eq, hy_eq]; linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hdiff_cont.continuousAt (x := x0'))
      ((f (e.symm (y 0, x0')) - f (e.symm (x 0, x0'))) / 2) (by linarith)
    let box : Set (Fin n → ℝ) := Set.univ.pi fun k => Ioo (x0' k - δ / 2) (x0' k + δ / 2)
    have hbox_open : IsOpen box := isOpen_set_pi Set.finite_univ fun k _ => isOpen_Ioo
    have hbox_ne : box.Nonempty := ⟨x0', fun k _ => ⟨by linarith, by linarith⟩⟩
    have hbox_pos : 0 < volume box := hbox_open.measure_pos volume hbox_ne
    have hF_pos_on : ∀ z' ∈ box, 0 < F z' := fun z' hz' => by
      have hdist : dist z' x0' < δ := by
        rw [dist_pi_lt_iff hδ_pos]
        intro k
        have hk := hz' k (Set.mem_univ k)
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
      have h1 := hδ hdist
      rw [Real.dist_eq] at h1
      have hlt : f (e.symm (x 0, z')) < f (e.symm (y 0, z')) := by linarith [(abs_lt.mp h1).1]
      have hslice_cont : Continuous fun t : ℝ => f (e.symm (t, z')) :=
        hf_cont.comp (continuous_pi fun i => Fin.cases (by simpa [e, MeasurableEquiv.piFinSuccAbove] using continuous_id')
          (fun k => by simpa [e, MeasurableEquiv.piFinSuccAbove] using continuous_const) i)
      have hslice_supp : ∀ t : ℝ, R < |t| → f (e.symm (t, z')) = 0 := fun t ht => hf.supp _ (by
        have : |t| ≤ euclidNorm (e.symm (t, z')) := by
          unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by rw [euclidNormSq_piFinSuccAbove_symm]; linarith [euclidNormSq_nonneg z'])
        linarith)
      have hstrict := (symmRearr1D_exp_ge_and_strict hM hR hslice_cont.measurable
        (fun t => hf.nonneg _) (fun t => hf.le_bound _) hslice_supp).2 hslice_cont ⟨x 0, y 0, hxy_abs, hlt⟩
      dsimp only [F, e]; simp_rw [steiner0_eq_on_split]
      exact sub_pos.mpr (mul_lt_mul_of_pos_left hstrict (Real.exp_pos _))
    -- An integrable nonnegative function strictly positive on a positive-measure set has strictly positive integral!
    by_contra hle; push Not at hle
    have hzero : (∫ x' : Fin n → ℝ, F x') = 0 := le_antisymm hle (integral_nonneg hF_nn)
    have hae0 : F =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hF_nn hF_int).mp hzero
    have hnull : volume { z' | F z' ≠ 0 } = 0 := ae_iff.mp hae0
    have hsub : box ⊆ { z' | F z' ≠ 0 } := fun z' hz' => (hF_pos_on z' hz').ne'
    have hbox0 : volume box = 0 := measure_mono_null hsub hnull
    exact hbox_pos.ne' hbox0

/-! ## Part 2: General Direction `steinerT`, Diagonal Extraction, and Radial Reduction -/

/-- General-direction Steiner symmetrization via a volume-preserving Euclidean isometry `T`. -/
noncomputable def steinerT {n : ℕ} (T : (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) → ℝ))
    (f : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  steiner0 (f ∘ T.symm) (T x)

/-- Elementary diagonal extraction for a sequence of pairs of `IsGoodLip L M R` functions on `ℝ^d`:
there is a strictly increasing subsequence converging pointwise everywhere (hence uniformly on `ℝ^d`)
to a pair of `IsGoodLip L M R` functions! -/
lemma exists_subseq_goodLip_pair {d : ℕ} {L M R : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (f_seq g_seq : ℕ → (Fin d → ℝ) → ℝ)
    (hf : ∀ k, IsGoodLip L M R (f_seq k)) (hg : ∀ k, IsGoodLip L M R (g_seq k)) :
    ∃ (φ : ℕ → ℕ) (f_lim g_lim : (Fin d → ℝ) → ℝ),
      StrictMono φ ∧
      IsGoodLip L M R f_lim ∧ IsGoodLip L M R g_lim ∧
      (∀ x, Tendsto (fun k => f_seq (φ k) x) atTop (𝓝 (f_lim x))) ∧
      (∀ x, Tendsto (fun k => g_seq (φ k) x) atTop (𝓝 (g_lim x))) := by
  -- Use countable enumeration of `ℚ^d` (`Countable (Fin d → ℚ)` + `Encodable` / `Nat.rec`)!
  let Q := Fin d → ℚ
  have hQ_ne : Nonempty Q := ⟨fun _ => 0⟩
  obtain ⟨enum, henum_surj⟩ := exists_surjective_nat Q
  let qpt : ℕ → (Fin d → ℝ) := fun m i => (enum m i : ℝ)
  -- Helper: extract a strictly increasing subsequence converging at `qpt m` for both `f` and `g`!
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        (∃ a ∈ Icc 0 M, Tendsto (fun k => f_seq (ψ (σ k)) (qpt m)) atTop (𝓝 a)) ∧
        (∃ b ∈ Icc 0 M, Tendsto (fun k => g_seq (ψ (σ k)) (qpt m)) atTop (𝓝 b)) := by
    intro m ψ _hψ
    have hmem_f : ∀ k, f_seq (ψ k) (qpt m) ∈ Icc 0 M := fun k => ⟨(hf _).nonneg _, (hf _).le_bound _⟩
    obtain ⟨a, ha, σ₁, hσ₁_mono, hσ₁_lim⟩ := isCompact_Icc.tendsto_subseq hmem_f
    have hmem_g : ∀ k, g_seq (ψ (σ₁ k)) (qpt m) ∈ Icc 0 M := fun k => ⟨(hg _).nonneg _, (hg _).le_bound _⟩
    obtain ⟨b, hb, σ₂, hσ₂_mono, hσ₂_lim⟩ := isCompact_Icc.tendsto_subseq hmem_g
    exact ⟨σ₁ ∘ σ₂, hσ₁_mono.comp hσ₂_mono, ⟨a, ha, hσ₁_lim.comp hσ₂_mono.tendsto_atTop⟩, ⟨b, hb, hσ₂_lim⟩⟩
  -- Build nested subsequences `sub : ℕ → (ℕ → ℕ)` recursively by `Nat.rec`!
  let build : ℕ → { ψ : ℕ → ℕ // StrictMono ψ } :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev =>
      let h := hstep m prev.1 prev.2
      ⟨prev.1 ∘ h.choose, prev.2.comp h.choose_spec.1⟩
  have hbuild_lim : ∀ m : ℕ,
      (∃ a, Tendsto (fun k => f_seq ((build (m + 1)).1 k) (qpt m)) atTop (𝓝 a)) ∧
      (∃ b, Tendsto (fun k => g_seq ((build (m + 1)).1 k) (qpt m)) atTop (𝓝 b)) := fun m => by
    have h := (hstep m (build m).1 (build m).2).choose_spec.2
    exact ⟨⟨h.1.choose, h.1.choose_spec.2⟩, ⟨h.2.choose, h.2.choose_spec.2⟩⟩
  -- For `m ≤ k`, `(build k).1` is a subsequence of `(build m).1`!
  have hsub_of : ∀ m n : ℕ, m ≤ n → ∃ τ : ℕ → ℕ, StrictMono τ ∧ (build n).1 = (build m).1 ∘ τ := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step n' hmn' ih =>
      obtain ⟨τ, hτ, heq⟩ := ih
      have hspec := (hstep n' (build n').1 (build n').2).choose_spec.1
      refine ⟨τ ∘ (hstep n' (build n').1 (build n').2).choose, hτ.comp hspec, ?_⟩
      change (build n').1 ∘ _ = _
      exact congrArg (· ∘ (hstep n' (build n').1 (build n').2).choose) heq
  -- Diagonal subsequence `φ k := (build k).1 k`!
  let φ : ℕ → ℕ := fun k => (build k).1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change (build k).1 k < (build k).1 ((hstep k (build k).1 (build k).2).choose (k + 1))
    have hσ := (hstep k (build k).1 (build k).2).choose_spec.1
    exact (build k).2 (lt_of_lt_of_le (Nat.lt_succ_self k) (hσ.id_le (k + 1)))
  -- For every `m`, `φ (k + (m + 1))` is a tail subsequence of `(build (m + 1)).1`!
  have hφ_lim_q : ∀ m : ℕ,
      (∃ a, Tendsto (fun k => f_seq (φ k) (qpt m)) atTop (𝓝 a)) ∧
      (∃ b, Tendsto (fun k => g_seq (φ k) (qpt m)) atTop (𝓝 b)) := by
    intro m
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hbuild_lim m
    -- Show `∃ ρ : ℕ → ℕ, Tendsto ρ atTop atTop ∧ ∀ j, φ (j + (m + 1)) = (build (m + 1)).1 (ρ j)`!
    have htail : ∀ j : ℕ, ∃ r : ℕ, j + (m + 1) ≤ r ∧ φ (j + (m + 1)) = (build (m + 1)).1 r := fun j => by
      obtain ⟨τ, hτ, heq⟩ := hsub_of (m + 1) (j + (m + 1)) (Nat.le_add_left _ _)
      refine ⟨τ (j + (m + 1)), hτ.id_le _, ?_⟩
      dsimp only [φ]; rw [heq]; rfl
    let ρ : ℕ → ℕ := fun j => (htail j).choose
    have hρ_top : Tendsto ρ atTop atTop :=
      tendsto_atTop_mono (fun j => (htail j).choose_spec.1) (Filter.tendsto_add_atTop_nat (m + 1))
    have hρ_eq : ∀ j, φ (j + (m + 1)) = (build (m + 1)).1 (ρ j) := fun j => (htail j).choose_spec.2
    constructor
    · refine ⟨a, (tendsto_add_atTop_iff_nat (m + 1)).mp ?_⟩
      simp_rw [hρ_eq]; exact ha.comp hρ_top
    · refine ⟨b, (tendsto_add_atTop_iff_nat (m + 1)).mp ?_⟩
      simp_rw [hρ_eq]; exact hb.comp hρ_top
  -- Density of `qpt` + uniform `L`-Lipschitzness ⇒ Cauchy at EVERY `x : Fin d → ℝ`!
  have hdense : ∀ (x : Fin d → ℝ) (ε : ℝ), 0 < ε → ∃ m : ℕ, euclidNorm (x - qpt m) < ε := by
    intro x ε hε
    have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    set η := ε / Real.sqrt ((d : ℝ) + 1)
    have hη_pos : 0 < η := by positivity
    have hcoord : ∀ i : Fin d, ∃ q : ℚ, |x i - (q : ℝ)| < η := fun i => by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x i - η < x i + η by linarith)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    let qv : Q := fun i => (hcoord i).choose
    obtain ⟨m, hm⟩ := henum_surj qv
    refine ⟨m, ?_⟩
    have hsq : euclidNormSq (x - qpt m) < ε ^ 2 := by
      unfold euclidNormSq
      simp only [Pi.sub_apply]
      have h1 : (∑ i : Fin d, (x i - qpt m i) ^ 2) ≤ ∑ _i : Fin d, η ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hlt : |x i - qpt m i| < η := by dsimp only [qpt]; rw [hm]; exact (hcoord i).choose_spec
        rw [← sq_abs]; exact (pow_lt_pow_left₀ hlt (abs_nonneg _) (by norm_num)).le
      have h2 : (∑ _i : Fin d, η ^ 2) = (d : ℝ) * η ^ 2 := by simp
      have h3 : (d : ℝ) * η ^ 2 < ((d : ℝ) + 1) * η ^ 2 := by nlinarith [sq_pos_of_pos hη_pos]
      have h4 : ((d : ℝ) + 1) * η ^ 2 = ε ^ 2 := by
        dsimp only [η]; rw [div_pow, Real.sq_sqrt hd_pos.le]
        exact mul_div_cancel₀ _ hd_pos.ne'
      linarith
    unfold euclidNorm
    calc Real.sqrt (euclidNormSq (x - qpt m)) < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (euclidNormSq_nonneg _) hsq
      _ = ε := Real.sqrt_sq hε.le
  have hcauchy_of : ∀ (u_seq : ℕ → (Fin d → ℝ) → ℝ),
      (∀ k, IsGoodLip L M R (u_seq k)) →
      (∀ m, ∃ a, Tendsto (fun k => u_seq (φ k) (qpt m)) atTop (𝓝 a)) →
      ∀ x : Fin d → ℝ, ∃ a : ℝ, Tendsto (fun k => u_seq (φ k) x) atTop (𝓝 a) := by
    intro u_seq hu hlim_q x
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨m, hm⟩ := hdense x (ε / (3 * (L + 1))) (by positivity)
    obtain ⟨a, ha⟩ := hlim_q m
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha (ε / 6) (by linarith)
    refine ⟨N, fun j hj k hk => ?_⟩
    rw [Real.dist_eq]
    have h1 := (hu (φ j)).lip x (qpt m)
    have h2 := (hu (φ k)).lip x (qpt m)
    have h3 : |u_seq (φ j) (qpt m) - a| < ε / 6 := by simpa [Real.dist_eq] using hN j hj
    have h4 : |u_seq (φ k) (qpt m) - a| < ε / 6 := by simpa [Real.dist_eq] using hN k hk
    have hL_bound : L * euclidNorm (x - qpt m) ≤ ε / 3 := by
      calc L * euclidNorm (x - qpt m) ≤ L * (ε / (3 * (L + 1))) := mul_le_mul_of_nonneg_left hm.le hL
        _ ≤ (L + 1) * (ε / (3 * (L + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 3 := by field_simp [show L + 1 ≠ 0 by linarith]
    have htri : |u_seq (φ j) x - u_seq (φ k) x| ≤
        |u_seq (φ j) x - u_seq (φ j) (qpt m)| + |u_seq (φ j) (qpt m) - a| +
        |u_seq (φ k) (qpt m) - a| + |u_seq (φ k) x - u_seq (φ k) (qpt m)| := by
      have heq : u_seq (φ j) x - u_seq (φ k) x =
          (u_seq (φ j) x - u_seq (φ j) (qpt m)) + (u_seq (φ j) (qpt m) - a) -
          (u_seq (φ k) (qpt m) - a) - (u_seq (φ k) x - u_seq (φ k) (qpt m)) := by ring
      rw [heq]
      linarith [abs_sub ((u_seq (φ j) x - u_seq (φ j) (qpt m)) + (u_seq (φ j) (qpt m) - a) - (u_seq (φ k) (qpt m) - a))
        (u_seq (φ k) x - u_seq (φ k) (qpt m)),
        abs_sub ((u_seq (φ j) x - u_seq (φ j) (qpt m)) + (u_seq (φ j) (qpt m) - a)) (u_seq (φ k) (qpt m) - a),
        abs_add_le (u_seq (φ j) x - u_seq (φ j) (qpt m)) (u_seq (φ j) (qpt m) - a)]
    linarith
  have hf_lim_ex := hcauchy_of f_seq hf (fun m => (hφ_lim_q m).1)
  have hg_lim_ex := hcauchy_of g_seq hg (fun m => (hφ_lim_q m).2)
  let f_lim : (Fin d → ℝ) → ℝ := fun x => (hf_lim_ex x).choose
  let g_lim : (Fin d → ℝ) → ℝ := fun x => (hg_lim_ex x).choose
  have hlim_good : ∀ (u_seq : ℕ → (Fin d → ℝ) → ℝ) (u_lim : (Fin d → ℝ) → ℝ),
      (∀ k, IsGoodLip L M R (u_seq k)) →
      (∀ x, Tendsto (fun k => u_seq (φ k) x) atTop (𝓝 (u_lim x))) →
      IsGoodLip L M R u_lim := fun u_seq u_lim hu hlim => by
    have hnn : ∀ x, 0 ≤ u_lim x := fun x => ge_of_tendsto (hlim x) (Eventually.of_forall fun k => (hu (φ k)).nonneg x)
    have hle : ∀ x, u_lim x ≤ M := fun x => le_of_tendsto (hlim x) (Eventually.of_forall fun k => (hu (φ k)).le_bound x)
    have hsupp : ∀ x, R < euclidNorm x → u_lim x = 0 := fun x hx =>
      tendsto_nhds_unique (hlim x) (by simp_rw [(hu _).supp x hx]; exact tendsto_const_nhds)
    have hlip : ∀ x y, |u_lim x - u_lim y| ≤ L * euclidNorm (x - y) := fun x y =>
      le_of_tendsto ((hlim x).sub (hlim y)).abs (Eventually.of_forall fun k => (hu (φ k)).lip x y)
    exact {
      meas := (continuous_of_euclidLip hL hlip).measurable
      nonneg := hnn, le_bound := hle, supp := hsupp, lip := hlip }
  exact ⟨φ, f_lim, g_lim, hφ_mono,
    hlim_good f_seq f_lim hf (fun x => (hf_lim_ex x).choose_spec),
    hlim_good g_seq g_lim hg (fun x => (hg_lim_ex x).choose_spec),
    fun x => (hf_lim_ex x).choose_spec, fun x => (hg_lim_ex x).choose_spec⟩

/-- **Main Radial Reduction Theorem for Bounded Compactly Supported Lipschitz Functions
(`exists_radial_from_goodLip`):**
Given `d ≥ 1`, `α > 1`, and `IsGoodLip L M R` functions `f₀, g₀ : (Fin d → ℝ) → ℝ`, there exist
`IsGoodLip L M R` **radially symmetric nonincreasing** functions `f_rad, g_rad` with the exact same
`L¹` and `L^α` integrals and `∫ (f₀ * g₀)^α ≤ ∫ (f_rad * g_rad)^α`. -/
theorem exists_radial_from_goodLip {d : ℕ} (hd : 1 ≤ d) {L M R α : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hR : 0 < R) (hα : 1 < α)
    {f₀ g₀ : (Fin d → ℝ) → ℝ} (hf₀ : IsGoodLip L M R f₀) (hg₀ : IsGoodLip L M R g₀) :
    ∃ f_rad g_rad : (Fin d → ℝ) → ℝ,
      IsGoodLip L M R f_rad ∧ IsGoodLip L M R g_rad ∧
      IsRadialNoninc f_rad ∧ IsRadialNoninc g_rad ∧
      (∫ x, f_rad x) = (∫ x, f₀ x) ∧ (∫ x, g_rad x) = (∫ x, g₀ x) ∧
      (∫ x, (f_rad x) ^ α) = (∫ x, (f₀ x) ^ α) ∧ (∫ x, (g_rad x) ^ α) = (∫ x, (g₀ x) ^ α) ∧
      (∫ z, (∫ y, f₀ y * g₀ (z - y)) ^ α) ≤ (∫ z, (∫ y, f_rad y * g_rad (z - y)) ^ α) := by
  -- Reduce to `d = n + 1`!
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  -- Define the admissible class `Adm (f, g)`:
  let Adm : ((Fin (n + 1) → ℝ) → ℝ) → ((Fin (n + 1) → ℝ) → ℝ) → Prop := fun f g =>
    IsGoodLip L M R f ∧ IsGoodLip L M R g ∧
    (∫ x, f x) = (∫ x, f₀ x) ∧ (∫ x, g x) = (∫ x, g₀ x) ∧
    (∫ x, (f x) ^ α) = (∫ x, (f₀ x) ^ α) ∧ (∫ x, (g x) ^ α) = (∫ x, (g₀ x) ^ α) ∧
    (∫ z, (∫ y, f₀ y * g₀ (z - y)) ^ α) ≤ (∫ z, (∫ y, f y * g (z - y)) ^ α)
  have hAdm0 : Adm f₀ g₀ := ⟨hf₀, hg₀, rfl, rfl, rfl, rfl, le_rfl⟩
  -- Upper bound on `gaussWeight f + gaussWeight g` for `(f, g) ∈ Adm`:
  let cube : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun _ => Icc (-R) R
  have hcube_m : MeasurableSet cube := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcube_fin : volume cube < ⊤ := by
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  let Jset : Set ℝ := { v : ℝ | ∃ f g, Adm f g ∧ v = gaussWeight f + gaussWeight g }
  have hJ_ne : Jset.Nonempty := ⟨gaussWeight f₀ + gaussWeight g₀, f₀, g₀, hAdm0, rfl⟩
  have hJ_bdd : BddAbove Jset := by
    refine ⟨2 * (M * (volume cube).toReal), ?_⟩
    rintro _ ⟨f, g, hfg, rfl⟩
    have hgw_le : ∀ (u : (Fin (n + 1) → ℝ) → ℝ), IsBddSupp M R u → gaussWeight u ≤ M * (volume cube).toReal := fun u hu => by
      have hle : gaussWeight u ≤ ∫ x : Fin (n + 1) → ℝ, M * cube.indicator (fun _ => (1 : ℝ)) x := by
        refine integral_mono (integrable_gaussWeight_of_bddSupp hM hR.le hu)
          (((integrableOn_const (C := (1 : ℝ)) (s := cube) (hs := hcube_fin.ne)).integrable_indicator hcube_m).const_mul M)
          fun x => ?_
        by_cases hx : x ∈ cube
        · rw [Set.indicator_of_mem hx, mul_one]
          have hexp : Real.exp (-euclidNormSq x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [euclidNormSq_nonneg x])
          calc u x * Real.exp (-euclidNormSq x) ≤ u x * 1 := mul_le_mul_of_nonneg_left hexp (hu.nonneg x)
            _ = u x := mul_one _
            _ ≤ M := hu.le_bound x
        · rw [Set.indicator_of_notMem hx, mul_zero]
          have hu0 : u x = 0 := hu.supp x (by
            rw [Set.mem_univ_pi] at hx; push Not at hx; obtain ⟨i, hi⟩ := hx
            have habs : R < |x i| := by
              rw [Set.mem_Icc] at hi; push Not at hi
              by_cases h1 : -R ≤ x i
              · exact lt_of_lt_of_le (hi h1) (le_abs_self _)
              · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
            have hle : |x i| ≤ euclidNorm x := by
              unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
              unfold euclidNormSq; exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
            linarith)
          rw [hu0, zero_mul]
      rw [integral_const_mul, integral_indicator hcube_m, setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hle
      exact hle
    linarith [hgw_le f hfg.1.toIsBddSupp, hgw_le g hfg.2.1.toIsBddSupp]
  set Jstar := sSup Jset
  -- Pick a maximizing sequence `(f_k, g_k) ∈ Adm` with `Jstar - 1 / (k + 1) < gaussWeight f_k + gaussWeight g_k`!
  have hmax_seq : ∀ k : ℕ, ∃ f g, Adm f g ∧ Jstar - 1 / ((k : ℝ) + 1) < gaussWeight f + gaussWeight g := fun k => by
    have hlt : Jstar - 1 / ((k : ℝ) + 1) < Jstar := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨v, ⟨f, g, hfg, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hJ_ne hlt
    exact ⟨f, g, hfg, hv⟩
  let f_seq : ℕ → (Fin (n + 1) → ℝ) → ℝ := fun k => (hmax_seq k).choose
  let g_seq : ℕ → (Fin (n + 1) → ℝ) → ℝ := fun k => (hmax_seq k).choose_spec.choose
  have hAdm_seq : ∀ k, Adm (f_seq k) (g_seq k) := fun k => (hmax_seq k).choose_spec.choose_spec.1
  have hJ_seq : ∀ k : ℕ, Jstar - 1 / ((k : ℝ) + 1) < gaussWeight (f_seq k) + gaussWeight (g_seq k) :=
    fun k => (hmax_seq k).choose_spec.choose_spec.2
  -- Extract a pointwise-convergent subsequence `(f_rad, g_rad)`!
  obtain ⟨φ, f_rad, g_rad, hφ_mono, hf_rad, hg_rad, hf_tend, hg_tend⟩ :=
    exists_subseq_goodLip_pair hL hM hR.le f_seq g_seq (fun k => (hAdm_seq k).1) (fun k => (hAdm_seq k).2.1)
  -- Pass ALL integrals to the limit via dominated convergence (`tendsto_integral_of_dominated_convergence`)!
  have hbound_cube : ∀ (u : (Fin (n + 1) → ℝ) → ℝ), IsBddSupp M R u →
      ∀ x, ‖u x‖ ≤ M * cube.indicator (fun _ => (1 : ℝ)) x := fun u hu x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu.nonneg x)]
    by_cases hx : x ∈ cube
    · rw [Set.indicator_of_mem hx, mul_one]; exact hu.le_bound x
    · rw [Set.indicator_of_notMem hx, mul_zero]
      rw [hu.supp x (by
        rw [Set.mem_univ_pi] at hx; push Not at hx; obtain ⟨i, hi⟩ := hx
        have habs : R < |x i| := by
          rw [Set.mem_Icc] at hi; push Not at hi
          by_cases h1 : -R ≤ x i
          · exact lt_of_lt_of_le (hi h1) (le_abs_self _)
          · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
        have hle : |x i| ≤ euclidNorm x := by
          unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
          unfold euclidNormSq; exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
        linarith)]
  have hcube_int : Integrable (fun x : Fin (n + 1) → ℝ => M * cube.indicator (fun _ => (1 : ℝ)) x) volume :=
    ((integrableOn_const (C := (1 : ℝ)) (s := cube) (hs := hcube_fin.ne)).integrable_indicator hcube_m).const_mul M
  have hlim_int1 : ∀ (u_seq : ℕ → (Fin (n + 1) → ℝ) → ℝ) (u_lim : (Fin (n + 1) → ℝ) → ℝ),
      (∀ k, IsBddSupp M R (u_seq k)) → (∀ x, Tendsto (fun k => u_seq (φ k) x) atTop (𝓝 (u_lim x))) →
      Tendsto (fun k => ∫ x, u_seq (φ k) x) atTop (𝓝 (∫ x, u_lim x)) := fun u_seq u_lim hu htend =>
    tendsto_integral_of_dominated_convergence (fun x => M * cube.indicator (fun _ => (1 : ℝ)) x)
      (fun k => (hu (φ k)).meas.aestronglyMeasurable) hcube_int
      (fun k => Eventually.of_forall fun x => hbound_cube (u_seq (φ k)) (hu (φ k)) x) (Eventually.of_forall htend)
  have hlim_intα : ∀ (u_seq : ℕ → (Fin (n + 1) → ℝ) → ℝ) (u_lim : (Fin (n + 1) → ℝ) → ℝ),
      (∀ k, IsBddSupp M R (u_seq k)) → (∀ x, Tendsto (fun k => u_seq (φ k) x) atTop (𝓝 (u_lim x))) →
      Tendsto (fun k => ∫ x, (u_seq (φ k) x) ^ α) atTop (𝓝 (∫ x, (u_lim x) ^ α)) := fun u_seq u_lim hu htend =>
    tendsto_integral_of_dominated_convergence (fun x => M ^ α * cube.indicator (fun _ => (1 : ℝ)) x)
      (fun k => ((hu (φ k)).meas.pow_const α).aestronglyMeasurable)
      (((integrableOn_const (C := (1 : ℝ)) (s := cube) (hs := hcube_fin.ne)).integrable_indicator hcube_m).const_mul (M ^ α))
      (fun k => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ((hu (φ k)).nonneg x) α)]
        by_cases hx : x ∈ cube
        · rw [Set.indicator_of_mem hx, mul_one]
          exact Real.rpow_le_rpow ((hu (φ k)).nonneg x) ((hu (φ k)).le_bound x) (by linarith)
        · rw [Set.indicator_of_notMem hx, mul_zero]
          have h0 : u_seq (φ k) x = 0 := (hu (φ k)).supp x (by
            rw [Set.mem_univ_pi] at hx; push Not at hx; obtain ⟨i, hi⟩ := hx
            have habs : R < |x i| := by
              rw [Set.mem_Icc] at hi; push Not at hi
              by_cases h1 : -R ≤ x i
              · exact lt_of_lt_of_le (hi h1) (le_abs_self _)
              · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
            have hle : |x i| ≤ euclidNorm x := by
              unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
              unfold euclidNormSq; exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
            linarith)
          rw [h0, Real.zero_rpow (by linarith)])
      (Eventually.of_forall fun x => (htend x).rpow_const (Or.inr (by linarith)))
  have hlim_gw : ∀ (u_seq : ℕ → (Fin (n + 1) → ℝ) → ℝ) (u_lim : (Fin (n + 1) → ℝ) → ℝ),
      (∀ k, IsBddSupp M R (u_seq k)) → (∀ x, Tendsto (fun k => u_seq (φ k) x) atTop (𝓝 (u_lim x))) →
      Tendsto (fun k => gaussWeight (u_seq (φ k))) atTop (𝓝 (gaussWeight u_lim)) := fun u_seq u_lim hu htend =>
    tendsto_integral_of_dominated_convergence (fun x => M * cube.indicator (fun _ => (1 : ℝ)) x)
      (fun k => ((hu (φ k)).meas.mul (by unfold euclidNormSq; fun_prop : Continuous fun x : Fin (n + 1) → ℝ => Real.exp (-euclidNormSq x)).measurable).aestronglyMeasurable)
      hcube_int
      (fun k => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ((hu (φ k)).nonneg x) (Real.exp_pos _).le)]
        have hexp : Real.exp (-euclidNormSq x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [euclidNormSq_nonneg x])
        calc u_seq (φ k) x * Real.exp (-euclidNormSq x) ≤ u_seq (φ k) x * 1 :=
              mul_le_mul_of_nonneg_left hexp ((hu (φ k)).nonneg x)
          _ = ‖u_seq (φ k) x‖ := by rw [mul_one, Real.norm_eq_abs, abs_of_nonneg ((hu (φ k)).nonneg x)]
          _ ≤ M * cube.indicator (fun _ => (1 : ℝ)) x := hbound_cube (u_seq (φ k)) (hu (φ k)) x)
      (Eventually.of_forall fun x => (htend x).mul_const _)
  -- Pass `∫ (f_k * g_k)^α` to the limit via DCT!
  let cube2 : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun _ => Icc (-(2 * R)) (2 * R)
  have hcube2_m : MeasurableSet cube2 := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcube2_fin : volume cube2 < ⊤ := by
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hconv_pt : ∀ z : Fin (n + 1) → ℝ,
      Tendsto (fun k => ∫ y, f_seq (φ k) y * g_seq (φ k) (z - y)) atTop (𝓝 (∫ y, f_rad y * g_rad (z - y))) := fun z =>
    tendsto_integral_of_dominated_convergence (fun y => M ^ 2 * cube.indicator (fun _ => (1 : ℝ)) y)
      (fun k => ((hAdm_seq (φ k)).1.meas.mul ((hAdm_seq (φ k)).2.1.meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (((integrableOn_const (C := (1 : ℝ)) (s := cube) (hs := hcube_fin.ne)).integrable_indicator hcube_m).const_mul (M ^ 2))
      (fun k => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ((hAdm_seq (φ k)).1.nonneg y) ((hAdm_seq (φ k)).2.1.nonneg _))]
        have h1 := hbound_cube (f_seq (φ k)) (hAdm_seq (φ k)).1.toIsBddSupp y
        rw [Real.norm_eq_abs, abs_of_nonneg ((hAdm_seq (φ k)).1.nonneg y)] at h1
        have h2 := (hAdm_seq (φ k)).2.1.le_bound (z - y)
        calc f_seq (φ k) y * g_seq (φ k) (z - y) ≤ (M * cube.indicator (fun _ => (1 : ℝ)) y) * M :=
              mul_le_mul h1 h2 ((hAdm_seq (φ k)).2.1.nonneg _) (mul_nonneg hM (Set.indicator_nonneg (fun _ _ => zero_le_one) y))
          _ = M ^ 2 * cube.indicator (fun _ => (1 : ℝ)) y := by ring)
      (Eventually.of_forall fun y => (hf_tend y).mul (hg_tend (z - y)))
  have hconv_int_lim : Tendsto (fun k => ∫ z, (∫ y, f_seq (φ k) y * g_seq (φ k) (z - y)) ^ α) atTop
      (𝓝 (∫ z, (∫ y, f_rad y * g_rad (z - y)) ^ α)) := by
    set B := M ^ 2 * (volume cube).toReal
    have hB_nn : 0 ≤ B := by positivity
    refine tendsto_integral_of_dominated_convergence (fun z => B ^ α * cube2.indicator (fun _ => (1 : ℝ)) z)
      (fun k => (((((hAdm_seq (φ k)).1.meas.comp measurable_snd).mul
        ((hAdm_seq (φ k)).2.1.meas.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right).measurable.pow_const α).aestronglyMeasurable)
      (((integrableOn_const (C := (1 : ℝ)) (s := cube2) (hs := hcube2_fin.ne)).integrable_indicator hcube2_m).const_mul (B ^ α))
      (fun k => Eventually.of_forall fun z => by
        have hnn : 0 ≤ ∫ y, f_seq (φ k) y * g_seq (φ k) (z - y) :=
          integral_nonneg fun y => mul_nonneg ((hAdm_seq (φ k)).1.nonneg y) ((hAdm_seq (φ k)).2.1.nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn α)]
        by_cases hz : z ∈ cube2
        · rw [Set.indicator_of_mem hz, mul_one]
          refine Real.rpow_le_rpow hnn ?_ (by linarith)
          have hle : (∫ y, f_seq (φ k) y * g_seq (φ k) (z - y)) ≤
              ∫ y, M ^ 2 * cube.indicator (fun _ => (1 : ℝ)) y :=
            integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg ((hAdm_seq (φ k)).1.nonneg y) ((hAdm_seq (φ k)).2.1.nonneg _))
              (((integrableOn_const (C := (1 : ℝ)) (s := cube) (hs := hcube_fin.ne)).integrable_indicator hcube_m).const_mul (M ^ 2))
              (Eventually.of_forall fun y => by
                have h1 := hbound_cube (f_seq (φ k)) (hAdm_seq (φ k)).1.toIsBddSupp y
                rw [Real.norm_eq_abs, abs_of_nonneg ((hAdm_seq (φ k)).1.nonneg y)] at h1
                calc f_seq (φ k) y * g_seq (φ k) (z - y) ≤ (M * cube.indicator (fun _ => (1 : ℝ)) y) * M :=
                      mul_le_mul h1 ((hAdm_seq (φ k)).2.1.le_bound _) ((hAdm_seq (φ k)).2.1.nonneg _)
                        (mul_nonneg hM (Set.indicator_nonneg (fun _ _ => zero_le_one) y))
                  _ = M ^ 2 * cube.indicator (fun _ => (1 : ℝ)) y := by ring)
          rw [integral_const_mul, integral_indicator hcube_m, setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hle
          exact hle
        · rw [Set.indicator_of_notMem hz, mul_zero]
          have hz_gt : 2 * R < euclidNorm z := by
            rw [Set.mem_univ_pi] at hz; push Not at hz; obtain ⟨i, hi⟩ := hz
            have habs : 2 * R < |z i| := by
              rw [Set.mem_Icc] at hi; push Not at hi
              by_cases h1 : -(2 * R) ≤ z i
              · exact lt_of_lt_of_le (hi h1) (le_abs_self _)
              · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
            have hle : |z i| ≤ euclidNorm z := by
              unfold euclidNorm; rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
              unfold euclidNormSq; exact Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
            linarith
          have h0 : (∫ y, f_seq (φ k) y * g_seq (φ k) (z - y)) = 0 := by
            have hz0 : ∀ y, f_seq (φ k) y * g_seq (φ k) (z - y) = 0 := fun y => by
              by_cases hy : R < euclidNorm y
              · rw [(hAdm_seq (φ k)).1.supp y hy, zero_mul]
              · push Not at hy
                have hzy : R < euclidNorm (z - y) := by
                  have htri := euclidNorm_add_le (z - y) y
                  rw [sub_add_cancel] at htri; linarith
                rw [(hAdm_seq (φ k)).2.1.supp (z - y) hzy, mul_zero]
            simp [hz0]
          rw [h0, Real.zero_rpow (by linarith)])
      (Eventually.of_forall fun z => (hconv_pt z).rpow_const (Or.inr (by linarith)))
  -- Deduce `Adm f_rad g_rad` and `gaussWeight f_rad + gaussWeight g_rad = Jstar`!
  have hf_int1 : (∫ x, f_rad x) = ∫ x, f₀ x :=
    tendsto_nhds_unique (hlim_int1 f_seq f_rad (fun k => (hAdm_seq k).1.toIsBddSupp) hf_tend)
      (by simp_rw [(hAdm_seq _).2.2.1]; exact tendsto_const_nhds)
  have hg_int1 : (∫ x, g_rad x) = ∫ x, g₀ x :=
    tendsto_nhds_unique (hlim_int1 g_seq g_rad (fun k => (hAdm_seq k).2.1.toIsBddSupp) hg_tend)
      (by simp_rw [(hAdm_seq _).2.2.2.1]; exact tendsto_const_nhds)
  have hf_intα : (∫ x, (f_rad x) ^ α) = ∫ x, (f₀ x) ^ α :=
    tendsto_nhds_unique (hlim_intα f_seq f_rad (fun k => (hAdm_seq k).1.toIsBddSupp) hf_tend)
      (by simp_rw [(hAdm_seq _).2.2.2.2.1]; exact tendsto_const_nhds)
  have hg_intα : (∫ x, (g_rad x) ^ α) = ∫ x, (g₀ x) ^ α :=
    tendsto_nhds_unique (hlim_intα g_seq g_rad (fun k => (hAdm_seq k).2.1.toIsBddSupp) hg_tend)
      (by simp_rw [(hAdm_seq _).2.2.2.2.2.1]; exact tendsto_const_nhds)
  have hconv_ge : (∫ z, (∫ y, f₀ y * g₀ (z - y)) ^ α) ≤ ∫ z, (∫ y, f_rad y * g_rad (z - y)) ^ α :=
    ge_of_tendsto hconv_int_lim (Eventually.of_forall fun k => (hAdm_seq (φ k)).2.2.2.2.2.2)
  have hAdm_rad : Adm f_rad g_rad := ⟨hf_rad, hg_rad, hf_int1, hg_int1, hf_intα, hg_intα, hconv_ge⟩
  have hJ_max : gaussWeight f_rad + gaussWeight g_rad = Jstar := by
    refine le_antisymm (le_csSup hJ_bdd ⟨f_rad, g_rad, hAdm_rad, rfl⟩) ?_
    have htend_J : Tendsto (fun k => gaussWeight (f_seq (φ k)) + gaussWeight (g_seq (φ k))) atTop
        (𝓝 (gaussWeight f_rad + gaussWeight g_rad)) :=
      (hlim_gw f_seq f_rad (fun k => (hAdm_seq k).1.toIsBddSupp) hf_tend).add
        (hlim_gw g_seq g_rad (fun k => (hAdm_seq k).2.1.toIsBddSupp) hg_tend)
    have hlow_tend : Tendsto (fun k : ℕ => Jstar - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 Jstar) := by
      have h0 : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
      simpa using tendsto_const_nhds.sub h0
    exact le_of_tendsto_of_tendsto hlow_tend htend_J (Eventually.of_forall fun k => (hJ_seq (φ k)).le)
  -- Helper: `steinerT T` preserves `Adm` and increases `gaussWeight`!
  have hsteinerT_adm : ∀ (T : (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) → ℝ)),
      MeasurePreserving T volume volume →
      (∀ z, euclidNorm (T z) = euclidNorm z) →
      (∀ z w, T (z - w) = T z - T w) →
      Adm (steinerT T f_rad) (steinerT T g_rad) ∧
      gaussWeight f_rad ≤ gaussWeight (steinerT T f_rad) ∧
      gaussWeight g_rad ≤ gaussWeight (steinerT T g_rad) := by
    intro T hT_mp hT_norm hT_sub
    have hT_symm_norm : ∀ z, euclidNorm (T.symm z) = euclidNorm z := fun z =>
      (by simpa using hT_norm (T.symm z) : euclidNorm z = euclidNorm (T.symm z)).symm
    have hT_symm_sub : ∀ z w, T.symm (z - w) = T.symm z - T.symm w := fun z w => by
      apply T.injective; rw [T.apply_symm_apply, hT_sub, T.apply_symm_apply, T.apply_symm_apply]
    have hcomp_good : ∀ (u : (Fin (n + 1) → ℝ) → ℝ), IsGoodLip L M R u → IsGoodLip L M R (u ∘ T.symm) := fun u hu => {
      meas := hu.meas.comp T.symm.measurable
      nonneg := fun z => hu.nonneg _
      le_bound := fun z => hu.le_bound _
      supp := fun z hz => hu.supp _ (by rwa [hT_symm_norm])
      lip := fun z w => by
        dsimp only [Function.comp_apply]
        calc |u (T.symm z) - u (T.symm w)| ≤ L * euclidNorm (T.symm z - T.symm w) := hu.lip _ _
          _ = L * euclidNorm (z - w) := by rw [← hT_symm_sub, hT_symm_norm] }
    have hcomp_back : ∀ (u : (Fin (n + 1) → ℝ) → ℝ), IsGoodLip L M R u → IsGoodLip L M R (u ∘ T) := fun u hu => {
      meas := hu.meas.comp T.measurable
      nonneg := fun z => hu.nonneg _
      le_bound := fun z => hu.le_bound _
      supp := fun z hz => hu.supp _ (by rwa [hT_norm])
      lip := fun z w => by
        dsimp only [Function.comp_apply]
        calc |u (T z) - u (T w)| ≤ L * euclidNorm (T z - T w) := hu.lip _ _
          _ = L * euclidNorm (z - w) := by rw [← hT_sub, hT_norm] }
    have hfT_s := steiner0_goodLip hL hM hR.le (hcomp_good f_rad hf_rad)
    have hgT_s := steiner0_goodLip hL hM hR.le (hcomp_good g_rad hg_rad)
    have hfT := hcomp_back _ hfT_s
    have hgT := hcomp_back _ hgT_s
    have hint_p : ∀ (u : (Fin (n + 1) → ℝ) → ℝ) (p : ℝ), 0 < p → IsGoodLip L M R u →
        (∫ x, (steinerT T u x) ^ p) = ∫ x, (u x) ^ p := fun u p hp hu => by
      dsimp only [steinerT]
      rw [hT_mp.integral_comp' (g := fun z => (steiner0 (u ∘ T.symm) z) ^ p),
        steiner0_integral_rpow hM hR.le hp (hcomp_good u hu).toIsBddSupp]
      exact hT_mp.symm.integral_comp' (g := fun z => (u z) ^ p)
    have hgw_eq : ∀ (u : (Fin (n + 1) → ℝ) → ℝ), gaussWeight (u ∘ T.symm) = gaussWeight u := fun u => by
      unfold gaussWeight
      have hsq : ∀ z, euclidNormSq (T.symm z) = euclidNormSq z := fun z => by
        have := congrArg (· ^ 2) (hT_symm_norm z)
        rwa [euclidNorm, euclidNorm, Real.sq_sqrt (euclidNormSq_nonneg _), Real.sq_sqrt (euclidNormSq_nonneg _)] at this
      have heq : (fun z => (u ∘ T.symm) z * Real.exp (-euclidNormSq z)) =
          fun z => u (T.symm z) * Real.exp (-euclidNormSq (T.symm z)) := by
        funext z; simp [Function.comp_apply, hsq z]
      rw [heq]
      exact hT_mp.symm.integral_comp' (g := fun x => u x * Real.exp (-euclidNormSq x))
    have hgw_back : ∀ (u : (Fin (n + 1) → ℝ) → ℝ), gaussWeight (u ∘ T) = gaussWeight u := fun u => by
      unfold gaussWeight
      have hsq : ∀ z, euclidNormSq (T z) = euclidNormSq z := fun z => by
        have := congrArg (· ^ 2) (hT_norm z)
        rwa [euclidNorm, euclidNorm, Real.sq_sqrt (euclidNormSq_nonneg _), Real.sq_sqrt (euclidNormSq_nonneg _)] at this
      have heq : (fun z => (u ∘ T) z * Real.exp (-euclidNormSq z)) =
          fun z => u (T z) * Real.exp (-euclidNormSq (T z)) := by
        funext z; simp [Function.comp_apply, hsq z]
      rw [heq]
      exact hT_mp.integral_comp' (g := fun x => u x * Real.exp (-euclidNormSq x))
    have hconv_T : (∫ z, (∫ y, f_rad y * g_rad (z - y)) ^ α) ≤
        ∫ z, (∫ y, steinerT T f_rad y * steinerT T g_rad (z - y)) ^ α := by
      have hconv_eq1 : (∫ z, (∫ y, (f_rad ∘ T.symm) y * (g_rad ∘ T.symm) (z - y)) ^ α) =
          ∫ z, (∫ y, f_rad y * g_rad (z - y)) ^ α := by
        have hinner : ∀ z, (∫ y, (f_rad ∘ T.symm) y * (g_rad ∘ T.symm) (z - y)) =
            ∫ y, f_rad y * g_rad (T.symm z - y) := fun z => by
          have heq : (fun y => (f_rad ∘ T.symm) y * (g_rad ∘ T.symm) (z - y)) =
              fun y => f_rad (T.symm y) * g_rad (T.symm z - T.symm y) := by
            funext y; simp [Function.comp_apply, hT_symm_sub]
          rw [heq]
          exact hT_mp.symm.integral_comp' (g := fun w => f_rad w * g_rad (T.symm z - w))
        simp_rw [hinner]
        exact hT_mp.symm.integral_comp' (g := fun w => (∫ y, f_rad y * g_rad (w - y)) ^ α)
      have hconv_eq2 : (∫ z, (∫ y, steinerT T f_rad y * steinerT T g_rad (z - y)) ^ α) =
          ∫ z, (∫ y, steiner0 (f_rad ∘ T.symm) y * steiner0 (g_rad ∘ T.symm) (z - y)) ^ α := by
        have hinner : ∀ z, (∫ y, steinerT T f_rad y * steinerT T g_rad (z - y)) =
            ∫ y, steiner0 (f_rad ∘ T.symm) y * steiner0 (g_rad ∘ T.symm) (T z - y) := fun z => by
          have heq : (fun y => steinerT T f_rad y * steinerT T g_rad (z - y)) =
              fun y => steiner0 (f_rad ∘ T.symm) (T y) * steiner0 (g_rad ∘ T.symm) (T z - T y) := by
            funext y; simp [steinerT, Function.comp_apply, hT_sub]
          rw [heq]
          exact hT_mp.integral_comp' (g := fun w => steiner0 (f_rad ∘ T.symm) w * steiner0 (g_rad ∘ T.symm) (T z - w))
        simp_rw [hinner]
        exact hT_mp.integral_comp' (g := fun w => (∫ y, steiner0 (f_rad ∘ T.symm) y * steiner0 (g_rad ∘ T.symm) (w - y)) ^ α)
      rw [← hconv_eq1, hconv_eq2]
      exact steiner0_conv_rpow_le hM hR hα (hcomp_good f_rad hf_rad).toIsBddSupp (hcomp_good g_rad hg_rad).toIsBddSupp
    have hf1 : (∫ x, steinerT T f_rad x) = ∫ x, f₀ x := by
      have h1 := hint_p f_rad 1 zero_lt_one hf_rad
      simp only [Real.rpow_one] at h1
      exact h1.trans hf_int1
    have hg1 : (∫ x, steinerT T g_rad x) = ∫ x, g₀ x := by
      have h1 := hint_p g_rad 1 zero_lt_one hg_rad
      simp only [Real.rpow_one] at h1
      exact h1.trans hg_int1
    refine ⟨⟨hfT, hgT, hf1, hg1, (hint_p f_rad α (by linarith) hf_rad).trans hf_intα,
      (hint_p g_rad α (by linarith) hg_rad).trans hg_intα, hconv_ge.trans hconv_T⟩, ?_, ?_⟩
    · change gaussWeight f_rad ≤ gaussWeight (steiner0 (f_rad ∘ T.symm) ∘ T)
      rw [hgw_back, ← hgw_eq f_rad]
      exact (steiner0_gauss_ge_and_strict hM hR (hcomp_good f_rad hf_rad).toIsBddSupp).1
    · change gaussWeight g_rad ≤ gaussWeight (steiner0 (g_rad ∘ T.symm) ∘ T)
      rw [hgw_back, ← hgw_eq g_rad]
      exact (steiner0_gauss_ge_and_strict hM hR (hcomp_good g_rad hg_rad).toIsBddSupp).1
  -- Finally, prove `IsRadialNoninc f_rad` and `IsRadialNoninc g_rad` by contradiction!
  have hrad_of_max : ∀ (u : (Fin (n + 1) → ℝ) → ℝ), IsGoodLip L M R u →
      (∀ (T : (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) → ℝ)),
        MeasurePreserving T volume volume →
        (∀ z, euclidNorm (T z) = euclidNorm z) →
        (∀ z w, T (z - w) = T z - T w) →
        gaussWeight (steinerT T u) ≤ gaussWeight u) →
      IsRadialNoninc u := by
    intro u hu hmax x y hxy
    by_contra hlt; push Not at hlt
    -- `y ≠ 0` (since if `y = 0`, `euclidNorm x ≤ 0 ⇒ x = 0 = y ⇒ u x = u y`).
    have hy_pos : 0 < euclidNorm y := by
      by_contra h0; push Not at h0
      have hy0 : euclidNorm y = 0 := le_antisymm h0 (euclidNorm_nonneg y)
      have hx0 : euclidNorm x = 0 := le_antisymm (hxy.trans hy0.le) (euclidNorm_nonneg x)
      have hxy_eq : x = y := by
        funext i
        have hxi : x i = 0 := by
          have h1 : euclidNormSq x = 0 := by
            have := congrArg (· ^ 2) hx0; rwa [euclidNorm, Real.sq_sqrt (euclidNormSq_nonneg _), zero_pow (by norm_num)] at this
          have h2 : (x i) ^ 2 ≤ 0 := h1 ▸ Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
          exact sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))
        have hyi : y i = 0 := by
          have h1 : euclidNormSq y = 0 := by
            have := congrArg (· ^ 2) hy0; rwa [euclidNorm, Real.sq_sqrt (euclidNormSq_nonneg _), zero_pow (by norm_num)] at this
          have h2 : (y i) ^ 2 ≤ 0 := h1 ▸ Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
          exact sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))
        rw [hxi, hyi]
      rw [hxy_eq] at hlt; exact lt_irrefl _ hlt
    -- Perturb `y` slightly outward to `y' = (1 + ε) • y` so `euclidNorm x < euclidNorm y'` and `u x < u y'`!
    have hcont_u : Continuous u := hu.continuous hL
    have hscale_cont : Continuous fun t : ℝ => u (t • y) := hcont_u.comp (continuous_id.smul continuous_const)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hscale_cont.continuousAt (x := 1))
      ((u y - u x) / 2) (by linarith)
    set t0 := 1 + δ / 2
    set y' : Fin (n + 1) → ℝ := t0 • y
    have hy'_lt : u x < u y' := by
      have hd : dist t0 1 < δ := by
        rw [Real.dist_eq]; dsimp only [t0]; rw [add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]; linarith
      have h1 := hδ hd
      rw [one_smul, Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
    have hnorm_y' : euclidNorm y' = t0 * euclidNorm y := by
      unfold euclidNorm euclidNormSq y'
      have hsq : (∑ i : Fin (n + 1), (t0 * y i) ^ 2) = t0 ^ 2 * ∑ i : Fin (n + 1), (y i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hsq, Real.sqrt_mul (sq_nonneg t0), Real.sqrt_sq (by dsimp only [t0]; linarith)]
    have hstrict_norm : euclidNorm x < euclidNorm y' := by
      rw [hnorm_y']; dsimp only [t0]; nlinarith
    -- Map `y' - x` to `e₀` via `exists_measurePreserving_norm_to_axis`!
    obtain ⟨T, hT_mp, hT_norm, hT_sub, hT_axis⟩ := exists_measurePreserving_norm_to_axis (Nat.succ_pos n) (y' - x)
    have hT_succ : ∀ k : Fin n, (T x) k.succ = (T y') k.succ := fun k => by
      have hdiff : (T y' - T x) k.succ = 0 := by
        rw [← hT_sub, hT_axis]; simp
      simp only [Pi.sub_apply] at hdiff; linarith
    have hT_abs : |(T x) 0| < |(T y') 0| := by
      have hsq_lt : euclidNormSq (T x) < euclidNormSq (T y') := by
        have h1 : (euclidNorm (T x)) ^ 2 < (euclidNorm (T y')) ^ 2 := by
          rw [hT_norm, hT_norm]; exact pow_lt_pow_left₀ hstrict_norm (euclidNorm_nonneg _) (by norm_num)
        rwa [euclidNorm, euclidNorm, Real.sq_sqrt (euclidNormSq_nonneg _), Real.sq_sqrt (euclidNormSq_nonneg _)] at h1
      rw [euclidNormSq_split (T x), euclidNormSq_split (T y')] at hsq_lt
      have htail_eq : euclidNormSq (fun k : Fin n => (T x) k.succ) = euclidNormSq (fun k : Fin n => (T y') k.succ) := by
        unfold euclidNormSq; refine Finset.sum_congr rfl fun k _ => by dsimp only; rw [hT_succ k]
      rw [htail_eq] at hsq_lt
      have h0 : |(T x) 0| ^ 2 < |(T y') 0| ^ 2 := by
        rw [sq_abs, sq_abs]; linarith
      nlinarith [abs_nonneg ((T x) 0), abs_nonneg ((T y') 0)]
    have hT_symm_norm : ∀ z, euclidNorm (T.symm z) = euclidNorm z := fun z =>
      (by simpa using hT_norm (T.symm z) : euclidNorm z = euclidNorm (T.symm z)).symm
    have hT_symm_sub : ∀ z w, T.symm (z - w) = T.symm z - T.symm w := fun z w => by
      apply T.injective; rw [T.apply_symm_apply, hT_sub, T.apply_symm_apply, T.apply_symm_apply]
    have huT_good : IsGoodLip L M R (u ∘ T.symm) := {
      meas := hu.meas.comp T.symm.measurable
      nonneg := fun z => hu.nonneg _
      le_bound := fun z => hu.le_bound _
      supp := fun z hz => hu.supp _ (by rwa [hT_symm_norm])
      lip := fun z w => by
        dsimp only [Function.comp_apply]
        calc |u (T.symm z) - u (T.symm w)| ≤ L * euclidNorm (T.symm z - T.symm w) := hu.lip _ _
          _ = L * euclidNorm (z - w) := by rw [← hT_symm_sub, hT_symm_norm] }
    have hstrict_gw := (steiner0_gauss_ge_and_strict hM hR huT_good.toIsBddSupp).2
      (huT_good.continuous hL) ⟨T x, T y', hT_succ, hT_abs, by simpa using hy'_lt⟩
    -- Rewrite `gaussWeight (u ∘ T.symm) = gaussWeight u` and `gaussWeight (steiner0 (u ∘ T.symm)) = gaussWeight (steinerT T u)`!
    have hgw1 : gaussWeight (u ∘ T.symm) = gaussWeight u := by
      unfold gaussWeight
      have hsq : ∀ z, euclidNormSq (T.symm z) = euclidNormSq z := fun z => by
        have := congrArg (· ^ 2) (hT_symm_norm z)
        rwa [euclidNorm, euclidNorm, Real.sq_sqrt (euclidNormSq_nonneg _), Real.sq_sqrt (euclidNormSq_nonneg _)] at this
      have heq : (fun z => (u ∘ T.symm) z * Real.exp (-euclidNormSq z)) =
          fun z => u (T.symm z) * Real.exp (-euclidNormSq (T.symm z)) := by
        funext z; simp [Function.comp_apply, hsq z]
      rw [heq]
      exact hT_mp.symm.integral_comp' (g := fun w => u w * Real.exp (-euclidNormSq w))
    have hgw2 : gaussWeight (steinerT T u) = gaussWeight (steiner0 (u ∘ T.symm)) := by
      unfold gaussWeight steinerT
      have hsq : ∀ z, euclidNormSq (T z) = euclidNormSq z := fun z => by
        have := congrArg (· ^ 2) (hT_norm z)
        rwa [euclidNorm, euclidNorm, Real.sq_sqrt (euclidNormSq_nonneg _), Real.sq_sqrt (euclidNormSq_nonneg _)] at this
      have heq : (fun z => steiner0 (u ∘ T.symm) (T z) * Real.exp (-euclidNormSq z)) =
          fun z => steiner0 (u ∘ T.symm) (T z) * Real.exp (-euclidNormSq (T z)) := by
        funext z; simp [hsq z]
      rw [heq]
      exact hT_mp.integral_comp' (g := fun w => steiner0 (u ∘ T.symm) w * Real.exp (-euclidNormSq w))
    have hle_max := hmax T hT_mp hT_norm hT_sub
    linarith
  have hf_isRad : IsRadialNoninc f_rad := hrad_of_max f_rad hf_rad fun T h1 h2 h3 => by
    obtain ⟨hadm, _, hge_g⟩ := hsteinerT_adm T h1 h2 h3
    have hsum_le : gaussWeight (steinerT T f_rad) + gaussWeight (steinerT T g_rad) ≤ Jstar :=
      le_csSup hJ_bdd ⟨steinerT T f_rad, steinerT T g_rad, hadm, rfl⟩
    linarith
  have hg_isRad : IsRadialNoninc g_rad := hrad_of_max g_rad hg_rad fun T h1 h2 h3 => by
    obtain ⟨hadm, hge_f, _⟩ := hsteinerT_adm T h1 h2 h3
    have hsum_le : gaussWeight (steinerT T f_rad) + gaussWeight (steinerT T g_rad) ≤ Jstar :=
      le_csSup hJ_bdd ⟨steinerT T f_rad, steinerT T g_rad, hadm, rfl⟩
    linarith
  exact ⟨f_rad, g_rad, hf_rad, hg_rad, hf_isRad, hg_isRad, hf_int1, hg_int1, hf_intα, hg_intα, hconv_ge⟩

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
