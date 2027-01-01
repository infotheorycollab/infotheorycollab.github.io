import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.Deriv
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.RankHessian
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Integration of the rank Taylor identity. Using a single primitive avoids
assuming that the remainder is integrable before its integral is known. -/
noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
open Real MeasureTheory Filter Topology Finset Classical

theorem rank_integral_identity (u u' d B : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu0 : u 0 = 0)
    (hb : ∀ x, 0 ≤ x → 0 ≤ u x ∧ u x ≤ 1)
    (hd : Continuous d) (hdi : IntegrableOn d (Set.Ioi 0))
    (hB : ∀ x, 0 < x → 0 ≤ B x)
    (ht : ∀ x, 0 < x → 1 - exp (-c * x ^ 2) = u x - x * u' x + c * x ^ 2 * d x - B x) :
    IntegrableOn (fun x => B x / x ^ 2) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi 0, d x) = (√(π * c) - u' 0) / c +
      (1 / c) * (∫ x in Set.Ioi 0, B x / x ^ 2) := by
  let g (x : ℝ) := exp (-c * x ^ 2)
  let j (x : ℝ) := 1 - g x - u x
  let G (x : ℝ) := dslope j 0 x - 2*c*(∫ t in (0:ℝ)..x, g t) +
    c*(∫ t in (0:ℝ)..x, d t)
  have hg : Continuous g := by unfold g; fun_prop
  have hj (x : ℝ) : HasDerivAt j (2*c*x*g x - u' x) x := by
    have e := (((hasDerivAt_pow 2 x).const_mul (-c)).exp.const_sub 1).sub (hu x)
    convert e using 1
    · unfold g; ring
  have hj0 : j 0 = 0 := by simp [j, g, hu0]
  have hprim {f : ℝ → ℝ} (h : Continuous f) (x : ℝ) :
      HasDerivAt (fun y => ∫ t in (0:ℝ)..y, f t) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have h0 : ContinuousWithinAt G (Set.Ici 0) 0 :=
    (((continuousAt_dslope_same.mpr (hj 0).differentiableAt).sub
      ((hprim hg 0).const_mul (2*c)).continuousAt).add
        ((hprim hd 0).const_mul c).continuousAt).continuousWithinAt
  have hjx : ∀ x, 0 < x → dslope j 0 x = j x / x := by
    intro x hx
    rw [dslope_of_ne _ hx.ne', slope_def_field, hj0, sub_zero, sub_zero]
  have hder : ∀ x ∈ Set.Ioi (0:ℝ), HasDerivAt G (B x / x ^ 2) x := by
    intro x hx
    have hx' : 0 < x := hx
    have hdx := ((hj x).div (hasDerivAt_id' x) hx'.ne').congr_of_eventuallyEq
      (show dslope j 0 =ᶠ[𝓝 x] (fun y => j y / y) from
        (lt_mem_nhds hx').mono fun y hy => hjx y hy)
    have h := (hdx.fun_sub ((hprim hg x).const_mul (2*c))).fun_add ((hprim hd x).const_mul c)
    convert h using 1
    · have he : j x = -x * u' x + c * x ^ 2 * d x - B x := by
        unfold j g; linarith [ht x hx']
      rw [he]
      field_simp
      ring
  have hpos : ∀ x ∈ Set.Ioi (0:ℝ), 0 ≤ B x / x ^ 2 :=
    fun x hx => div_nonneg (hB x hx) (sq_nonneg _)
  have hlim : Tendsto (dslope j 0) atTop (𝓝 0) := by
    have hbd : ∀ᶠ x in atTop, -1 ≤ j x ∧ j x ≤ 1 := by
      filter_upwards [eventually_ge_atTop 0] with x hx
      have h1 : g x ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hc.le) (sq_nonneg x))
      have h2 : 0 < g x := exp_pos _
      unfold j
      constructor <;> linarith [(hb x hx).1, (hb x hx).2]
    exact (tendsto_bdd_div_atTop_nhds_zero (hbd.mono fun _ h => h.1)
      (hbd.mono fun _ h => h.2) tendsto_id).congr'
        ((eventually_gt_atTop (0:ℝ)).mono fun x hx => (hjx x hx).symm)
  have hgl : Tendsto (fun x => ∫ t in (0:ℝ)..x, g t) atTop (𝓝 (√(π / c) / 2)) := by
    rw [← integral_gaussian_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi _ (integrable_exp_neg_mul_sq hc).integrableOn tendsto_id
  have hl := (hlim.sub (hgl.const_mul (2*c))).add
    ((intervalIntegral_tendsto_integral_Ioi _ hdi tendsto_id).const_mul c)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg h0 hder hpos hl, ?_⟩
  have H := integral_Ioi_of_hasDerivAt_of_nonneg h0 hder hpos hl
  have e : G 0 = -u' 0 := by simp [G, dslope_same, (hj 0).deriv]
  have eq : √(π * c) = c * √(π / c) := by
    calc
      _ = √(c ^ 2 * (π / c)) := by congr 1; field_simp
      _ = _ := by rw [sqrt_mul (sq_nonneg c), sqrt_sq hc.le]
  rw [H, e, eq]
  field_simp
  ring

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
local notation "Space" => Submodule F (Fin k → F)
local notation "Line" => ProjLine F k

def coordPlane (F : Type*) [Field F] {k : ℕ} (i : Fin k) : Submodule F (Fin k → F) :=
  LinearMap.ker (LinearMap.proj i : (Fin k → F) →ₗ[F] F)

omit [Fintype F] [DecidableEq F] in
lemma axis_le_plane (i j : Fin k) :
    (stdBasisLine F j).1 ≤ coordPlane F i ↔ j ≠ i := by
  change Submodule.span F {stdBasisVec F j} ≤ _ ↔ _
  rw [Submodule.span_singleton_le_iff_mem, coordPlane, LinearMap.mem_ker]
  by_cases h : j = i
  · subst j; simp [stdBasisVec]
  · simp [stdBasisVec, h, Ne.symm h]

omit [Fintype F] [DecidableEq F] in
lemma axis_inj : Function.Injective (stdBasisLine F (k := k)) := by
  intro i j h
  by_contra hn
  have he := (axis_le_plane (F := F) i j).mpr (Ne.symm hn)
  rw [← h, axis_le_plane] at he
  exact he rfl

def axes (F : Type*) [Field F] {k : ℕ} (s : Finset (Fin k)) :
    Submodule F (Fin k → F) := ⨆ i ∈ s, (stdBasisLine F i).1

omit [Fintype F] [DecidableEq F] in
lemma axes_le_plane (s : Finset (Fin k)) (i : Fin k) :
    axes F s ≤ coordPlane F i ↔ i ∉ s := by
  simp only [axes, iSup_le_iff, axis_le_plane]
  exact ⟨fun h hi => h i hi rfl, fun h j hj e => h (e ▸ hj)⟩

omit [Fintype F] [DecidableEq F] in
lemma rank_axes (s : Finset (Fin k)) : Module.finrank F (axes F s) = s.card := by
  induction s using Finset.induction_on with
  | empty =>
    have he : axes F (∅ : Finset (Fin k)) = ⊥ := bot_unique (by unfold axes; simp)
    rw [he, finrank_bot, card_empty]
  | @insert i s hi ih =>
    have he : axes F (insert i s) = axes F s ⊔ (stdBasisLine F i).1 := by
      unfold axes
      rw [Finset.iSup_insert, sup_comm]
    have hn : ¬ (stdBasisLine F i).1 ≤ axes F s := fun h =>
      (axis_le_plane i i).mp (h.trans ((axes_le_plane s i).mpr hi)) rfl
    rw [he, ← (sup_line_isSubspaceCover (le_top : axes F s ≤ ⊤) le_top hn).1.2, ih,
      card_insert_of_notMem hi]

def axisRates (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (y : ℝ)
    (L : ProjLine F k) : ℝ := if L ∈ Set.range (stdBasisLine F) then y else 0

lemma axis_rates_sum (y : ℝ) (g : Line → ℝ) :
    ∑ L, axisRates F k y L * g L = ∑ i : Fin k, y * g (stdBasisLine F i) := by
  unfold axisRates
  simp only [ite_mul, zero_mul, ← sum_filter]
  have he : univ.filter (fun L : Line => L ∈ Set.range (stdBasisLine F)) =
      univ.image (stdBasisLine F (k := k)) := by ext; simp
  rw [he, sum_image (axis_inj.injOn)]

lemma spanLaw_sum (b : Line → ℝ) : ∑ V, spanLaw b V = 1 := by
  simpa [outside] using spanLaw_cumulative b ⊤

lemma axis_avoidance (y : ℝ) (i : Fin k) :
    ∑ V with V ≤ coordPlane F i, spanLaw (axisRates F k y) V = exp (-y) := by
  rw [spanLaw_cumulative]
  have he : outside (axisRates F k y) (coordPlane F i) = y := by
    simpa [outside, sum_filter, axis_le_plane] using
      axis_rates_sum (F := F) (k := k) y (fun L => if ¬ L.1 ≤ coordPlane F i then 1 else 0)
  rw [he]

lemma active_axes (y : ℝ) (a : Line → Bool)
    (ha : (∏ L, activeWeight (axisRates F k y) L (a L)) ≠ 0) :
    activeSpan a = axes F (univ.filter (fun i : Fin k => a (stdBasisLine F i))) := by
  apply le_antisymm
  · apply iSup_le
    intro L
    split
    next h =>
      have hL : L ∈ Set.range (stdBasisLine F) := by
        by_contra hnot
        apply ha
        exact prod_eq_zero (mem_univ L) (by simp [activeWeight, axisRates, h, hnot])
      obtain ⟨i, rfl⟩ := hL
      exact le_iSup₂_of_le i (mem_filter.mpr ⟨mem_univ _, h⟩) le_rfl
    next => exact bot_le
  · apply iSup₂_le
    intro i hi
    have hh := (mem_filter.mp hi).2
    exact le_iSup_of_le (stdBasisLine F i) (by simp [hh])

lemma rank_axis_mean (y : ℝ) :
    spanMean (axisRates F k y) rankStat = (k : ℝ) * (1 - exp (-y)) := by
  let b := axisRates F k y
  have he : ∀ V : Space, spanLaw b V * rankStat V =
      ∑ i : Fin k, (spanLaw b V - if V ≤ coordPlane F i then spanLaw b V else 0) := by
    intro V
    by_cases h : spanLaw b V = 0
    · simp [h]
    obtain ⟨a, ha, hne⟩ : ∃ a : Line → Bool, activeSpan a = V ∧
        (∏ L, activeWeight b L (a L)) ≠ 0 := by
      by_contra! hh
      apply h
      rw [spanLaw_activity]
      exact sum_eq_zero fun a ha => hh a (mem_filter.mp ha).2
    have hV : V = axes F (univ.filter (fun i : Fin k => a (stdBasisLine F i))) :=
      ha.symm.trans (active_axes y a hne)
    let s := univ.filter (fun i : Fin k => a (stdBasisLine F i))
    have hf : ∀ i : Fin k, (spanLaw b V - if V ≤ coordPlane F i then spanLaw b V else 0) =
        if i ∈ s then spanLaw b V else 0 := by
      intro i
      have hi : V ≤ coordPlane F i ↔ i ∉ s := hV ▸ axes_le_plane s i
      by_cases hh : i ∈ s <;> simp [hi, hh]
    simp_rw [hf]
    rw [← sum_filter, show univ.filter (fun i => i ∈ s) = s by ext; simp, sum_const,
      nsmul_eq_mul, mul_comm, rankStat, hV, rank_axes]
  unfold spanMean
  change ∑ V, spanLaw b V * rankStat V = _
  simp_rw [he]
  rw [sum_comm]
  simp_rw [sum_sub_distrib, ← sum_filter, spanLaw_sum, b, axis_avoidance]
  simp

  ring
lemma axis_outside (V : Space) :
    outside (axisRates F k 1) V = numOmitted V := by
  have he : ∀ i : Fin k, (stdBasisLine F i).1 ≤ V ↔ stdBasisVec F i ∈ V :=
    fun i => Submodule.span_singleton_le_iff_mem _ _
  have hn : (numOmitted V : ℝ) = ∑ i : Fin k with stdBasisVec F i ∉ V, (1:ℝ) := by simp [numOmitted]
  rw [hn]
  simpa only [outside, sum_filter, he, mul_ite, mul_one, mul_zero, one_mul] using
    axis_rates_sum (F := F) (k := k) 1 (fun L => if ¬ L.1 ≤ V then 1 else 0)

def uniformQ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :=
  axisRates F k (1 / (k : ℝ))

lemma endpoint_rank (p : Line → ℝ) (x y : ℝ) (hk : 0 < k) :
    spanMean (segmentRate p (uniformQ F k) x y 1) rankStat / (k : ℝ) = 1 - exp (-y) := by
  have hne : (k : ℝ) ≠ 0 := by positivity
  have he : segmentRate p (uniformQ F k) x y 1 = axisRates F k y := by
    ext L
    simp only [segmentRate, uniformQ, axisRates]
    split <;> field_simp <;> ring
  rw [he, rank_axis_mean]
  field_simp

omit [DecidableEq F] in
lemma outside_scale (v : Line → ℝ) (x : ℝ) (V : Space) :
    outside (fun L => x * v L) V = x * outside v V := by
  unfold outside
  rw [mul_sum]

lemma outside_P (P : ProjDist F k) (V : Space) : outside P.prob V = 1 - subProb P V := by
  rw [eq_sub_iff_add_eq, add_comm]
  exact (sum_filter_add_sum_filter_not univ (fun L : Line => L.1 ≤ V) P.prob).trans P.sum_one

def codeRate (P : ProjDist F k) (r x : ℝ) (L : Line) : ℝ :=
  (k : ℝ) * x * (r * P.prob L)

lemma codeRate_occ (P : ProjDist F k) (hk : 0 < k) {r : ℝ} (hr : 0 < r)
    (V : Space) (hV : V ≠ ⊤) :
    IntegrableOn (fun x => spanLaw (codeRate P r x) V) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi 0, spanLaw (codeRate P r x) V) = occTime P V / (k * r) := by
  let d (U : Space) := -(k * r * (1 - subProb P U))
  let s := univ.filter (fun U : Space => U ≤ V)
  let f (U : Space) (x : ℝ) := mobiusSub (Fintype.card F) U V * exp (d U * x)
  have hd : ∀ U ∈ s, d U < 0 := by
    intro U hU
    have hle := (mem_filter.mp hU).2
    have hp := sub_pos.mpr (subProb_lt_one P (show U ≠ ⊤ from fun e => hV (top_unique (e ▸ hle))))
    exact neg_neg_of_pos (by positivity)
  have h : ∀ x, spanLaw (codeRate P r x) V = ∑ U ∈ s, f U x := by
    intro x
    unfold spanLaw f
    apply sum_congr rfl
    intro U _
    have he : outside (codeRate P r x) U = (k : ℝ) * x * (r * (1 - subProb P U)) := by
      unfold codeRate
      rw [outside_scale, outside_scale, outside_P]
    rw [he]
    unfold d
    ring_nf
  have hi : ∀ U ∈ s, Integrable (f U) (volume.restrict (Set.Ioi 0)) :=
    fun U hU => (integrableOn_exp_mul_Ioi (hd U hU) 0).const_mul _
  simp_rw [h]
  refine ⟨integrable_finsetSum s hi, ?_⟩
  rw [integral_finsetSum s hi, occTime_eq_mobius_sum P hV, sum_div]
  apply sum_congr rfl
  intro U hU
  unfold f
  rw [integral_const_mul, integral_exp_mul_Ioi (hd U hU) 0]
  simp only [mul_zero, exp_zero, d, div_eq_mul_inv, inv_neg, mul_inv_rev]
  ring

def deficit (P : ProjDist F k) (r x : ℝ) : ℝ :=
  spanMean (codeRate P r x) (fun V => (numOmitted V : ℝ)) / k

theorem deficit_integral (P : ProjDist F k) (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (deficit P r) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi 0, deficit P r x) = Tavg P / (k * r) := by
  let f (V : Space) (x : ℝ) := spanLaw (codeRate P r x) V * (numOmitted V : ℝ) / k
  have ht : numOmitted (⊤ : Space) = 0 := by simp [numOmitted]
  have hi : ∀ V ∈ univ, Integrable (f V) (volume.restrict (Set.Ioi 0)) := by
    intro V _
    by_cases hV : V = ⊤
    · simp [f, hV, ht]
    exact (((codeRate_occ P hk hr V hV).1).mul_const _).div_const _
  have he : ∀ x, deficit P r x = ∑ V, f V x := by
    intro x
    unfold deficit spanMean f
    rw [sum_div]
  simp_rw [show deficit P r = fun x => ∑ V, f V x from funext he]
  refine ⟨integrable_finsetSum univ hi, ?_⟩
  rw [integral_finsetSum univ hi, Tavg, sum_expTau_eq_sum_numOmitted, mul_sum, sum_div]
  apply sum_congr rfl
  intro V _
  by_cases hV : V = ⊤
  · simp [hV, f, ht]
  unfold f
  rw [integral_div, integral_mul_const, (codeRate_occ P hk hr V hV).2]
  ring
def codeRank (P : ProjDist F k) (r x : ℝ) : ℝ :=
  spanMean (codeRate P r x) rankStat / k

def codeDerivative (P : ProjDist F k) (r x : ℝ) : ℝ :=
  spanMean (codeRate P r x) (addLine (codeRate P r 1) rankStat) / k

lemma codeRate_derivative (P : ProjDist F k) (r x : ℝ) (L : Line) :
    HasDerivAt (fun t => codeRate P r t L) (codeRate P r 1 L) x :=
  ((hasDerivAt_id' x).const_mul (k : ℝ)).mul_const _

lemma codeRank_derivative (P : ProjDist F k) (r x : ℝ) :
    HasDerivAt (codeRank P r) (codeDerivative P r x) x :=
  (spanMean_derivative _ _ x (codeRate_derivative P r x) rankStat).div_const _

lemma deficit_continuous (P : ProjDist F k) (r : ℝ) : Continuous (deficit P r) :=
  continuous_iff_continuousAt.mpr fun x =>
    ((spanMean_derivative _ _ x (codeRate_derivative P r x)
      (fun V => (numOmitted V : ℝ))).div_const (k : ℝ)).continuousAt

lemma spanLaw_bot (b : Line → ℝ) :
    spanLaw b ⊥ = exp (- ∑ L, b L) := by
  have hn : ∀ L : Line, ¬ L.1 ≤ ⊥ := by
    intro L h
    have he := L.2
    rw [le_bot_iff.mp h, finrank_bot] at he
    omega
  simpa [outside, hn, sum_filter] using spanLaw_cumulative b ⊥

lemma codeRate_at_zero (P : ProjDist F k) (r : ℝ) (f : Space → ℝ) :
    spanMean (codeRate P r 0) f = f ⊥ := by
  have he : ∀ V : Space, spanLaw (codeRate P r 0) V = if V = ⊥ then 1 else 0 := by
    intro V
    symm
    apply spanLaw_unique _ (fun U => if U = ⊥ then 1 else 0)
    intro W
    simp [codeRate, outside]
  simp [spanMean, he]

lemma codeDerivative_zero (P : ProjDist F k) (r : ℝ) (hk : 0 < k) : codeDerivative P r 0 = r := by
  unfold codeDerivative
  rw [codeRate_at_zero, addLine_rank]
  unfold codeRate
  rw [outside_scale, outside_scale, outside_P,
    subProb_bot]
  have hne : (k : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma codeRank_bounds (P : ProjDist F k) (hk : 0 < k) {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    0 ≤ codeRank P r x ∧ codeRank P r x ≤ 1 := by
  have hn : ∀ V, 0 ≤ spanLaw (codeRate P r x) V := by
    apply spanLaw_nonneg
    intro L
    have := P.nonneg L
    unfold codeRate
    positivity
  refine ⟨div_nonneg (sum_nonneg fun V _ => mul_nonneg (hn V) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _), ?_⟩
  unfold codeRank spanMean
  rw [div_le_iff₀ (by positivity : (0:ℝ) < k), ← spanLaw_sum (codeRate P r x), sum_mul]
  apply sum_le_sum
  intro V _
  apply mul_le_mul_of_nonneg_left _ (hn V)
  unfold rankStat
  exact_mod_cast (show Module.finrank F V ≤ k from by
    simpa using Submodule.finrank_le V)

def codeRemainder (P : ProjDist F k) (r x y : ℝ) : ℝ :=
  rankRemainder (fun L => r * P.prob L) (uniformQ F k) x y

lemma code_taylor (P : ProjDist F k) (hk : 0 < k) (r x y : ℝ) :
    1 - exp (-y) = codeRank P r x - x * codeDerivative P r x +
      y * deficit P r x - codeRemainder P r x y := by
  let p := fun L => r * P.prob L
  have hs := poisson_rank_taylor p (uniformQ F k) x y hk
  have he : segmentRate p (uniformQ F k) x y 0 = codeRate P r x := by
    ext L
    simp [segmentRate, codeRate, p, mul_assoc]
  rw [endpoint_rank _ _ _ hk, he] at hs
  have ht : ∀ V : Space, addLine (segmentSlope p (uniformQ F k) x y) rankStat V =
      y * (numOmitted V : ℝ) - x * addLine (codeRate P r 1) rankStat V := by
    intro V
    rw [addLine_rank, addLine_rank, ← axis_outside, outside, outside, outside, mul_sum, mul_sum,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro L _
    have hne : (k : ℝ) ≠ 0 := by positivity
    simp only [segmentSlope, uniformQ, axisRates, codeRate, p]
    split <;> field_simp; ring
  rw [hs]
  unfold codeRank codeDerivative deficit codeRemainder spanMean
  simp_rw [ht, mul_sub, sum_sub_distrib, mul_left_comm _ y, mul_left_comm _ x,
    ← mul_sum]
  ring

lemma uniformQ_nn (L : Line) : 0 ≤ uniformQ F k L := by
  unfold uniformQ axisRates
  split <;> positivity

lemma uniformQ_sum (hk : 0 < k) : ∑ L, uniformQ F k L = 1 := by
  have h0 : (k : ℝ) ≠ 0 := by positivity
  simpa [uniformQ, h0] using axis_rates_sum (F := F) (k := k) (1 / (k : ℝ)) (fun _ => 1)

omit [DecidableEq F] in
lemma quotient_bot (v : Line → ℝ) (L : Line) : quotientMass v ⊥ L.1 = v L := by
  unfold quotientMass
  rw [sum_eq_single L]
  · intro K hK hne
    exact False.elim (hne (Subtype.ext (by simpa using (mem_filter.mp hK).2)))
  · simp

lemma gram_at_bot (hk : 0 < k) (p : Line → ℝ) (x y : ℝ) :
    (x * (∑ i : Fin k, p (stdBasisLine F i)) - y) ^ 2 ≤
    (k : ℝ) * ∑ W : Space with W ≠ ⊥,
      (x * quotientMass p ⊥ W - y * quotientMass (uniformQ F k) ⊥ W)^2 := by
  let f (i : Fin k) := (stdBasisLine F i).1
  have hi : Function.Injective f := fun _ _ e => axis_inj (Subtype.ext e)
  have hs : univ.image f ⊆ univ.filter (fun W : Space => W ≠ ⊥) := by
    intro W hW
    obtain ⟨i, _, rfl⟩ := mem_image.mp hW
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro h
    have he := (stdBasisLine F i).2
    unfold f at h
    rw [h, finrank_bot] at he
    omega
  refine (lem_pi4_basis_cs hk (fun i => p (stdBasisLine F i)) x y).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)
  rw [sum_image hi.injOn]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  unfold f
  rw [quotient_bot, quotient_bot]
  have hr : stdBasisLine F i ∈ Set.range (stdBasisLine F) := ⟨i, rfl⟩
  simp [uniformQ, axisRates, hr, div_eq_mul_inv]

lemma empty_mass (P : ProjDist F k) (hk : 0 < k) {r x y t : ℝ}
    (hr : r ≤ 1) (hx : 0 ≤ x) (hy : y ≤ x) (hxk : (k : ℝ) * x ≤ 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    1 / exp 1 ≤ spanLaw (segmentRate (fun L => r * P.prob L) (uniformQ F k) x y t) ⊥ := by
  rw [spanLaw_bot, one_div, ← exp_neg, exp_le_exp, neg_le_neg_iff]
  unfold segmentRate
  simp_rw [← mul_sum, sum_add_distrib, ← mul_sum, P.sum_one, uniformQ_sum (F := F) hk]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hxk
  have h := mul_le_mul_of_nonneg_left hr (mul_nonneg (sub_nonneg.mpr ht.2) hx)
  nlinarith [mul_le_mul_of_nonneg_left hy ht.1]
def weightOne (P : ProjDist F k) (r : ℝ) := ∑ i : Fin k, r * P.prob (stdBasisLine F i)

theorem codeRemainder_lower (P : ProjDist F k) (hk : 0 < k) {r x y : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ x) (hxk : (k : ℝ) * x ≤ 1) :
    (1 / (2 * exp 1)) * (x * weightOne P r - y)^2 ≤ codeRemainder P r x y := by
  let p := fun L => r * P.prob L
  let q := uniformQ F k
  let b := segmentRate p q x y
  let g (V : Space) := ∑ W : Space with W ≠ V,
    (x * quotientMass p V W - y * quotientMass q V W)^2
  let A := (x * weightOne P r - y)^2
  have hn : ∀ V, 0 ≤ g V := fun V => sum_nonneg fun _ _ => sq_nonneg _
  have ht : Continuous (fun t => (1 - t) * (k * spanMean (b t) g)) := by
    have hh : Continuous (fun t => spanMean (b t) g) :=
      continuous_iff_continuousAt.mpr fun t =>
        (spanMean_derivative b _ t (segment_derivative p q x y t) g).continuousAt
    exact (continuous_const.sub continuous_id).mul (continuous_const.mul hh)
  have ha : (1 / (2 * exp 1)) * A =
      ∫ t in (0:ℝ)..1, (1 - t) * (1 / exp 1 * A) := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
        (continuous_const.intervalIntegrable _ _) ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    simp
    ring
  change (1 / (2 * exp 1)) * A ≤ ∫ t in (0:ℝ)..1, (1 - t) * (k * spanMean (b t) g)
  rw [ha]
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) (ht.intervalIntegrable _ _)
  intro t ht
  have ht0 := ht.1
  have ht1 := sub_nonneg.mpr ht.2
  have hnn : ∀ V, 0 ≤ spanLaw (b t) V := by
    apply spanLaw_nonneg
    intro L
    have hp := P.nonneg L
    have hq := uniformQ_nn L
    unfold b p q segmentRate
    positivity
  apply mul_le_mul_of_nonneg_left _ ht1
  calc
    _ ≤ spanLaw (b t) ⊥ * ((k : ℝ) * g ⊥) := mul_le_mul
      (empty_mass P hk hr1 hx hyx hxk ht) (gram_at_bot hk p x y)
      (sq_nonneg _) (hnn _)
    _ = (k : ℝ) * (spanLaw (b t) ⊥ * g ⊥) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun V => spanLaw (b t) V * g V)
      (fun V _ => mul_nonneg (hnn V) (hn V)) (mem_univ ⊥)) (Nat.cast_nonneg _)

theorem interpolation_main (P : ProjDist F k) (hk : 0 < k) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    let c := 4 / π
    let I := ∫ x : ℝ in Set.Ioi 0, codeRemainder P r x (c * x ^ 2) / x ^ 2
    Tavg P / (k * r) = (√(π * c) - r) / c + (1/c) * I ∧
    π / 4 + (1/c) * I ≤ Tavg P / (k * r) ∧
    π ^ 2 / (384 * exp 1 * (k : ℝ)^3) ≤ (1/c) * I := by
  intro c I
  let B := fun x => codeRemainder P r x (c * x ^ 2)
  have hc : 0 < c := by unfold c; positivity
  have hn : ∀ x, 0 < x → 0 ≤ B x := fun x hx =>
    rankRemainder_nonneg _ _ _ _ (fun L => mul_nonneg hr.le (P.nonneg L)) uniformQ_nn
      hx.le (by positivity)
  have hu : codeRank P r 0 = 0 := by simp [codeRank, codeRate_at_zero, rankStat]
  have h := rank_integral_identity _ _ _ B hc (codeRank_derivative P r) hu
    (fun _ hx => codeRank_bounds P hk hr hx) (deficit_continuous P r) (deficit_integral P hk hr).1 hn
    (fun x _ => by simpa [B] using code_taylor P hk r x (c*x^2))
  rw [(deficit_integral P hk hr).2, codeDerivative_zero P r hk] at h
  refine ⟨h.2, ?_, ?_⟩
  · rw [h.2]
    apply add_le_add_left
    simpa [c] using lem_pi4_constant_bound (sub_nonneg.mpr hr1)
  let L := 1 / (c * (k : ℝ))
  have hL : 0 < L := by unfold L; positivity
  let f := fun x => (1 / (2 * exp 1)) * (weightOne P r - c * x)^2
  have he : ∀ x ∈ Set.Ioc 0 L, f x ≤ B x / x ^ 2 := by
    intro x hx
    have hx0 := hx.1
    have h1 := (le_div_iff₀ (show 0 < c * (k : ℝ) by positivity)).mp hx.2
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hc1 : 1 ≤ c := by
      rw [show c = 4 / π from rfl, le_div_iff₀ pi_pos, one_mul]
      exact pi_lt_four.le
    have hxk : (k : ℝ) * x ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right hc1 (show 0 ≤ k*x by positivity)]
    have hyx : c * x ^ 2 ≤ x := by
      have hcx : c * x ≤ 1 := by
        nlinarith [mul_le_mul_of_nonneg_right hk1 (show 0 ≤ c*x by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hcx hx0.le]
    rw [le_div_iff₀ (by positivity : 0 < x ^ 2)]
    apply le_trans _ (codeRemainder_lower P hk hr hr1 hx0.le (by positivity) hyx hxk)
    unfold f
    exact le_of_eq (by ring)
  have hfi : IntegrableOn f (Set.Ioc 0 L) :=
    (show Continuous f by unfold f; fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hl : (∫ x in Set.Ioc 0 L, f x) ≤ I := by
    refine (setIntegral_mono_on hfi (h.1.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc he).trans
      (setIntegral_mono_set h.1 ?_ (Eventually.of_forall fun _ hx => hx.1))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact div_nonneg (hn x hx) (sq_nonneg _)
  refine (lem_pi4_empty_span_baseline hk (weightOne P r)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (show 0 ≤ 1/c by positivity))
  unfold f
  rw [integral_const_mul, intervalIntegral.integral_of_le hL.le]
  unfold L c
  exact le_of_eq (by ring)
def rankSurface (p q : Line → ℝ) (z : ℝ × ℝ) : ℝ :=
  spanMean (fun L => k * (z.1 * p L + z.2 * q L)) rankStat / k

omit [DecidableEq F] in
theorem rankSurface_smooth (p q : Line → ℝ) :
    ContDiff ℝ ⊤ (rankSurface p q) := by
  unfold rankSurface spanMean spanLaw outside
  fun_prop

set_option maxHeartbeats 500000 in
theorem rankSurface_concave (p q : Line → ℝ) (hp : ∀ L, 0 ≤ p L) (hq : ∀ L, 0 ≤ q L) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ × ℝ)) (rankSurface p q) := by
  refine ⟨?_, ?_⟩
  · intro z hz w hw a b ha hb _
    exact ⟨add_nonneg (mul_nonneg ha hz.1) (mul_nonneg hb hw.1),
      add_nonneg (mul_nonneg ha hz.2) (mul_nonneg hb hw.2)⟩
  intro x hx y hy a b ha hb hab
  let u := fun L => x.1 * p L + x.2 * q L
  let w := fun L => y.1 * p L + y.2 * q L
  let c := segmentRate u w 1 1
  let v := segmentSlope u w 1 1
  let m (f : Space → ℝ) (t : ℝ) := spanMean (c t) f / k
  have hd : ∀ f t, HasDerivAt (m f) (m (addLine v f) t) t := fun f t =>
    (spanMean_derivative c v t (segment_derivative u w 1 1 t) f).div_const _
  have hc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (m rankStat) := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (f' := m (addLine v rankStat)) (f'' := m (addLine v (addLine v rankStat)))
      (fun t _ => (hd _ t).continuousAt.continuousWithinAt)
      (fun t _ => (hd _ t).hasDerivWithinAt) (fun t _ => (hd _ t).hasDerivWithinAt)
    intro t ht
    have ht' := interior_subset ht
    refine div_nonpos_of_nonpos_of_nonneg (rank_hessian_nonpos _ _ ?_) (Nat.cast_nonneg _)
    intro L
    unfold c segmentRate u w
    have hx1 : 0 ≤ x.1 := hx.1
    have hx2 : 0 ≤ x.2 := hx.2
    have hy1 : 0 ≤ y.1 := hy.1
    have hy2 : 0 ≤ y.2 := hy.2
    have h1 := ht'.1
    have h2 := sub_nonneg.mpr ht'.2
    have h3 := hp L
    have h4 := hq L
    positivity
  have he := hc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) ha hb hab
  have e0 : m rankStat 0 = rankSurface p q x := by
    unfold m rankSurface
    apply congrArg (fun u : Line → ℝ => spanMean u rankStat / k)
    funext L
    unfold c
    simp [segmentRate, u]
  have e1 : m rankStat 1 = rankSurface p q y := by
    unfold m rankSurface
    apply congrArg (fun u : Line → ℝ => spanMean u rankStat / k)
    funext L
    unfold c
    simp [segmentRate, w]
  have eb : m rankStat b = rankSurface p q (a • x + b • y) := by
    unfold m rankSurface
    apply congrArg (fun u : Line → ℝ => spanMean u rankStat / k)
    funext L
    unfold c
    simp [segmentRate, u, w, show 1 - b = a by linarith]
    ring_nf
    simp
  rw [smul_zero, zero_add, show b • (1:ℝ) = b by simp, e0, e1, eb] at he
  exact he

section ZeroCoded
open Real
local notation "VSpace" => Submodule F (Fin k → F)
local notation "PLine" => ProjLine F k

/-- Two independent Poisson inputs generate the sum of their spans. -/
theorem spanLaw_sum_sources (a b : PLine → ℝ) (V : VSpace) :
    spanLaw (fun L => a L + b L) V =
      ∑ U, spanLaw a U * ∑ W : VSpace with U ⊔ W = V, spanLaw b W := by
  symm
  apply spanLaw_unique _ (fun T => ∑ U, spanLaw a U * ∑ W : VSpace with U ⊔ W = T, spanLaw b W)
  intro S
  rw [sum_comm]
  have he : ∀ U : VSpace, (∑ V : VSpace with V ≤ S,
      spanLaw a U * ∑ W : VSpace with U ⊔ W = V, spanLaw b W) =
      if U ≤ S then spanLaw a U * exp (-outside b S) else 0 := by
    intro U
    rw [← mul_sum, sum_fiberwise_eq_sum_filter]
    by_cases h : U ≤ S
    · simp only [mem_filter, mem_univ, true_and, sup_le_iff, h, spanLaw_cumulative, ite_true]
    simp [sup_le_iff, h]
  simp_rw [he]
  rw [← sum_filter, ← sum_mul, spanLaw_cumulative, ← exp_add]
  simp only [outside, sum_add_distrib, neg_add]

theorem spanLaw_zero_source (a b : PLine → ℝ) (ha : ∀ L, 0 ≤ a L)
    (hb : ∀ L, 0 ≤ b L) (V : VSpace) :
    exp (-(∑ L, a L)) * spanLaw b V ≤ spanLaw (fun L => a L + b L) V := by
  rw [spanLaw_sum_sources, ← spanLaw_bot]
  have h := single_le_sum (s := univ)
    (f := fun U : VSpace => spanLaw a U * ∑ W ∈ univ.filter (fun W : VSpace => U ⊔ W = V), spanLaw b W)
    (fun U _ => mul_nonneg (spanLaw_nonneg a ha U)
      (sum_nonneg fun W _ => spanLaw_nonneg b hb W)) (mem_univ ⊥)
  simpa [sum_filter] using h

def axisProjection (p : PLine → ℝ) (z : ℝ) : ℝ :=
  spanMean (axisRates F k z) (fun V =>
    ∑ W : VSpace with W ≠ V, quotientMass (axisRates F k 1) V W * quotientMass p V W)

lemma axisRate_diff (z : ℝ) (L : PLine) :
    HasDerivAt (fun s => axisRates F k s L) (axisRates F k 1 L) z := by
  unfold axisRates
  by_cases h : L ∈ Set.range (stdBasisLine F)
  · simp only [ite_eq_left h]; exact hasDerivAt_id' z
  simp only [ite_eq_right h]
  exact hasDerivAt_const _ _

theorem axisProjection_deriv (p : PLine → ℝ) (z : ℝ) :
    HasDerivAt (fun s => spanMean (axisRates F k s) (outside p)) (-axisProjection p z) z := by
  have h := rank_hessian (axisRates F k) _ p z (axisRate_diff z)
  rw [show addLine p rankStat = outside p from funext (addLine_rank _)] at h
  simpa only [spanMean, axisProjection, mul_neg, sum_neg_distrib] using h

lemma axisProjection_self (z : ℝ) :
    axisProjection (axisRates F k 1) z = (k:ℝ) * exp (-z) := by
  have he : ∀ s : ℝ, spanMean (axisRates F k s) (outside (axisRates F k 1)) =
      (k:ℝ)*exp (-s) := by
    intro s
    have h := spanMean_derivative (axisRates F k) _ s (axisRate_diff s) rankStat
    simp only [rank_axis_mean, show addLine (axisRates F k 1) rankStat =
      outside (axisRates F k 1) from funext (addLine_rank _)] at h
    have hd := (((hasDerivAt_id' s).neg.exp).const_sub 1).const_mul (k:ℝ)
    simpa using h.unique hd
  have h := axisProjection_deriv (axisRates F k 1) z
  simp_rw [he] at h
  have hd := ((hasDerivAt_id' z).neg.exp).const_mul (k:ℝ)
  have ht := h.unique hd
  simp at ht
  exact ht


/-- Projection of the directional rank Hessian onto the systematic direction.
The scalar is extracted from the actual span law, with no symmetry assumption. -/
theorem axisProjection_lower (p : PLine → ℝ) (hk : 0 < k) (x y z : ℝ) (hz : 0 ≤ z) :
    exp (-z) * (x * (axisProjection p z / exp (-z)) - y)^2 ≤
      (k:ℝ) * spanMean (axisRates F k z) (fun V =>
        ∑ W : VSpace with W ≠ V,
          (x * quotientMass p V W - y * quotientMass (uniformQ F k) V W)^2) := by
  let u := axisRates F k 1
  let b := axisRates F k z
  let s := x * (axisProjection p z / exp (-z)) - y
  have hk' : 0 < (k:ℝ) := by positivity
  have hu : ∀ V W : VSpace, quotientMass (uniformQ F k) V W =
      quotientMass u V W / (k:ℝ) := by
    intro V W
    unfold quotientMass
    rw [sum_div]
    exact sum_congr rfl fun A _ => by unfold u uniformQ axisRates; split <;> simp
  have hV : ∀ V W : VSpace,
      (2*s*x)*(quotientMass u V W * quotientMass p V W) -
        ((2*s*y+s^2)/k)*(quotientMass u V W * quotientMass u V W) ≤
        k * (x * quotientMass p V W - y * quotientMass (uniformQ F k) V W)^2 := by
    intro V W
    rw [hu]
    field_simp
    nlinarith only [sq_nonneg ((k:ℝ)*x*quotientMass p V W - (y+s)*quotientMass u V W)]
  have h : (2*s*x)*axisProjection p z - ((2*s*y+s^2)/k)*axisProjection u z ≤
      (k:ℝ) * spanMean b (fun V =>
        ∑ W : VSpace with W ≠ V,
          (x * quotientMass p V W - y * quotientMass (uniformQ F k) V W)^2) := by
    unfold axisProjection spanMean
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro V _
    rw [mul_left_comm, mul_left_comm _ (spanLaw _ _), ← mul_sub, mul_left_comm (k:ℝ)]
    apply mul_le_mul_of_nonneg_left
    · simp only [mul_sum, ← sum_sub_distrib]
      exact sum_le_sum fun W _ => hV V W
    exact spanLaw_nonneg _ (fun L => by unfold axisRates; split <;> simp [hz]) _
  apply le_trans _ h
  unfold u
  rw [axisProjection_self]
  apply le_of_eq
  unfold s
  have hp := exp_pos (-z)
  field_simp
  ring


def lineSupport (L : PLine) : Finset (Fin k) :=
  univ.filter (fun i => ¬ L.1 ≤ coordPlane F i)

omit [Fintype F] [DecidableEq F] in
lemma line_axes_iff (L : PLine) (s : Finset (Fin k)) :
    L.1 ≤ axes F s ↔ lineSupport L ⊆ s := by
  constructor
  · intro h i hi
    by_contra hn
    exact (mem_filter.mp hi).2 (h.trans ((axes_le_plane _ _).mpr hn))
  intro h x hx
  have he : x = ∑ i : Fin k, x i • stdBasisVec F i := by
    ext j
    simp [stdBasisVec, Pi.single_apply]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ s
  · apply (axes F s).smul_mem
    have hm : (stdBasisLine F i).1 ≤ axes F s := le_iSup₂_of_le i hi le_rfl
    exact hm (Submodule.subset_span (Set.mem_singleton _))
  have hz : L.1 ≤ coordPlane F i := by
    by_contra hn
    exact hi (h (mem_filter.mpr ⟨mem_univ _,hn⟩))
  have hx0 : x i = 0 := hz hx
  simp [hx0]

lemma axis_contains (z : ℝ) (L : PLine) :
    ∑ V : VSpace with L.1 ≤ V, spanLaw (axisRates F k z) V =
      (1-exp (-z))^(lineSupport L).card := by
  let r := (lineSupport L).image (stdBasisLine F)
  let s := fun A : PLine => univ.filter fun a : Bool => A ∈ r → a = true
  let b := axisRates F k z
  simp_rw [spanLaw_activity]
  rw [sum_fiberwise_eq_sum_filter]
  have hw : ∀ a : PLine → Bool, (∏ A, activeWeight b A (a A)) ≠ 0 →
      (L.1 ≤ activeSpan a ↔ a ∈ Fintype.piFinset s) := by
    intro a ha
    rw [active_axes z a ha, line_axes_iff]
    simp only [Fintype.mem_piFinset, s, mem_filter, mem_univ, true_and]
    constructor
    · intro h A hA
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
      exact (mem_filter.mp (h hi)).2
    intro h i hi
    exact mem_filter.mpr ⟨mem_univ _,h _ (mem_image_of_mem _ hi)⟩
  have he : ∑ a ∈ Fintype.piFinset s, ∏ A, activeWeight b A (a A) =
      (1-exp (-z))^(lineSupport L).card := by
    rw [← prod_univ_sum s (activeWeight b)]
    have h : ∀ A : PLine, ∑ x ∈ s A, activeWeight b A x =
        if A ∈ r then 1-exp (-z) else 1 := by
      intro A
      by_cases ha : A ∈ r
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        have hh : stdBasisLine F i ∈ Set.range (stdBasisLine F (k:=k)) := ⟨i,rfl⟩
        simp [s, ha, sum_filter, activeWeight, b, axisRates, hh]
      simp [s, ha, activeWeight]
    simp_rw [h]
    rw [← prod_filter, show (univ.filter (fun A => A ∈ r)) = r by ext; simp,
      prod_const, card_image_of_injective _ axis_inj]
  rw [← he]
  have hset : Fintype.piFinset s = univ.filter (fun a => a ∈ Fintype.piFinset s) := by ext; simp
  conv_rhs => rw [hset, sum_filter]
  rw [sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases h : (∏ A, activeWeight b A (a A)) = 0
  · simp [b] at h; simp [h,b]
  simp [hw _ h,b]

def supportPGF (p : PLine → ℝ) (x : ℝ) :=
  ∑ L, p L * x^(lineSupport L).card

lemma axis_outside_PGF (z : ℝ) (p : PLine → ℝ) :
    spanMean (axisRates F k z) (outside p) =
      ∑ L, p L - supportPGF p (1-exp (-z)) := by
  unfold spanMean outside supportPGF
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  apply sum_congr rfl
  intro L _
  have he := sum_filter_add_sum_filter_not univ (fun V : VSpace => L.1 ≤ V)
    (spanLaw (axisRates F k z))
  rw [axis_contains,spanLaw_sum] at he
  simp_rw [mul_ite_zero, ← sum_filter, ← sum_mul]
  rw [show (∑ V : VSpace with ¬L.1 ≤ V, spanLaw (axisRates F k z) V) =
    1 - (1-exp (-z))^(lineSupport L).card by linarith]
  ring


theorem axisProjection_eq (p : PLine → ℝ) (z : ℝ) :
    axisProjection p z / exp (-z) = deriv (supportPGF p) (1-exp (-z)) := by
  have h := axisProjection_deriv p z
  simp_rw [axis_outside_PGF] at h
  have he : DifferentiableAt ℝ (supportPGF p) (1-exp (-z)) := by
    unfold supportPGF
    fun_prop
  have hd := (he.hasDerivAt.comp z (((hasDerivAt_id' z).neg.exp).const_sub 1)).const_sub (∑ L,p L)
  have hq := h.unique hd
  simp at hq
  rw [div_eq_iff (exp_pos _).ne']
  linarith

/-- Zero-coded-arrival contribution, before the two changes of variables.
Here z is the intensity per systematic coordinate. -/
theorem zero_coded_bound (p : PLine → ℝ) (hp : ∀ L, 0 ≤ p L)
    (hs : ∑ L, p L ≤ 1) (hk : 0 < k) {x y t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    exp (-(k:ℝ)*((1-t)*x)) *
      (exp (-(t*y)) * (x * deriv (supportPGF p) (1-exp (-(t*y))) - y)^2) ≤
    (k:ℝ) * spanMean (segmentRate p (uniformQ F k) x y t) (fun V =>
      ∑ W : VSpace with W ≠ V,
        (x * quotientMass p V W - y * quotientMass (uniformQ F k) V W)^2) := by
  let a := fun L => (k:ℝ)*((1-t)*x*p L)
  let b := axisRates F k (t*y)
  have hk' : 0 < (k:ℝ) := by positivity
  have ha : ∀ L, 0 ≤ a L := fun L => mul_nonneg hk'.le
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (hp L))
  have hb : ∀ L, 0 ≤ b L := fun L => by
    unfold b axisRates
    split
    · exact mul_nonneg ht.1 hy
    exact le_rfl
  have he : segmentRate p (uniformQ F k) x y t = fun L => a L + b L := by
    ext L
    unfold segmentRate uniformQ a b axisRates
    split <;> field_simp <;> ring
  have hu : exp (-(k:ℝ)*((1-t)*x)) ≤ exp (-∑ L, a L) := by
    rw [exp_le_exp, neg_mul, neg_le_neg_iff]
    unfold a
    simp_rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr ht.2) hx) hs) hk'.le
  rw [← axisProjection_eq p (t*y), he]
  apply le_trans (mul_le_mul_of_nonneg_left (axisProjection_lower p hk x y _ (mul_nonneg ht.1 hy))
    (exp_pos _).le)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hk'.le
  unfold spanMean
  rw [mul_sum]
  apply sum_le_sum
  intro V _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hu
    (spanLaw_nonneg b hb V)).trans (spanLaw_zero_source a b ha hb V))
      (sum_nonneg fun _ _ => sq_nonneg _)

end ZeroCoded
end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
