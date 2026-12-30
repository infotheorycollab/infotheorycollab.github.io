module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Harmonic barriers and dilation limits for curves in a product of half-planes. -/

public noncomputable section
open Complex Filter Set Metric
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-! ### 2. Harmonic Barriers `b_R(w) = 2 (1 - Re(R / (R + w)))` (Appendix D) -/

/-- Harmonic barrier `b_R(w) = 2 (1 - Re(R / (R + w)))` on `overline{ℍ}` (Appendix D). -/
def harmonicBarrier (R : ℝ) (w : ℂ) : ℝ :=
  2 * (1 - ((R : ℂ) / ((R : ℂ) + w)).re)

/-- Exact closed-form real formula for `b_R(w)` when `R > 0`, `Re w ≥ 0`:
`b_R(w) = 2 (R w.re + ‖w‖²) / ((R + w.re)² + w.im²)`. -/
lemma harmonicBarrier_eq {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : 0 ≤ w.re) :
    harmonicBarrier R w =
      2 * (R * w.re + ‖w‖ ^ 2) / ((R + w.re) ^ 2 + w.im ^ 2) := by
  have hden_pos : 0 < (R + w.re) ^ 2 + w.im ^ 2 := by positivity
  have hre : ((R : ℂ) / ((R : ℂ) + w)).re = R * (R + w.re) / ((R + w.re) ^ 2 + w.im ^ 2) := by
    rw [Complex.div_re, Complex.normSq_apply]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, zero_add,
      zero_mul, add_zero, zero_div]
    ring_nf
  have hnorm : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  unfold harmonicBarrier
  rw [hre, hnorm]
  field_simp [hden_pos.ne']
  ring

/-- `b_R(w) ≥ 0` on `overline{ℍ}` (`Re w ≥ 0`, `R > 0`). -/
lemma harmonicBarrier_nonneg {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : 0 ≤ w.re) :
    0 ≤ harmonicBarrier R w := by
  rw [harmonicBarrier_eq hR hw]
  positivity

/-- Exact threshold characterization (Appendix D): on `overline{ℍ}`,
`1 ≤ b_R(w) ↔ R ≤ ‖w‖`. -/
theorem one_le_harmonicBarrier_iff {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : 0 ≤ w.re) :
    1 ≤ harmonicBarrier R w ↔ R ≤ ‖w‖ := by
  rw [harmonicBarrier_eq hR hw]
  have hden_pos : 0 < (R + w.re) ^ 2 + w.im ^ 2 := by positivity
  have hnorm : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [one_le_div hden_pos]
  constructor
  · intro h
    have hsq : R ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg w]
  · intro h
    have hsq : R ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (le_of_lt hR) h 2
    nlinarith

/-- Scaling limit of the harmonic barrier (Appendix D):
`T * b_{K * T}(w) → 2 * w.re / K` as `T → ∞` for fixed `K > 0` and `w ∈ overline{ℍ}`. -/
theorem tendsto_mul_harmonicBarrier {K : ℝ} (hK : 0 < K) {w : ℂ} (hw : 0 ≤ w.re) :
    Tendsto (fun T : ℝ => T * harmonicBarrier (K * T) w) atTop (𝓝 (2 * w.re / K)) := by
  have heq : ∀ᶠ T : ℝ in atTop,
      T * harmonicBarrier (K * T) w =
        (2 * K * w.re + 2 * ‖w‖ ^ 2 * T⁻¹) / ((K + w.re * T⁻¹) ^ 2 + (w.im * T⁻¹) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [harmonicBarrier_eq (mul_pos hK hT) hw]
    have hT0 : T ≠ 0 := hT.ne'
    have hden1 : (K * T + w.re) ^ 2 + w.im ^ 2 ≠ 0 := by positivity
    have hden2 : (K + w.re * T⁻¹) ^ 2 + (w.im * T⁻¹) ^ 2 ≠ 0 := by positivity
    field_simp [hT0, hden1, hden2]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have hinv : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun T : ℝ => 2 * K * w.re + 2 * ‖w‖ ^ 2 * T⁻¹) atTop (𝓝 (2 * K * w.re)) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul (2 * ‖w‖ ^ 2))
  have hden : Tendsto (fun T : ℝ => (K + w.re * T⁻¹) ^ 2 + (w.im * T⁻¹) ^ 2) atTop (𝓝 (K ^ 2)) := by
    have h1 : Tendsto (fun T : ℝ => K + w.re * T⁻¹) atTop (𝓝 K) := by
      simpa using tendsto_const_nhds.add (hinv.const_mul w.re)
    have h2 : Tendsto (fun T : ℝ => w.im * T⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul w.im
    simpa using (h1.pow 2).add (h2.pow 2)
  have hdiv := hnum.div hden (pow_ne_zero 2 hK.ne')
  have hval : 2 * K * w.re / K ^ 2 = 2 * w.re / K := by field_simp [hK.ne']
  rwa [hval] at hdiv


/-- Every point lies on a local nonconstant holomorphic disc in the set. -/
@[expose] def HasLocalDiscs {m : ℕ} (C : Set (Fin m → ℂ)) : Prop :=
  ∀ x ∈ C, ∃ γ : ℂ → Fin m → ℂ, γ 0 = x ∧ AnalyticAt ℂ γ 0 ∧
    (∀ᶠ t in 𝓝 0, γ t ∈ C) ∧ ∀ᶠ t in 𝓝[≠] 0, γ t ≠ x

private theorem locally_constant_of_max_re {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0)
    (hmax : ∀ᶠ t in 𝓝 0, (f t).re ≤ (f 0).re) :
    ∀ᶠ t in 𝓝 0, f t = f 0 := by
  refine ha.eventually_constant_or_nhds_le_map_nhds.resolve_right ?_
  intro h
  have hev : ∀ᶠ y in 𝓝 (f 0), y.re ≤ (f 0).re :=
    Filter.Eventually.filter_mono h (Filter.eventually_map.mpr hmax)
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hh : f 0 + (↑(r/2) : ℂ) ∈ ball (f 0) r := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,
      Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  have he := hs _ hh
  rw [Complex.add_re,Complex.ofReal_re] at he
  linarith

/-- A strictly positive maximum on a compact piece has to occur at its
relative frontier. Among the maximizers choose one farthest from the
origin in the Euclidean norm and use the supporting linear functional. -/
theorem HasLocalDiscs.positive_frontier {m : ℕ} {C K : Set (Fin m → ℂ)}
    (hC : HasLocalDiscs C) (hK : IsCompact K) (H : (Fin m → ℂ) → ℂ)
    (ha : ∀ x ∈ K, AnalyticAt ℂ H x)
    (hx : ∃ x ∈ K, 0 < (H x).re) :
    ∃ y ∈ K, 0 < (H y).re ∧ (y ∉ C ∨ ¬ (∀ᶠ z in 𝓝 y, z ∈ C → z ∈ K)) := by
  obtain ⟨x,hx,hpos⟩ := hx
  let h (w) := (H w).re
  have hc : ContinuousOn h K := fun w hw =>
    (Complex.continuous_re.continuousAt.comp (ha w hw).continuousAt).continuousWithinAt
  obtain ⟨a,haK,hma⟩ := hK.exists_isMaxOn ⟨x,hx⟩ hc
  let L := K ∩ h ⁻¹' {h a}
  have hL : IsCompact L := hK.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) inter_subset_left
  let sq (w : Fin m → ℂ) := ∑ i, ‖w i‖^2
  have hsq : Continuous sq := by unfold sq; fun_prop
  obtain ⟨y,hy,hmy⟩ := hL.exists_isMaxOn ⟨a,haK,rfl⟩ hsq.continuousOn
  have he : h y = h a := hy.2
  refine ⟨y,hy.1,lt_of_lt_of_le hpos ((hma hx).trans_eq he.symm),?_⟩
  by_contra! hn
  obtain ⟨γ,hγ,hd,hmem,hne⟩ := hC _ hn.1
  have hev : ∀ᶠ t in 𝓝 0, γ t ∈ K := by
    have ht := hd.continuousAt.tendsto
    rw [hγ] at ht
    filter_upwards [ht.eventually hn.2,hmem] with t ht' h
    exact ht' h
  have hm : ∀ᶠ t in 𝓝 0, γ t ∈ L := by
    have he' := locally_constant_of_max_re (f := H ∘ γ) (by
      apply AnalyticAt.comp _ hd
      rw [hγ]; exact ha _ hy.1) (by
        filter_upwards [hev] with t ht
        rw [Function.comp_apply,Function.comp_apply,hγ]
        exact (hma ht).trans_eq he.symm)
    filter_upwards [hev,he'] with t ht hh
    exact ⟨ht,show h (γ t) = h a from
      (congrArg Complex.re hh).trans (by rw [Function.comp_apply,hγ];exact he)⟩
  let g (t : ℂ) := ∑ i, ((y i).re : ℂ) * γ t i - ∑ i, I * ((y i).im : ℂ) * γ t i
  have hg : AnalyticAt ℂ g 0 := by
    apply DifferentiableOn.analyticOnNhd (s := {t | AnalyticAt ℂ γ t}) _
      (isOpen_analyticAt ℂ γ) 0 hd
    intro t ht
    have hh (i) := differentiableAt_pi.mp (show AnalyticAt ℂ γ t from ht).differentiableAt i
    unfold g
    apply DifferentiableAt.differentiableWithinAt
    exact (DifferentiableAt.fun_sum fun i _ => (hh i).const_mul _).sub
      (DifferentiableAt.fun_sum fun i _ => (hh i).const_mul _)
  have hid (t) : (∑ i, ‖γ t i - y i‖^2) = sq (γ t) + sq y - 2 * (g t).re := by
    simp only [sq,g,Complex.sub_re,Complex.re_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im]
    ring
  have hg0 : (g 0).re = sq y := by
    have h0 := hid 0
    simp only [hγ,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero] at h0
    linarith
  have hgc := locally_constant_of_max_re hg (by
    filter_upwards [hm] with t ht
    have hh : sq (γ t) ≤ sq y := hmy ht
    have hn' : 0 ≤ ∑ i, ‖γ t i - y i‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hid t])
  obtain ⟨t,ht,htL,htg⟩ := (hne.and ((hm.and hgc).filter_mono nhdsWithin_le_nhds)).exists
  have hh : sq (γ t) ≤ sq y := hmy htL
  apply ht
  funext i
  have hb := Finset.single_le_sum (f := fun j => ‖γ t j - y j‖^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hid,htg,hg0] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
private def barrierFunction (R : ℝ) (z : ℂ) := 2 * (1 - (R : ℂ) / ((R : ℂ) + z))

private theorem barrierFunction_re (R : ℝ) (z : ℂ) :
    (barrierFunction R z).re = harmonicBarrier R z := by
  simp [barrierFunction,harmonicBarrier]

private theorem barrierFunction_analytic {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : 0 ≤ w.re) :
    AnalyticAt ℂ (barrierFunction R) w := by
  have hn : (R : ℂ) + w ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re,Complex.zero_re] at he
    linarith
  exact analyticAt_const.mul (analyticAt_const.sub
    (analyticAt_const.div (analyticAt_const.add analyticAt_id) hn))

private theorem analyticAt_coord {m : ℕ} (i : Fin m) (x : Fin m → ℂ) :
    AnalyticAt ℂ (fun z : Fin m → ℂ => z i) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt x

private theorem closed_nonneg {m : ℕ} {C : Set (Fin m → ℂ)}
    (hp : ∀ x ∈ C, ∀ i, 0 < (x i).re) {y} (hy : y ∈ closure C) (i) :
    0 ≤ (y i).re :=
  closure_minimal (fun z hz => (hp z hz i).le)
    (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_apply i))) hy

/-- A coordinate vanishing in real part along the entire boundary reaches
each sufficiently high level with all other coordinates still controlled. -/
theorem HasLocalDiscs.reaches_level {m : ℕ} {C : Set (Fin m → ℂ)}
    (hC : HasLocalDiscs C) (hne : C.Nonempty)
    (hp : ∀ x ∈ C, ∀ i, 0 < (x i).re)
    (k : Fin m) (hb : ∀ y ∈ closure C, y ∉ C → (y k).re = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      ∃ y ∈ C, (y k).re = T ∧ ‖y‖ ≤ K*T := by
  obtain ⟨x,hx⟩ := hne
  have hxk := hp x hx k
  let c := ∑ i, 2 * (x i).re
  obtain ⟨K,hK,hc⟩ : ∃ K : ℝ, 0 < K ∧ c/K < (x k).re := by
    obtain ⟨K,hK,hl⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
        |>.eventually (Iio_mem_nhds hxk) : ∀ᶠ K : ℝ in atTop, c/K < (x k).re)).exists
    exact ⟨K,hK,hl⟩
  have hlim : Tendsto (fun T => T * ∑ i, harmonicBarrier (K*T) (x i)) atTop (𝓝 (c/K)) := by
    simpa only [c,Finset.sum_div,Finset.mul_sum] using
      tendsto_finsetSum Finset.univ fun i _ => tendsto_mul_harmonicBarrier hK (hp x hx i).le
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_gt_atTop (x k).re,eventually_gt_atTop (‖x‖ / K),
    hlim.eventually (Iio_mem_nhds hc)] with T ht htx ht'
  have ht0 := hxk.trans ht
  have hR := mul_pos hK ht0
  let U := (closure C ∩ closedBall 0 (K*T)) ∩ {w | (w k).re ≤ T}
  have hu : IsCompact U :=
    ((isCompact_closedBall _ _).inter_left isClosed_closure).inter_right
      (isClosed_le (continuous_re.comp (continuous_apply k)) continuous_const)
  let H := fun z : Fin m → ℂ => z k - (T : ℂ) * ∑ i, barrierFunction (K*T) (z i)
  have he (z) : (H z).re = (z k).re - T * ∑ i, harmonicBarrier (K*T) (z i) := by
    simp only [H, Complex.sub_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,sub_zero,Complex.re_sum,barrierFunction_re]
  have ha (z) (hz : z ∈ U) : AnalyticAt ℂ H z :=
    (analyticAt_coord k z).sub (analyticAt_const.mul (Finset.analyticAt_fun_sum _
      fun i _ => (barrierFunction_analytic hR (closed_nonneg hp hz.1.1 i)).comp (f := fun w : Fin m → ℂ => w i)
        (analyticAt_coord i z)))
  have hxU : x ∈ U := by
    refine ⟨⟨subset_closure hx,mem_closedBall.mpr ?_⟩,ht.le⟩
    rw [dist_zero_right,mul_comm K]
    exact ((div_lt_iff₀ hK).mp htx).le
  obtain ⟨y,hy,hhy,hfr⟩ := hC.positive_frontier hu H ha
    ⟨x,hxU,by rw [he]; exact sub_pos.mpr ht'⟩
  have hyb (i) := closed_nonneg hp hy.1.1 i
  have hbn (i) := harmonicBarrier_nonneg hR (hyb i)
  have hbs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hbn i)
  rw [he,sub_pos] at hhy
  have hypos : 0 < (y k).re := (mul_nonneg ht0.le hbs).trans_lt hhy
  have hyc : y ∈ C := Classical.byContradiction fun hn => hypos.ne' (hb _ hy.1.1 hn)
  have hyT : (y k).re ≤ T := hy.2
  have hyn : ‖y‖ < K*T := by
    refine (pi_norm_lt_iff hR).mpr fun i => ?_
    have hle := Finset.single_le_sum (f := fun i => harmonicBarrier (K*T) (y i))
      (fun i _ => hbn i) (Finset.mem_univ i)
    apply lt_of_not_ge
    intro h
    have hge := ((one_le_harmonicBarrier_iff hR (hyb i)).mpr h).trans hle
    exact (mul_le_mul_of_nonneg_left hge ht0.le).not_gt (by simpa using hhy.trans_le hyT)
  refine ⟨y,hyc,hyT.eq_or_lt.resolve_right ?_,hyn.le⟩
  intro h
  apply hfr.resolve_left (not_not.mpr hyc)
  filter_upwards [(continuous_id.norm.tendsto y).eventually (Iio_mem_nhds hyn),
    ((continuous_re.comp (continuous_apply k)).tendsto y).eventually
      (Iio_mem_nhds h)] with z hz hz' hzc
  exact ⟨⟨subset_closure hzc,mem_closedBall.mpr (by rw [dist_zero_right];exact le_of_lt hz)⟩,
    le_of_lt hz'⟩


variable {m : ℕ} {C : Set (Fin m → ℂ)} {k : Fin m} {Q : ℝ}

@[expose] def dilate (C : Set (Fin m → ℂ)) (a : ℝ) := (fun x => (a : ℂ) • x) '' C

@[expose] def DilationLimit (C : Set (Fin m → ℂ)) (Q : ℝ) (p : Fin m → ℂ) : Prop :=
  ∃ (σ : ℕ → ℕ) (y : ℕ → Fin m → ℂ), Tendsto σ atTop atTop ∧
    (∀ n, y n ∈ dilate C (Q^(σ n))⁻¹) ∧ Tendsto y atTop (𝓝 p)

theorem HasLocalDiscs.dilate_of_pos (hC : HasLocalDiscs C)
    (hp : ∀ x ∈ C, ∀ i, 0 < (x i).re)
    (hb : ∀ y ∈ closure C, y ∉ C → (y k).re = 0) {a : ℝ} (ha : 0 < a) :
    HasLocalDiscs (dilate C a) ∧ (∀ x ∈ dilate C a, ∀ i, 0 < (x i).re) ∧
      ∀ y ∈ closure (dilate C a), y ∉ dilate C a → (y k).re = 0 := by
  have hn : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨γ,hγ,hd,hm,hn'⟩ := hC x hx
    refine ⟨fun t => (a : ℂ) • γ t, by simp [hγ],(analyticAt_const (v := (a : ℂ))).smul hd,?_,?_⟩
    · exact hm.mono fun t ht => ⟨_,ht,rfl⟩
    · exact hn'.mono fun t ht he => ht (smul_right_injective _ hn he)
  · rintro _ ⟨x,hx,rfl⟩ i
    simpa using mul_pos ha (hp _ hx i)
  · intro y hy hy'
    let f := fun w : Fin m → ℂ => (a : ℂ)⁻¹ • w
    have hm : MapsTo f (dilate C a) C := by
      rintro _ ⟨x,hx,rfl⟩
      simpa only [f,inv_smul_smul₀ hn] using hx
    have he := hb _ (hm.closure (continuous_id.const_smul ((a : ℂ)⁻¹)) hy)
      (fun h => hy' ⟨f y,h,smul_inv_smul₀ hn _⟩)
    simpa [f,← Complex.ofReal_inv,ha.ne'] using he

theorem HasLocalDiscs.limit_at_one (hC : HasLocalDiscs C) (hne : C.Nonempty)
    (hp : ∀ x ∈ C, ∀ i, 0 < (x i).re)
    (hb : ∀ y ∈ closure C, y ∉ C → (y k).re = 0) (hQ : 1 < Q) :
    ∃ p, DilationLimit C Q p ∧ (p k).re = 1 := by
  obtain ⟨K,hK,h⟩ := hC.reaches_level hne hp k hb
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_pow_atTop_atTop_of_one_lt hQ).eventually h)
  choose x hx hk hn using (fun n : ℕ => hN (n+N) (by omega))
  let y := fun n => (((Q^(n+N))⁻¹ : ℝ) : ℂ) • x n
  have hq (n : ℕ) : 0 < Q^n := pow_pos (zero_lt_one.trans hQ) _
  have hy (n) : y n ∈ closedBall 0 K := by
    rw [mem_closedBall,dist_zero_right]
    unfold y
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (hq _).le),
      inv_mul_le_iff₀ (hq _),mul_comm]
    exact hn n
  obtain ⟨p,_,σ,hσ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hy
  refine ⟨p,⟨fun n => σ n + N,y ∘ σ, tendsto_atTop_mono (fun n => Nat.le_add_right _ _)
    hσ.tendsto_atTop,fun n => ⟨_,hx (σ n),rfl⟩,ht⟩,?_⟩
  have hk' (n) : (y (σ n) k).re = 1 := by
    simp only [y,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hk,inv_mul_cancel₀ (hq _).ne']
  exact tendsto_nhds_unique (continuous_re.continuousAt.tendsto.comp (tendsto_pi_nhds.mp ht k))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hk' n).symm))


/-- The barrier also controls a chosen family of boundary coordinates on
small spheres. Compactness will let the tolerance go to zero. -/
private theorem between_spheres {p : Fin m → ℂ} {E : Finset (Fin m)}
    (hE : ∀ i ∈ E, (p i).re = 0) {r : ℝ} (hr : 0 < r)
    (hk : ∀ y ∈ closedBall p r, 0 < (y k).re)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝 p, ∀ A : Set (Fin m → ℂ), HasLocalDiscs A → x ∈ A →
      (∀ z ∈ A, ∀ i, 0 < (z i).re) →
      (∀ y ∈ closure A, y ∉ A → (y k).re = 0) →
      ∃ y ∈ A, dist y p = r ∧ ∀ i ∈ E, ‖y i - p i‖ < ε := by
  let H := fun z : Fin m → ℂ => (1 : ℂ) - ∑ i ∈ E, barrierFunction ε (z i - p i)
  have hRe (z) : (H z).re = 1 - ∑ i ∈ E, harmonicBarrier ε (z i - p i) := by
    simp only [H,Complex.sub_re,Complex.one_re,Complex.re_sum,barrierFunction_re]
  have ha (z : Fin m → ℂ) (hz : ∀ i ∈ E, 0 ≤ (z i - p i).re) : AnalyticAt ℂ H z :=
    analyticAt_const.sub (Finset.analyticAt_fun_sum _ fun i hi =>
      (barrierFunction_analytic he (hz i hi)).comp (f := fun w : Fin m → ℂ => w i - p i)
        ((analyticAt_coord i z).sub analyticAt_const))
  have hh : 0 < (H p).re := by simp [hRe,harmonicBarrier,he.ne']
  have hc := continuous_re.continuousAt.comp (ha p (by simp)).continuousAt
  filter_upwards [closedBall_mem_nhds p hr,hc.eventually (Ioi_mem_nhds hh)] with x hx hx'
  intro A hA hxa hp hb
  have hz (z : Fin m → ℂ) (hz : z ∈ closure A) (i) (hi : i ∈ E) :
      0 ≤ (z i - p i).re := by
    rw [Complex.sub_re,hE i hi,sub_zero]; exact closed_nonneg hp hz i
  obtain ⟨y,hy,hhy,hfront⟩ := hA.positive_frontier
    ((isCompact_closedBall p r).inter_left (isClosed_closure (s := A)))
    H (fun z h => ha z (hz _ h.1)) ⟨x,⟨subset_closure hxa,hx⟩,hx'⟩
  have hya : y ∈ A := Classical.byContradiction fun hn => (hk y hy.2).ne' (hb y hy.1 hn)
  refine ⟨y,hya,(mem_closedBall.mp hy.2).eq_or_lt.resolve_right ?_,?_⟩
  · intro h
    apply hfront.resolve_left (not_not.mpr hya)
    filter_upwards [isOpen_ball.eventually_mem (mem_ball.mpr h)] with z hza hz'
    exact ⟨subset_closure hz',ball_subset_closedBall hza⟩
  · rw [hRe,sub_pos] at hhy
    intro i hi
    apply lt_of_not_ge
    intro h
    exact hhy.not_ge (((one_le_harmonicBarrier_iff he (hz y hy.1 i hi)).mpr h).trans
      (Finset.single_le_sum (fun j hj => harmonicBarrier_nonneg he (hz y hy.1 j hj)) hi))



theorem DilationLimit.nonneg {p : Fin m → ℂ}
    (h : DilationLimit C Q p) (hp : ∀ x ∈ C, ∀ i, 0 < (x i).re)
    (hQ : 1 < Q) (i : Fin m) : 0 ≤ (p i).re := by
  obtain ⟨σ,y,_,hy,ht⟩ := h
  refine ge_of_tendsto (continuous_re.continuousAt.tendsto.comp (tendsto_pi_nhds.mp ht i))
    (Eventually.of_forall fun n => ?_)
  obtain ⟨x,hx,he⟩ := hy n
  change 0 ≤ (y n i).re
  simp only [← he,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  exact (mul_pos (inv_pos.mpr (pow_pos (zero_lt_one.trans hQ) _)) (hp _ hx i)).le

/-- A dilation limit touching the faces E, but with k positive, cannot be
isolated even after fixing the boundary coordinates. In fact every small
sphere carries such a limit. -/
theorem DilationLimit.nearby {p : Fin m → ℂ} (h : DilationLimit C Q p)
    (hC : HasLocalDiscs C) (hp : ∀ x ∈ C, ∀ i, 0 < (x i).re)
    (hb : ∀ y ∈ closure C, y ∉ C → (y k).re = 0) (hQ : 1 < Q)
    (hk : 0 < (p k).re) (E : Finset (Fin m)) (hE : ∀ i ∈ E, (p i).re = 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Ioo 0 R, ∃ q, DilationLimit C Q q ∧
      dist q p = r ∧ ∀ i ∈ E, q i = p i := by
  obtain ⟨σ,x,hσ,hx,ht⟩ := h
  obtain ⟨R,hR,hR'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (((continuous_re.comp (continuous_apply k)).tendsto p).eventually
      (Ioi_mem_nhds hk) : ∀ᶠ z : Fin m → ℂ in 𝓝 p, 0 < (z k).re)
  refine ⟨R,hR,?_⟩
  intro r hr
  have hkr (z) (hz : z ∈ closedBall p r) : 0 < (z k).re :=
    hR' (closedBall_subset_closedBall hr.2.le hz)
  let ε (n : ℕ) := 1 / ((n:ℝ)+1)
  have hex (n : ℕ) : ∃ j ≥ n, ∃ y ∈ dilate C (Q^(σ j))⁻¹, dist y p = r ∧
      ∀ i ∈ E, ‖y i - p i‖ < ε n := by
    have hε : 0 < ε n := by unfold ε; positivity
    obtain ⟨j,hj,hy⟩ := ((eventually_ge_atTop n).and
      (ht.eventually (between_spheres hE hr.1 hkr hε))).exists
    obtain ⟨hA,hpos,hb'⟩ := hC.dilate_of_pos hp hb
      (inv_pos.mpr (pow_pos (zero_lt_one.trans hQ) (σ j)))
    exact ⟨j,hj,hy _ hA (hx j) hpos hb'⟩
  choose j hj y hy hd hε using hex
  have hj' := tendsto_atTop_mono hj tendsto_id
  obtain ⟨q,hq,φ,hφ,hl⟩ := (isCompact_sphere p r).tendsto_subseq
    (x := y) (fun n => mem_sphere.mpr (hd n))
  refine ⟨q,⟨σ ∘ j ∘ φ, y ∘ φ,hσ.comp (hj'.comp hφ.tendsto_atTop),fun n => hy _,hl⟩,
    mem_sphere.mp hq,?_⟩
  intro i hi
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact tendsto_nhds_unique ((tendsto_pi_nhds.mp hl i).sub_const (p i)).norm
    (squeeze_zero (fun n => norm_nonneg _) (fun n => (hε (φ n) i hi).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))


end InfoTheory.PaperProofs.MarkovLz78Oscillations
