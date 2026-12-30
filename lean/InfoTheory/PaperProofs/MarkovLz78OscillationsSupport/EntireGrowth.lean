module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Bounds after twice integrating an exponential series with a separated top rate. -/

public noncomputable section
open Filter Set Complex
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations.EntireGrowth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {ι : Type*} {r : ι → ℝ} {u : ι → V} {μ : ℝ}

@[expose] def wave (r : ℝ) (v : V) (z : ℂ) := Complex.exp (-(r:ℂ)*z) • v

theorem wave_deriv (r : ℝ) (v : V) (z : ℂ) :
    HasDerivAt (wave r v) (wave r (-(r:ℂ) • v) z) z := by
  unfold wave
  simpa only [Function.comp_def,smul_smul] using
    (((Complex.hasDerivAt_exp _).comp z (hasDerivAt_const_mul (-(r:ℂ)))).smul_const v)

theorem norm_wave (r : ℝ) (v : V) (z : ℂ) :
    ‖wave r v z‖ = Real.exp (r * -z.re) * ‖v‖ := by
  simp [wave,norm_smul,Complex.norm_exp,Complex.mul_re]

theorem wave_bound (hr : ∀ p, 0 < r p) (hu : ∀ p, u p ≠ 0 → r p ≤ μ)
    {x : ℝ} (hx : 0 ≤ x) (z : ℂ) (hz : -x ≤ z.re) (p : ι) :
    ‖wave (r p) (u p) z‖ ≤ Real.exp (μ*x)*‖u p‖ := by
  by_cases hp : u p = 0
  · simp [hp,wave]
  rw [norm_wave]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left (show -z.re ≤ x by linarith) (hr p).le).trans
      (mul_le_mul_of_nonneg_right (hu p hp) hx))) (norm_nonneg _)

section
variable [CompleteSpace V]
theorem series_diff (hr : ∀ p, 0 < r p) (hu : ∀ p, u p ≠ 0 → r p ≤ μ)
    (hs : Summable (fun p => ‖u p‖)) :
    Differentiable ℂ (fun z => ∑' p, wave (r p) (u p) z) := by
  intro z
  let x := |z.re| + 1
  have hx : 0 ≤ x := by unfold x; positivity
  have hz : -x < z.re := by unfold x; linarith [neg_le_abs z.re]
  let v p := -(r p : ℂ) • u p
  have hv (p) (hp : v p ≠ 0) : r p ≤ μ := hu p fun he => hp (by simp [v,he])
  have hs' : Summable (fun p => ‖v p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (hs.mul_left μ)
    by_cases h : u p = 0
    · simp [v,h]
    simpa [v,norm_smul,Real.norm_of_nonneg (hr p).le] using
      mul_le_mul_of_nonneg_right (hu p h) (norm_nonneg (u p))
  exact (hasDerivAt_tsum_of_isPreconnected (g := fun p => wave (r p) (u p))
    (g' := fun p => wave (r p) (v p)) (hs'.mul_left (Real.exp (μ*x)))
    (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt (-x)).isPreconnected
    (fun p w _ => wave_deriv _ _ _)
    (fun p w hw => wave_bound hr hv hx w (le_of_lt hw) p) hz
    (Summable.of_norm_bounded (hs.mul_left (Real.exp (μ*x)))
      (wave_bound hr hu hx z hz.le)) hz).differentiableAt

structure Expansion (G : ℂ → V) (a μ : ℝ) (b : V) where
  top : μ < a
  pos : 0 < μ
  nonzero : b ≠ 0
  H' : ℂ → V
  H'' : ℂ → V
  first : ∀ z, HasDerivAt (fun w => G w - wave a b w) (H' z) z
  second : ∀ z, HasDerivAt H' (H'' z) z
  M : ℝ
  Mpos : 0 ≤ M
  bounded : ∀ x : ℝ, 0 ≤ x → ∀ z : ℂ, -x ≤ z.re → ‖H'' z‖ ≤ Real.exp (μ*x) * M

theorem extend [FiniteDimensional ℝ V] (hr : ∀ p, 0 < r p) {p : ι} (hp : u p ≠ 0) (hm : 0 < μ)
    (ht : μ < r p) (hu : ∀ q, q ≠ p → u q ≠ 0 → r q ≤ μ)
    (hs : Summable (fun q => ‖u q‖)) (y v : V) :
    ∃ (G G' : ℂ → V) (b : V), G 1 = y ∧ G' 1 = v ∧
      (∀ z, HasDerivAt G (G' z) z) ∧
      (∀ z, HasDerivAt G' (∑' q, wave (r q) (u q) z) z) ∧
      Nonempty (Expansion G (r p) μ b) := by
  have ha (q) (hq : u q ≠ 0) : r q ≤ r p := by
    by_cases h : q = p
    · rw [h]
    exact le_trans (hu q h hq) ht.le
  obtain ⟨G',hg',hd'⟩ := (series_diff hr ha hs).isExactOn_univ.with_val_at 1 v
  have hd : Differentiable ℂ G' := fun z => (hd' z trivial).differentiableAt
  obtain ⟨G,hg,hder⟩ := hd.isExactOn_univ.with_val_at 1 y
  let a := -(r p : ℂ)
  have han : a ≠ 0 := neg_ne_zero.mpr (ofReal_ne_zero.mpr (hr p).ne')
  let b := a⁻¹ • a⁻¹ • u p
  have hb : b ≠ 0 := smul_ne_zero (inv_ne_zero han) (smul_ne_zero (inv_ne_zero han) hp)
  refine ⟨G,G',b,hg,hg',fun z => hder z trivial,fun z => hd' z trivial,
    ⟨⟨ht,hm,hb,fun z => G' z - wave (r p) (a • b) z,
      fun z => (∑' q, wave (r q) (u q) z) - wave (r p) (u p) z,
      fun z => (hder z trivial).fun_sub (wave_deriv _ _ _),?_,∑' q, ‖u q‖,
      tsum_nonneg (fun _ => norm_nonneg _),?_⟩⟩⟩
  · intro z
    have he : a • a • b = u p := by simp [b,smul_inv_smul₀ han]
    have h := (hd' z trivial).fun_sub (wave_deriv (r p) (a • b) z)
    change HasDerivAt _ (_ - wave (r p) (a • a • b) z) z at h
    rwa [he] at h
  intro x hx z hz
  classical
  let f q := wave (r q) (u q) z
  have hf : Summable f := Summable.of_norm_bounded (hs.mul_left (Real.exp (r p*x)))
    (wave_bound hr ha hx z hz)
  have hh := hf.hasSum.sub (hasSum_ite_eq p (f p))
  change ‖(∑' q, f q) - f p‖ ≤ _
  rw [← hh.tsum_eq,← tsum_mul_left]
  apply (norm_tsum_le_tsum_norm hh.summable.norm).trans
  apply Summable.tsum_le_tsum _ hh.summable.norm (hs.mul_left (Real.exp (μ*x)))
  intro q
  by_cases h : q = p
  · simp [h]
    positivity
  simp only [ite_eq_right h,sub_zero,f]
  rw [norm_wave]
  by_cases hn : u q = 0
  · simp [hn]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left (show -z.re ≤ x by linarith) (hr q).le).trans
      (mul_le_mul_of_nonneg_right (hu q h hn) hx))) (norm_nonneg _)


end
namespace Expansion

variable {G : ℂ → V} {a : ℝ} {b : V} (E : Expansion G a μ b)
@[expose] def remainder (G : ℂ → V) (a : ℝ) (b : V) (z : ℂ) := G z - wave a b z

theorem taylor {x : ℝ} (hx : 0 ≤ x) {z w : ℂ} (hz : -x ≤ z.re) (hw : -x ≤ w.re) :
    ‖remainder G a b w - remainder G a b z - (w-z) • E.H' z‖ ≤
      Real.exp (μ*x) * E.M * ‖w-z‖ * ‖w-z‖ := by
  let S := {t : ℂ | -x ≤ t.re} ∩ Metric.closedBall z ‖w-z‖
  have hs : Convex ℝ S := (convex_halfSpace_re_ge (-x)).inter (convex_closedBall _ _)
  have h₁ : z ∈ S := ⟨hz,Metric.mem_closedBall_self (norm_nonneg _)⟩
  have h₂ : w ∈ S := ⟨hw,by rw [Metric.mem_closedBall,dist_eq_norm]⟩
  have hd (u : ℂ) : HasDerivAt (fun t => remainder G a b t - t • E.H' z)
      (E.H' u - E.H' z) u := by
    simpa only [one_smul,remainder] using (E.first u).fun_sub ((hasDerivAt_id' u).smul_const (E.H' z))
  have hb (u : ℂ) (hu : u ∈ S) : ‖E.H' u - E.H' z‖ ≤ Real.exp (μ*x) * E.M * ‖w-z‖ := by
    have he : ‖u-z‖ ≤ ‖w-z‖ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu.2
    exact (hs.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (E.second t).hasDerivWithinAt)
      (fun t ht => E.bounded x hx t (show t ∈ S from ht).1) h₁ hu).trans
        (mul_le_mul_of_nonneg_left he (mul_nonneg (Real.exp_pos _).le E.Mpos))
  have ht := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hd u).hasDerivWithinAt) hb h₁ h₂
  rw [sub_smul,sub_sub_sub_comm]
  exact ht


theorem slope {K T : ℝ} (hT : 1 ≤ T) (_hK : 0 ≤ K) {z : ℂ} (hz : 0 ≤ z.re)
    (hz₀ : ‖remainder G a b z‖ ≤ K*T)
    (hz₁ : ‖remainder G a b (z + (Real.sqrt T : ℂ))‖ ≤ K*T) :
    ‖E.H' z‖ ≤ (2*K + E.M)*Real.sqrt T := by
  have ht : 0 < T := by linarith
  let w := z + (Real.sqrt T : ℂ)
  have hw : -0 ≤ w.re := by simp [w]; positivity
  have he : ‖w-z‖ = Real.sqrt T := by simp [w,Real.norm_of_nonneg (Real.sqrt_nonneg T)]
  have hh := E.taylor (le_refl 0) (show -0 ≤ z.re by simpa) hw
  rw [mul_zero,Real.exp_zero,one_mul,he,mul_assoc,Real.mul_self_sqrt ht.le] at hh
  have hi := norm_sub_le (remainder G a b w - remainder G a b z)
    (remainder G a b w - remainder G a b z - (w-z) • E.H' z)
  rw [sub_sub_cancel,norm_smul,he] at hi
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr ht)
  have hb := norm_sub_le (remainder G a b w) (remainder G a b z)
  change ‖remainder G a b w‖ ≤ K*T at hz₁
  rw [mul_left_comm,Real.mul_self_sqrt ht.le]
  linarith

theorem difference {K T x : ℝ} (hT : 1 ≤ T) (hK : 0 ≤ K) {w : ℂ}
    (hx : 0 ≤ x) (hw : -x ≤ w.re)
    (hz₀ : ‖remainder G a b (w+(x:ℂ))‖ ≤ K*T)
    (hz₁ : ‖remainder G a b (w+(x:ℂ)+(Real.sqrt T : ℂ))‖ ≤ K*T) :
    ‖remainder G a b w - remainder G a b (w+(x:ℂ))‖ ≤
      x * ((2*K + E.M)*Real.sqrt T) + Real.exp (μ*x) * E.M * x^2 := by
  let z := w + (x:ℂ)
  have hz : 0 ≤ z.re := by simp [z];linarith
  have h₁ := E.slope hT hK hz hz₀ hz₁
  have he : ‖w-z‖ = x := by simp [z,Real.norm_of_nonneg hx]
  have hh := E.taylor hx (show -x ≤ z.re by linarith) hw
  rw [he] at hh
  have hi := norm_sub_le (remainder G a b w - remainder G a b z - (w-z) • E.H' z)
    (-((w-z) • E.H' z))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_smul,he] at hi
  change ‖remainder G a b w - remainder G a b z‖ ≤ _
  linarith [mul_le_mul_of_nonneg_left h₁ hx]



theorem absorb {a μ ε C : ℝ} (ht : μ < a) (hm : 0 < μ) (he : 0 < ε) (hc : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, 0 ≤ x →
      C*x^2 * Real.exp (μ*x) ≤ ε*Real.exp (a*x) + D := by
  have hδ := sub_pos.mpr ht
  have hl : Tendsto (fun x : ℝ => C/(a-μ)^2 * (((a-μ)*x)^2 * Real.exp (-((a-μ)*x))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,mul_zero] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_id.const_mul_atTop hδ)).const_mul (C/(a-μ)^2)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds he))
  refine ⟨C*R^2 * Real.exp (μ*R),by positivity,fun x hx => ?_⟩
  rcases le_total x R with h|h
  · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul
      (mul_le_mul_of_nonneg_left (by nlinarith : x^2 ≤ R^2) hc)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hm.le)) (by positivity) (by positivity))
  have hh := mul_le_mul_of_nonneg_right (le_of_lt (hR x h)) (Real.exp_pos (a*x)).le
  apply le_add_of_le_of_nonneg _ (by positivity)
  convert! hh using 1
  rw [mul_assoc (C / _),mul_assoc _ (Real.exp _),← Real.exp_add,
    show -((a-μ)*x)+a*x = μ*x by ring]
  field_simp

include E in
theorem raw_bound {K : ℝ} (hK : 0 ≤ K) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (T : ℝ) (w : ℂ) (x : ℝ), 1 ≤ T → 0 ≤ x → -x ≤ w.re →
      ‖remainder G a b (w+(x:ℂ))‖ ≤ K*T →
      ‖remainder G a b (w+(x:ℂ)+(Real.sqrt T : ℂ))‖ ≤ K*T →
      x^2 + ‖remainder G a b w - remainder G a b (w+(x:ℂ))‖ ≤
        ε * (T + Real.exp (a*x)) + D := by
  let c := 2*K + E.M
  have hm := E.Mpos
  obtain ⟨D,hD,h⟩ := absorb E.top E.pos he
    (show 0 ≤ 1 + c^2/ε + E.M by positivity)
  refine ⟨D,hD,fun T w x hT hx hw h₀ h₁ => ?_⟩
  have hs : x * (c*Real.sqrt T) ≤ ε*T + c^2/ε*x^2 := by
    apply le_of_mul_le_mul_left _ he
    have hh := sq_nonneg (ε*Real.sqrt T - c*x)
    have hh' := sq_nonneg (ε*Real.sqrt T + c*x)
    have hh'' := Real.sq_sqrt (show 0 ≤ T by linarith)
    field_simp
    nlinarith [congrArg (fun y => ε^2 * y) hh'']
  have hg := mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg E.pos.le hx))
    (show 0 ≤ (1+c^2/ε)*x^2 by positivity)
  have hd := E.difference hT hK hx hw h₀ h₁
  change _ ≤ x * (c * Real.sqrt T) + _ at hd
  linarith [h x hx]

@[expose] def depth (w : ℂ) := max 0 (-w.re)
@[expose] def clipped (w : ℂ) := w + (depth w : ℂ)

theorem depth_spec (w : ℂ) : 0 ≤ depth w ∧ -depth w ≤ w.re := by
  exact ⟨le_max_left _ _,neg_le.mp (le_max_right 0 (-w.re))⟩

theorem clip_nonneg (w : ℂ) : 0 ≤ (clipped w).re := by
  simp only [clipped,add_re,ofReal_re]
  linarith [(depth_spec w).2]

theorem norm_clip (w : ℂ) : ‖clipped w‖ ≤ 2*‖w‖ := by
  have h : depth w ≤ ‖w‖ := max_le (norm_nonneg _) ((neg_le_abs _).trans (abs_re_le_norm w))
  refine (norm_add_le w (depth w:ℂ)).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (depth_spec w).1]
  linarith

include E in
theorem control {K : ℝ} (hK : 0 ≤ K) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (T : ℝ) (w : ℂ), 1 ≤ T → ‖G w‖ ≤ K*T →
      ‖remainder G a b (clipped w)‖ ≤ K*T →
      ‖remainder G a b (clipped w+(Real.sqrt T : ℂ))‖ ≤ K*T →
      depth w ^ 2 + ‖remainder G a b w - remainder G a b (clipped w)‖ ≤ ε*T + D := by
  have hb := norm_pos_iff.mpr E.nonzero
  let A := 2*(2*K+‖b‖)/‖b‖
  have ha : 0 ≤ A := by unfold A; positivity
  let η := min (‖b‖/2) (ε/(1+A))
  have hn : 0 < η := by unfold η; positivity
  obtain ⟨D,hD,h⟩ := E.raw_bound hK hn
  refine ⟨2*D,by positivity,fun T w hT hg h₀ h₁ => ?_⟩
  obtain ⟨hx,hw⟩ := depth_spec w
  by_cases hp : 0 ≤ w.re
  · simp only [clipped,depth,max_eq_left (neg_nonpos.mpr hp),ofReal_zero,add_zero,
      sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    have : 0 ≤ T := by linarith
    positivity
  have heq : depth w = -w.re := max_eq_right (by linarith)
  have hh := h T w (depth w) hT hx hw h₀ h₁
  change _ + ‖_ - remainder _ _ _ (clipped w)‖ ≤ _ at hh
  have hwv := norm_sub_le (G w) (remainder G a b w)
  have hd := norm_sub_le (remainder G a b w - remainder G a b (clipped w))
    (-remainder G a b (clipped w))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hd
  rw [show G w - remainder G a b w = wave a b w by simp [remainder],norm_wave,← heq] at hwv
  have hn' : η ≤ ‖b‖/2 := min_le_left _ _
  have ht' : 0 ≤ T := by linarith
  have hb' : Real.exp (a*depth w) ≤ A*T + 2*D/‖b‖ := by
    unfold A
    field_simp
    linarith [mul_le_mul_of_nonneg_right hn' (Real.exp_pos (a*depth w)).le,
      mul_le_mul_of_nonneg_right hn' ht',mul_nonneg hb.le ht',sq_nonneg (depth w)]
  have hη : η * (1+A) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hD' : η * (2*D/‖b‖) ≤ D := by
    rw [← mul_div_assoc,div_le_iff₀ hb]
    linarith [mul_le_mul_of_nonneg_right hn' hD]
  linarith [mul_le_mul_of_nonneg_right hη ht',mul_le_mul_of_nonneg_left hb' hn.le]


theorem top_rate {m : ℕ} {Q : ℝ} (hQ : 1 < Q) {b : Fin m → ℝ} (hb : ∀ i, 0 < b i)
    {r : Fin m × ℤ → ℝ} (hr : ∀ i n, r (i,n) = b i * Q^n) (hinj : Function.Injective r)
    {u : Fin m × ℤ → V} (hn : ∃ p, u p ≠ 0)
    (he : ∀ᶠ n : ℕ in atTop, ∀ i, u (i,(n:ℤ)) = 0) :
    ∃ (p : Fin m × ℤ) (μ : ℝ), u p ≠ 0 ∧ 0 < μ ∧ μ < r p ∧
      ∀ q, q ≠ p → u q ≠ 0 → r q ≤ μ := by
  classical
  obtain ⟨w,hw⟩ := hn
  have hpos (p : Fin m × ℤ) : 0 < r p := by
    rw [hr p.1 p.2]
    exact mul_pos (hb _) (zpow_pos (zero_lt_one.trans hQ) _)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  have : Nonempty (Fin m) := ⟨w.1⟩
  obtain ⟨j,hj⟩ := Finite.exists_max b
  obtain ⟨L,hL,_⟩ := exists_mem_Ico_zpow (div_pos (half_pos (hpos w)) (hb j)) hQ
  let F := (Finset.univ ×ˢ Finset.Icc L (N:ℤ)).filter fun p => u p ≠ 0
  have hf (p) (hp : u p ≠ 0) (hh : r w / 2 ≤ r p) : p ∈ F := by
    rcases p with ⟨i,n⟩
    simp only [F,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,Finset.mem_Icc,true_and]
    refine ⟨⟨?_,?_⟩,hp⟩
    · apply (zpow_right_strictMono₀ hQ).le_iff_le.mp
      apply le_trans hL
      rw [div_le_iff₀ (hb j),mul_comm,← hr]
      rw [hr i n] at hh
      rw [hr j n]
      exact hh.trans (mul_le_mul_of_nonneg_right (hj i) (zpow_pos (zero_lt_one.trans hQ) _).le)
    by_contra! h
    apply hp
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ n)] using hN n.toNat (by omega) i
  obtain ⟨p,hp,hmax⟩ := F.exists_max_image r ⟨w,hf w hw (half_lt_self (hpos w)).le⟩
  have hlt : r w / 2 < r p :=
    (half_lt_self (hpos w)).trans_le (hmax _ (hf w hw (half_lt_self (hpos w)).le))
  have hu := (Finset.mem_filter.mp hp).2
  by_cases h : (F.erase p).Nonempty
  · obtain ⟨q,hq,hm⟩ := (F.erase p).exists_max_image r h
    have hh := Finset.mem_erase.mp hq
    refine ⟨p,max (r w/2) (r q),hu,lt_max_of_lt_left (half_pos (hpos _)),
      max_lt hlt (lt_of_le_of_ne (hmax q hh.2) (fun e => hh.1 (hinj e))),?_⟩
    intro t ht ht'
    rcases le_total (r t) (r w/2) with hl|hl
    · exact le_max_of_le_left hl
    exact le_max_of_le_right (hm _ (Finset.mem_erase.mpr ⟨ht,hf _ ht' hl⟩))
  exact ⟨p,r w/2,hu,half_pos (hpos _),hlt,fun q hq hq' =>
    le_of_not_ge fun h' => h ⟨q,Finset.mem_erase.mpr ⟨hq,hf _ hq' h'⟩⟩⟩

end Expansion
end InfoTheory.PaperProofs.MarkovLz78Oscillations.EntireGrowth
