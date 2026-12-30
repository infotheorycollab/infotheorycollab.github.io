module

public import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.EntireGrowth
public import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CurveBarrier
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Tactic.FinCases

/-! Sending a curve with a sublinear leftward excursion into two half-planes.
The change of coordinates and its inverse preserve the dilation limits. -/

public noncomputable section
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations.Rectification

open Complex Filter Set EntireGrowth.Expansion

abbrev Plane := Fin 2 → ℂ

@[expose] def middle (K : ℝ) (z w : ℂ) := w + (64:ℂ)*K*(1+z).sqrt
@[expose] def rectify (K : ℝ) (p : Plane) : Plane :=
  ![p 0, ((middle K (p 0) (p 1)).sqrt + (4:ℂ)*K)^2]
@[expose] def recover (K : ℝ) (p : Plane) : Plane :=
  ![p 0, ((p 1).sqrt - (4:ℂ)*K)^2 - (64:ℂ)*K*(1+p 0).sqrt]

theorem sq_sqrt (z : ℂ) : z.sqrt^2 = z := by
  unfold Complex.sqrt
  rw [← cpow_mul_nat]
  norm_num

theorem sqrt_re_sq (z : ℂ) : 2*z.sqrt.re^2 = ‖z‖ + z.re := by
  rw [Complex.sqrt,cpow_inv_two_re,Real.sq_sqrt (by linarith [neg_le_abs z.re,abs_re_le_norm z])]
  ring

theorem sqrt_re_nn (z : ℂ) : 0 ≤ z.sqrt.re := by
  rw [Complex.sqrt,cpow_inv_two_re]
  exact Real.sqrt_nonneg _

theorem sqrt_sq {z : ℂ} (hz : 0 < z.re) : (z^2).sqrt = z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq_sqrt (z^2)) with h|h
  · exact h
  have hh := sqrt_re_nn (z^2)
  rw [h,neg_re] at hh
  linarith

theorem arithmetic {K h x d : ℝ} (hK : 1 ≤ K) (hh : 1 ≤ h) (hx : 0 ≤ x)
    (hd : d^2 ≤ K*(4*h^2 + 2*x^2+d+128*K*h)) :
    d ≤ 32*K*h + 4*K*x := by
  have hk : 0 < K := by linarith
  have hg : 0 < h := by linarith
  have hkk : K ≤ K^2 := by nlinarith
  have hhh : h ≤ h^2 := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_right hkk (sq_nonneg h)
  have h₂ := mul_le_mul_of_nonneg_right hkk (sq_nonneg x)
  have h₃ := mul_le_mul_of_nonneg_left hhh (sq_nonneg K)
  have h₄ := mul_le_mul_of_nonneg_left hh (sq_nonneg K)
  have hl : d^2 ≤ (32*K*h)^2 + (4*K*x)^2 := by
    linarith [sq_nonneg (d-K),mul_nonneg (sq_nonneg K) (sq_nonneg x),
      mul_nonneg (sq_nonneg K) (sq_nonneg h)]
  nlinarith [show 0 ≤ 32*K*h by positivity,show 0 ≤ 4*K*x by positivity,
    show 0 ≤ 32*K*h * (4*K*x) by positivity]

theorem left_bound {K : ℝ} (hK : 1 ≤ K) {z w : ℂ} (hz : 0 ≤ z.re)
    (hd : depth w ^ 2 ≤ K*(1+‖z‖+‖w‖)) :
    0 < (middle K z w).re + 4*K*(middle K z w).sqrt.re := by
  let u := middle K z w
  let h := (1+z).sqrt.re
  let x := u.sqrt.re
  have hk : 0 < K := by linarith
  have hu : u.re = w.re + 64*K*h := by simp [u,middle,h]
  have h₁ : 2*h^2 = ‖1+z‖ + (1+z).re := sqrt_re_sq _
  have h₂ : 2*x^2 = ‖u‖ + u.re := sqrt_re_sq _
  have hh : 1 ≤ h := by
    have hp : 1 ≤ (1+z).re := by simp [hz]
    nlinarith [re_le_norm (1+z),show 0 ≤ h from sqrt_re_nn _]
  have h₃ : 1+‖z‖ ≤ 4*h^2 := by
    have ht := norm_sub_le (1+z) (1:ℂ)
    rw [add_sub_cancel_left,norm_one] at ht
    have hp : 1 ≤ (1+z).re := by simp [hz]
    linarith [norm_nonneg (1+z)]
  have h₄ : ‖(1+z).sqrt‖ ≤ 2*h := by
    have he := congrArg norm (sq_sqrt (1+z))
    rw [norm_pow] at he
    have hp : 1 ≤ (1+z).re := by simp [hz]
    nlinarith
  have h₅ : ‖w‖ ≤ 2*x^2 + depth w + 128*K*h := by
    have ht := norm_sub_le u ((64:ℂ)*K*(1+z).sqrt)
    rw [show u - (64:ℂ)*K*(1+z).sqrt = w by simp [u,middle],norm_mul,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg hk.le] at ht
    norm_num at ht
    linarith [(depth_spec w).2,mul_le_mul_of_nonneg_left h₄ hk.le,mul_le_mul_of_nonneg_left hh hk.le]
  have hl := arithmetic hK hh (show 0 ≤ x from sqrt_re_nn _) (hd.trans
    (mul_le_mul_of_nonneg_left (by linarith) hk.le))
  change 0 < u.re + 4*K*x
  linarith [(depth_spec w).2,mul_le_mul_of_nonneg_left hh hk.le]

theorem slit {K : ℝ} {u : ℂ} (h : 0 < u.re + 4*K*u.sqrt.re) : u ∈ slitPlane := by
  by_cases hp : 0 < u.re
  · exact Or.inl hp
  apply Or.inr
  intro he
  have h₁ : u = (u.re:ℂ) := by apply Complex.ext <;> simp [he]
  have h₂ : ‖u‖ = -u.re := by
    conv_lhs => rw [h₁,Complex.norm_real,Real.norm_of_nonpos (le_of_not_gt hp)]
  have h₃ : u.sqrt.re = 0 := by nlinarith [sqrt_re_sq u]
  rw [h₃,mul_zero,add_zero] at h
  exact hp h

theorem positive {K : ℝ} (hK : 1 ≤ K) {p : Plane} (hz : 0 < (p 0).re)
    (hd : depth (p 1) ^ 2 ≤ K*(1+‖p 0‖+‖p 1‖)) : ∀ i, 0 < (rectify K p i).re := by
  intro i
  fin_cases i
  · exact hz
  let u := middle K (p 0) (p 1)
  change 0 < ((u.sqrt + (4:ℂ)*K)^2).re
  rw [add_sq,sq_sqrt]
  have h : 0 < u.re + 4*K*u.sqrt.re := left_bound hK hz.le hd
  simp [pow_two]
  nlinarith [mul_nonneg (show 0 ≤ K by linarith) (sqrt_re_nn u)]

theorem inverse {K : ℝ} (hK : 1 ≤ K) (p : Plane) : recover K (rectify K p) = p := by
  funext i
  fin_cases i
  · rfl
  let u := middle K (p 0) (p 1)
  change (((u.sqrt + (4:ℂ)*K)^2).sqrt - (4:ℂ)*K)^2 - (64:ℂ)*K*(1+p 0).sqrt = p 1
  have hp : 0 < (u.sqrt + (4:ℂ)*K).re := by simp;linarith [sqrt_re_nn u]
  rw [sqrt_sq hp,add_sub_cancel_right,sq_sqrt]
  exact add_sub_cancel_right _ _


theorem sqrtAnalytic {u : ℂ} (hu : u ∈ slitPlane) : AnalyticAt ℂ Complex.sqrt u :=
  (Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane) u hu

theorem analytic {K : ℝ} (hK : 1 ≤ K) {p : Plane} (hz : 0 < (p 0).re)
    (hd : depth (p 1) ^ 2 ≤ K*(1+‖p 0‖+‖p 1‖)) : AnalyticAt ℂ (rectify K) p := by
  have h₀ := (analyticAt_pi_iff.mp (analyticAt_id (𝕜 := ℂ) (z := p))) (0:Fin 2)
  have h₁ := (analyticAt_pi_iff.mp (analyticAt_id (𝕜 := ℂ) (z := p))) (1:Fin 2)
  have ha : AnalyticAt ℂ (fun q : Plane => (1+q 0).sqrt) p :=
    (sqrtAnalytic (u := 1+p 0) (Or.inl (by simp;linarith))).comp
      (f := fun q : Plane => 1+q 0) (analyticAt_const.add h₀)
  have hb : AnalyticAt ℂ (fun q : Plane => middle K (q 0) (q 1)) p :=
    h₁.add (analyticAt_const.mul ha)
  have hc := (sqrtAnalytic (slit (left_bound hK hz.le hd))).comp
    (f := fun q : Plane => middle K (q 0) (q 1)) hb
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact h₀
  exact (hc.add (analyticAt_const (v := (4:ℂ)*K))).pow 2

theorem continuous_recover {p : Plane} (K : ℝ) (hp : ∀ i, 0 ≤ (p i).re) :
    ContinuousAt (recover K) p := by
  have h₀ := (continuous_apply (0:Fin 2) (A := fun _ => ℂ)).continuousAt (x := p)
  have h₁ := (continuous_apply (1:Fin 2) (A := fun _ => ℂ)).continuousAt (x := p)
  have ha : ContinuousAt (fun q : Plane => (1+q 0).sqrt) p :=
    (Complex.continuousAt_sqrt (z := 1+p 0) (Or.inl (by simp;linarith [hp 0]))).comp
      (f := fun q : Plane => 1+q 0) (continuousAt_const.add h₀)
  have hb := (Complex.continuousAt_sqrt (Or.inl (hp 1))).comp
    (f := fun q : Plane => q 1) h₁
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact h₀
  exact ((hb.sub continuousAt_const).pow 2).sub (continuousAt_const.mul ha)

variable {C : Set Plane} {K : ℝ}

theorem transformed (hK : 1 ≤ K) (hC : HasLocalDiscs C)
    (hz : ∀ p ∈ C, 0 < (p 0).re)
    (hb : ∀ p ∈ closure C, p ∉ C → (p 0).re = 0)
    (hd : ∀ p ∈ C, depth (p 1) ^ 2 ≤ K*(1+‖p 0‖+‖p 1‖)) :
    HasLocalDiscs (rectify K '' C) ∧ (∀ p ∈ rectify K '' C, ∀ i, 0 < (p i).re) ∧
      ∀ p ∈ closure (rectify K '' C), p ∉ rectify K '' C → (p 0).re = 0 := by
  have hp : ∀ p ∈ rectify K '' C, ∀ i, 0 < (p i).re := by
    rintro _ ⟨p,hp,rfl⟩
    exact positive hK (hz p hp) (hd p hp)
  refine ⟨?_,hp,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨γ,hγ,ha,hm,hn⟩ := hC p hp
    have hi : Function.Injective (rectify K) := Function.LeftInverse.injective (inverse hK)
    refine ⟨rectify K ∘ γ,by simp [hγ],?_,hm.mono fun t ht => ⟨_,ht,rfl⟩,
      hn.mono fun t ht he => ht (hi he)⟩
    exact (show AnalyticAt ℂ (rectify K) (γ 0) by
      rw [hγ]; exact analytic hK (hz p hp) (hd p hp)).comp ha
  intro p hcl hn
  have hp' (i) : 0 ≤ (p i).re :=
    closure_minimal (fun q hq => (hp q hq i).le)
      (isClosed_le continuous_const (continuous_re.comp (continuous_apply i))) hcl
  have hr := continuous_recover K hp'
  have hm : MapsTo (recover K) (rectify K '' C) C := by
    rintro _ ⟨q,hq,rfl⟩
    rwa [inverse hK]
  have hrc : recover K p ∈ closure C := hr.continuousWithinAt.mem_closure hcl hm
  by_cases h : recover K p ∈ C
  · have ha := (analytic hK (hz _ h) (hd _ h)).continuousAt.comp hr
    have he : ∀ᶠ q in 𝓝[rectify K '' C] p, (rectify K ∘ recover K) q = q := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      obtain ⟨x,hx,rfl⟩ := hq
      simp [inverse hK]
    have : (𝓝[rectify K '' C] p).NeBot := mem_closure_iff_clusterPt.mp hcl
    exact (hn ⟨_,h,tendsto_nhds_unique_of_eventuallyEq ha.continuousWithinAt.tendsto
      continuousWithinAt_id.tendsto he⟩).elim
  exact hb (recover K p) hrc h


theorem root_decay {e z : ℕ → ℂ} {u : ℂ} (he : Tendsto e atTop (𝓝 0))
    (hz : Tendsto (fun n => e n * z n) atTop (𝓝 u)) :
    Tendsto (fun n => e n * (z n).sqrt) atTop (𝓝 0) := by
  have ht := he.mul hz
  rw [zero_mul] at ht
  have hn := ht.norm.sqrt
  rw [norm_zero,Real.sqrt_zero] at hn
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (hn.congr' (Eventually.of_forall fun n => ?_))
  change Real.sqrt ‖e n * (e n * z n)‖ = ‖e n * (z n).sqrt‖
  rw [show e n * (e n * z n) = (e n * (z n).sqrt)^2 by rw [mul_pow,sq_sqrt];ring,
    norm_pow,Real.sqrt_sq (norm_nonneg _)]

theorem recover_limit {e : ℕ → ℂ} {x : ℕ → Plane} {p : Plane}
    (he : Tendsto e atTop (𝓝 0))
    (hx : Tendsto (fun n => e n • x n) atTop (𝓝 p)) :
    Tendsto (fun n => e n • recover K (x n)) atTop (𝓝 p) := by
  have h₀ : Tendsto (fun n => e n * x n 0) atTop (𝓝 (p 0)) := tendsto_pi_nhds.mp hx 0
  have h₁ : Tendsto (fun n => e n * x n 1) atTop (𝓝 (p 1)) := tendsto_pi_nhds.mp hx 1
  have h₂ : Tendsto (fun n => e n * (1 + x n 0)) atTop (𝓝 (p 0)) := by
    simpa only [mul_add,mul_one,zero_add] using he.add h₀
  have h₃ := root_decay he (z := fun n => x n 1) h₁
  have h₄ := root_decay he (z := fun n => 1+x n 0) h₂
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · exact h₀
  have ht := ((h₁.sub (h₃.mul_const (8*(K:ℂ)))).add
    (he.mul_const (16*(K:ℂ)^2))).sub (h₄.mul_const (64*(K:ℂ)))
  simp only [zero_mul,sub_zero,add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  change _ = e n * (((x n 1).sqrt - (4:ℂ)*K)^2 - (64:ℂ)*K*(1+x n 0).sqrt)
  rw [sub_sq,sq_sqrt]
  ring

theorem original_limit {Q : ℝ} (hQ : 1 < Q) (hK : 1 ≤ K) {p : Plane}
    (hp : DilationLimit (rectify K '' C) Q p) : DilationLimit C Q p := by
  obtain ⟨σ,y,hσ,hy,ht⟩ := hp
  let e := fun n => (((Q^(σ n))⁻¹ : ℝ) : ℂ)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e,Function.comp_def,Pi.inv_apply,ofReal_zero] using
      (continuous_ofReal.tendsto _).comp
        (((tendsto_pow_atTop_atTop_of_one_lt hQ).comp hσ).inv_tendsto_atTop)
  have hex (n) : ∃ q ∈ C, e n • rectify K q = y n := by
    obtain ⟨_,⟨q,hq,rfl⟩,heq⟩ := hy n
    exact ⟨_,hq,heq⟩
  choose x hx hxy using hex
  refine ⟨σ,fun n => e n • x n,hσ,fun n => ⟨_,hx n,rfl⟩,?_⟩
  have hr := recover_limit (K := K) he (x := fun n => rectify K (x n))
    (ht.congr' (Eventually.of_forall fun n => (hxy n).symm))
  simpa only [inverse hK] using hr


theorem many_limits {Q : ℝ} (hQ : 1 < Q) (hK : 1 ≤ K)
    (hC : HasLocalDiscs C) (hne : C.Nonempty)
    (hz : ∀ p ∈ C, 0 < (p 0).re)
    (hb : ∀ p ∈ closure C, p ∉ C → (p 0).re = 0)
    (hd : ∀ p ∈ C, depth (p 1) ^ 2 ≤ K*(1+‖p 0‖+‖p 1‖))
    (hf : ∀ w : ℂ, w.re = 0 →
      {p : Plane | 0 < (p 0).re ∧ DilationLimit C Q p ∧ p 1 = w}.Countable) :
    ¬ {p : Plane | 0 < (p 0).re ∧ 0 < (p 1).re ∧ DilationLimit C Q p}.Countable := by
  obtain ⟨hc,hp,hfr⟩ := transformed hK hC hz hb hd
  obtain ⟨p,hl,hpk⟩ := hc.limit_at_one (hne.image _) hp hfr hQ
  have hpos : 0 < (p 0).re := by rw [hpk]; exact one_pos
  have hm (E : Finset (Fin 2)) (hE : ∀ i ∈ E, (p i).re = 0) :
      ¬ {q : Plane | 0 < (q 0).re ∧ DilationLimit C Q q ∧
        ∀ i ∈ E, q i = p i}.Countable := by
    obtain ⟨R,hR,hnear⟩ := hl.nearby hc hp hfr hQ hpos E hE
    obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_lt continuous_const (continuous_re.comp (continuous_apply (0:Fin 2) (A := fun _ => ℂ)))).mem_nhds (x := p) hpos)
    intro h
    have hh := (h.image (fun z => dist z p)).dense_compl ℝ
    obtain ⟨r,hmiss,hr,hrr⟩ := hh.exists_between (lt_min hR hδ)
    obtain ⟨q,hql,hq,hqe⟩ := hnear r ⟨hr,lt_of_lt_of_le hrr (min_le_left _ _)⟩
    exact hmiss ⟨q,⟨hδ' (Metric.mem_ball.mpr
      (hq.trans_lt (lt_of_lt_of_le hrr (min_le_right _ _)))),original_limit hQ hK hql,hqe⟩,hq⟩
  have h₁ : 0 < (p 1).re := by
    refine lt_of_le_of_ne (hl.nonneg hp hQ 1) fun he => ?_
    apply hm {1} (by simpa using he.symm)
    apply (hf (p 1) he.symm).mono
    intro q h
    exact ⟨h.1,h.2.1,h.2.2 1 (by simp)⟩
  obtain ⟨R,hR,hnear⟩ := hl.nearby hc hp hfr hQ hpos ∅ (by simp)
  have ho : IsOpen {q : Plane | 0 < (q 0).re ∧ 0 < (q 1).re} :=
    (isOpen_lt continuous_const (continuous_re.comp (continuous_apply 0))).inter
      (isOpen_lt continuous_const (continuous_re.comp (continuous_apply 1)))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (show p ∈ _ from ⟨hpos,h₁⟩))
  intro h
  have hh := (h.image (fun z => dist z p)).dense_compl ℝ
  obtain ⟨r,hmiss,hr,hrr⟩ := hh.exists_between (lt_min hR hδ)
  obtain ⟨q,hql,hq,_⟩ := hnear r ⟨hr,lt_of_lt_of_le hrr (min_le_left _ _)⟩
  have hq' := hδ' (show q ∈ Metric.ball p δ from Metric.mem_ball.mpr
    (hq.trans_lt (lt_of_lt_of_le hrr (min_le_right _ _))))
  exact hmiss ⟨q,⟨hq'.1,hq'.2,original_limit hQ hK hql⟩,hq⟩

theorem small_error {e t f : ℕ → ℝ} {c : ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hn : ∀ n, 0 ≤ e n)
    (ht : Tendsto (fun n => e n * t n) atTop (𝓝 c))
    (hf : ∀ n, 0 ≤ f n)
    (hh : ∀ ε : ℝ, 0 < ε → ∃ D, ∀ n, f n ≤ ε*t n + D) :
    Tendsto (fun n => e n*f n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ := (tendsto_id.mul_const c).eventually
    (gt_mem_nhds (show (0:ℝ)*c < ε by simpa))
  obtain ⟨δ,hδ',hδ''⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and (hδ.filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists
  obtain ⟨D,hD⟩ := hh δ hδ'
  have hu := (ht.const_mul δ).add (he.mul_const D)
  rw [zero_mul,add_zero] at hu
  filter_upwards [hu.eventually (gt_mem_nhds hδ'')] with n h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (hn _) (hf _))]
  exact lt_of_le_of_lt (by linarith [mul_le_mul_of_nonneg_left (hD n) (hn n)] :
    e n * f n ≤ δ * (e n * t n) + e n * D) h

end InfoTheory.PaperProofs.MarkovLz78Oscillations.Rectification
