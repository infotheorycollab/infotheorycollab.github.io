module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! Local boundary uniqueness by the maximum principle on half-discs. -/

public noncomputable section

open Complex Filter Set Metric
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- A continuous holomorphic half-disc vanishing on the diameter vanishes
on a smaller half-disc. Use a pole on the opposite side of the diameter
and let its order tend to infinity. -/
theorem vanishes_near_diameter {F : ℂ → ℂ} {z : ℂ} (hz : z.re = 0)
    {R : ℝ} (hR : 0 < R)
    (hF : ContinuousOn F (closedBall z R ∩ {w | 0 ≤ w.re}))
    (hd : DifferentiableOn ℂ F (ball z R ∩ {w | 0 < w.re}))
    (hv : ∀ w ∈ closedBall z R, w.re = 0 → F w = 0) :
    ∀ w ∈ ball z (R/3), 0 < w.re → F w = 0 := by
  let U := ball z R ∩ {w : ℂ | 0 < w.re}
  let K := closedBall z R ∩ {w : ℂ | 0 ≤ w.re}
  have hu : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_re)
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_re)
  have hUK : U ⊆ K := fun x h => ⟨ball_subset_closedBall h.1, (show 0 < x.re from h.2).le⟩
  have hcl : closure U ⊆ K := closure_minimal hUK hk.isClosed
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hF
  have hC0 : 0 ≤ C := (norm_nonneg _).trans
    (hC z ⟨mem_closedBall_self hR.le,hz.ge⟩)
  let a := z - (↑(R/3) : ℂ)
  have ha : dist z a = R/3 := by
    rw [dist_eq_norm, show z-a = (↑(R/3) : ℂ) by dsimp [a]; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn (w : ℂ) (hw : w ∈ K) : w - a ≠ 0 := by
    have hp : 0 ≤ w.re := hw.2
    intro he
    rw [sub_eq_zero.mp he, show a.re = -(R/3) by simp [a,hz]] at hp
    linarith
  let L := 2 * R / 3
  have hL : 0 < L := by unfold L; positivity
  intro w hw hp
  have hu' : w ∈ U := ⟨ball_subset_ball (by linarith : R/3 ≤ R) hw,hp⟩
  have hsmall : ‖w - a‖ < L := by
    rw [← dist_eq_norm]
    have := dist_triangle w z a
    rw [ha] at this
    unfold L
    linarith [mem_ball.mp hw]
  have hb (n : ℕ) : ‖F w‖ ≤ C * (‖w - a‖ / L)^n := by
    let G (x : ℂ) := F x / (x - a)^n
    have hG : DiffContOnCl ℂ G U := by
      refine ⟨hd.div ((differentiableOn_id.sub (differentiableOn_const a)).pow n)
        (fun x hx => pow_ne_zero _ (hn _ (hUK hx))), ?_⟩
      exact (hF.mono hcl).div ((continuousOn_id.sub continuousOn_const).pow n)
        (fun x hx => pow_ne_zero _ (hn _ (hcl hx)))
    have hmax : ‖G w‖ ≤ C / L^n := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le
        (isBounded_ball.subset inter_subset_left) hG ?_ (subset_closure hu')
      intro x hx
      have hK := hcl hx.1
      have hx0 : 0 ≤ x.re := hK.2
      rcases hx0.eq_or_lt with he | he
      · simp only [G, hv x hK.1 he.symm, zero_div, norm_zero]
        positivity
      have hlarge : L ≤ ‖x-a‖ := by
        have hh : R ≤ dist x z := le_of_not_gt fun h =>
          hx.2 (hu.interior_eq.symm ▸ (show x ∈ U from ⟨mem_ball.mpr h,he⟩))
        have := dist_triangle x a z
        rw [dist_comm a z, ha] at this
        rw [← dist_eq_norm]
        unfold L
        linarith
      simp only [G, norm_div, norm_pow]
      exact div_le_div₀ hC0 (hC _ hK) (pow_pos hL n) (pow_le_pow_left₀ hL.le hlarge n)
    rw [show G w = F w / (w-a)^n from rfl, norm_div, norm_pow, div_le_iff₀
      (pow_pos (norm_pos_iff.mpr (hn _ (hUK hu'))) n)] at hmax
    rwa [div_pow, ← mul_div_assoc, mul_div_right_comm]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg _) hL.le)
    ((div_lt_one hL).mpr hsmall)).const_mul C
  rw [mul_zero] at ht
  exact norm_le_zero_iff.mp (ge_of_tendsto ht (Eventually.of_forall hb))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem analytic_directional {P : E → ℂ} {x : E} (h : AnalyticAt ℂ P x) (v : E) :
    AnalyticAt ℂ (fun y => fderiv ℂ P y v) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp h.fderiv

/-- A class of analytic germs vanishing at x and closed under differentiation
in direction v can only contain functions vanishing on the corresponding line. -/
theorem vanishes_on_line_of_derivative_closed (S : (E → ℂ) → Prop) (x v : E)
    (hz : ∀ P, S P → P x = 0)
    (hd : ∀ P, AnalyticAt ℂ P x → S P → S (fun y => fderiv ℂ P y v))
    {P : E → ℂ} (hP : AnalyticAt ℂ P x) (hs : S P) :
    ∀ᶠ t : ℂ in 𝓝 0, P (x + t • v) = 0 := by
  let l (t : ℂ) := x + t • v
  have h0 : l 0 = x := by simp [l]
  have hl (t) : HasDerivAt l v t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add x)
  have hD : ∀ n : ℕ, iteratedDeriv n (P ∘ l) 0 = 0 := by
    intro n
    induction n generalizing P with
    | zero => simpa [h0] using hz P hs
    | succ n ih =>
      let Q y := fderiv ℂ P y v
      have he : deriv (P ∘ l) =ᶠ[𝓝 0] Q ∘ l := by
        have ht : Tendsto l (𝓝 0) (𝓝 x) := h0 ▸ (hl 0).continuousAt.tendsto
        filter_upwards [ht.eventually hP.eventually_analyticAt] with t ht'
        exact (ht'.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
      rw [iteratedDeriv_succ', he.iteratedDeriv_eq]
      exact ih (analytic_directional hP v) (hd P hP hs)
  have ht : Tendsto l (𝓝 0) (𝓝 x) := h0 ▸ (hl 0).continuousAt.tendsto
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff_ball.mp
    (ht.eventually hP.eventually_analyticAt)
  have hdiff : DifferentiableOn ℂ (P ∘ l) (ball 0 r) := fun t h =>
    ((hu t h).differentiableAt.comp t (hl t).differentiableAt).differentiableWithinAt
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with t ht'
  have he := Complex.taylorSeries_eq_on_ball hdiff ht'
  simpa only [hD, smul_zero, tsum_zero, Function.comp_apply, l] using he.symm


/-- If no regular relation exists on any open subarc, every local analytic
relation persists in the specified direction. -/
theorem boundary_relation_persists {U : Set ℂ} {z : ℂ} (hU : IsOpen U)
    (hz : z ∈ U) (hzero : z.re = 0) (X : ℂ → E) (v : E)
    (hc : ContinuousOn X (U ∩ {w | 0 ≤ w.re}))
    (hd : DifferentiableOn ℂ X (U ∩ {w | 0 < w.re}))
    (hkill : ∀ W : Set ℂ, IsOpen W → W ⊆ U → ∀ w ∈ W, w.re = 0 →
      ∀ P : E → ℂ, (∀ y ∈ W, y.re = 0 → AnalyticAt ℂ P (X y) ∧
        fderiv ℂ P (X y) v ≠ 0) → (∀ y ∈ W, 0 < y.re → P (X y) = 0) → False)
    {P : E → ℂ} (hP : AnalyticAt ℂ P (X z))
    (hvan : ∀ᶠ w in 𝓝 z, 0 ≤ w.re → P (X w) = 0) :
    ∀ᶠ t : ℂ in 𝓝 0, P (X z + t • v) = 0 := by
  let S (G : E → ℂ) := ∀ᶠ w in 𝓝 z, 0 ≤ w.re → G (X w) = 0
  refine vanishes_on_line_of_derivative_closed S (X z) v (fun G h =>
    Eventually.self_of_nhds h hzero.ge) ?_ hP hvan
  intro G hG hS
  let H (x) := fderiv ℂ G x v
  have ha : ∀ᶠ w in 𝓝 z, w ∈ U ∩ {w | 0 ≤ w.re} → AnalyticAt ℂ G (X w) :=
    eventually_nhdsWithin_iff.mp ((hc z ⟨hz,hzero.ge⟩).tendsto.eventually
      hG.eventually_analyticAt)
  obtain ⟨R,hR,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (((hU.eventually_mem hz).and ha).and hS)
  let K := closedBall z R ∩ {w : ℂ | 0 ≤ w.re}
  have hKU : K ⊆ U ∩ {w | 0 ≤ w.re} := fun w hw => ⟨(h hw.1).1.1, hw.2⟩
  have hA (w) (hw : w ∈ K) := (h hw.1).1.2 (hKU hw)
  have hcont : ContinuousOn (H ∘ X) K :=
    ContinuousOn.comp (g := H) (s := K) (t := X '' K)
      (by rintro _ ⟨w,hw,rfl⟩; exact (analytic_directional (hA w hw) v).continuousAt.continuousWithinAt)
      (hc.mono hKU) (mapsTo_image _ _)
  have hdiff : DifferentiableOn ℂ (H ∘ X) (ball z R ∩ {w | 0 < w.re}) := by
    intro w hw
    have hwk : w ∈ K := ⟨ball_subset_closedBall hw.1,(show 0 < w.re from hw.2).le⟩
    exact ((analytic_directional (hA w hwk) v).differentiableAt.comp w
      (hd.differentiableAt ((hU.inter (isOpen_lt continuous_const continuous_re)).mem_nhds
        ⟨(hKU hwk).1,hw.2⟩))).differentiableWithinAt
  have hdiam (w) (hw : w ∈ ball z R) (h0 : w.re = 0) : H (X w) = 0 := by
    by_contra hn
    have hk : w ∈ K := ⟨ball_subset_closedBall hw,h0.ge⟩
    have hev : ∀ᶠ y in 𝓝 w, y ∈ K → H (X y) ≠ 0 :=
      eventually_nhdsWithin_iff.mp ((hcont w hk).tendsto.eventually (eventually_ne_nhds hn))
    obtain ⟨W,hW,hopen,hwW⟩ := _root_.mem_nhds_iff.mp ((isOpen_ball.eventually_mem hw).and hev)
    refine hkill W hopen (fun y hy => (h (ball_subset_closedBall (hW hy).1)).1.1) w hwW h0 G ?_ ?_
    · intro y hy he
      have hyk : y ∈ K := ⟨ball_subset_closedBall (hW hy).1,he.ge⟩
      exact ⟨hA y hyk,(hW hy).2 hyk⟩
    · exact fun y hy he => (h (ball_subset_closedBall (hW hy).1)).2 he.le
  have hh := half_pos hR
  have hsub := closedBall_subset_ball (x := z) (half_lt_self hR)
  have he := vanishes_near_diameter hzero hh
    (hcont.mono (Set.inter_subset_inter_left _ (closedBall_subset_closedBall (half_le_self hR.le))))
    (hdiff.mono (Set.inter_subset_inter_left _ (ball_subset_ball (half_le_self hR.le))))
    (fun w hw => hdiam w (hsub hw))
  filter_upwards [ball_mem_nhds z (show 0 < R/2/3 by positivity)] with w hw
  intro h0
  rcases h0.eq_or_lt with heq | hlt
  · exact hdiam w (ball_subset_ball (by linarith : R/2/3 ≤ R) hw) heq.symm
  · exact he w hw hlt

/-- A sphere avoiding the central base fiber gives a compact neighborhood
inside the proper part of the graph, with room to vary the base point. -/
theorem local_graph_compactness {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [ProperSpace A] (F : A → E × ℂ) {p : A}
    (hf : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ F x)
    (hi : ∀ᶠ x in 𝓝 p, (F x).1 = (F p).1 → x = p) :
    ∃ (U W : Set A) (V : Set E), IsOpen U ∧ IsOpen V ∧ W ∈ 𝓝 p ∧
      IsCompact (F '' W) ∧ W ⊆ U ∧ (∀ x ∈ W, (F x).1 ∈ V) ∧
      DifferentiableOn ℂ F U ∧
      ∀ K : Set (E × ℂ), IsClosed K → (∀ y ∈ K, y.1 ∈ V) → IsCompact (U ∩ F ⁻¹' K) := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (hf.and hi)
  have hc : ContinuousOn F (closedBall p r) := fun _ hx =>
    (hb hx).1.continuousAt.continuousWithinAt
  let f := fun x => (F x).1
  let V := (f '' sphere p r)ᶜ
  have hv : IsOpen V :=
    ((isCompact_sphere _ _).image_of_continuousOn (hc.fst.mono sphere_subset_closedBall)).isClosed.isOpen_compl
  have hp : f p ∈ V := by
    rintro ⟨x,hx,he⟩
    have h := (hb (sphere_subset_closedBall hx)).2 he
    exact hr.ne (by simpa only [h, dist_self] using mem_sphere.mp hx)
  have ht : ContinuousAt f p := (hf.self_of_nhds.continuousAt.fst)
  obtain ⟨a,ha,hw⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds p hr) (ht.preimage_mem_nhds (hv.mem_nhds hp)))
  have hw' : closedBall p a ⊆ ball p r := fun _ h => (hw h).1
  refine ⟨ball p r,closedBall p a,V,isOpen_ball,hv,closedBall_mem_nhds p ha,
    (isCompact_closedBall _ _).image_of_continuousOn (hc.mono (hw'.trans ball_subset_closedBall)),
    hw',fun _ h => (hw h).2,fun _ h =>
      (hb (ball_subset_closedBall h)).1.differentiableWithinAt,?_⟩
  intro K hK hkv
  have he : ball p r ∩ F ⁻¹' K = closedBall p r ∩ F ⁻¹' K := by
    refine Set.Subset.antisymm (inter_subset_inter_left _ ball_subset_closedBall) ?_
    intro x hx
    refine ⟨mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hx.1) ?_), hx.2⟩
    exact fun hd => hkv (F x) hx.2 ⟨x,mem_sphere.mpr hd,rfl⟩
  rw [he]
  exact (isCompact_closedBall _ _).of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_closedBall hK) inter_subset_left

/-- A regular vertical relation on a half-disc detects a fixed interior
tangent's horizontal part along some open boundary subarc. -/
theorem regular_relation_detects_tangent {U : Set ℂ} {z : ℂ} (hU : IsOpen U)
    (hz : z ∈ U) (hzero : z.re = 0) (X : ℂ → E × ℂ) (v : ℂ → E) (q : ℂ → ℂ)
    (hc : ContinuousOn X (U ∩ {w | 0 ≤ w.re}))
    (hd : ∀ w ∈ U, 0 < w.re → HasDerivAt X (v w,q w) w)
    (hq : ContinuousAt q z) (hne : q z ≠ 0)
    (P : E × ℂ → ℂ) (ha : AnalyticAt ℂ P (X z)) (hp : fderiv ℂ P (X z) (0,1) ≠ 0)
    (hv : ∀ w ∈ U, 0 < w.re → P (X w) = 0) :
    ∃ x ∈ U, 0 < x.re ∧ ∃ W : Set ℂ, IsOpen W ∧ W ⊆ U ∧
      (∃ w ∈ W, w.re = 0) ∧
      ∀ y ∈ W, y.re = 0 → AnalyticAt ℂ P (X y) ∧ fderiv ℂ P (X y) (v x,0) ≠ 0 := by
  let dir : E × ℂ := (0,1)
  have ht := (hc z ⟨hz,hzero.ge⟩).tendsto
  have h1 := eventually_nhdsWithin_iff.mp (ht.eventually
    (ha.eventually_analyticAt.and ((analytic_directional ha dir).continuousAt.tendsto.eventually
      (eventually_ne_nhds hp))))
  obtain ⟨R,hR,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (((hU.eventually_mem hz).and (hq.tendsto.eventually (eventually_ne_nhds hne))).and h1)
  let x := z + (↑(R/6) : ℂ)
  have hx : x ∈ ball z (R/3) := by
    simp only [x,mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ R/6 by positivity)]
    linarith
  have hxR := ball_subset_closedBall (ball_subset_ball (show R/3 ≤ R by linarith) hx)
  have hxU := (h hxR).1.1
  have hx0 : 0 < x.re := by simp [x,hzero]; positivity
  have hxK : x ∈ U ∩ {w | 0 ≤ w.re} := ⟨hxU,hx0.le⟩
  let H (w) := fderiv ℂ P (X w) (v x,0)
  have hH : H x ≠ 0 := by
    intro he
    have heq : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 x] P ∘ X := by
      filter_upwards [hU.eventually_mem hxU,(continuous_re.tendsto _).eventually
        (Ioi_mem_nhds hx0)] with w hw hw'
      exact (hv w hw hw').symm
    have hder := (((((h hxR).2 hxK).1.differentiableAt.hasFDerivAt).comp_hasDerivAt x
      (hd _ hxU hx0)).congr_of_eventuallyEq heq).unique (hasDerivAt_const x 0)
    have hs : (v x,q x) = (v x,0) + q x • dir := by simp [dir]
    change fderiv ℂ P (X x) (v x,0) = 0 at he
    rw [hs,map_add,he,zero_add,map_smul,smul_eq_mul] at hder
    exact mul_ne_zero (h hxR).1.2 ((h hxR).2 hxK).2 hder
  let K := closedBall z R ∩ {w : ℂ | 0 ≤ w.re}
  have hKU : K ⊆ U ∩ {w | 0 ≤ w.re} := fun _ hw => ⟨(h hw.1).1.1,hw.2⟩
  have hA (w) (hw : w ∈ K) := ((h hw.1).2 (hKU hw)).1
  have hC : ContinuousOn H K := by
    intro w hw
    exact (analytic_directional (hA _ hw) (v x,0)).continuousAt.comp_continuousWithinAt
      ((hc.mono hKU) _ hw)
  have hD : DifferentiableOn ℂ H (ball z R ∩ {w | 0 < w.re}) := by
    intro w hw
    have hk : w ∈ K := ⟨ball_subset_closedBall hw.1,(show 0 < w.re from hw.2).le⟩
    exact ((analytic_directional (hA _ hk) (v x,0)).differentiableAt.comp w
      (hd _ (hKU hk).1 hw.2).differentiableAt).differentiableWithinAt
  obtain ⟨w,hw,hw0,hn⟩ : ∃ w ∈ closedBall z R, w.re = 0 ∧ H w ≠ 0 := by
    by_contra! hvan
    exact hH (vanishes_near_diameter hzero hR hC hD hvan x hx hx0)
  have hwK : w ∈ K := ⟨hw,hw0.ge⟩
  have hwU := hKU hwK
  have hd' := (analytic_directional (hA _ hwK) (v x,0)).continuousAt.tendsto
  have hev := eventually_nhdsWithin_iff.mp ((hc _ hwU).tendsto.eventually
    ((hA _ hwK).eventually_analyticAt.and (hd'.eventually (eventually_ne_nhds hn))))
  obtain ⟨W,hW,ho,hwW⟩ := _root_.mem_nhds_iff.mp ((hU.eventually_mem hwU.1).and hev)
  exact ⟨x,hxU,hx0,W,ho,fun _ hy => (hW hy).1,⟨w,hwW,hw0⟩,
    fun y hy hy0 => (hW hy).2 ⟨(hW hy).1,hy0.ge⟩⟩

end InfoTheory.PaperProofs.MarkovLz78Oscillations
