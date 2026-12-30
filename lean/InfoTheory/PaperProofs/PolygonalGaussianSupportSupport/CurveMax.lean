import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.CitedInputs

/-!
# The boundary maximum property on the nonisolated stationary locus and on its limit directions
-/

open Filter Topology Metric Set

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- The nonisolated part of `{s : G s = s}`. -/
def Nonisol (G : ℂ × ℂ → ℂ × ℂ) : Set (ℂ × ℂ) :=
  {s | G s = s ∧ ∃ᶠ z in 𝓝[≠] s, G z = z}

lemma Nonisol.fixed {G : ℂ × ℂ → ℂ × ℂ} {s} (h : s ∈ Nonisol G) : G s = s := h.1

lemma isClosed_nonisol {G : ℂ × ℂ → ℂ × ℂ} (hG : Continuous G) : IsClosed (Nonisol G) := by
  have hcl : IsClosed {s | G s = s} := isClosed_eq hG continuous_id
  refine isClosed_of_closure_subset fun s hs => ?_
  have hs1 : G s = s := by
    have : s ∈ closure {s | G s = s} := closure_mono (fun x (hx : x ∈ Nonisol G) => Nonisol.fixed hx) hs
    rwa [hcl.closure_eq] at this
  refine ⟨hs1, ?_⟩
  by_cases hsX : s ∈ Nonisol G
  · exact hsX.2
  · rw [mem_closure_iff_frequently] at hs
    rw [frequently_nhdsWithin_iff]
    refine hs.mono fun x hx => ⟨hx.1, ?_⟩
    rintro rfl; exact hsX hx

/-- A nonconstant holomorphic disk inside the nonisolated locus through each of its points. -/
lemma nonisol_disk (hdisk : HolomorphicDiskTheorem) {G : ℂ × ℂ → ℂ × ℂ}
    (hG : Differentiable ℂ G) {a : ℂ × ℂ} (ha : a ∈ Nonisol G) :
    ∃ γ : ℂ → ℂ × ℂ, DifferentiableOn ℂ γ (ball 0 1) ∧ γ 0 = a ∧
      (∀ w ∈ ball (0 : ℂ) 1, γ w ∈ Nonisol G) ∧ ¬ (∀ᶠ w in 𝓝 (0:ℂ), γ w = a) := by
  obtain ⟨γ, hγ, h0, hz, w1, hw1, hne⟩ := hdisk (fun s => G s - s) univ a isOpen_univ trivial
    (hG.sub differentiable_id).differentiableOn (sub_eq_zero.mpr ha.1)
    (ha.2.mono fun z (hz : G z = z) => sub_eq_zero.mpr hz)
  have hb : IsPreconnected (ball (0:ℂ) 1) := (convex_ball _ _).isPreconnected
  have han : AnalyticOnNhd ℂ γ (ball 0 1) := hγ.analyticOnNhd isOpen_ball
  -- not locally constant anywhere
  have key : ∀ w ∈ ball (0:ℂ) 1, ¬ (∀ᶠ z in 𝓝 w, γ z = γ w) := by
    intro w hw hc
    have := han.eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ => γ w) (fun _ _ => analyticAt_const) hb hw hc
    apply hne
    rw [this hw1, ← h0, this (mem_ball_self one_pos)]
  refine ⟨γ, hγ, h0, fun w hw => ⟨by simpa [sub_eq_zero] using (hz w hw).2, ?_⟩, ?_⟩
  · have hcont : ContinuousAt γ w := (hγ.continuousOn).continuousAt (isOpen_ball.mem_nhds hw)
    have hfr : ∃ᶠ z in 𝓝 w, γ z ≠ γ w :=
      fun h => key w hw (h.mono fun z hz => not_not.mp hz)
    have hfr2 : ∃ᶠ z in 𝓝 w, γ z ≠ γ w ∧ G (γ z) = γ z :=
      (hfr.and_eventually (isOpen_ball.mem_nhds hw)).mono fun z hz' =>
        ⟨hz'.1, by simpa [sub_eq_zero] using (hz z hz'.2).2⟩
    rw [frequently_nhdsWithin_iff]
    exact hcont.frequently (hfr2.mono fun z hz' => ⟨hz'.2, hz'.1⟩)
  · have := key 0 (mem_ball_self one_pos); rwa [h0] at this

/-- Squared Hermitian norm. -/
noncomputable def hsq (s : ℂ × ℂ) : ℝ := ‖s.1‖ ^ 2 + ‖s.2‖ ^ 2

lemma continuous_hsq : Continuous hsq := by unfold hsq; fun_prop

lemma hsq_expand (a s : ℂ × ℂ) : hsq s =
    hsq (s - a) + 2 * ((starRingEnd ℂ) a.1 * s.1 + (starRingEnd ℂ) a.2 * s.2).re - hsq a := by
  simp only [hsq, Complex.sq_norm, Complex.normSq_apply, Prod.fst_sub, Prod.snd_sub,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

lemma hsq_nonneg (s : ℂ × ℂ) : 0 ≤ hsq s := by unfold hsq; positivity

lemma hsq_eq_zero {s : ℂ × ℂ} (h : hsq s ≤ 0) : s = 0 := by
  unfold hsq at h
  have h1 : ‖s.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖s.1‖, sq_nonneg ‖s.2‖]
  have h2 : ‖s.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖s.1‖, sq_nonneg ‖s.2‖]
  exact Prod.ext (by simpa using h1) (by simpa using h2)

/-- **Boundary maximum property on the nonisolated locus.** -/
theorem nonisol_max (hdisk : HolomorphicDiskTheorem) {G : ℂ × ℂ → ℂ × ℂ}
    (hG : Differentiable ℂ G) {N U : Set (ℂ × ℂ)} (hN : IsCompact N) (hU : IsOpen U) (hNU : N ⊆ U)
    {φ : ℂ × ℂ → ℂ} (hφ : DifferentiableOn ℂ φ U) {x₀ : ℂ × ℂ} (hx₀ : x₀ ∈ Nonisol G)
    (hx₀N : x₀ ∈ N) :
    ∃ x ∈ Nonisol G ∩ frontier N, (φ x₀).re ≤ (φ x).re := by
  classical
  by_contra hcon
  push Not at hcon
  have hXcl := isClosed_nonisol hG.continuous
  have hφc : ContinuousOn (fun x => (φ x).re) N :=
    Complex.continuous_re.comp_continuousOn (hφ.continuousOn.mono hNU)
  have hKc : IsCompact (Nonisol G ∩ frontier N) :=
    hN.of_isClosed_subset (hXcl.inter isClosed_frontier)
      (fun x hx => hN.isClosed.frontier_subset hx.2)
  -- a uniform gap
  obtain ⟨g, hg, hgap⟩ : ∃ g > 0, ∀ x ∈ Nonisol G ∩ frontier N, (φ x).re + g ≤ (φ x₀).re := by
    rcases (Nonisol G ∩ frontier N).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨m, hm, hmax⟩ := hKc.exists_isMaxOn hne
        (hφc.mono fun x hx => hN.isClosed.frontier_subset hx.2)
      exact ⟨(φ x₀).re - (φ m).re, by linarith [hcon m hm], fun x hx => by
        have := hmax hx; simp only [mem_ofPred_eq] at this; linarith⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ x ∈ N, hsq x ≤ B := by
    obtain ⟨B, hB⟩ := (hN.image continuous_hsq).bddAbove
    exact ⟨B, fun x hx => hB (mem_image_of_mem _ hx)⟩
  have hB0 : 0 ≤ B := (hsq_nonneg x₀).trans (hB _ hx₀N)
  set ε : ℝ := g / (2 * (B + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεB : ε * B < g := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have hXNc : IsCompact (Nonisol G ∩ N) := hN.of_isClosed_subset (hXcl.inter hN.isClosed)
    inter_subset_right
  obtain ⟨x₁, hx₁, hmax⟩ := hXNc.exists_isMaxOn ⟨x₀, hx₀, hx₀N⟩
    (f := fun x => (φ x).re + ε * hsq x)
    ((hφc.mono inter_subset_right).add (continuous_hsq.continuousOn.const_smul ε))
  have h01 : (φ x₀).re ≤ (φ x₁).re + ε * hsq x₁ := by
    have := hmax ⟨hx₀, hx₀N⟩; simp only [mem_ofPred_eq] at this
    nlinarith [hsq_nonneg x₀]
  have hint : x₁ ∈ interior N := by
    by_contra hni
    have hfr : x₁ ∈ frontier N := by
      rw [hN.isClosed.frontier_eq]; exact ⟨hx₁.2, hni⟩
    have h1 := hgap x₁ ⟨hx₁.1, hfr⟩
    have h2 := hB x₁ hx₁.2
    nlinarith
  obtain ⟨γ, hγ, hγ0, hγX, hγn⟩ := nonisol_disk hdisk hG hx₁.1
  have hγc : ContinuousAt γ 0 := hγ.continuousOn.continuousAt (ball_mem_nhds _ one_pos)
  have hγN : ∀ᶠ w in 𝓝 (0:ℂ), γ w ∈ interior N :=
    hγc.eventually (by rw [hγ0]; exact isOpen_interior.mem_nhds hint)
  set g₁ : ℂ → ℂ := fun w => φ (γ w) + 2 * ε * ((starRingEnd ℂ) x₁.1 * (γ w).1 +
    (starRingEnd ℂ) x₁.2 * (γ w).2) with hg₁
  have hball : ∀ᶠ w in 𝓝 (0:ℂ), w ∈ ball (0:ℂ) 1 := ball_mem_nhds _ one_pos
  have hineq : ∀ᶠ w in 𝓝 (0:ℂ), (g₁ w).re + ε * hsq (γ w - x₁) ≤ (g₁ 0).re := by
    filter_upwards [hγN, hball] with w hw hw1
    have h1 := hmax ⟨hγX w hw1, interior_subset hw⟩
    simp only [mem_ofPred_eq] at h1
    have e1 := hsq_expand x₁ (γ w)
    have e2 := hsq_expand x₁ x₁
    have e0 : hsq (x₁ - x₁) = 0 := by simp [hsq]
    have er : ∀ z : ℂ, (2 * (ε:ℂ) * z).re = 2 * ε * z.re := by
      intro z
      rw [show (2 * (ε:ℂ) * z) = ((2 * ε : ℝ) : ℂ) * z by push_cast; ring, Complex.re_ofReal_mul]
    simp only [hg₁, Complex.add_re _ (2 * (ε:ℂ) * _), er, hγ0]
    have e3 : ε * hsq (γ w) - ε * hsq x₁ = ε * hsq (γ w - x₁) +
        2 * ε * ((starRingEnd ℂ) x₁.1 * (γ w).1 + (starRingEnd ℂ) x₁.2 * (γ w).2).re -
        2 * ε * ((starRingEnd ℂ) x₁.1 * x₁.1 + (starRingEnd ℂ) x₁.2 * x₁.2).re := by
      rw [e0] at e2
      linear_combination ε * e1 - ε * e2
    linarith
  have hdiff : ∀ᶠ w in 𝓝 (0:ℂ), DifferentiableAt ℂ (fun w => Complex.exp (g₁ w)) w := by
    filter_upwards [hγN, hball] with w hw hw1
    have hd := hγ.differentiableAt (isOpen_ball.mem_nhds hw1)
    have h1 : DifferentiableAt ℂ (fun w => φ (γ w)) w :=
      (hφ.differentiableAt (hU.mem_nhds (hNU (interior_subset hw)))).comp w hd
    have h2 : DifferentiableAt ℂ (fun w => (γ w).1) w := hd.fst
    have h3 : DifferentiableAt ℂ (fun w => (γ w).2) w := hd.snd
    exact (h1.add (((h2.const_mul _).add (h3.const_mul _)).const_mul _)).cexp
  have hlm : IsLocalMax (norm ∘ fun w => Complex.exp (g₁ w)) 0 := by
    filter_upwards [hineq] with w hw
    simp only [Function.comp, Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by nlinarith [hsq_nonneg (γ w - x₁)])
  have hconst := Complex.eventually_eq_of_isLocalMax_norm hdiff hlm
  apply hγn
  filter_upwards [hconst, hineq] with w hw1 hw2
  have : (g₁ w).re = (g₁ 0).re := by
    have := congrArg norm hw1
    simpa only [Complex.norm_exp, Real.exp_eq_exp] using this
  have h3 : hsq (γ w - x₁) ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (hsq_eq_zero h3)

/-- The set of nonzero limits of `s / r` along `s ∈ X`, `r → ∞`. -/
def LimDir (X : Set (ℂ × ℂ)) : Set (ℂ × ℂ) :=
  {z | z ≠ 0 ∧ ∃ (s : ℕ → ℂ × ℂ) (r : ℕ → ℝ), (∀ l, s l ∈ X) ∧ (∀ l, 0 < r l) ∧
    Tendsto r atTop atTop ∧ Tendsto (fun l => (r l)⁻¹ • s l) atTop (𝓝 z)}

/-- Membership test avoiding sequences. -/
lemma mem_limDir_iff {X : Set (ℂ × ℂ)} {z : ℂ × ℂ} : z ∈ LimDir X ↔
    z ≠ 0 ∧ ∀ ε > 0, ∀ R : ℝ, ∃ s ∈ X, ∃ r : ℝ, 0 < r ∧ R ≤ r ∧ ‖r⁻¹ • s - z‖ < ε := by
  constructor
  · rintro ⟨h0, s, r, hs, hr, hr2, ht⟩
    refine ⟨h0, fun ε hε R => ?_⟩
    obtain ⟨l, h1, h2⟩ := ((hr2.eventually_ge_atTop R).and
      ((Metric.tendsto_nhds.mp ht) ε hε)).exists
    exact ⟨s l, hs l, r l, hr l, h1, by rwa [dist_eq_norm] at h2⟩
  · rintro ⟨h0, h⟩
    choose s hs r hr hR hd using fun l : ℕ =>
      h (1 / ((l:ℝ) + 1)) (by positivity) l
    refine ⟨h0, s, r, hs, hr, tendsto_atTop_mono hR tendsto_natCast_atTop_atTop, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun l => (hd l).le)
      tendsto_one_div_add_atTop_nhds_zero_nat

lemma limDir_smul {X : Set (ℂ × ℂ)} {z : ℂ × ℂ} (hz : z ∈ LimDir X) {c : ℝ} (hc : 0 < c) :
    c • z ∈ LimDir X := by
  obtain ⟨h0, s, r, hs, hr, hr2, ht⟩ := hz
  refine ⟨smul_ne_zero hc.ne' h0, s, fun l => c⁻¹ * r l, hs, fun l => by have := hr l; positivity,
    hr2.const_mul_atTop (by positivity), ?_⟩
  have := ht.const_smul c
  refine this.congr fun l => ?_
  rw [smul_smul, mul_inv, inv_inv]

lemma limDir_closed {X : Set (ℂ × ℂ)} {z : ℂ × ℂ} (hz : z ∈ closure (LimDir X)) (h0 : z ≠ 0) :
    z ∈ LimDir X := by
  rw [mem_limDir_iff]
  refine ⟨h0, fun ε hε R => ?_⟩
  obtain ⟨y, hy, hyz⟩ := Metric.mem_closure_iff.mp hz (ε/2) (by positivity)
  obtain ⟨s, hs, r, hr, hR, hd⟩ := (mem_limDir_iff.mp hy).2 (ε/2) (by positivity) R
  refine ⟨s, hs, r, hr, hR, ?_⟩
  calc ‖r⁻¹ • s - z‖ = ‖(r⁻¹ • s - y) + (y - z)‖ := by congr 1; abel
    _ ≤ ‖r⁻¹ • s - y‖ + ‖y - z‖ := norm_add_le _ _
    _ < ε := by rw [dist_comm, dist_eq_norm] at hyz; linarith

/-- **Boundary maximum property on the limit directions.** -/
theorem limDir_max (hdisk : HolomorphicDiskTheorem) {G : ℂ × ℂ → ℂ × ℂ}
    (hG : Differentiable ℂ G) {N U : Set (ℂ × ℂ)} (hN : IsCompact N) (hU : IsOpen U) (hNU : N ⊆ U)
    (h0 : (0 : ℂ × ℂ) ∉ N)
    {φ : ℂ × ℂ → ℂ} (hφ : DifferentiableOn ℂ φ U) {z₀ : ℂ × ℂ} (hz₀ : z₀ ∈ LimDir (Nonisol G))
    (hz₀N : z₀ ∈ interior N) :
    ∃ z ∈ LimDir (Nonisol G) ∩ frontier N, (φ z₀).re ≤ (φ z).re := by
  obtain ⟨-, s, r, hs, hr, hr2, ht⟩ := hz₀
  have hev : ∀ᶠ l in atTop, (r l)⁻¹ • s l ∈ interior N :=
    ht.eventually (isOpen_interior.mem_nhds hz₀N)
  have hφc : ContinuousOn φ N := hφ.continuousOn.mono hNU
  -- apply the property on `X` at scale `r l`
  have key : ∀ l, ∃ y, (r l)⁻¹ • s l ∈ interior N →
      y ∈ frontier N ∧ r l • y ∈ Nonisol G ∧ (φ ((r l)⁻¹ • s l)).re ≤ (φ y).re := by
    intro l
    by_cases hl : (r l)⁻¹ • s l ∈ interior N
    swap
    · exact ⟨0, fun h => absurd h hl⟩
    have hrl := (hr l).ne'
    let e : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) := Homeomorph.smulOfNeZero (r l) hrl
    have he : ∀ x, e x = r l • x := fun _ => rfl
    have hes : ∀ x, e.symm x = (r l)⁻¹ • x := fun _ => rfl
    obtain ⟨x, ⟨hxX, hxf⟩, hx⟩ := nonisol_max hdisk hG (N := e '' N) (U := e '' U)
      (hN.image e.continuous) (e.isOpenMap _ hU) (image_mono hNU)
      (φ := fun x => φ ((r l)⁻¹ • x)) (by
        rintro x ⟨u, hu, rfl⟩
        have h1 : DifferentiableAt ℂ φ ((r l)⁻¹ • (e u)) := by
          rw [he, inv_smul_smul₀ hrl]; exact hφ.differentiableAt (hU.mem_nhds hu)
        have h2 : DifferentiableAt ℂ (fun x : ℂ × ℂ => (r l)⁻¹ • x) (e u) :=
          (differentiableAt_id.const_smul (((r l)⁻¹ : ℝ) : ℂ)).congr_of_eventuallyEq
            (Eventually.of_forall fun x => (Complex.coe_smul _ x).symm)
        exact (DifferentiableAt.comp (e u) h1 h2).differentiableWithinAt)
      (hs l) ⟨(r l)⁻¹ • s l, interior_subset hl, by rw [he, smul_inv_smul₀ hrl]⟩
    rw [← e.image_frontier] at hxf
    obtain ⟨y, hy, rfl⟩ := hxf
    refine ⟨y, fun _ => ⟨hy, by rwa [he] at hxX, ?_⟩⟩
    simpa only [he, inv_smul_smul₀ hrl] using hx
  choose y hy using key
  have hfN : frontier N ⊆ N := hN.isClosed.frontier_subset
  have hfc : IsCompact (frontier N) := hN.of_isClosed_subset isClosed_frontier hfN
  obtain ⟨a, haf, ψ, hψ, hψt⟩ := hfc.tendsto_subseq' (x := y)
    (hev.mono fun l hl => (hy l hl).1).frequently
  have ha0 : a ≠ 0 := fun h => h0 (h ▸ hfN haf)
  have hevψ := hψ.tendsto_atTop.eventually hev
  refine ⟨a, ⟨?_, haf⟩, ?_⟩
  · rw [mem_limDir_iff]
    refine ⟨ha0, fun ε hε R => ?_⟩
    obtain ⟨l, h1, h2, h3⟩ := (hevψ.and (((hr2.comp hψ.tendsto_atTop).eventually_ge_atTop R).and
      (Metric.tendsto_nhds.mp hψt ε hε))).exists
    refine ⟨_, (hy _ h1).2.1, r (ψ l), hr _, h2, ?_⟩
    rw [inv_smul_smul₀ (hr _).ne']; rwa [dist_eq_norm] at h3
  · have hyN : ∀ᶠ l in atTop, y (ψ l) ∈ N := hevψ.mono fun l hl => hfN (hy _ hl).1
    have t1 : Tendsto (fun l => (φ (y (ψ l))).re) atTop (𝓝 (φ a).re) :=
      (Complex.continuous_re.tendsto _).comp
        ((hφc a (hfN haf)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hψt, hyN⟩))
    have t2 : Tendsto (fun l => (φ ((r (ψ l))⁻¹ • s (ψ l))).re) atTop (𝓝 (φ z₀).re) :=
      (Complex.continuous_re.tendsto _).comp
        (((hφ.continuousOn.continuousAt (hU.mem_nhds (hNU (interior_subset hz₀N)))).tendsto.comp
          ht).comp hψ.tendsto_atTop)
    exact le_of_tendsto_of_tendsto t2 t1 (hevψ.mono fun l hl => (hy _ hl).2.2)

/-- No strict local peak: two real-part constraints that cut out a point locally are impossible. -/
theorem limDir_no_peak (hdisk : HolomorphicDiskTheorem) {G : ℂ × ℂ → ℂ × ℂ}
    (hG : Differentiable ℂ G) {f₁ f₂ : ℂ × ℂ → ℂ} (h₁ : Differentiable ℂ f₁)
    (h₂ : Differentiable ℂ f₂) {z₀ : ℂ × ℂ} (hz₀ : z₀ ∈ LimDir (Nonisol G))
    (hre : ∀ᶠ z in 𝓝 z₀, z ∈ LimDir (Nonisol G) →
      (f₁ z).re = (f₁ z₀).re ∧ (f₂ z).re = (f₂ z₀).re)
    (hinj : ∀ᶠ z in 𝓝 z₀, f₁ z = f₁ z₀ → f₂ z = f₂ z₀ → z = z₀) : False := by
  have h0 : z₀ ≠ 0 := hz₀.1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hre.and (hinj.and (isOpen_ne.mem_nhds h0)))
  set N := closedBall z₀ (ε/2)
  have hNε : N ⊆ ball z₀ ε := closedBall_subset_ball (by linarith)
  obtain ⟨z, ⟨hzY, hzf⟩, hz⟩ := limDir_max hdisk hG (isCompact_closedBall z₀ (ε/2)) isOpen_univ
    (subset_univ _) (fun h => (hball 0 (hNε h)).2.2 rfl)
    (φ := fun z => (f₁ z - f₁ z₀)^2 + (f₂ z - f₂ z₀)^2)
    (by fun_prop) hz₀ (by
      rw [interior_closedBall _ (by positivity)]; exact mem_ball_self (by positivity))
  have hzs : z ∈ sphere z₀ (ε/2) := frontier_closedBall_subset_sphere hzf
  have hzN : z ∈ ball z₀ ε := hNε (sphere_subset_closedBall hzs)
  obtain ⟨hr, hi, -⟩ := hball z hzN
  obtain ⟨r1, r2⟩ := hr hzY
  have e : ∀ w : ℂ, (w^2).re = w.re^2 - w.im^2 := fun w => by simp [sq]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Complex.zero_re, Complex.add_re, e, Complex.sub_re, Complex.sub_im, r1, r2] at hz
  have q1 := sq_nonneg ((f₁ z).im - (f₁ z₀).im)
  have q2 := sq_nonneg ((f₂ z).im - (f₂ z₀).im)
  have i1 : (f₁ z).im = (f₁ z₀).im := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm (by linarith) q1))
  have i2 : (f₂ z).im = (f₂ z₀).im := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm (by linarith) q2))
  have := hi (Complex.ext r1 i1) (Complex.ext r2 i2)
  rw [this, mem_sphere, dist_self] at hzs
  linarith

end InfoTheory.PaperProofs.PolygonalGaussianSupport
