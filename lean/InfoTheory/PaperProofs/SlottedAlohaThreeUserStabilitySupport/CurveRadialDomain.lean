import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveArcEmbedding
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.PathConnected

/-! A radial description of the domain bounded by upper and reflected
arcs whose moduli strictly increase between their real endpoints. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Metric Set Topology

/-- A cut in each intermediate circle, between the left and right real
endpoints of a reflected contour. -/
structure RadialContour where
  inner : ℝ
  outer : ℝ
  threshold : ℝ → ℝ
  inner_pos : 0 < inner
  inner_lt_outer : inner < outer
  continuous_threshold : Continuous threshold
  threshold_inner : threshold inner = -inner
  threshold_outer : threshold outer = outer
  threshold_between : ∀ r ∈ Ioo inner outer, -r < threshold r ∧ threshold r < r

namespace RadialContour

variable (C : RadialContour)

/-- The open disk at small radii and the right-hand sectors at
intermediate radii. -/
def interiorSet : Set ℂ :=
  {z | ‖z‖ < C.outer ∧ (‖z‖ < C.inner ∨ C.threshold ‖z‖ < z.re)}

/-- The radial closed set bounded by the contour. -/
def closedSet : Set ℂ :=
  {z | ‖z‖ ≤ C.outer ∧ (‖z‖ ≤ C.inner ∨ C.threshold ‖z‖ ≤ z.re)}

/-- The two contour points in a typical intermediate circle and their
common endpoint at either extreme radius. -/
def boundarySet : Set ℂ :=
  {z | ‖z‖ ∈ Icc C.inner C.outer ∧ z.re = C.threshold ‖z‖}

theorem interiorSet_open : IsOpen C.interiorSet :=
  (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_norm continuous_const).union
      (isOpen_lt (C.continuous_threshold.comp continuous_norm) Complex.continuous_re))

theorem closedSet_closed : IsClosed C.closedSet :=
  (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_norm continuous_const).union
      (isClosed_le (C.continuous_threshold.comp continuous_norm) Complex.continuous_re))

theorem interiorSet_subset_closedSet : C.interiorSet ⊆ C.closedSet :=
  fun _ hz => ⟨hz.1.le, hz.2.imp le_of_lt le_of_lt⟩

theorem inner_ball_subset : ball (0 : ℂ) C.inner ⊆ C.interiorSet := by
  intro z hz
  have h : ‖z‖ < C.inner := by simpa only [mem_ball, dist_zero_right] using hz
  exact ⟨h.trans C.inner_lt_outer, Or.inl h⟩

theorem closedSet_subset_closedBall : C.closedSet ⊆ closedBall (0 : ℂ) C.outer :=
  fun _ hz => mem_closedBall_zero_iff.mpr hz.1

theorem pos_real_mem {r : ℝ} (hr : 0 ≤ r) (hR : r < C.outer) :
    (r : ℂ) ∈ C.interiorSet := by
  have hnorm : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg hr
  change ‖(r : ℂ)‖ < C.outer ∧ (‖(r : ℂ)‖ < C.inner ∨ C.threshold ‖(r : ℂ)‖ < (r : ℂ).re)
  rw [hnorm, Complex.ofReal_re]
  refine ⟨hR, ?_⟩
  rcases lt_trichotomy r C.inner with h | h | h
  · exact Or.inl h
  · rw [h, C.threshold_inner]
    exact Or.inr (by linarith [C.inner_pos])
  · exact Or.inr (C.threshold_between r ⟨h, hR⟩).2

private theorem norm_re_bounds (z : ℂ) : -‖z‖ ≤ z.re ∧ z.re ≤ ‖z‖ :=
  abs_le.mp (Complex.abs_re_le_norm z)

/-- Removing the open interior from the closed set leaves exactly the
two radial contour points. -/
theorem closedSet_sdiff_interiorSet : C.closedSet \ C.interiorSet = C.boundarySet := by
  ext z
  let r := ‖z‖
  change (r ≤ C.outer ∧ (r ≤ C.inner ∨ C.threshold r ≤ z.re)) ∧
      ¬ (r < C.outer ∧ (r < C.inner ∨ C.threshold r < z.re)) ↔
    r ∈ Icc C.inner C.outer ∧ z.re = C.threshold r
  constructor
  · rintro ⟨⟨hrO, hcl⟩, hnot⟩
    have hrI : C.inner ≤ r := by
      by_contra! h
      exact hnot ⟨h.trans C.inner_lt_outer, Or.inl h⟩
    refine ⟨⟨hrI, hrO⟩, ?_⟩
    rcases eq_or_lt_of_le hrO with he | he
    · have hge : C.threshold r ≤ z.re :=
        hcl.resolve_left (by simpa [he] using C.inner_lt_outer.not_ge)
      have hle : z.re ≤ C.threshold r := by
        rw [he, C.threshold_outer]
        exact he ▸ (norm_re_bounds z).2
      exact le_antisymm hle hge
    · have hle : z.re ≤ C.threshold r := le_of_not_gt fun h => hnot ⟨he, Or.inr h⟩
      refine le_antisymm hle (hcl.elim ?_ id)
      intro h
      have hr : r = C.inner := le_antisymm h hrI
      rw [hr, C.threshold_inner]
      exact hr ▸ (norm_re_bounds z).1
  · rintro ⟨hr, he⟩
    exact ⟨⟨hr.2, Or.inr he.ge⟩,
      fun h => h.2.elim hr.1.not_gt (fun hlt => hlt.ne he.symm)⟩

private def circlePoint (r a s : ℝ) : ℂ :=
  ⟨a, s * Real.sqrt (r ^ 2 - a ^ 2)⟩

private theorem circlePoint_norm {r a s : ℝ} (hr : 0 ≤ r) (ha : |a| ≤ r)
    (hs : s ^ 2 = 1) : ‖circlePoint r a s‖ = r := by
  have hsq : a ^ 2 ≤ r ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg a) hr).mpr ha
  have hp : ‖circlePoint r a s‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change a * a + (s * Real.sqrt (r ^ 2 - a ^ 2)) * (s * Real.sqrt (r ^ 2 - a ^ 2)) = r ^ 2
    calc
      _ = a ^ 2 + s ^ 2 * (Real.sqrt (r ^ 2 - a ^ 2)) ^ 2 := by ring
      _ = _ := by rw [hs, Real.sq_sqrt (sub_nonneg.mpr hsq)]; ring
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) hr).mp hp.le)
    ((sq_le_sq₀ hr (norm_nonneg _)).mp hp.ge)

private theorem circlePoint_continuous (r s : ℝ) : Continuous (fun a => circlePoint r a s) := by
  have h : (fun a => circlePoint r a s) =
      (fun a : ℝ => (a : ℂ) + ((s * Real.sqrt (r ^ 2 - a ^ 2) : ℝ) : ℂ) * Complex.I) := by
    funext a
    apply Complex.ext <;> simp [circlePoint, Complex.mul_im, Complex.mul_re]
  rw [h]
  fun_prop

private theorem circlePoint_at (z : ℂ) :
    circlePoint ‖z‖ z.re (if z.im < 0 then -1 else 1) = z := by
  have h : ‖z‖ ^ 2 - z.re ^ 2 = z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  apply Complex.ext (by rfl)
  change (if z.im < 0 then -1 else 1) * Real.sqrt (‖z‖ ^ 2 - z.re ^ 2) = z.im
  rw [h, Real.sqrt_sq_eq_abs]
  by_cases hi : z.im < 0
  · rw [if_pos hi, abs_of_neg hi]
    ring
  · rw [if_neg hi, abs_of_nonneg (le_of_not_gt hi), one_mul]

/-- Every contour point is approached by points of the indicated open
domain, including the two real endpoints. -/
theorem boundarySet_subset_closure : C.boundarySet ⊆ closure C.interiorSet := by
  intro z hz
  rcases hz with ⟨⟨hzI, hzO⟩, hre⟩
  let r := ‖z‖
  rcases eq_or_lt_of_le hzI with hI | hI
  · have hre' : z.re = -C.inner := by rw [← hI, C.threshold_inner] at hre; exact hre
    have him : z.im = 0 := Complex.abs_re_eq_norm.mp (by rw [hre', abs_neg, abs_of_pos C.inner_pos, hI])
    have hz : z = ((-C.inner : ℝ) : ℂ) := by apply Complex.ext <;> simp [hre', him]
    subst z
    let p : ℝ → ℂ := fun t => ((-C.inner + t : ℝ) : ℂ)
    have hC : Continuous p := by dsimp only [p]; fun_prop
    have ht : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 ((-C.inner : ℝ) : ℂ)) := by
      have h := hC.continuousAt (x := (0 : ℝ))
      exact (by simpa [p] using h.mono_left nhdsWithin_le_nhds)
    apply mem_closure_of_tendsto ht
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < C.inner :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds C.inner_pos)
    filter_upwards [self_mem_nhdsWithin, hev] with t ht0 htI
    apply C.inner_ball_subset
    have ht' : t < C.inner := htI
    have hp : -C.inner + t < 0 := by linarith
    rw [mem_ball, dist_zero_right, show p t = ((-C.inner + t : ℝ) : ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg hp]
    linarith [show 0 < t from ht0]
  rcases eq_or_lt_of_le hzO with hO | hO
  · have hre' : z.re = C.outer := by rw [hO, C.threshold_outer] at hre; exact hre
    have hpos := C.inner_pos.trans C.inner_lt_outer
    have him : z.im = 0 := Complex.abs_re_eq_norm.mp (by rw [hre', abs_of_pos hpos, hO])
    have hz : z = (C.outer : ℂ) := by apply Complex.ext <;> simp [hre', him]
    subst z
    let p : ℝ → ℂ := fun t => ((C.outer - t : ℝ) : ℂ)
    have hC : Continuous p := by dsimp only [p]; fun_prop
    have ht : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 (C.outer : ℂ)) := by
      have h := hC.continuousAt (x := (0 : ℝ))
      exact (by simpa [p] using h.mono_left nhdsWithin_le_nhds)
    apply mem_closure_of_tendsto ht
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < C.outer :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hpos)
    filter_upwards [self_mem_nhdsWithin, hev] with t ht0 htO
    exact C.pos_real_mem (by linarith [show t < C.outer from htO]) (by linarith [show 0 < t from ht0])
  let s : ℝ := if z.im < 0 then -1 else 1
  let p : ℝ → ℂ := fun t => circlePoint r (z.re + t) s
  have hC : Continuous p := (circlePoint_continuous r s).comp (by fun_prop)
  have ht : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have he : p 0 = z := by simpa [p, r, s] using circlePoint_at z
    rw [← he]
    exact hC.continuousAt.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have hbetween := C.threshold_between r ⟨hI, hO⟩
  have hpos : 0 < r - z.re := by
    rw [hre]
    exact sub_pos.mpr hbetween.2
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < r - z.re :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hpos)
  filter_upwards [self_mem_nhdsWithin, hev] with t ht0 htR
  have hsmall : t < r - z.re := htR
  have htn : 0 < t := ht0
  have ha : |z.re + t| ≤ r := by
    apply abs_le.mpr
    rw [hre]
    constructor <;> linarith [hbetween.1]
  have hsq : s ^ 2 = 1 := by dsimp only [s]; split <;> norm_num
  have hpn : ‖p t‖ = r := circlePoint_norm (norm_nonneg _) ha hsq
  change ‖p t‖ < C.outer ∧ (‖p t‖ < C.inner ∨ C.threshold ‖p t‖ < (p t).re)
  rw [hpn]
  exact ⟨hO, Or.inr (by change C.threshold r < z.re + t; linarith)⟩

theorem closure_interiorSet_eq : closure C.interiorSet = C.closedSet := by
  refine Subset.antisymm (closure_minimal C.interiorSet_subset_closedSet C.closedSet_closed) ?_
  intro z hz
  by_cases hy : z ∈ C.interiorSet
  · exact subset_closure hy
  · have hb : z ∈ C.boundarySet := by rw [← C.closedSet_sdiff_interiorSet]; exact ⟨hz, hy⟩
    exact C.boundarySet_subset_closure hb

theorem frontier_interiorSet_eq : frontier C.interiorSet = C.boundarySet := by
  rw [C.interiorSet_open.frontier_eq, C.closure_interiorSet_eq, C.closedSet_sdiff_interiorSet]

/-- Each point of the contour is also approached from outside the
closed radial domain. -/
theorem boundarySet_subset_exterior_closure : C.boundarySet ⊆ closure C.closedSetᶜ := by
  intro z hz
  rcases hz with ⟨⟨hzI, hzO⟩, hre⟩
  rcases eq_or_lt_of_le hzI with hI | hI
  · have hre' : z.re = -C.inner := by rw [← hI, C.threshold_inner] at hre; exact hre
    have him : z.im = 0 := Complex.abs_re_eq_norm.mp (by rw [hre', abs_neg, abs_of_pos C.inner_pos, hI])
    have hz : z = ((-C.inner : ℝ) : ℂ) := by apply Complex.ext <;> simp [hre', him]
    subst z
    let p : ℝ → ℂ := fun t => ((-C.inner - t : ℝ) : ℂ)
    have hC : Continuous p := by dsimp only [p]; fun_prop
    have ht : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 ((-C.inner : ℝ) : ℂ)) := by
      simpa [p] using (hC.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < C.outer - C.inner :=
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr C.inner_lt_outer))
    filter_upwards [self_mem_nhdsWithin, hev] with t ht0 htO
    have hp : ‖p t‖ = C.inner + t := by
      rw [show p t = ((-C.inner - t : ℝ) : ℂ) from rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (by linarith [C.inner_pos, show 0 < t from ht0])]
      ring
    have hR : C.inner + t ∈ Ioo C.inner C.outer :=
      ⟨by linarith [show 0 < t from ht0], by linarith [show t < C.outer - C.inner from htO]⟩
    intro hz
    rcases hz.2 with hz | hz
    · exact hR.1.not_ge (hp ▸ hz)
    · have hn := (C.threshold_between _ hR).1
      have hRe : (p t).re = -(C.inner + t) := by simp [p]; ring
      rw [hp, hRe] at hz
      exact hn.not_ge hz
  rcases eq_or_lt_of_le hzO with hO | hO
  · have hre' : z.re = C.outer := by rw [hO, C.threshold_outer] at hre; exact hre
    have hpos := C.inner_pos.trans C.inner_lt_outer
    have him : z.im = 0 := Complex.abs_re_eq_norm.mp (by rw [hre', abs_of_pos hpos, hO])
    have hz : z = (C.outer : ℂ) := by apply Complex.ext <;> simp [hre', him]
    subst z
    let p : ℝ → ℂ := fun t => ((C.outer + t : ℝ) : ℂ)
    have hC : Continuous p := by dsimp only [p]; fun_prop
    have ht : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 (C.outer : ℂ)) := by
      simpa [p] using (hC.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht0
    intro hz
    have hn := hz.1
    change ‖((C.outer + t : ℝ) : ℂ)‖ ≤ C.outer at hn
    rw [Complex.norm_of_nonneg (add_nonneg hpos.le (show 0 < t from ht0).le)] at hn
    linarith [show 0 < t from ht0]
  let r := ‖z‖
  let s : ℝ := if z.im < 0 then -1 else 1
  let p : ℝ → ℂ := fun t => circlePoint r (z.re - t) s
  have hC : Continuous p := (circlePoint_continuous r s).comp (by fun_prop)
  have ht : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have he : p 0 = z := by simpa [p, r, s] using circlePoint_at z
    rw [← he]
    exact hC.continuousAt.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have hbetween := C.threshold_between r ⟨hI, hO⟩
  have hpos : 0 < z.re + r := by rw [hre]; linarith [hbetween.1]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < z.re + r :=
    nhdsWithin_le_nhds (Iio_mem_nhds hpos)
  filter_upwards [self_mem_nhdsWithin, hev] with t ht0 htR
  have hsmall : t < z.re + r := htR
  have htn : 0 < t := ht0
  have ha : |z.re - t| ≤ r := by
    apply abs_le.mpr
    exact ⟨by linarith, by linarith [hbetween.2, hre]⟩
  have hsq : s ^ 2 = 1 := by dsimp only [s]; split <;> norm_num
  have hpn : ‖p t‖ = r := circlePoint_norm (norm_nonneg _) ha hsq
  intro hz
  rcases hz.2 with hz | hz
  · rw [hpn] at hz
    exact hI.not_ge hz
  · rw [hpn] at hz
    change C.threshold r ≤ z.re - t at hz
    linarith

/-- Moving around each fixed circle towards its positive real point,
and then down the positive radius, stays in the indicated domain. -/
theorem interiorSet_pathConnected : IsPathConnected C.interiorSet := by
  have h0 : (0 : ℂ) ∈ ball 0 C.inner := mem_ball_self C.inner_pos
  refine ⟨0, C.inner_ball_subset h0, ?_⟩
  intro z hz
  let r := ‖z‖
  by_cases hri : r < C.inner
  · have hzI : z ∈ ball (0 : ℂ) C.inner := by rwa [mem_ball, dist_zero_right]
    exact ((isPathConnected_ball C.inner_pos).joinedIn 0 h0 z hzI).mono C.inner_ball_subset
  have hr : 0 ≤ r := norm_nonneg _
  have hzO : r < C.outer := hz.1
  have hzA : C.threshold r < z.re := hz.2.resolve_left hri
  have hPosPath : JoinedIn C.interiorSet (0 : ℂ) (r : ℂ) := by
    let p : ℝ → ℂ := fun t => ((r * t : ℝ) : ℂ)
    apply JoinedIn.ofLine (f := p) (by dsimp only [p]; fun_prop)
      (by simp [p]) (by simp [p])
    rintro _ ⟨t, ht, rfl⟩
    have hti : 0 ≤ t ∧ t ≤ 1 := ht
    apply C.pos_real_mem (mul_nonneg hr hti.1)
    exact (mul_le_of_le_one_right hr hti.2).trans_lt hzO
  have hCirclePath : JoinedIn C.interiorSet z (r : ℂ) := by
    let s : ℝ := if z.im < 0 then -1 else 1
    let a : ℝ → ℝ := fun t => z.re + (r - z.re) * t
    let p : ℝ → ℂ := fun t => circlePoint r (a t) s
    apply JoinedIn.ofLine (f := p)
      ((circlePoint_continuous r s).comp (show Continuous a by dsimp only [a]; fun_prop)).continuousOn
    · simpa [p, a, r, s] using circlePoint_at z
    · have he : a 1 = r := by dsimp [a]; ring
      simp [p, he, circlePoint, Complex.ext_iff]
    · rintro _ ⟨t, ht, rfl⟩
      have hti : 0 ≤ t ∧ t ≤ 1 := ht
      obtain ⟨hzL, hzR⟩ := norm_re_bounds z
      have hdelta : 0 ≤ r - z.re := sub_nonneg.mpr hzR
      have hal : z.re ≤ a t := by dsimp only [a]; linarith [mul_nonneg hdelta hti.1]
      have har : a t ≤ r := by dsimp only [a]; linarith [mul_le_of_le_one_right hdelta hti.2]
      have hpn : ‖p t‖ = r := circlePoint_norm hr (abs_le.mpr ⟨hzL.trans hal, har⟩)
        (by dsimp only [s]; split <;> norm_num)
      change ‖p t‖ < C.outer ∧ (‖p t‖ < C.inner ∨ C.threshold ‖p t‖ < (p t).re)
      rw [hpn]
      exact ⟨hzO, Or.inr (hzA.trans_le hal)⟩
  exact hPosPath.trans hCirclePath.symm

end RadialContour

open Lean Elab Command in
run_cmd do
  for n in [``RadialContour.interiorSet_open, ``RadialContour.closedSet_closed,
      ``RadialContour.interiorSet_subset_closedSet, ``RadialContour.inner_ball_subset,
      ``RadialContour.closedSet_subset_closedBall, ``RadialContour.closedSet_sdiff_interiorSet,
      ``RadialContour.boundarySet_subset_closure, ``RadialContour.boundarySet_subset_exterior_closure,
      ``RadialContour.closure_interiorSet_eq,
      ``RadialContour.frontier_interiorSet_eq, ``RadialContour.pos_real_mem,
      ``RadialContour.interiorSet_pathConnected] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
