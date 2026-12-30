import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveRadialDomain
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveAnnulusSheet
import Mathlib.Topology.Homeomorph.Lemmas

/-! The exact bounded domain of the two reflected asymmetric kernel
arcs, constructed directly from their strictly increasing modulus.
A conformal disk chart uses simple connectedness of the bounded Jordan
component and the Riemann mapping theorem. Smooth boundary regularity
supplies the boundary chart and its smooth inverse. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Metric Set Topology

variable {P : Params3}

private theorem connectedComponentIn_frontier_compl_eq {Ω : Set ℂ} {x : ℂ}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hx : x ∈ Ω) :
    connectedComponentIn (frontier Ω)ᶜ x = Ω := by
  have hΩc : Ω ⊆ (frontier Ω)ᶜ := by
    rw [hΩ.frontier_eq]
    exact fun y hy h'y => h'y.2 hy
  refine Subset.antisymm ?_ (hconn.subset_connectedComponentIn hx hΩc)
  have hdisj : Disjoint Ω (closure Ω)ᶜ := Set.disjoint_left.2
    (fun _ hy hz => hz (subset_closure hy))
  have hcover : (frontier Ω)ᶜ ⊆ Ω ∪ (closure Ω)ᶜ := by
    rw [hΩ.frontier_eq]
    intro y hy
    by_cases h : y ∈ Ω
    · exact Or.inl h
    · exact Or.inr (fun hz => hy ⟨hz, h⟩)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
    hΩ isClosed_closure.isOpen_compl hdisj ((connectedComponentIn_subset _ _).trans hcover)
    ⟨x, mem_connectedComponentIn (hΩc hx), hx⟩

/-- The ordered asymmetric kernel arcs bound a concrete open,
path-connected domain. Its closure and frontier are the radial closed
set and the exact pair of reflected arcs, respectively. -/
theorem lemma1_asymmetric_jordan_domain_with_endpoints (hB1 : P.Branch1) (law : ArrivalLaw) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < P.yMax law ∧
      P.discX law l = 0 ∧ P.discX law r = 0 ∧
      (∀ y ∈ Ioo 0 (P.yMax law), P.discX law y < 0 ↔ y ∈ Ioo l r) ∧
      ∃ C : RadialContour,
        (P.xPlusCurve law l = ((-C.inner : ℝ) : ℂ)) ∧
        (P.xPlusCurve law r = (C.outer : ℂ)) ∧
        1 < C.outer ∧ C.outer < P.xEq law ∧
        (law = .bernoulli → 0 < arrivalPGFReal .bernoulli P.lam2 (-C.inner)) ∧
        IsOpen C.interiorSet ∧ IsPathConnected C.interiorSet ∧
        (1 : ℂ) ∈ C.interiorSet ∧
        connectedComponentIn (frontier C.interiorSet)ᶜ 1 = C.interiorSet ∧
        closure C.interiorSet = C.closedSet ∧
        C.closedSet ⊆ closedBall 0 C.outer ∧
        frontier C.interiorSet = P.xPlusCurve law '' Icc l r ∪
          (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r) := by
  classical
  obtain ⟨l, r, hl, hlr, hr, hDl, hDr, hleft, hright, he, hphi⟩ := lemma1_branch_endpoint_order hB1 law
  obtain ⟨l', r', hl', hlr', hr', hDl', hDr', hwin⟩ := lemma1_unique_negative_discriminant_interval hB1 law
  obtain ⟨a, b, _, hab, _, _, _, hzeros⟩ := lemma1_discriminant_simple_positive_roots hB1 law
  have hp (l₀ r₀ : ℝ) (hl₀ : 0 < l₀) (hr₀ : r₀ < P.yMax law) (hlr₀ : l₀ < r₀)
      (hDl₀ : P.discX law l₀ = 0) (hDr₀ : P.discX law r₀ = 0) : l₀ = a ∧ r₀ = b := by
    rcases (hzeros l₀ ⟨hl₀, hlr₀.trans hr₀⟩).1 hDl₀ with h | h <;>
      rcases (hzeros r₀ ⟨hl₀.trans hlr₀, hr₀⟩).1 hDr₀ with h' | h'
    all_goals first | exact ⟨h, h'⟩ | exfalso; linarith
  obtain ⟨ha, hb⟩ := hp l r hl hr hlr hDl hDr
  obtain ⟨ha', hb'⟩ := hp l' r' hl' hr' hlr' hDl' hDr'
  rw [ha'.trans ha.symm, hb'.trans hb.symm] at hwin
  have hneg (y : ℝ) (hy : y ∈ Ioo l r) : P.discX law y < 0 :=
    (hwin y ⟨hl.trans hy.1, hy.2.trans hr⟩).2 hy
  let X := P.xPlusCurve law
  let inner := ‖X l‖
  let outer := ‖X r‖
  have hlim := hr.trans_le (yMax_le_one (P := P) law)
  have hlI : l ∈ Icc l r := ⟨le_rfl, hlr.le⟩
  have hrI : r ∈ Icc l r := ⟨hlr.le, le_rfl⟩
  have hX := xPlusCurve_continuousOn hB1 law hl hlim.le
  have hDlIm : (X l).im = 0 := by simp [X, xPlusCurve, hDl]
  have hDrIm : (X r).im = 0 := by simp [X, xPlusCurve, hDr]
  have hReL : (X l).re = -inner := by
    have hA := Complex.abs_re_eq_norm.mpr hDlIm
    change (X l).re < 0 at hleft
    rw [abs_of_neg hleft] at hA
    dsimp only [inner]
    linarith
  have hReR : (X r).re = outer := by
    have hA := Complex.abs_re_eq_norm.mpr hDrIm
    exact (abs_of_pos (zero_lt_one.trans hright)).symm.trans hA
  have hi : 0 < inner := by linarith [hReL]
  have hDle (t : ℝ) (ht : t ∈ Icc l r) : P.discX law t ≤ 0 := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · simp [← h, hDl]
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · simp [h', hDr]
    exact (hneg t ⟨h, h'⟩).le
  have hNorm (t : ℝ) (ht : t ∈ Icc l r) :
      ‖X t‖ ^ 2 = P.coeffC law t / P.coeffA law t := by
    rw [Complex.sq_norm]
    exact xPlusCurve_normSq law (P.coeffA_pos_of_mem_Ioc law (hl.trans_le ht.1)
      (ht.2.trans hlim.le)) (hDle t ht)
  have hmono : StrictMonoOn (fun t => ‖X t‖) (Icc l r) := by
    intro t ht s hs hts
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hNorm t ht, hNorm s hs]
    exact lemma1_normSq_strictMono hB1 law ⟨hl.trans_le ht.1, ht.2.trans hlim.le⟩
      ⟨hl.trans_le hs.1, hs.2.trans hlim.le⟩ hts
  have hio : inner < outer := hmono hlI hrI hlr
  let M : Icc l r → Icc inner outer := fun t =>
    ⟨‖X t.1‖, hmono.monotoneOn hlI t.2 t.2.1, hmono.monotoneOn t.2 hrI t.2.2⟩
  have hs : Function.Surjective M := by
    intro t
    obtain ⟨y, hy, hye⟩ := intermediate_value_Icc hlr.le hX.norm t.2
    exact ⟨⟨y, hy⟩, Subtype.ext hye⟩
  have hM : Continuous M := by
    have hMC : Continuous (fun t : Icc l r => ‖X t.1‖) :=
      continuousOn_iff_continuous_restrict.1 hX.norm
    exact hMC.subtype_mk _
  letI : CompactSpace (Icc l r) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc l r ≃ₜ Icc inner outer :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective M
      ⟨fun a b h => Subtype.ext (hmono.injOn a.2 b.2 (congrArg Subtype.val h)), hs⟩) hM
  let clamp : ℝ → Icc inner outer := fun a =>
    ⟨max inner (min a outer), le_max_left _ _, max_le hio.le (min_le_right _ _)⟩
  have hclamp : Continuous clamp :=
    (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  let G : ℝ → ℝ := fun a => (X (e.symm (clamp a)).1).re
  have hG : Continuous G := by
    have hp : Continuous (fun t : Icc l r => (X t.1).re) :=
      Complex.continuous_re.comp (continuousOn_iff_continuous_restrict.1 hX)
    exact hp.comp (e.symm.continuous.comp hclamp)
  have hCl (a : Icc inner outer) : clamp a.1 = a :=
    Subtype.ext (by simp [clamp, min_eq_left a.2.2, max_eq_right a.2.1])
  have hEm (y : Icc l r) : (e y).1 = ‖X y.1‖ := rfl
  have hGarc (y : ℝ) (hy : y ∈ Icc l r) : G ‖X y‖ = (X y).re := by
    change (X (e.symm (clamp (e ⟨y, hy⟩).1)).1).re = _
    rw [hCl, e.symm_apply_apply]
  let C : RadialContour := {
    inner := inner
    outer := outer
    threshold := G
    inner_pos := hi
    inner_lt_outer := hio
    continuous_threshold := hG
    threshold_inner := (hGarc l hlI).trans hReL
    threshold_outer := (hGarc r hrI).trans hReR
    threshold_between := by
      intro a ha
      let b : Icc inner outer := ⟨a, ha.1.le, ha.2.le⟩
      let y := e.symm b
      have hN : ‖X y.1‖ = a := by
        rw [← hEm y, e.apply_symm_apply]
      have hy : y.1 ∈ Ioo l r := by
        refine ⟨lt_of_le_of_ne y.2.1 ?_, lt_of_le_of_ne y.2.2 ?_⟩
        · intro h
          rw [← h] at hN
          exact ha.1.ne hN
        · intro h
          rw [h] at hN
          exact ha.2.ne hN.symm
      have him := (thm2_kernel_upper_arc hB1 law (hl.trans hy.1) (hy.2.trans hlim) (hneg _ hy)).1
      have hRe := Complex.abs_re_lt_norm.2 (ne_of_gt him)
      rw [hN] at hRe
      have hG' : G a = (X y.1).re := by rw [← hN]; exact hGarc _ y.2
      rw [hG']
      exact abs_lt.mp hRe
  }
  have hB : C.boundarySet = X '' Icc l r ∪ (starRingEnd ℂ) '' (X '' Icc l r) := by
    ext z
    constructor
    · intro hz
      let b : Icc inner outer := ⟨‖z‖, hz.1⟩
      let y := e.symm b
      have hN : ‖X y.1‖ = ‖z‖ := by rw [← hEm y, e.apply_symm_apply]
      have hR : z.re = (X y.1).re := by
        have hzR := hz.2
        change z.re = G ‖z‖ at hzR
        rw [← hN] at hzR
        exact hzR.trans (hGarc _ y.2)
      have hq := congrArg (fun a : ℝ => a ^ 2) hN
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hR] at hq
      have hs : (z.im - (X y.1).im) * (z.im + (X y.1).im) = 0 := by nlinarith
      rcases mul_eq_zero.mp hs with h | h
      · exact Or.inl ⟨y.1, y.2, Complex.ext hR.symm (sub_eq_zero.mp h).symm⟩
      · refine Or.inr ⟨X y.1, ⟨y.1, y.2, rfl⟩, ?_⟩
        apply Complex.ext
        · simpa using hR.symm
        · simp only [Complex.conj_im]
          linarith
    · rintro (⟨y, hy, rfl⟩ | ⟨w, ⟨y, hy, rfl⟩, rfl⟩)
      · exact ⟨(M ⟨y, hy⟩).2, (hGarc y hy).symm⟩
      · change ‖starRingEnd ℂ (X y)‖ ∈ Icc inner outer ∧
          (starRingEnd ℂ (X y)).re = G ‖starRingEnd ℂ (X y)‖
        rw [Complex.norm_conj, Complex.conj_re]
        exact ⟨(M ⟨y, hy⟩).2, (hGarc y hy).symm⟩
  have hR1 : 1 < C.outer := by change 1 < outer; rwa [← hReR]
  have hRE : C.outer < P.xEq law := by change outer < P.xEq law; rwa [← hReR]
  have hphi' : law = .bernoulli → 0 < arrivalPGFReal .bernoulli P.lam2 (-C.inner) := by
    intro hc
    change 0 < arrivalPGFReal .bernoulli P.lam2 (-inner)
    rw [← hReL]
    exact hphi hc
  have hone : (1 : ℂ) ∈ C.interiorSet := by simpa using C.pos_real_mem zero_le_one hR1
  exact ⟨l, r, hl, hlr, hr, hDl, hDr, hwin, C,
    Complex.ext (by simpa using hReL) (by simpa using hDlIm),
    Complex.ext (by simpa using hReR) (by simpa using hDrIm),
    hR1, hRE, hphi', C.interiorSet_open,
    C.interiorSet_pathConnected, hone,
    connectedComponentIn_frontier_compl_eq C.interiorSet_open C.interiorSet_pathConnected.isConnected.isPreconnected hone,
    C.closure_interiorSet_eq, C.closedSet_subset_closedBall, C.frontier_interiorSet_eq.trans hB⟩

/-- The asymmetric Jordan domain and its compact closure, retaining the
radius data needed by the stationary continuation. -/
theorem lemma1_asymmetric_jordan_domain (hB1 : P.Branch1) (law : ArrivalLaw) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < P.yMax law ∧
      (∀ y ∈ Ioo l r, P.discX law y < 0) ∧
      ∃ C : RadialContour,
        C.inner = ‖P.xPlusCurve law l‖ ∧ C.outer = (P.xPlusCurve law r).re ∧
        1 < C.outer ∧ C.outer < P.xEq law ∧
        (law = .bernoulli → 0 < arrivalPGFReal .bernoulli P.lam2 (-C.inner)) ∧
        IsOpen C.interiorSet ∧ IsPathConnected C.interiorSet ∧
        (1 : ℂ) ∈ C.interiorSet ∧
        connectedComponentIn (frontier C.interiorSet)ᶜ 1 = C.interiorSet ∧
        closure C.interiorSet = C.closedSet ∧
        C.closedSet ⊆ closedBall 0 C.outer ∧
        frontier C.interiorSet = P.xPlusCurve law '' Icc l r ∪
          (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r) := by
  obtain ⟨l, r, hl, hlr, hr, _, _, hneg, C, hL, hR, hR1, hRE, hphi, hO, hpc,
    h1, hcc, hC, hB, hF⟩ := lemma1_asymmetric_jordan_domain_with_endpoints hB1 law
  have hi : C.inner = ‖P.xPlusCurve law l‖ := by
    rw [hL, Complex.norm_real, norm_neg, Real.norm_eq_abs, abs_of_pos C.inner_pos]
  have ho : C.outer = (P.xPlusCurve law r).re := by simp [hR]
  exact ⟨l, r, hl, hlr, hr, fun y hy => (hneg y ⟨hl.trans hy.1, hy.2.trans hr⟩).2 hy,
    C, hi, ho, hR1, hRE, hphi, hO, hpc, h1, hcc, hC, hB, hF⟩

open Lean Elab Command in
run_cmd do
  for n in [``lemma1_asymmetric_jordan_domain_with_endpoints, ``lemma1_asymmetric_jordan_domain] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
