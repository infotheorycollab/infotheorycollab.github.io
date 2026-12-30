import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicArcFactors
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricGraphHeight

/-! The exact symmetric Bernoulli and geometric arcs are height
graphs over the real axis. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Set

private def dividedDenominator (law : ArrivalLaw) (lam s u : ℝ) : ℝ :=
  match law with
  | .bernoulli => 2*(1-lam)*(1+2*s*u)+2*s*lam+lam*(1-2*s)/(1+u)
  | .geometric => 2*(1+lam)-lam/(1+u)

private theorem divided_denominator_eq (law : ArrivalLaw) (lam s u : ℝ) (hu : 0 ≤ u) :
    symmetricAlgebraicArcDenominator law lam s u = lam * (1+u) * dividedDenominator law lam s u := by
  have h : 1+u ≠ 0 := by linarith
  cases law <;> dsimp [symmetricAlgebraicArcDenominator, dividedDenominator] <;>
    field_simp [h] <;> ring

private theorem divided_denominator_strictMono (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) :
    StrictMonoOn (dividedDenominator law lam s) (Ici 0) := by
  intro u hu v hv huv
  have hU : 0 < 1+u := by have : 0 ≤ u := hu; linarith
  have hV : 0 < 1+v := by have : 0 ≤ v := hv; linarith
  have hprod : 1 ≤ (1+u)*(1+v) := by
    have hu0 : 0 ≤ u := hu
    have hv0 : 0 ≤ v := hv
    nlinarith only [hu0, hv0, mul_nonneg hu0 hv0]
  have hs0 := hl.trans hls
  cases law
  · have hrec : lam*(1-2*s)/((1+u)*(1+v)) ≤ lam := by
      apply (div_le_iff₀ (mul_pos hU hV)).mpr
      exact (mul_le_mul_of_nonneg_left (by linarith : 1-2*s ≤ 1) hl.le).trans
        (mul_le_mul_of_nonneg_left hprod hl.le)
    have hbig : lam < 4*s*(1-lam) := by
      have hL : 1 < 4*(1-lam) := by linarith
      exact hls.trans (by nlinarith only [mul_lt_mul_of_pos_left hL hs0])
    have hid : dividedDenominator .bernoulli lam s v - dividedDenominator .bernoulli lam s u =
        (v-u)*(4*s*(1-lam)-lam*(1-2*s)/((1+u)*(1+v))) := by
      dsimp [dividedDenominator]
      field_simp [hU.ne', hV.ne'] <;> ring
    exact sub_pos.mp (hid.symm ▸ mul_pos (sub_pos.mpr huv) (sub_pos.mpr (hrec.trans_lt hbig)))
  · have hid : dividedDenominator .geometric lam s v - dividedDenominator .geometric lam s u =
        (v-u)* (lam/((1+u)*(1+v))) := by
      dsimp [dividedDenominator]
      field_simp [hU.ne', hV.ne'] <;> ring
    exact sub_pos.mp (hid.symm ▸ mul_pos (sub_pos.mpr huv) (div_pos hl (mul_pos hU hV)))

theorem symmetric_algebraic_arc_real_strictAnti (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) :
    StrictAntiOn (fun u => (symmetricAlgebraicArcPoint law lam s u).re)
      (Icc 0 (symmetricAlgebraicArcEndpoint law lam s)) := by
  let K := symmetricAlgebraicArcEndpoint law lam s
  let N := fun u => symmetricAlgebraicArcSlope law lam s * (K-u)
  let E := dividedDenominator law lam s
  have hp : ∀ u ∈ Ici (0 : ℝ), 0 < lam * E u := by
    intro u hu
    have hU : 0 < 1+u := by have : 0 ≤ u := hu; linarith
    have ht := symmetric_algebraic_arc_denominator_pos law hl hls hs hu
    rw [divided_denominator_eq law lam s u hu] at ht
    have he : lam * (1+u) * E u = (lam * E u) * (1+u) := by ring
    rw [he] at ht
    exact pos_of_mul_pos_left ht hU.le
  have hX (u : ℝ) (hu : 0 ≤ u) :
      (symmetricAlgebraicArcPoint law lam s u).re = N u / (lam * E u) := by
    change (1+u) * symmetricAlgebraicArcRadius law lam s u = _
    rw [symmetric_algebraic_arc_radius_factor law hl hls hs, divided_denominator_eq law lam s u hu]
    have hU : 1+u ≠ 0 := by linarith
    have he := (hp u hu).ne'
    change (1+u)*(N u/(lam*(1+u)*E u)) = N u/(lam*E u)
    rw [show lam*(1+u)*E u = (lam*E u)*(1+u) by ring]
    field_simp [he, hU]
  intro u hu v hv huv
  have hu0 : 0 ≤ u := hu.1
  have hv0 : 0 ≤ v := hv.1
  have hvK : v ≤ K := hv.2
  have ha := symmetric_algebraic_arc_slope_pos law hl hls hs
  have hNv : 0 ≤ N v := mul_nonneg ha.le (sub_nonneg.mpr hvK)
  have hN : N v < N u := mul_lt_mul_of_pos_left (sub_lt_sub_left huv K) ha
  have hE : lam * E u ≤ lam * E v := mul_le_mul_of_nonneg_left
    (divided_denominator_strictMono law hl hls hs hu0 hv0 huv).le hl.le
  change (symmetricAlgebraicArcPoint law lam s v).re <
    (symmetricAlgebraicArcPoint law lam s u).re
  rw [hX u hu0, hX v hv0]
  exact (div_le_div_of_nonneg_left hNv (hp u hu0) hE).trans_lt
    (div_lt_div_of_pos_right hN (hp u hu0))

theorem symmetric_algebraic_graph_domain (law : ArrivalLaw) {lam s : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) :
    let K := symmetricAlgebraicArcEndpoint law lam s
    let X := fun u => (symmetricAlgebraicArcPoint law lam s u).re
    let Y := fun u => (symmetricAlgebraicArcPoint law lam s u).im
    ∃ H : ℝ → ℝ,
      Continuous H ∧ H 0 = 0 ∧ H 1 = 0 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < H x) ∧
      (∀ u ∈ Icc (0 : ℝ) K, H (X u) = Y u) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) K, X u = x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, H x^2 + x^2 < x) := by
  let K := symmetricAlgebraicArcEndpoint law lam s
  let q := symmetricAlgebraicArcRadius law lam s
  let X := fun u => (symmetricAlgebraicArcPoint law lam s u).re
  let Y := fun u => (symmetricAlgebraicArcPoint law lam s u).im
  have hK : 0 < K := symmetric_algebraic_arc_endpoint_pos law hl hls hs
  have hqC : ContinuousOn q (Icc (0 : ℝ) K) := by
    let N := fun u => symmetricAlgebraicArcSlope law lam s*(K-u)
    let D := symmetricAlgebraicArcDenominator law lam s
    have hN : Continuous N := by dsimp [N]; fun_prop
    have hD : Continuous D := by
      change Continuous (fun u => symmetricAlgebraicArcDenominator law lam s u)
      cases law <;> simp only [symmetricAlgebraicArcDenominator] <;> fun_prop
    have hND : ContinuousOn (fun u => N u / D u) (Icc (0 : ℝ) K) :=
      hN.continuousOn.div hD.continuousOn (fun u hu =>
        (symmetric_algebraic_arc_denominator_pos law hl hls hs hu.1).ne')
    refine hND.congr ?_
    intro u _
    exact symmetric_algebraic_arc_radius_factor law hl hls hs u
  have hX : ContinuousOn X (Icc (0 : ℝ) K) :=
    (continuousOn_const.add continuousOn_id).mul hqC
  have hY : ContinuousOn Y (Icc (0 : ℝ) K) :=
    Real.continuous_sqrt.comp_continuousOn (hqC.sub (hX.pow 2))
  have hq0 : q 0 = 1 := by
    have hl1 : 0 < 2-lam := by linarith
    have hl2 : 0 < 2+lam := by linarith
    cases law <;> simp [q, symmetricAlgebraicArcRadius, hl.ne', hl1.ne', hl2.ne']
  have hqK : q K = 0 := by
    change symmetricAlgebraicArcRadius law lam s K = 0
    rw [symmetric_algebraic_arc_radius_factor law hl hls hs K]
    simp [K]
  have hX0 : X 0 = 1 := by change (1+0)*q 0 = 1; simp [hq0]
  have hXK : X K = 0 := by change (1+K)*q K = 0; simp [hqK]
  have hY0 : Y 0 = 0 := by change Real.sqrt (q 0-X 0^2) = 0; simp [hq0, hX0]
  have hYK : Y K = 0 := by change Real.sqrt (q K-X K^2) = 0; simp [hqK, hXK]
  have hRad (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) K) : 0 < q u-X u^2 := by
    change 0 < q u-((1+u)*q u)^2
    rw [symmetric_algebraic_arc_height_factorization law hl hls hs hu.1.le]
    exact mul_pos (mul_pos hu.1 (sub_pos.mpr hu.2))
      (symmetric_algebraic_arc_height_factor_pos law hl hls hs hu.1.le)
  have hYp (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) K) : 0 < Y u := Real.sqrt_pos.mpr (hRad u hu)
  obtain ⟨H, hH, hH0, hH1, hp, heq⟩ := symmetric_graph_height_of_decreasing_arc hK hX
    (symmetric_algebraic_arc_real_strictAnti law hl hls hs) hX0 hXK hY hY0 hYK hYp
  have hsurj (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : x ∈ X '' Icc (0 : ℝ) K := by
    apply intermediate_value_Icc' hK.le hX
    simpa only [hX0, hXK] using hx
  refine ⟨H, hH, hH0, hH1, hp, heq, hsurj, ?_⟩
  intro x hx
  obtain ⟨u, hu, hux⟩ := hsurj x ⟨hx.1.le, hx.2.le⟩
  have hui : u ∈ Ioo (0 : ℝ) K := by
    refine ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩
    · intro hh
      rw [← hh, hX0] at hux
      exact hx.2.ne hux.symm
    · intro hh
      rw [hh, hXK] at hux
      exact hx.1.ne hux
  have hqpos : 0 < q u := by linarith [hRad u hui, sq_nonneg (X u)]
  have hXX : X u = (1+u)*q u := rfl
  have hYY : (Y u)^2 = q u-X u^2 := Real.sq_sqrt (hRad u hui).le
  rw [← hux, heq u hu, hYY, sub_add_cancel, hXX]
  nlinarith only [mul_pos hui.1 hqpos]

open Lean Elab Command in
run_cmd do
  for n in [``symmetric_algebraic_arc_real_strictAnti, ``symmetric_algebraic_graph_domain] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
