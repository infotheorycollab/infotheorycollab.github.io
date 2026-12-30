import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricStationaryOblique
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicKernel
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaCanonicalOpenSigns
import Lean.Util.CollectAxioms

/-! The actual symmetric Bernoulli and geometric stationary queue laws
satisfy the oblique identity on their explicit upper kernel arcs. -/

open Complex Set MeasureTheory
open scoped NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The two algebraic PGFs use the same canonical arrival distributions
as the invariant queue law. -/
def alohaAlgebraicArrivalFamily : ArrivalLaw → AlohaArrivalFamily
  | .bernoulli => alohaBernoulliFamily
  | .geometric => alohaGeometricFamily

theorem aloha_algebraic_family_pgf (law : ArrivalLaw) (lam : unitInterval) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    complexArrivalPgf ((alohaAlgebraicArrivalFamily law).law lam) z = arrivalPGF law (lam : ℝ) z := by
  cases law
  · let A := alohaBernoulliArrivals lam lam.2.1 lam.2.2
    change complexArrivalPgf A z = _
    apply aloha_bernoulli_complex_arrival_pgf A lam
    · simp [A,aloha_bernoulli_arrival_atom]
    · simp [A,aloha_bernoulli_arrival_atom]
    · intro n hn
      apply (ENNReal.toReal_eq_toReal_iff' (A.apply_ne_top n) ENNReal.zero_ne_top).1
      have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      simp only [A,aloha_bernoulli_arrival_atom,ite_eq_right hn0,ite_eq_right hn1,ENNReal.toReal_zero]
  · let l : ℝ≥0 := ⟨lam,lam.2.1⟩
    change complexArrivalPgf (alohaGeometricArrivals l) z = _
    exact aloha_geometric_complex_arrival_pgf _ lam.2.1 (aloha_geometric_arrival_atom l) hz

/-- With equal ordinary-user parameters and one arrival family, the
canonical invariant queues share a transition law under exchange
and charge the empty state. -/
theorem canonical_symmetric_stationary_data (P : Params3) (F : AlohaArrivalFamily)
    (hp : P.p3 = P.p2) (hl : P.lam3 = P.lam2) (hs2 : P.lam2 < P.s2) (hs3 : P.lam3 < P.s3) :
    let A := F.law (alohaArrivalRate2 P hs2)
    let π := alohaCanonicalStationaryLaw P F F hs2 hs3
    π.bind (alohaAccessBitSlotLaw P A A) = π ∧
      π.map Prod.swap = π ∧ (π (0,0)).toReal ≠ 0 := by
  let A := F.law (alohaArrivalRate2 P hs2)
  let π := alohaCanonicalStationaryLaw P F F hs2 hs3
  have hRate : alohaArrivalRate3 P hs3 = alohaArrivalRate2 P hs2 := Subtype.ext hl
  have hπ : π.bind (alohaAccessBitSlotLaw P A A) = π := by
    have hh := aloha_canonical_stationary_invariant P F F hs2 hs3
    rw [hRate] at hh
    exact hh
  have hslot (q : ℕ × ℕ) :
      (alohaAccessBitSlotLaw P A A q).map Prod.swap = alohaAccessBitSlotLaw P A A q.swap := by
    simp only [aloha_access_bit_slot_eq]
    exact aloha_slot_law_swap P hp A q
  have hswap : (π.map Prod.swap).bind (alohaAccessBitSlotLaw P A A) = π.map Prod.swap := calc
    _ = (π.bind (alohaAccessBitSlotLaw P A A)).map Prod.swap := by
      rw [PMF.bind_map,PMF.map_bind]
      congr 1
      funext q
      exact (hslot q).symm
    _ = _ := by rw [hπ]
  have hswap' : (π.map Prod.swap).bind
      (alohaAccessBitSlotLaw P (F.law (alohaArrivalRate2 P hs2)) (F.law (alohaArrivalRate3 P hs3))) =
      π.map Prod.swap := by rw [hRate]; exact hswap
  have hnonzero := (alohaCanonicalStationaryQuadrants P F F hs2 hs3).hpi00_pos
  change 0 < π.toMeasure.real {(0,0)} at hnonzero
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hnonzero
  exact ⟨hπ,aloha_canonical_stationary_unique P F F hs2 hs3 (π.map Prod.swap) hswap',hnonzero.ne'⟩

private theorem symmetric_other_load (P : Params3) (hp : P.p3 = P.p2) (hl : P.lam3 = P.lam2)
    (h : P.lam2 < P.s2) : P.lam3 < P.s3 := by
  have hs : P.s3 = P.s2 := by simp [Params3.s2,Params3.s3,hp]
  simpa only [hl,hs] using h

/-- The normalized boundary PGF of the actual invariant pair satisfies
the printed oblique equation along the explicit Bernoulli or geometric arc. -/
theorem aloha_algebraic_actual_stationary_oblique (law : ArrivalLaw) (P : Params3)
    (hp : P.p3 = P.p2) (hl : P.lam3 = P.lam2) (hstable : P.lam2 < P.s2)
    {u : ℝ} (hu : u ∈ Ioo 0 (symmetricAlgebraicArcEndpoint law P.lam2 P.s2)) :
    let F := alohaAlgebraicArrivalFamily law
    let π := alohaCanonicalStationaryLaw P F F hstable (symmetric_other_load P hp hl hstable)
    let q := symmetricAlgebraicArcRadius law P.lam2 P.s2 u
    let x := symmetricAlgebraicArcPoint law P.lam2 P.s2 u
    let H := (complexQueuePgf π x 0 - (π (0,0)).toReal)/(π (0,0)).toReal
    let κ := u*q/x.im
    H.im+(2*P.p2-1)*κ*H.re = (1-P.p2)*κ := by
  let F := alohaAlgebraicArrivalFamily law
  let hs3 := symmetric_other_load P hp hl hstable
  let l := alohaArrivalRate2 P hstable
  let A := F.law l
  let π := alohaCanonicalStationaryLaw P F F hstable hs3
  let q := symmetricAlgebraicArcRadius law P.lam2 P.s2 u
  let x := symmetricAlgebraicArcPoint law P.lam2 P.s2 u
  let y := starRingEnd ℂ x
  let H : ℂ := (complexQueuePgf π x 0 - (π (0,0)).toReal)/(π (0,0)).toReal
  have hu0 := hu.1
  have hs4 : P.s2 ≤ 1/4 := by
    have hh := mul_le_mul_of_nonneg_right P.q1_le_one
      (show 0 ≤ P.p2*(1-P.p2) from mul_nonneg P.hp2_pos.le (sub_pos.mpr P.hp2_lt).le)
    have hs : P.s2 = P.q1*(P.p2*(1-P.p2)) := by
      rw [Params3.s2,hp,mul_assoc]
    rw [hs]
    nlinarith only [hh,sq_nonneg (P.p2-1/2)]
  obtain ⟨hnorm,him,_,hre,hκ,hprod⟩ :=
    symmetric_algebraic_arc_kernel law P.hlam2_pos hstable hs4 hu
  change ‖x‖ ≤ 1 at hnorm
  change 0 < x.im at him
  change (x⁻¹-1).re = u at hre
  change (x⁻¹-1).re / (-(x⁻¹-1).im) = u*q/x.im at hκ
  have hy : ‖y‖ ≤ 1 := by simpa [y] using hnorm
  have hAx : complexArrivalPgf A x = arrivalPGF law P.lam2 x := aloha_algebraic_family_pgf law l hnorm
  have hAy : complexArrivalPgf A y = arrivalPGF law P.lam2 y := aloha_algebraic_family_pgf law l hy
  have hArr : complexArrivalPgf A x * complexArrivalPgf A y =
      ((1+2*P.s2*u : ℝ) : ℂ)⁻¹ := by rw [hAx,hAy]; exact hprod
  have hφ : complexArrivalPgf A x * complexArrivalPgf A y ≠ 0 := by
    rw [hArr]
    have ht : 0 < 1+2*P.s2*u := by have := P.s2_pos; positivity
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')
  have hr : (x⁻¹-1)+(y⁻¹-1) = ((2*u : ℝ) : ℂ) := by
    have hh : y⁻¹-1 = starRingEnd ℂ (x⁻¹-1) := by simp only [y,map_sub,map_inv₀,map_one]
    rw [hh]
    apply Complex.ext
    · simp only [Complex.add_re,Complex.conj_re,Complex.ofReal_re,hre]
      ring
    · simp only [Complex.add_im,Complex.conj_im,Complex.ofReal_im,add_neg_cancel]
  have hs : P.s3 = P.s2 := by simp [Params3.s2,Params3.s3,hp]
  have hker : (complexArrivalPgf A x * complexArrivalPgf A y)⁻¹ - 1 -
      (P.s2 : ℂ)*(x⁻¹-1) - (P.s3 : ℂ)*(y⁻¹-1) = 0 := by
    rw [hs,hArr,inv_inv,sub_sub,← mul_add,hr]
    push_cast
    ring
  obtain ⟨hinv,hswap,hm⟩ := canonical_symmetric_stationary_data P F hp hl hstable hs3
  have h := aloha_symmetric_stationary_oblique P π A hinv hswap hp hnorm him hφ hker hm
  change H.im+(2*P.p2-1)*((x⁻¹-1).re/(-(x⁻¹-1).im))*H.re =
    (1-P.p2)*((x⁻¹-1).re/(-(x⁻¹-1).im)) at h
  rw [hκ] at h
  exact h

open Lean Elab Command in
run_cmd do
  for n in [``alohaAlgebraicArrivalFamily, ``aloha_algebraic_family_pgf,
      ``canonical_symmetric_stationary_data,
      ``aloha_algebraic_actual_stationary_oblique] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
