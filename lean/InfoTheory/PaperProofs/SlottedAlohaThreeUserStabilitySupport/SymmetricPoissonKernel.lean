import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonArcEmbedding
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaPoissonArrivals
import Lean.Util.CollectAxioms

/-! The actual Poisson arrival PGF vanishes against the conjugate
kernel equation along the explicit upper arc. -/

open Complex Metric Set

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

theorem symmetric_poisson_kernel_at_arc (P : Params3) (hp : P.p3 = P.p2)
    (hstable : P.lam2 < P.s2) (hl1 : P.lam2 ≤ 1)
    {u : ℝ} (hu : u ∈ Ioo 0 (poissonArcEndpoint P.lam2 P.s2)) :
    let x := poissonArcPoint P.lam2 P.s2 u
    let A := alohaPoissonArrivals ⟨P.lam2,P.hlam2_pos.le⟩
    ‖x‖ ≤ 1 ∧ 0 < x.im ∧
    complexArrivalPgf A x * complexArrivalPgf A (starRingEnd ℂ x) ≠ 0 ∧
    (complexArrivalPgf A x * complexArrivalPgf A (starRingEnd ℂ x))⁻¹ - 1 -
      (P.s2 : ℂ)*(x⁻¹-1) - (P.s3 : ℂ)*((starRingEnd ℂ x)⁻¹-1)=0 := by
  obtain ⟨_,_,_,_,hArc⟩ := symmetric_poisson_contour_embedding P.hlam2_pos hstable hl1
  obtain ⟨hi,hball,hprod⟩ := hArc u hu
  let x := poissonArcPoint P.lam2 P.s2 u
  let X := poissonArcX P.lam2 P.s2 u
  let A := alohaPoissonArrivals ⟨P.lam2,P.hlam2_pos.le⟩
  have hx : ‖x‖ ≤ 1 := by
    have hdist := mem_ball.mp hball
    rw [Complex.dist_eq] at hdist
    have ht := norm_add_le (x-((1/2 : ℝ) : ℂ)) ((1/2 : ℝ) : ℂ)
    rw [sub_add_cancel] at ht
    have hn : ‖((1/2 : ℝ) : ℂ)‖ = 1/2 := by norm_num
    linarith only [ht,hdist,hn]
  let φ := complexArrivalPgf A x * complexArrivalPgf A (starRingEnd ℂ x)
  have hφ (z : ℂ) : complexArrivalPgf A z = Complex.exp ((P.lam2 : ℂ)*(z-1)) := by
    exact aloha_poisson_arrival_pgf ⟨P.lam2,P.hlam2_pos.le⟩ z
  have hφe : φ = ((1+2*P.s2*u : ℝ) : ℂ)⁻¹ := by
    dsimp only [φ]
    rw [hφ,hφ]
    exact hprod
  have hnφ : φ ≠ 0 := by
    dsimp only [φ]
    rw [hφ,hφ]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hs : P.s3 = P.s2 := by simp [Params3.s2,Params3.s3,hp]
  obtain ⟨_,_,_,hc⟩ := symmetric_poisson_arc_coordinates P.hlam2_pos hstable hl1
  obtain ⟨hX0,_,hY0⟩ := hc u hu
  have hX : x.re = X := rfl
  have hY : x.im^2 = X/(1+u)-X^2 := Real.sq_sqrt hY0.le
  have hq : x.normSq = X/(1+u) := by
    rw [Complex.normSq_apply,hX,← pow_two,← pow_two,hY]
    ring
  have hre : (x⁻¹-1).re = u := by
    rw [Complex.sub_re,Complex.one_re,Complex.inv_re,hX,hq]
    have hden : 0 < 1+u := by have hu0 := hu.1; positivity
    have hX0' : 0 < X := hX0
    field_simp [hden.ne',hX0'.ne'] <;> ring
  have hreal : (x⁻¹ - 1)+((starRingEnd ℂ x)⁻¹-1) = ((2*u : ℝ) : ℂ) := by
    have he : (starRingEnd ℂ x)⁻¹-1 = starRingEnd ℂ (x⁻¹-1) := by
      simp only [map_sub,map_inv₀,map_one]
    rw [he]
    apply Complex.ext
    · simp only [Complex.add_re,Complex.conj_re,Complex.ofReal_re,hre]
      ring
    · simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im, add_neg_cancel]
  refine ⟨hx,hi,hnφ,?_⟩
  change φ⁻¹ - 1 - (P.s2 : ℂ)*(x⁻¹-1) -
    (P.s3 : ℂ)*((starRingEnd ℂ x)⁻¹-1) = 0
  rw [hs,hφe,inv_inv,sub_sub,← mul_add,hreal]
  push_cast
  ring

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_poisson_kernel_at_arc
  let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless axioms.isEmpty do
    throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
