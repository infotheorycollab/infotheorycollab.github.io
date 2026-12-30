import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingEvent
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellProjectionTail

/-! Deterministic acceptance constraints force all transverse projections
to vanish in probability under uniform keys and messages. -/
open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

open Finset
open scoped InnerProductSpace
variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
  (Q : Option I → ProbDist Z) (H : Submodule ℝ (EuclideanSpace ℝ Z))
  (hG : ∀ z, multiWardenEval (Q none) z ∈ H)
  (u : I → H) (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
  (hI : ∀ t : H, multiWardenCov (Q none) (multiWardenEval (Q none)) t t = ‖t‖^2)
  (d : I → ℝ) (hgeom : ProjectionGeometry u d)
  (g v : H) (hg : ‖g‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪g,v⟫_ℝ = 0)

include hG hu hI hgeom hg hv ho in
theorem multiTesting_direction (s t A : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {M K : ℕ → ℕ} [∀ j, NeZero (M j)] [∀ j, NeZero (K j)]
    (enc : ∀ j, Fin (K j) → Fin (M j) → Fin (n j) → Option I)
    (hcover : ∀ᶠ j in atTop, multiTestingCover (iidDist (Q none) (n j))
      (multiWardenMixture Q (Function.uncurry (enc j))) t s)
    (hfloor : ∀ᶠ j in atTop, ∀ p : Fin (K j) × Fin (M j), p.2 ∈ multiRetained (enc j p.1) →
      s-A/(n j:ℝ)^(1/4:ℝ) ≤ ⟪g,multiWardenShift u (enc j p.1 p.2)⟫_ℝ) :
    Tendsto (fun j => ∑ p : Fin (K j) × Fin (M j),
      if δ ≤ |⟪v,multiWardenShift u (enc j p.1 p.2)⟫_ℝ| then
        (ProbDist.uniform : ProbDist (Fin (K j) × Fin (M j))).pmf p else 0) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  obtain ⟨ε,F,D,he,hD,hF,hgap,hevent⟩ :=
    multiTesting_event Q H hG u hu hI d hgeom g v hg hv ho s t A hδ hη
  have h : Tendsto (fun j => (n j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have ht := (tendsto_const_nhds (x := 1+D)).div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_atTop_add_const_right _ 1 h))
  filter_upwards [hcover,hfloor,hn.eventually hevent,ht.eventually (gt_mem_nhds he)]
    with j hc hl hev hsmall
  obtain ⟨T,hnull,htest⟩ := hev
  have hmean := hc T hnull
  rw [multiChance_mixture] at hmean
  let W : ProbDist (Fin (K j) × Fin (M j)) := ProbDist.uniform
  let X := Function.uncurry (enc j)
  let f := fun p => multiChance (trueWordLaw (Q ∘ X p)) T
  let b := fun p => if δ ≤ |⟪v,multiWardenShift u (X p)⟫_ℝ| then W.pmf p else 0
  let a := fun p : Fin (K j) × Fin (M j) => if p.2 ∈ multiRetained (enc j p.1) then 0 else W.pmf p
  have hb (p) : 0 ≤ b p ∧ b p ≤ W.pmf p := by
    unfold b
    split <;> simp [W.nonneg]
  have hp (p) : W.pmf p*f p + D*b p ≤ W.pmf p*(F+2*ε) + (1+D)*a p := by
    by_cases hr : p.2 ∈ multiRetained (enc j p.1)
    · have hh := mul_le_mul_of_nonneg_left (htest (X p) (hl p hr)) (W.nonneg p)
      simpa only [a,ite_eq_left hr,mul_zero,add_zero,b,f,mul_add,mul_ite,ite_mul,zero_mul,mul_comm D] using hh
    · simp only [a,ite_eq_right hr]
      have hf : f p ≤ 1 := (multiChance_bound _ _).2
      linarith only [mul_le_mul_of_nonneg_left hf (W.nonneg p),mul_le_mul_of_nonneg_left
        (hb p).2 hD,mul_nonneg (W.nonneg p) (show 0 ≤ F+2*ε by linarith only [hD,hF,he])]
  have hsum := sum_le_sum (s := univ) fun p _ => hp p
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_mul,W.sum_one,one_mul] at hsum
  change stdNormalCDF (t-s) ≤ ∑ p, W.pmf p * f p at hmean
  have ha : ∑ p, a p ≤ 1 / ((n j:ℝ)+1)^2 := multiRetained_exception (enc j)
  have hsm : (1+D)*(∑ p, a p) < ε :=
    (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1+D)).trans_lt
      (by rw [← mul_div_assoc,mul_one]; exact hsmall)
  change dist (∑ p, b p) 0 < η
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sum_nonneg fun i _ => (hb i).1)]
  by_contra! hx
  linarith only [hsum,hmean,hgap,hsm,he,mul_le_mul_of_nonneg_left hx hD]

end
open Lean in
run_cmd do
  for decl in [``multiTesting_direction] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

