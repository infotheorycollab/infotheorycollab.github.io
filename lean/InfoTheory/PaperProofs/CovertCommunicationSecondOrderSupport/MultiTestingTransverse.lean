import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingDirection

/-! The uniform law of the actual codeword shifts concentrates transversely,
including a one-dimensional warden space where the residual is zero. -/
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

private theorem multiNormalise {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g v : H) (ho : ⟪g,v⟫_ℝ = 0) (hp : 0 < ‖v‖) (δ : ℝ) :
    ∃ w : H, ‖w‖ = 1 ∧ ⟪g,w⟫_ℝ = 0 ∧
      ∀ y : H, (δ / ‖v‖ ≤ |⟪w,y⟫_ℝ|) ↔ δ ≤ |⟪v,y⟫_ℝ| := by
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by simp [w,norm_smul,inv_mul_cancel₀ hp.ne']
  have he : ⟪g,w⟫_ℝ = 0 := by simp [w,inner_smul_right,ho]
  have heq (y : H) : (δ / ‖v‖ ≤ |⟪w,y⟫_ℝ|) ↔ δ ≤ |⟪v,y⟫_ℝ| := by
    rw [show w = ‖v‖⁻¹ • v from rfl,real_inner_smul_left,abs_mul,abs_inv,
      abs_norm,← div_eq_inv_mul,div_le_div_iff_of_pos_right hp]
  exact ⟨w,hw,he,heq⟩

private theorem multiBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (g : H) (hg : ‖g‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (w : Fin m → H) (r : ℝ), 0 < r ∧ (∀ i, ⟪g,w i⟫_ℝ = 0) ∧
      ∀ y : H, δ ≤ ‖y - ⟪g,y⟫_ℝ • g‖ → ∃ i, r ≤ |⟪w i,y⟫_ℝ| := by
  let m := Module.finrank ℝ H
  let b := stdOrthonormalBasis ℝ H
  let w := fun i : Fin m => b i - ⟪g,b i⟫_ℝ • g
  have ho' (i) : ⟪g,w i⟫_ℝ = 0 := by
    simp [w,inner_sub_right,inner_smul_right,hg]
  let r := δ / ((m:ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  have hex (y : H) (h : δ ≤ ‖y - ⟪g,y⟫_ℝ • g‖) : ∃ i, r ≤ |⟪w i,y⟫_ℝ| := by
    by_contra! hc
    have he (i : Fin m) : ‖⟪b i,y - ⟪g,y⟫_ℝ • g⟫_ℝ • b i‖ ≤ r := by
      rw [norm_smul,b.norm_eq_one,mul_one,Real.norm_eq_abs,inner_sub_right,
        inner_smul_right,real_inner_comm g (b i),mul_comm ⟪g,y⟫_ℝ]
      simpa only [w,inner_sub_left,real_inner_smul_left] using (hc i).le
    have hx := (norm_sum_le univ (fun i : Fin m => ⟪b i,y - ⟪g,y⟫_ℝ • g⟫_ℝ • b i)).trans
      (sum_le_sum fun i _ => he i)
    rw [b.sum_repr',sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hx
    have hd : r*((m:ℝ)+1) = δ := div_mul_cancel₀ _ (by positivity)
    linarith only [hd,hr,hx,h]
  exact ⟨m,w,r,hr,ho',hex⟩

include hG hu hI hgeom hg ho in
theorem multiTesting_orthogonal (s t A : ℝ) {δ : ℝ} (hδ : 0 < δ)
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
  by_cases h : v = 0
  · simp [h,hδ.not_ge]
  have hp := norm_pos_iff.mpr h
  obtain ⟨w,hw,he,heq⟩ := multiNormalise g v ho hp δ
  simpa only [heq] using multiTesting_direction Q H hG u hu hI d hgeom g w hg hw he s t A
    (div_pos hδ hp) hn enc hcover hfloor


include hG hu hI hgeom hg in
theorem multiTesting_transverse (s t A : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {M K : ℕ → ℕ} [∀ j, NeZero (M j)] [∀ j, NeZero (K j)]
    (enc : ∀ j, Fin (K j) → Fin (M j) → Fin (n j) → Option I)
    (hcover : ∀ᶠ j in atTop, multiTestingCover (iidDist (Q none) (n j))
      (multiWardenMixture Q (Function.uncurry (enc j))) t s)
    (hfloor : ∀ᶠ j in atTop, ∀ p : Fin (K j) × Fin (M j), p.2 ∈ multiRetained (enc j p.1) →
      s-A/(n j:ℝ)^(1/4:ℝ) ≤ ⟪g,multiWardenShift u (enc j p.1 p.2)⟫_ℝ) :
    Tendsto (fun j => ∑ p : Fin (K j) × Fin (M j),
      if δ ≤ ‖multiWardenShift u (enc j p.1 p.2) -
          ⟪g,multiWardenShift u (enc j p.1 p.2)⟫_ℝ • g‖ then
        (ProbDist.uniform : ProbDist (Fin (K j) × Fin (M j))).pmf p else 0) atTop (𝓝 0) := by
  obtain ⟨m,w,r,hr,ho',hex⟩ := multiBasis g hg hδ
  let W := fun j => (ProbDist.uniform : ProbDist (Fin (K j) × Fin (M j)))
  let y := fun j (p : Fin (K j) × Fin (M j)) => multiWardenShift u (enc j p.1 p.2)
  let z := fun i j (p : Fin (K j) × Fin (M j)) =>
    if r ≤ |⟪w i,y j p⟫_ℝ| then (W j).pmf p else 0
  have hz (i j p) : 0 ≤ z i j p := by
    unfold z
    split <;> first | exact (W j).nonneg p | exact le_rfl
  have hl (i) : Tendsto (fun j => ∑ p, z i j p) atTop (𝓝 0) :=
    multiTesting_orthogonal Q H hG u hu hI d hgeom g (w i) hg (ho' i)
      s t A hr hn enc hcover hfloor
  have ht : Tendsto (fun j => ∑ i, ∑ p, z i j p) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ (fun i _ => hl i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro j
    refine sum_nonneg fun p _ => ?_
    split <;> first | exact (W j).nonneg p | exact le_rfl
  intro j
  dsimp only
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  split
  · next h =>
      obtain ⟨i,hi⟩ := hex (y j p) h
      exact (show (W j).pmf p = z i j p by simp only [z,ite_eq_left hi]).le.trans
        (single_le_sum (fun i _ => hz i j p) (mem_univ i))
  · exact sum_nonneg fun i _ => hz i j p

end
open Lean in
run_cmd do
  for decl in [``multiNormalise, ``multiBasis, ``multiTesting_orthogonal,
      ``multiTesting_transverse] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

