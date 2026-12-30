import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingReject

/-! Theorem 1, Step 4, testing. A sequence with strictly supercritical
second-order message floor contradicts the physical warden budget. -/

open InfoTheory InfoTheory.Bridge Real Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe u v
variable {Y : Type u} [Fintype Y] {I : Type*} {Z : Type v} [Fintype I] [DecidableEq I]
  [Fintype Z] [DecidableEq Z]

theorem multiTesting_no_sequence [Nonempty I] (P : Option I → ProbDist Y) (Q : Option I → ProbDist Z)
    (hP : ∀ y, 0 < (P none).pmf y)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) {C : ℝ} (hc : 0 < C)
    (hBE : PetrovIndependentRows.{u} C)
    {Cz : ℝ} (hZ : 0 < Cz) (hBEZ : PetrovIndependentRows.{v} Cz) (t : ℝ)
    (H : Submodule ℝ (EuclideanSpace ℝ Z))
    (hG : ∀ z, multiWardenEval (Q none) z ∈ H) (u : I → H)
    (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
    (hI : ∀ t g : H, multiWardenCov (Q none) (multiWardenEval (Q none)) t g = ⟪t,g⟫_ℝ)
    (g : H) (hg : ‖g‖ = 1)
    {c L : ℝ} (hpos : 0 < c) (hL : 0 < L) {B η : ℝ} (hη : 0 < η)
    (hgeom : ProjectionGeometry u (fun i => klNats (P (some i)) (P none)))
    (hsup : ∀ b : I → ℝ, (∀ i, 0 ≤ b i) →
      c * objective (fun i => trueRowMean (P none) (P (some i))) b ≤ ⟪g,mix u b⟫_ℝ)
    (hB : ∀ b ∈ compositionFace u (fun i => trueRowMean (P none) (P (some i))) c g (c*L),
      gaussQinv (1-ε) * √(objective (fun i => trueRowVar (P none) (P (some i))) b) ≤ B)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {M K : ℕ → ℕ} [∀ j, NeZero (M j)] [∀ j, NeZero (K j)]
    (enc : ∀ j, Fin (K j) → Fin (M j) → Fin (n j) → Option I)
    (dec : ∀ j, Fin (K j) → (Fin (n j) → Y) → Fin (M j))
    (herr : ∀ᶠ j in atTop, ∀ k m, (∑ y, if dec j k y ≠ m then
      (trueWordLaw (P ∘ enc j k m)).pmf y else 0) ≤ ε)
    (hM : ∀ᶠ j in atTop, L * √(n j:ℝ) + (B+η) * (n j:ℝ)^(1/4:ℝ) ≤ log (M j))
    (hcover : ∀ᶠ j in atTop, multiTestingCover (iidDist (Q none) (n j))
      (multiWardenMixture Q (Function.uncurry (enc j))) t (c*L)) : False := by
  let s := c*L
  have hd : (fun i => trueRowMean (P none) (P (some i))) =
      (fun i => klNats (P (some i)) (P none)) := funext fun i => trueRowMean_kl _ _
  obtain ⟨A,δ,hA,hδ,ha⟩ := multiProjection_surplus P hP he he' hc hBE u g hg hpos hL.le
    hη (by rw [hd]; exact hgeom) hsup hB
  let e := c*(η/4)
  have hep : 0 < e := by unfold e; positivity
  have hI' (t : H) : multiWardenCov (Q none) (multiWardenEval (Q none)) t t = ‖t‖^2 := by
    rw [hI,real_inner_self_eq_norm_sq]
  have hfloor : ∀ᶠ j in atTop, ∀ p : Fin (K j) × Fin (M j), p.2 ∈ multiRetained (enc j p.1) →
      s-A/(n j:ℝ)^(1/4:ℝ) ≤ ⟪g,multiWardenShift u (enc j p.1 p.2)⟫_ℝ := by
    filter_upwards [hn.eventually ha,herr,hM] with j h1 h2 h3
    exact fun p hp => (h1 (M j) (K j) (enc j) (dec j) h2 h3 p.1 p.2 hp).1
  have hbad := multiTesting_transverse Q H hG u hu hI' _ hgeom g hg s t A
    (half_pos hδ) hn enc hcover hfloor
  obtain ⟨r,hr,hreject⟩ := multiTesting_reject Q H hG u hu hI' _ hgeom g hg
    hZ hBEZ s t hA hep
  obtain ⟨N,hN⟩ := eventually_atTop.mp hreject
  choose! f hf using hN
  let bad := fun j (p : Fin (K j) × Fin (M j)) =>
    δ/2 ≤ ‖multiWardenShift u (enc j p.1 p.2) -
      ⟪g,multiWardenShift u (enc j p.1 p.2)⟫_ℝ • g‖
  have hN' := hn.eventually (eventually_ge_atTop N)
  refine multiProjection_no_excess (sub_nonneg.mpr (multiTesting_range (t-s)).2.le)
    (show 0 ≤ A+e+r by positivity) hr (B := 0) hn enc
    (fun j p => f (n j) (enc j p.1 p.2)) bad hbad ?_ ?_ ?_ ?_
  · filter_upwards [hN'] with j hj p
    exact ((hf _ hj).2 _).1
  · filter_upwards [hN',hcover] with j hj hco
    rw [zero_div,add_zero]
    exact (hf _ hj).1 _ _ (enc j) hco
  · filter_upwards [hN',hfloor] with j hj hlo p hp
    exact ((hf _ hj).2 _).2.1 (hlo p hp)
  filter_upwards [hN',hn.eventually (multiTesting_near g hg s A e hδ),hn.eventually ha,herr,hM]
    with j hj hn' h1 h2 h3 p hp hp'
  have h := h1 (M j) (K j) (enc j) (dec j) h2 h3 p.1 p.2 hp
  exact ((hf _ hj).2 _).2.2 (hn' _ h.1 (lt_of_not_ge hp') h.2)

end

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``multiTesting_no_sequence).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "multiTesting_no_sequence depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
