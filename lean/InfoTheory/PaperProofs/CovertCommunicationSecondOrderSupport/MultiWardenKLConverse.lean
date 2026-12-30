import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiProjectionSurplus

/-! Theorem 1, Step 4, KL. A sequence with strictly supercritical
second-order message floor contradicts the physical warden budget. -/

open InfoTheory InfoTheory.Bridge Real Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe u
variable {Y : Type u} [Fintype Y] {I Z : Type*} [Fintype I] [DecidableEq I]
  [Fintype Z] [DecidableEq Z]

theorem multiWarden_kl_no_sequence [Nonempty I] (P : Option I → ProbDist Y) (Q : Option I → ProbDist Z)
    (hP : ∀ y, 0 < (P none).pmf y) (hQ : ∀ z, 0 < (Q none).pmf z)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) {C : ℝ} (hc : 0 < C)
    (hBE : PetrovIndependentRows.{u} C)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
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
    (hkl : ∀ᶠ j in atTop, klNats (multiWardenMixture Q (Function.uncurry (enc j)))
      (iidDist (Q none) (n j)) ≤ (c*L)^2/2) : False := by
  let s := c*L
  have hs : 0 < s := mul_pos hpos hL
  have hd : (fun i => trueRowMean (P none) (P (some i))) =
      (fun i => klNats (P (some i)) (P none)) := funext fun i => trueRowMean_kl _ _
  obtain ⟨A,δ,hA,hδ,ha⟩ := multiProjection_surplus P hP he he' hc hBE u g hg hpos hL.le
    hη (by rw [hd]; exact hgeom) hsup hB
  have hbad := multiWarden_kl_shift P Q hP hQ he he' hc hBE H u hu hI g hg hpos hL
    (B+η) hgeom hsup hn enc dec herr hM hkl hδ
  have hcov : multiWardenCov (Q none) (multiWardenEval (Q none)) g g = 1 := by
    rw [hI g g,real_inner_self_eq_norm_sq,hg,one_pow]
  obtain ⟨R,_,hr⟩ := multiWarden_kl_budget Q hQ H u hu g hcov hs
  let a := fun j (p : Fin (K j) × Fin (M j)) => ⟪g,multiWardenShift u (enc j p.1 p.2)⟫_ℝ
  let bad := fun j (p : Fin (K j) × Fin (M j)) =>
    δ ≤ ‖multiWardenShift u (enc j p.1 p.2) - s • g‖
  refine multiProjection_no_excess hs.le hA (show 0 < c*(η/4) by positivity)
    (B := R/s) hn enc a bad hbad ?_ ?_ ?_ ?_
  · filter_upwards with j
    intro p
    let m := fun i => ((multiActiveType (enc j p.1 p.2) i).val:ℝ)
    have hm (i) : 0 ≤ m i := Nat.cast_nonneg _
    have hd' (i : I) : 0 ≤ trueRowMean (P none) (P (some i)) := by
      rw [trueRowMean_kl]
      exact mul_nonneg (Real.log_nonneg (by norm_num))
        (InfoTheory.Bridge.klDivergence_nonneg _ _ fun y hy => ((hP y).ne' hy).elim)
    have hμ : 0 ≤ ∑ i, m i * trueRowMean (P none) (P (some i)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (hd' i)
    change 0 ≤ ⟪g,(√(n j:ℝ))⁻¹ • mix u m⟫_ℝ
    refine le_of_le_of_eq ?_ (real_inner_smul_right g (mix u m) (√(n j:ℝ))⁻¹).symm
    exact mul_nonneg (by positivity) ((mul_nonneg hpos.le hμ).trans (hsup m hm))
  · filter_upwards [hn.eventually hr,hkl] with j h1 h2
    exact (h1 (Fin (K j) × Fin (M j)) (Function.uncurry (enc j)) h2).1
  · filter_upwards [hn.eventually ha,herr,hM] with j h1 h2 h3
    exact fun p hp => (h1 (M j) (K j) (enc j) (dec j) h2 h3 p.1 p.2 hp).1
  · filter_upwards [hn.eventually ha,herr,hM] with j h1 h2 h3
    exact fun p hp hp' => (h1 (M j) (K j) (enc j) (dec j) h2 h3 p.1 p.2 hp).2 (lt_of_not_ge hp')

end

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``multiWarden_kl_no_sequence).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "multiWarden_kl_no_sequence depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
