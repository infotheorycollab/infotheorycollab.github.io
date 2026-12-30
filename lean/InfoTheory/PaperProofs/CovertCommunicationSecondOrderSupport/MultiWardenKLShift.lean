import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenKLConcentration
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenDeconvolution

/-! Theorem 1, Step 3, Case A. Full vector concentration along every
diverging sequence of blocklengths under the hypothesized message floor.
This route uses the tilted product instead of the average marginal. -/

open InfoTheory InfoTheory.Bridge Real Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe u
variable {Y : Type u} [Fintype Y] {I Z : Type*} [Fintype I] [DecidableEq I]
  [Fintype Z] [DecidableEq Z]

private theorem shiftError_vanish (A B s : ℝ) :
    Tendsto (fun n : ℕ => A / (n:ℝ)^(1/4:ℝ) + 2*s^2 / ((n:ℝ)+1)^2 + B/√(n:ℝ))
      atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp h
  have hp : Tendsto (fun n : ℕ => ((n:ℝ)+1)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ (0:ℕ))).comp (tendsto_atTop_add_const_right _ 1 h)
  have hs : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp h
  simpa only [add_zero] using (((tendsto_const_nhds (x := A)).div_atTop ht).add
    ((tendsto_const_nhds (x := 2*s^2)).div_atTop hp)).add
      ((tendsto_const_nhds (x := B)).div_atTop hs)

theorem multiWarden_kl_shift [Nonempty I] (P : Option I → ProbDist Y) (Q : Option I → ProbDist Z)
    (hP : ∀ y, 0 < (P none).pmf y) (hQ : ∀ z, 0 < (Q none).pmf z)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) {C : ℝ} (hc : 0 < C)
    (hBE : PetrovIndependentRows.{u} C)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
    (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
    (hI : ∀ t g : H, multiWardenCov (Q none) (multiWardenEval (Q none)) t g = ⟪t,g⟫_ℝ)
    (g : H) (hg : ‖g‖ = 1)
    {c L : ℝ} (hpos : 0 < c) (hL : 0 < L) (D : ℝ)
    (hgeom : ProjectionGeometry u (fun i => klNats (P (some i)) (P none)))
    (hsup : ∀ b : I → ℝ, (∀ i, 0 ≤ b i) →
      c * objective (fun i => trueRowMean (P none) (P (some i))) b ≤ ⟪g,mix u b⟫_ℝ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {M K : ℕ → ℕ} [∀ j, NeZero (M j)] [∀ j, NeZero (K j)]
    (enc : ∀ j, Fin (K j) → Fin (M j) → Fin (n j) → Option I)
    (dec : ∀ j, Fin (K j) → (Fin (n j) → Y) → Fin (M j))
    (herr : ∀ᶠ j in atTop, ∀ k m, (∑ y, if dec j k y ≠ m then
      (trueWordLaw (P ∘ enc j k m)).pmf y else 0) ≤ ε)
    (hM : ∀ᶠ j in atTop, L * √(n j:ℝ) + D * (n j:ℝ)^(1/4:ℝ) ≤ log (M j))
    (hkl : ∀ᶠ j in atTop, klNats (multiWardenMixture Q (Function.uncurry (enc j)))
      (iidDist (Q none) (n j)) ≤ (c*L)^2/2) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun j =>
      let W : ProbDist (Fin (K j) × Fin (M j)) := ProbDist.uniform
      ∑ p, if η ≤ ‖multiWardenShift u (enc j p.1 p.2) - (c*L) • g‖ then W.pmf p else 0)
      atTop (𝓝 0) := by
  let s := c*L
  have hs : 0 < s := mul_pos hpos hL
  let J := fun j => Fin (K j) × Fin (M j)
  let W := fun j => (ProbDist.uniform : ProbDist (J j))
  let X := fun j => Function.uncurry (enc j)
  let R := fun j => multiWardenMixture Q (X j)
  let T := fun j => iidDist (multiWardenTilt (Q none)
    (multiWardenTiltScore (Q none) g s (n j))) (n j)
  have hcov : multiWardenCov (Q none) (multiWardenEval (Q none)) g g = 1 := by
    rw [hI g g,real_inner_self_eq_norm_sq,hg,one_pow]
  obtain ⟨A,B,_,_,hb⟩ :=
    multiWarden_kl_concentration P Q hP hQ he he' hc hBE H u hu g hcov hpos hL D hsup
  have hr : Tendsto (fun j => klNats (R j) (T j)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((shiftError_vanish A B s).comp hn) ?_ ?_
    · filter_upwards [hn.eventually hb,herr,hM,hkl] with j h1 h2 h3 h4
      exact (h1 (M j) (K j) (enc j) (dec j) h2 h3 h4).1
    filter_upwards [hn.eventually hb,herr,hM,hkl] with j h1 h2 h3 h4
    refine le_trans (le_add_of_nonneg_left ?_) (h1 (M j) (K j) (enc j) (dec j) h2 h3 h4).2
    exact mul_nonneg hs.le (Finset.sum_nonneg fun p _ =>
      mul_nonneg ((W j).nonneg p) (abs_nonneg _))
  exact multiWarden_cf_dirac W (fun j p => multiWardenShift u (X j p)) (s • g)
    (multiWarden_shift_cf Q hQ H u hu hI _ hgeom hs g hn X hkl hr) hη

end

open Lean in
run_cmd do
  for decl in [``shiftError_vanish, ``multiWarden_kl_shift] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
