import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenLevy

/-! Theorem 1, Step 3. From the geometric separation of active directions
to uniform weak convergence on bounded balls of conditional means. -/

open InfoTheory Finset Real Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z] {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def multiWardenShift (u : I → E) (x : Fin n → Option I) : E :=
  (√(n:ℝ))⁻¹ • mix u (fun i => ((univ.filter fun j => x j = some i).card:ℝ))

theorem multiWarden_active_count (x : Fin n → Option I) :
    ((univ.filter fun j => (x j).isSome).card:ℝ) =
      ∑ i : I, ((univ.filter fun j => x j = some i).card:ℝ) := by
  let f := fun a : Option I => if a.isSome then (1:ℝ) else 0
  have h := sum_fiberwise' univ x f
  rw [Fintype.sum_option] at h
  have ht : (∑ i, f (x i)) = ((univ.filter fun i => (x i).isSome).card:ℝ) := by
    unfold f
    rw [← sum_filter]
    simp
  rw [ht] at h
  simpa [f] using h.symm

/-- The same separator bounds the active weight on every ball and at
every positive blocklength. -/
theorem multiWardenShift_weight (u : I → E) (d : I → ℝ) (hgeom : ProjectionGeometry u d) :
    ∃ (h : E) (a : ℝ), 0 < a ∧ (∀ i, a ≤ ⟪h,u i⟫_ℝ) ∧
      ∀ n : ℕ, 0 < n → ∀ x : Fin n → Option I,
      ((univ.filter fun j => (x j).isSome).card:ℝ) ≤
        ‖h‖ / a * ‖multiWardenShift u x‖ * √(n:ℝ) := by
  obtain ⟨h,a,ha,hi,hsep⟩ := hgeom.1
  refine ⟨h,a,ha,hi,?_⟩
  intro n hn x
  let m := fun i => ((univ.filter fun j => x j = some i).card:ℝ)
  have hm (i) : 0 ≤ m i := Nat.cast_nonneg _
  have hb := (hsep m hm).1.trans (hsep m hm).2
  have hab (i) := abs_of_nonneg (hm i)
  simp only [hab] at hb
  have hs : 0 < √(n:ℝ) := by positivity
  rw [multiWarden_active_count]
  change (∑ i, m i) ≤ ‖h‖ / a * ‖(√(n:ℝ))⁻¹ • mix u m‖ * √(n:ℝ)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  calc
    _ ≤ ‖h‖ * ‖mix u m‖ / a := (le_div_iff₀ ha).mpr (by rwa [mul_comm])
    _ = _ := by field_simp

/-- Exact identification of the shift with the mean in the physical
Euclidean coordinates. -/
theorem multiWardenShift_mean (P : Option I → ProbDist Z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
    (hu : ∀ i, multiWardenU (P none) (P (some i)) = (u i : EuclideanSpace ℝ Z))
    (hn : 0 < n) (x : Fin n → Option I) :
    (∑ y, (trueWordLaw (P ∘ x)).pmf y • multiWardenScore (multiWardenEval (P none)) y) =
      ((multiWardenShift u x : H) : EuclideanSpace ℝ Z) := by
  obtain ⟨_,_,hm⟩ := multiWarden_moments P
  refine (hm n hn x).1.trans ?_
  change _ = H.subtype (multiWardenShift u x)
  unfold multiWardenShift
  rw [map_smul]
  congr 1
  let m := fun i => ((univ.filter fun j => x j = some i).card:ℝ)
  change (∑ i, m i • multiWardenU (P none) (P (some i))) = H.subtype (∑ i, m i • u i)
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,hu] <;> rfl

/-- The conditional law is centered at the shift by multiWardenShift_mean.
Each weak neighborhood has a common threshold on the entire shift ball. -/
theorem multiWarden_weak_ball (P : Option I → ProbDist Z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (hG : ∀ z, multiWardenEval (P none) z ∈ H)
    (hI : ∀ t : H, multiWardenCov (P none) (multiWardenEval (P none)) t t = ‖t‖^2)
    (u : I → H) (d : I → ℝ) (hgeom : ProjectionGeometry u d)
    (hu : ∀ i, multiWardenU (P none) (P (some i)) = (u i : EuclideanSpace ℝ Z))
    (K : ℝ) (hK : 0 ≤ K) {U : Set (ProbabilityMeasure H)}
    (hU : U ∈ 𝓝 (multiWardenGaussianLaw H)) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → Option I, ‖multiWardenShift u x‖ ≤ K →
      (∑ y, (trueWordLaw (P ∘ x)).pmf y • multiWardenScore (multiWardenEval (P none)) y) =
        ((multiWardenShift u x : H) : EuclideanSpace ℝ Z) ∧
      multiWardenConditionalLaw P H hG x ∈ U := by
  obtain ⟨h,a,ha,_,hw⟩ := multiWardenShift_weight u d hgeom
  have hc := div_nonneg (norm_nonneg h) ha.le
  filter_upwards [eventually_gt_atTop (0:ℕ),
    multiWarden_weak_uniform P H hG hI (‖h‖ / a * K) (mul_nonneg hc hK) hU] with n hn ht
  intro x hx
  refine ⟨multiWardenShift_mean P H u hu hn x,ht x ((hw n hn x).trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hc) (Real.sqrt_nonneg _)

end

open Lean in
run_cmd do
  for decl in [``multiWarden_active_count, ``multiWardenShift_weight,
      ``multiWardenShift_mean, ``multiWarden_weak_ball] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
