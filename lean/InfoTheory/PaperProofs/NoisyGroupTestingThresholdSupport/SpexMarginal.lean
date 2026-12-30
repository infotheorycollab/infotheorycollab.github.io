import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedObservation

/-! Moment factorization for a score reading one distinct test per layer. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical

variable {n T D : ℕ}

theorem marginal_product (p : ℝ) (pool : Fin T → Finset (Fin n))
    (S : Finset (Fin n)) {f : Fin D → Fin T} (hf : Function.Injective f)
    (w : Fin D → Bool → ℝ) :
    (∑ b : Fin T → Bool, (∏ r, noisyRowMass p (pool r) S (b r)) *
      ∏ j, w j (b (f j))) = ∏ j, ∑ y, noisyRowMass p (pool (f j)) S y * w j y := by
  let v (r : Fin T) (y : Bool) := if h : ∃ j, f j = r then w h.choose y else 1
  have hv (j) (y) : v (f j) y = w j y := by
    have he : ∃ k, f k = f j := ⟨j,rfl⟩
    unfold v
    rw [dif_pos he, hf he.choose_spec]
  have hz (r) (hr : r ∉ univ.image f) (y) : v r y = 1 := by
    have he : ¬ ∃ j, f j = r := by simpa using hr
    simp [v,he]
  have hw (b : Fin T → Bool) :
      (∏ j, w j (b (f j))) = ∏ r, v r (b r) := by
    calc
      _ = ∏ r ∈ univ.image f, v r (b r) := by rw [prod_image hf.injOn]; simp [hv]
      _ = _ := prod_subset (subset_univ _) (fun r _ hr => hz r hr _)
  simp_rw [hw,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun r y => noisyRowMass p (pool r) S y * v r y)]
  symm
  calc
    _ = ∏ r ∈ univ.image f, ∑ y, noisyRowMass p (pool r) S y * v r y := by
      rw [prod_image hf.injOn]
      simp [hv]
    _ = _ := by
      apply prod_subset (subset_univ _)
      intro r _ hr
      by_cases h : (pool r ∩ S).Nonempty <;> simp [Fintype.sum_bool,hz r hr,noisyRowMass,h]

theorem marginal_moment (p : ℝ) (pool : Fin T → Finset (Fin n))
    (S : Finset (Fin n)) {f : Fin D → Fin T} (hf : Function.Injective f)
    (w : Fin D → Bool → ℝ) :
    (∑ b : Fin T → Bool, (∏ r, noisyRowMass p (pool r) S (b r)) *
      Real.exp (∑ j, w j (b (f j)))) =
      ∏ j, ∑ y, noisyRowMass p (pool (f j)) S y * Real.exp (w j y) := by
  simp_rw [Real.exp_sum]
  exact marginal_product p pool S hf (fun j y => Real.exp (w j y))

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``marginal_moment
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
