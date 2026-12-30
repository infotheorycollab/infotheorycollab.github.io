import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianReceiverRows
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianLikelihoodMean

/-! The actual receiver likelihood in the scalar Gaussian comparison coordinates. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.ComparisonLaw

/-- The conditional receiver law, the Gaussian normalization identity,
and the mean of the transmitted log likelihood for either receiver. -/
theorem receiver_block_likelihood {n : ℕ} {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (k ℓ : ℝ) (x : Fin n → ℝ) :
    let u := r+(k-ℓ)^2
    let d := Real.sqrt t * (1+ℓ*(k-ℓ)/u)
    let v := 1+t*(ℓ^2*r/u)
    let w := 1+t*(r+k^2)
    let a := Real.sqrt u
    let b := Real.sqrt w
    let ρ := d*a/b
    let c := Real.sqrt v/b
    (0 < a ∧ 0 < b ∧ 0 < c ∧ c^2 = 1-ρ^2) ∧
    ((gaussianAffineRows ((k-ℓ)/u) (r/u).toNNReal x).prod
      (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map
        (fun z i => Real.sqrt t * (x i+ℓ*z.1 i) + z.2 i) =
    (books (normalSD b) n).withDensity
      (fun y => ENNReal.ofReal (Real.exp (blockLog (gaussianIota a b ρ c) (y,x)))) ∧
    (∫ p, gaussianIota a b ρ c p * Real.exp (gaussianIota a b ρ c p)
      ∂(normalSD b).prod (normalSD a)) = Real.log w/2 - Real.log v/2 := by
  intro u d v w a b ρ c
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hw : 0 < w := by unfold w; positivity
  have ha : 0 < a := Real.sqrt_pos.mpr hu
  have hb : 0 < b := Real.sqrt_pos.mpr hw
  have hc : 0 < c := div_pos (Real.sqrt_pos.mpr hv) hb
  have hs : w = v + d^2*u := by
    unfold w v d
    rw [mul_pow, Real.sq_sqrt ht]
    field_simp [hu.ne']
    unfold u
    ring
  have hn : c^2 = 1-ρ^2 := by
    unfold c ρ
    rw [div_pow, div_pow, mul_pow, show a^2 = u from Real.sq_sqrt hu.le,
      show b^2 = w from Real.sq_sqrt hw.le, Real.sq_sqrt hv.le]
    field_simp [hw.ne']
    linarith
  refine ⟨⟨ha,hb,hc,hn⟩, ?_, ?_⟩
  · rw [gaussianAffineRows_likelihood hu hw hv (d := d)]
    have h := gaussianAffineRows_noisy ((k-ℓ)/u) (Real.sqrt t) (Real.sqrt t*ℓ)
      (r/u).toNNReal x
    have hd : Real.sqrt t + Real.sqrt t*ℓ*((k-ℓ)/u) = d := by unfold d; ring
    have hV : ((Real.sqrt t*ℓ)^2).toNNReal * (r/u).toNNReal + 1 = v.toNNReal := by
      apply NNReal.eq
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one,
        Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (div_nonneg hr.le hu.le),
        Real.coe_toNNReal _ hv.le]
      rw [mul_pow, Real.sq_sqrt ht]
      unfold v
      ring
    rw [hd, hV] at h
    convert h using 2
    funext z i
    ring
  · rw [gaussian_likelihood_mean ha hb hc hn]
    unfold c b
    rw [Real.log_div (Real.sqrt_ne_zero'.mpr hv) (Real.sqrt_ne_zero'.mpr hw),
      Real.log_sqrt hv.le, Real.log_sqrt hw.le]
    ring

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``receiver_block_likelihood
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "receiver_block_likelihood depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.ComparisonLaw
