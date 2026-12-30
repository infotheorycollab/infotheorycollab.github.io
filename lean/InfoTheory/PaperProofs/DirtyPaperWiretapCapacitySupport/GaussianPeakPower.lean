import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BlockMoments
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ScalarPhysical
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.GaussianEnergy

/-! The physical Gaussian signaling law and its peak-power outage. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

namespace ComparisonLaw

/-- The transmitted signal is the total signal minus the physical state. -/
def input (Q k r : ℝ) (z : Space) : ℝ := T k r z - Real.sqrt Q * G z

theorem input_affine_aux (Q k r ℓ : ℝ) (z : Space) :
    input Q k r z = U k r ℓ z + (ℓ - Real.sqrt Q) * G z := by
  unfold input U
  ring

theorem input_gaussian {Q k r : ℝ} (hr : 0 ≤ r) :
    law.map (input Q k r) = gaussianReal 0 (((k - Real.sqrt Q)^2 + r).toNNReal) := by
  have he : input Q k r = form ![k - Real.sqrt Q, Real.sqrt r, 0] := by
    funext z
    rw [form_apply, Fin.sum_univ_three]
    change (k * z 0 + Real.sqrt r * z 1) - Real.sqrt Q * z 0 =
      (k - Real.sqrt Q) * z 0 + Real.sqrt r * z 1 + 0 * z 2
    ring
  rw [he]
  apply form_map
  rw [Fin.sum_univ_three]
  change (k - Real.sqrt Q) * (k - Real.sqrt Q) + Real.sqrt r * Real.sqrt r + 0 * 0 =
    (k - Real.sqrt Q)^2 + r
  nlinarith only [Real.sq_sqrt hr]

end ComparisonLaw

open SparsePcaHerglotzQueryBounds RdpFisherWassersteinLaw

namespace ComparisonLaw

/-- Transmitting the scalar Gaussian profile independently in each use
gives precisely the block Gaussian law with the profile's input variance. -/
theorem input_block_gaussian (n : ℕ) {P Q : ℝ} {p : ℝ × ℝ}
    (hQ : 0 ≤ Q) (hp : p ∈ feasible P Q) :
    (Measure.pi (fun _ : Fin n => law)).map
      (fun z i => input Q p.2 (residual p) (z i)) =
        heatNoise n (p.1 + Q - 2 * p.2 * Real.sqrt Q) := by
  have hm : Measurable (input Q p.2 (residual p)) := by unfold input T G; fun_prop
  rw [Measure.pi_map_pi (X := fun _ : Fin n => Space) (Y := fun _ => ℝ)
    (fun _ => hm.aemeasurable)]
  unfold heatNoise
  congr 1
  funext i
  rw [input_gaussian (residual_nonneg hp)]
  have he : (p.2 - Real.sqrt Q)^2 + residual p = p.1 + Q - 2 * p.2 * Real.sqrt Q := by
    unfold residual
    nlinarith only [Real.sq_sqrt hQ]
  rw [he]

end ComparisonLaw

/-- An iid Gaussian signal whose variance is strictly below the power
constraint has exponentially small peak-power outage. -/
theorem gaussian_peak_outage {P u : ℝ} (hu : 0 < u) (hPu : u < P) :
    ∃ β > 0, ∀ n : ℕ, (heatNoise n u).real {x | (n : ℝ)*P < ∑ i, (x i)^2} ≤
      Real.exp (-(n : ℝ)*β) := by
  let δ := P / u - 1
  have hδ : 0 < δ := sub_pos.mpr ((one_lt_div hu).2 hPu)
  let β := δ^2 / (4 * (1+δ))
  have hβ : 0 < β := div_pos (sq_pos_of_pos hδ) (by positivity)
  refine ⟨β, hβ, fun n => ?_⟩
  let scale := fun x : Fin n → ℝ => fun i => Real.sqrt u * x i
  have hscale : Measurable scale := by unfold scale; fun_prop
  have hmap : (gaussianRows n).map scale = heatNoise n u := by
    have h := scale_noise (Q := 1) n zero_lt_one (Real.sqrt u)
    rw [Real.sq_sqrt hu.le, mul_one] at h
    simpa only [gaussianRows, heatNoise, Real.toNNReal_one] using h
  have hpow : Measurable (rowEnergy (n := n)) := by unfold rowEnergy; fun_prop
  change ((heatNoise n u) {x | (n : ℝ)*P < rowEnergy x}).toReal ≤ _
  rw [← hmap, Measure.map_apply hscale (measurableSet_lt measurable_const hpow)]
  have hsub : scale ⁻¹' {x | (n : ℝ)*P < rowEnergy x} ⊆
      {x | (n : ℝ)*(1+δ) ≤ rowEnergy x} := by
    intro x hx
    change (n : ℝ)*P < rowEnergy (scale x) at hx
    change (n : ℝ)*(1+δ) ≤ rowEnergy x
    have hpow' : rowEnergy (scale x) = u * rowEnergy x := by
      unfold scale rowEnergy
      simp only [mul_pow, Real.sq_sqrt hu.le, Finset.mul_sum]
    rw [hpow'] at hx
    have hratio : 1 + δ = P / u := by unfold δ; ring
    rw [hratio, ← mul_div_assoc, div_le_iff₀ hu, mul_comm _ u]
    exact hx.le
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
    ((gaussianRows_energy_upper n hδ).trans_eq (congrArg Real.exp (by unfold β; ring)))

end

open Lean in
run_cmd do
  for decl in #[``ComparisonLaw.input_affine_aux, ``ComparisonLaw.input_gaussian,
      ``ComparisonLaw.input_block_gaussian,
      ``gaussian_peak_outage] do
    let extra := (← Lean.collectAxioms decl).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
