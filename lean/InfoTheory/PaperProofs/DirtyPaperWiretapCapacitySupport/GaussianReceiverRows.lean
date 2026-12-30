import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianAffineRows
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianLikelihoodRows

/-! A physical noisy observation of an affine Gaussian state draw. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

private theorem gaussian_receiver_row (x d p q : ℝ) (v : ℝ≥0) :
    ((gaussianReal (d*x) v).prod (gaussianReal 0 1)).map
      (fun z : ℝ × ℝ => p*x + q*z.1 + z.2) =
    gaussianReal ((p+q*d)*x) ((q^2).toNNReal*v+1) := by
  let μ := gaussianReal (d*x) v
  let ν := gaussianReal 0 1
  let f := fun z : ℝ × ℝ => p*x + q*z.1
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ (μ.prod ν) :=
    ⟨measurable_fst.aemeasurable, by simp⟩
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) ν (μ.prod ν) :=
    ⟨measurable_snd.aemeasurable, by simp⟩
  have hfLaw : HasLaw f (gaussianReal (p*x + q*(d*x)) ((q^2).toNNReal*v)) (μ.prod ν) := by
    rw [add_comm (p*x), show (q^2).toNNReal = (⟨q^2, sq_nonneg q⟩ : ℝ≥0) from
      NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))]
    exact gaussianReal_const_add (gaussianReal_const_mul hfst q) (p*x)
  have hi : IndepFun f Prod.snd (μ.prod ν) :=
    indepFun_prod (show Measurable (fun z : ℝ => p*x + q*z) by fun_prop) measurable_id
  have h := gaussianReal_add_gaussianReal_of_indepFun hi hfLaw hsnd
  rw [add_zero, show p*x + q*(d*x) = (p+q*d)*x by ring] at h
  exact h

/-- Drawing the state conditionally on the selected word and adding
independent standard Gaussian noise gives the affine receiver kernel. -/
theorem gaussianAffineRows_noisy {n : ℕ} (d p q : ℝ) (v : ℝ≥0) (x : Fin n → ℝ) :
    ((gaussianAffineRows d v x).prod
      (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map
      (fun z i => p*x i + q*z.1 i + z.2 i) =
    gaussianAffineRows (p+q*d) ((q^2).toNNReal*v+1) x := by
  rw [gaussianAffineRows_apply, gaussianAffineRows_apply]
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  let μ := fun i : Fin n => gaussianReal (d*x i) v
  let ν := fun _ : Fin n => gaussianReal 0 1
  let f := fun i (z : ℝ × ℝ) => p*x i + q*z.1 + z.2
  have he := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) μ ν).map_eq
  have hf (i : Fin n) : Measurable (f i) := by unfold f; fun_prop
  have hmap : Measurable (fun (z : (Fin n → ℝ) × (Fin n → ℝ)) i =>
      p*x i + q*z.1 i + z.2 i) := by fun_prop
  change ((Measure.pi μ).prod (Measure.pi ν)).map _ = _
  rw [← he, Measure.map_map hmap e.measurable]
  change (Measure.pi fun i => (μ i).prod (ν i)).map (fun z i => f i (z i)) = _
  rw [Measure.pi_map_pi (f := f) (fun i => (hf i).aemeasurable)]
  congr 1
  funext i
  exact gaussian_receiver_row (x i) d p q v

/-- Normalizing the Gaussian pair gives the decoder's likelihood for the
same physical compound state and noise kernel. -/
theorem gaussianAffineRows_likelihood {n : ℕ} {u w v : ℝ} {d : ℝ}
    (hu : 0 < u) (hw : 0 < w) (hv : 0 < v) (x : Fin n → ℝ) :
    let a := Real.sqrt u
    let b := Real.sqrt w
    let ρ := d*a/b
    let c := Real.sqrt v/b
    (books (normalSD b) n).withDensity
      (fun y => ENNReal.ofReal (Real.exp (blockLog (gaussianIota a b ρ c) (y,x)))) =
    gaussianAffineRows d v.toNNReal x := by
  intro a b ρ c
  have ha : 0 < a := Real.sqrt_pos.mpr hu
  have hb : 0 < b := Real.sqrt_pos.mpr hw
  have hc : 0 < c := div_pos (Real.sqrt_pos.mpr hv) hb
  rw [gaussian_block_likelihood (a := a) (ρ := ρ) hb hc x, gaussianAffineRows_apply]
  congr 1
  funext i
  have hm : b*(ρ*(x i/a)) = d*x i := by unfold ρ; field_simp
  have hd : b*c = Real.sqrt v := by unfold c; field_simp
  rw [hm, hd, Real.sq_sqrt hv.le]

open Lean in
run_cmd do
  for result in #[``gaussianAffineRows_noisy, ``gaussianAffineRows_likelihood] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
