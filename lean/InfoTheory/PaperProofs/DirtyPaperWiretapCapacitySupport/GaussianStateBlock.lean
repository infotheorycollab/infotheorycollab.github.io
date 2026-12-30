import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ScalarPhysical
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianAffineRows
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianLikelihoodRows

/-! Identification of the Gaussian auxiliary and state block experiment. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.ComparisonLaw

/-- Generating the auxiliary and drawing the conditional state via
independent Gaussian innovations gives the physical joint law. -/
theorem auxiliary_state_block (n : ℕ) {r : ℝ} (hr : 0 < r) (k ℓ : ℝ) :
    let u := r + (k-ℓ)^2
    let d := (k-ℓ) / u
    let v := (r/u).toNNReal
    (Measure.pi fun _ : Fin n => law).map
      (fun z => ((fun i => U k r ℓ (z i)), fun i => G (z i))) =
    (Measure.pi fun _ : Fin n => gaussianReal 0 u.toNNReal) ⊗ₘ gaussianAffineRows d v := by
  intro u d v
  let R := fun z => G z - d * U k r ℓ z
  let F := fun z => (U k r ℓ z, R z)
  have hu : Measurable (U k r ℓ) := by unfold U T G; fun_prop
  have hg : Measurable G := by unfold G; fun_prop
  have hr' : Measurable R := hg.sub (hu.const_mul d)
  have hf : Measurable F := hu.prodMk hr'
  obtain ⟨hI, hnoise⟩ := auxiliary_state_innovation hr k ℓ
  have hpair : law.map F = (gaussianReal 0 u.toNNReal).prod (gaussianReal 0 v) := by
    rw [show law.map F = (law.map (U k r ℓ)).prod (law.map R) from
      hI.map_prod_eq_prod_map_map hu.aemeasurable hr'.aemeasurable,
      auxiliary_gaussian hr.le, show law.map R = gaussianReal 0 v from hnoise]
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => gaussianReal 0 u.toNNReal) (fun _ => gaussianReal 0 v)
  let shift := fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.1, d • p.1 + p.2)
  have hshift : Measurable shift := by unfold shift; fun_prop
  have hF : Measurable (fun z : Fin n → Space => fun i => F (z i)) :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  have harray : (Measure.pi fun _ : Fin n => law).map (fun z i => F (z i)) =
      Measure.pi (fun _ : Fin n => (gaussianReal 0 u.toNNReal).prod (gaussianReal 0 v)) := by
    rw [Measure.pi_map_pi (f := fun _ : Fin n => F) (fun _ => hf.aemeasurable)]
    simp only [hpair]
  calc
    _ = (((Measure.pi fun _ : Fin n => law).map (fun z i => F (z i))).map e).map shift := by
      rw [Measure.map_map hshift e.measurable, Measure.map_map (hshift.comp e.measurable) hF]
      congr 1
      funext z
      change ((fun i => U k r ℓ (z i)), fun i => G (z i)) =
        ((fun i => U k r ℓ (z i)), fun i => d * U k r ℓ (z i) + R (z i))
      apply Prod.ext
      · rfl
      · funext i
        dsimp [R]
        ring
    _ = _ := by
      rw [harray, show (Measure.pi (fun _ : Fin n =>
        (gaussianReal 0 u.toNNReal).prod (gaussianReal 0 v))).map e = _ from he.map_eq,
        gaussianAffineRows_joint]

theorem auxiliary_state_likelihood {n : ℕ} {r : ℝ} (hr : 0 < r) (k ℓ : ℝ)
    (x : Fin n → ℝ) :
    let u := r + (k-ℓ)^2
    let a := Real.sqrt u
    let ρ := (k-ℓ)/a
    let c := Real.sqrt (r/u)
    (books (normalSD 1) n).withDensity
      (fun g => ENNReal.ofReal (Real.exp (blockLog (gaussianIota a 1 ρ c) (g,x)))) =
      gaussianAffineRows ((k-ℓ)/u) (r/u).toNNReal x := by
  intro u a ρ c
  have hu : 0 < u := by unfold u; positivity
  have ha : 0 < a := Real.sqrt_pos.mpr hu
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hr hu)
  rw [gaussian_block_likelihood (a := a) (ρ := ρ) one_pos hc x, gaussianAffineRows_apply]
  congr 1
  funext i
  have hm : 1*(ρ*(x i/a)) = (k-ℓ)/u * x i := by
    calc
      _ = ((k-ℓ)*x i)/a^2 := by unfold ρ; field_simp [ha.ne']
      _ = _ := by rw [show a^2 = u from Real.sq_sqrt hu.le]; ring
  rw [hm, one_mul, show c^2 = r/u from Real.sq_sqrt (div_pos hr hu).le]

open Lean in
run_cmd do
  for result in #[``auxiliary_state_block, ``auxiliary_state_likelihood] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.ComparisonLaw
