import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerTimeFlatten
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

theorem sigmaPiCurry_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : ι → Type*) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (Measure.pi (fun _ : (Σ i, κ i) => ν)).map (fun x i j => x ⟨i,j⟩) =
      Measure.pi (fun i : ι => Measure.pi (fun _ : κ i => ν)) := by
  let c := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ)
  have hinv : (Measure.pi (fun i : ι => Measure.pi (fun _ : κ i => ν))).map c.symm =
      Measure.pi (fun _ : (Σ i, κ i) => ν) := by
    symm
    apply Measure.pi_eq
    intro A hA
    rw [Measure.map_apply c.symm.measurable (MeasurableSet.univ_pi hA)]
    have hp : c.symm ⁻¹' Set.univ.pi A = Set.univ.pi (fun i : ι => Set.univ.pi (fun j : κ i => A ⟨i,j⟩)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h i j
        exact h ⟨i,j⟩
      · intro h ij
        exact h ij.1 ij.2
    rw [hp,Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_sigma]
  have hh := congrArg (fun μ => μ.map c) hinv
  rw [Measure.map_map c.measurable c.symm.measurable, c.self_comp_symm, Measure.map_id] at hh
  exact hh.symm

theorem layerTimeFlattenEquiv_gaussian (width : ℕ → ℕ) (time L : ℕ) (v : ℝ≥0) :
    (vectorGaussian (0 : Fin (Fintype.card (layerTimeIndex width time L)) → ℝ) v).map
      (layerTimeFlattenEquiv width time L) =
    Measure.pi (fun a : Fin L => Measure.pi (fun _ : Fin time =>
      vectorGaussian (0 : Fin (width a.val) → ℝ) v)) := by
  let I := layerTimeIndex width time L
  let e := Fintype.equivFin I
  let ν := gaussianReal 0 v
  have hpi : (Measure.pi (fun _ : Fin (Fintype.card I) => ν)).map (fun x i => x (e i)) =
      Measure.pi (fun _ : I => ν) := by
    have h := Measure.pi_map_piCongrLeft e.symm (fun _ : I => ν)
    convert h using 1
    congr 1
    funext x p
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hout := sigmaPiCurry_map (fun a : Fin L => Σ _t : Fin time, Fin (width a.val)) ν
  have hin (a : Fin L) := sigmaPiCurry_map (fun _t : Fin time => Fin (width a.val)) ν
  have hm : Measurable (fun (x : ∀ a : Fin L, (Σ _t : Fin time, Fin (width a.val)) → ℝ) a t i => x a ⟨t,i⟩) := by fun_prop
  let F (a : Fin L) (x : (Σ _t : Fin time, Fin (width a.val)) → ℝ) t i := x ⟨t,i⟩
  have hF (a : Fin L) : Measurable (F a) := by unfold F; fun_prop
  haveI (a : Fin L) : SigmaFinite ((Measure.pi (fun _ : (Σ _t : Fin time, Fin (width a.val)) => ν)).map (F a)) := by
    change SigmaFinite ((Measure.pi (fun _ : (Σ _t : Fin time, Fin (width a.val)) => ν)).map (fun x t i => x ⟨t,i⟩))
    rw [hin a]
    infer_instance
  have hinmap := Measure.pi_map_pi (μ := fun a : Fin L => Measure.pi (fun _ : (Σ _t : Fin time, Fin (width a.val)) => ν)) (fun a => (hF a).aemeasurable)
  have hcompose : (Measure.pi (fun _ : Fin (Fintype.card I) => ν)).map (layerTimeFlattenEquiv width time L) =
      (((Measure.pi (fun _ : Fin (Fintype.card I) => ν)).map (fun x (i : I) => x (e i))).map
        (fun x a j => x ⟨a,j⟩)).map (fun x a t i => x a ⟨t,i⟩) := by
    rw [Measure.map_map hm (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  change (Measure.pi (fun _ : Fin (Fintype.card I) => ν)).map _ = _
  simp_rw [vectorGaussian]
  rw [hcompose,hpi,hout]
  change (Measure.pi (fun a : Fin L => Measure.pi (fun _ : (Σ _t : Fin time, Fin (width a.val)) => ν))).map (fun x a => F a (x a)) = _
  rw [hinmap]
  congr 1
  funext a
  exact hin a

open Lean in
run_cmd do
  for decl in #[``sigmaPiCurry_map, ``layerTimeFlattenEquiv_gaussian] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
