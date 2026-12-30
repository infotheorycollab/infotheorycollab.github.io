import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerTupleGaussianReference
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

theorem sigmaRealCurry_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : ι → Type*) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] :
    (volume : Measure ((Σ i, κ i) → ℝ)).map (fun x i j => x ⟨i,j⟩) =
      Measure.pi (fun i : ι => (volume : Measure (κ i → ℝ))) := by
  let c := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ)
  have hinv : (Measure.pi (fun i : ι => Measure.pi (fun _ : κ i => (volume : Measure ℝ)))).map c.symm =
      Measure.pi (fun _ : (Σ i, κ i) => (volume : Measure ℝ)) := by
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
  rw [volume_pi]
  simp_rw [volume_pi]
  exact hh.symm

abbrev layerTimeIndex (width : ℕ → ℕ) (time L : ℕ) :=
  Σ a : Fin L, Σ _t : Fin time, Fin (width a.val)

def layerTimeFlattenEquiv (width : ℕ → ℕ) (time L : ℕ) :
    (Fin (Fintype.card (layerTimeIndex width time L)) → ℝ) ≃ᵐ
      (∀ a : Fin L, Fin time → Fin (width a.val) → ℝ) where
  toFun x a t i := x ((Fintype.equivFin (layerTimeIndex width time L)) ⟨a,t,i⟩)
  invFun y k := let p := (Fintype.equivFin (layerTimeIndex width time L)).symm k
    y p.1 p.2.1 p.2.2
  left_inv x := by funext k; simp
  right_inv y := by
    funext a t i
    dsimp only
    rw [Equiv.symm_apply_apply]
  measurable_toFun := by
    change Measurable (fun (x : Fin (Fintype.card (layerTimeIndex width time L)) → ℝ) a t i => x ((Fintype.equivFin (layerTimeIndex width time L)) ⟨a,t,i⟩))
    fun_prop
  measurable_invFun := by
    change Measurable (fun (y : ∀ a : Fin L, Fin time → Fin (width a.val) → ℝ) k => let p := (Fintype.equivFin (layerTimeIndex width time L)).symm k; y p.1 p.2.1 p.2.2)
    fun_prop

theorem layerTimeFlattenEquiv_add (width : ℕ → ℕ) (time L : ℕ)
    (x y : ∀ a : Fin L, Fin time → Fin (width a.val) → ℝ) :
    (layerTimeFlattenEquiv width time L).symm (x+y) =
      (layerTimeFlattenEquiv width time L).symm x + (layerTimeFlattenEquiv width time L).symm y := by
  funext k
  rfl

theorem layerTimeFlattenEquiv_volume (width : ℕ → ℕ) (time L : ℕ) :
    (volume : Measure (Fin (Fintype.card (layerTimeIndex width time L)) → ℝ)).map
      (layerTimeFlattenEquiv width time L) =
    Measure.pi (fun a : Fin L => Measure.pi (fun _ : Fin time =>
      (volume : Measure (Fin (width a.val) → ℝ)))) := by
  let I := layerTimeIndex width time L
  let e := Fintype.equivFin I
  have hpi : (volume : Measure (Fin (Fintype.card I) → ℝ)).map (fun x i => x (e i)) =
      (volume : Measure (I → ℝ)) := by
    rw [volume_pi, volume_pi]
    have h := Measure.pi_map_piCongrLeft e.symm (fun _ : I => (volume : Measure ℝ))
    convert h using 1
    congr 1
    funext x p
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hout := sigmaRealCurry_volume (fun a : Fin L => Σ _t : Fin time, Fin (width a.val))
  have hin (a : Fin L) := sigmaRealCurry_volume (fun _t : Fin time => Fin (width a.val))
  have hm : Measurable (fun (x : ∀ a : Fin L, (Σ _t : Fin time, Fin (width a.val)) → ℝ) a t i => x a ⟨t,i⟩) := by fun_prop
  let F (a : Fin L) (x : (Σ _t : Fin time, Fin (width a.val)) → ℝ) t i := x ⟨t,i⟩
  have hF (a : Fin L) : Measurable (F a) := by unfold F; fun_prop
  haveI (a : Fin L) : SigmaFinite ((volume : Measure ((Σ _t : Fin time, Fin (width a.val)) → ℝ)).map (F a)) := by
    change SigmaFinite ((volume : Measure ((Σ _t : Fin time, Fin (width a.val)) → ℝ)).map (fun x t i => x ⟨t,i⟩))
    rw [hin a]
    infer_instance
  have hinmap := Measure.pi_map_pi (μ := fun a : Fin L => (volume : Measure ((Σ _t : Fin time, Fin (width a.val)) → ℝ))) (fun a => (hF a).aemeasurable)
  have hcompose : (volume : Measure (Fin (Fintype.card I) → ℝ)).map (layerTimeFlattenEquiv width time L) =
      (((volume : Measure (Fin (Fintype.card I) → ℝ)).map (fun x (i : I) => x (e i))).map
        (fun x a j => x ⟨a,j⟩)).map (fun x a t i => x a ⟨t,i⟩) := by
    rw [Measure.map_map hm (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hcompose,hpi,hout]
  change (Measure.pi (fun a : Fin L => (volume : Measure ((Σ _t : Fin time, Fin (width a.val)) → ℝ)))).map (fun x a => F a (x a)) = _
  rw [hinmap]
  congr 1
  funext a
  exact hin a

open Lean in
run_cmd do
  for decl in #[``sigmaRealCurry_volume, ``layerTimeFlattenEquiv_add, ``layerTimeFlattenEquiv_volume] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
