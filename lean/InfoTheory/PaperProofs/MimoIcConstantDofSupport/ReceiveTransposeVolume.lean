import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveLayerTranspose
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
set_option maxHeartbeats 1600000

theorem sigmaFiniteRealCurry_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : ι → Type*) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (ν : Measure ℝ) [SigmaFinite ν] :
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

theorem receiveLayerTranspose_pi (width : ℕ → ℕ) (n L : ℕ) (ν : Measure ℝ) [SigmaFinite ν] :
    (Measure.pi (fun _ : Fin n => Measure.pi (fun a : Fin L =>
      Measure.pi (fun _ : Fin (width a.val) => ν)))).map (receiveLayerTranspose width n L) =
    Measure.pi (fun a : Fin L => Measure.pi (fun _ : Fin n =>
      Measure.pi (fun _ : Fin (width a.val) => ν))) := by
  let A := Σ a : Fin L, Fin (width a.val)
  let I := Σ _ : Fin n, A
  let J := layerTimeIndex width n L
  let e : I ≃ J := { toFun := fun x => ⟨x.2.1,x.1,x.2.2⟩
                     invFun := fun x => ⟨x.2.1,x.1,x.2.2⟩
                     left_inv := by rintro ⟨s,a,i⟩; rfl
                     right_inv := by rintro ⟨a,s,i⟩; rfl }
  have hpi : (Measure.pi (fun _ : I => ν)).map (fun x j => x (e.symm j)) = Measure.pi (fun _ : J => ν) := by
    have h := Measure.pi_map_piCongrLeft e (fun _ : J => ν)
    convert h using 1
    congr 1

  have hout := sigmaFiniteRealCurry_map (fun _ : Fin n => A) ν
  have hin := sigmaFiniteRealCurry_map (fun a : Fin L => Fin (width a.val)) ν
  let F : (A → ℝ) → ((a : Fin L) → Fin (width a.val) → ℝ) := fun x a i => x ⟨a,i⟩
  have hF : Measurable F := by unfold F; fun_prop
  haveI : SigmaFinite ((Measure.pi (fun _ : A => ν)).map F) := by
    change SigmaFinite ((Measure.pi (fun _ : A => ν)).map (fun x a i => x ⟨a,i⟩))
    rw [hin]
    infer_instance
  have hinner := Measure.pi_map_pi (μ := fun _ : Fin n => Measure.pi (fun _ : A => ν))
    (f := fun _ : Fin n => F) (fun _ => hF.aemeasurable)
  have htime : (Measure.pi (fun _ : I => ν)).map (fun x s a i => x ⟨s,a,i⟩) =
      Measure.pi (fun _ : Fin n => Measure.pi (fun a : Fin L => Measure.pi (fun _ : Fin (width a.val) => ν))) := by
    rw [show (fun (x : I → ℝ) s a i => x ⟨s,a,i⟩) = (fun x s => F (x s)) ∘ (fun x s z => x ⟨s,z⟩) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hout, hinner]
    congr 1
    funext s
    exact hin
  have hj := sigmaFiniteRealCurry_map (fun a : Fin L => Σ _ : Fin n, Fin (width a.val)) ν
  let G (a : Fin L) : ((Σ _ : Fin n, Fin (width a.val)) → ℝ) → (Fin n → Fin (width a.val) → ℝ) := fun x s i => x ⟨s,i⟩
  have hG (a : Fin L) : Measurable (G a) := by unfold G; fun_prop
  haveI (a : Fin L) : SigmaFinite ((Measure.pi (fun _ : (Σ _ : Fin n, Fin (width a.val)) => ν)).map (G a)) := by
    change SigmaFinite ((Measure.pi (fun _ : (Σ _ : Fin n, Fin (width a.val)) => ν)).map (fun x s i => x ⟨s,i⟩))
    rw [sigmaFiniteRealCurry_map]
    infer_instance
  have hg := Measure.pi_map_pi (μ := fun a : Fin L => Measure.pi (fun _ : (Σ _ : Fin n, Fin (width a.val)) => ν)) (fun a => (hG a).aemeasurable)
  have hlayer : (Measure.pi (fun _ : J => ν)).map (fun x a s i => x ⟨a,s,i⟩) =
      Measure.pi (fun a : Fin L => Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (width a.val) => ν))) := by
    rw [show (fun (x : J → ℝ) a s i => x ⟨a,s,i⟩) = (fun x a => G a (x a)) ∘ (fun x a z => x ⟨a,z⟩) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hj, hg]
    congr 1
    funext a
    exact sigmaFiniteRealCurry_map _ ν
  change (Measure.pi (fun _ : Fin n => Measure.pi (fun a : Fin L => Measure.pi (fun _ : Fin (width a.val) => ν)))).map (receiveLayerTranspose width n L) =
    Measure.pi (fun a : Fin L => Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (width a.val) => ν)))
  rw [← htime, Measure.map_map (receiveLayerTranspose width n L).measurable (by fun_prop), ← hlayer, ← hpi,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

theorem receiveLayerTranspose_volume (width : ℕ → ℕ) (n L : ℕ) :
    (Measure.pi (fun _ : Fin n => Measure.pi (fun a : Fin L =>
      (volume : Measure (Fin (width a.val) → ℝ))))).map (receiveLayerTranspose width n L) =
    Measure.pi (fun a : Fin L => Measure.pi (fun _ : Fin n =>
      (volume : Measure (Fin (width a.val) → ℝ)))) := by
  simp_rw [volume_pi]
  exact receiveLayerTranspose_pi width n L volume

open Lean in
run_cmd do
  for decl in #[``sigmaFiniteRealCurry_map, ``receiveLayerTranspose_pi, ``receiveLayerTranspose_volume] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
