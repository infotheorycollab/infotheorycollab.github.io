import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Tensor
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset
namespace Product
variable {X I : Type} [Fintype X] [Fintype I]
    {q : X → ℝ} (w : I → ℝ) (r : I → X → ℝ)
    (hw : w ∈ simplex I) (hr : ∀ i, r i ∈ simplex X)
    (hm : ∀ x, ∑ i, w i * r i x = q x)
include hw hr hm in
theorem indexed :
    ∃ s : Split q, ∀ f : Functional X, s.avg f = ∑ i, w i * f (r i) := by
  let e := (Fintype.equivFin I).symm
  let s : Split q := {
    n := Fintype.card I
    w := fun i => w (e i)
    r := fun i => r (e i)
    weights := ⟨fun _ => hw.1 _,(e.sum_comp w).trans hw.2⟩
    rows := fun _ => hr _
    mean := by
      funext x
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact (e.sum_comp (fun i => w i * r i x)).trans (hm x) }
  exact ⟨s,fun f => e.sum_comp (fun i => w i * f (r i))⟩

variable {n : ℕ} {p : Fin n → X → ℝ}

theorem splits (s : ∀ i, Split (p i)) :
    ∃ t : Split (tensor p), ∀ f : Functional (Fin n → X),
      t.avg f = ∑ u : ∀ i, Fin (s i).n, (∏ i, (s i).w (u i)) *
        f (tensor (fun i => (s i).r (u i))) := by
  let w := fun u : ∀ i, Fin (s i).n => ∏ i, (s i).w (u i)
  let R := fun u : ∀ i, Fin (s i).n => tensor (fun i => (s i).r (u i))
  apply indexed w R
  · refine ⟨fun _ => prod_nonneg fun i _ => (s i).weights.1 _,?_⟩
    unfold w
    rw [← Fintype.prod_sum (fun i => (s i).w)]
    exact prod_eq_one fun i _ => (s i).weights.2
  · intro u
    exact mem fun i => (s i).rows _
  · intro x
    unfold w R tensor
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i j => (s i).w j * (s i).r j (x i))]
    exact prod_congr rfl fun i _ => (s i).coordinate _

end Product

open Lean in
run_cmd do
  for n in #[``Product.indexed, ``Product.splits] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
