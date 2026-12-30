import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Box
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {k M r : ℕ} [NeZero M]

theorem symmetric_box (S : Finset (Fin (k+1) → Fin M)) (hr : r ≤ M)
    (he : 2*(Sᶜ.card*r^k) ≤ M^k*M) {n : ℕ} (hn : n ≤ r) (ha : n ≤ (M+1)/2) :
    ∃ T : Fin (k+1) → Finset (Fin M), (∀ i, (T i).card = n) ∧
      ∀ x : Fin (k+1) → Fin M, (∀ i, x i ∈ T i) → x ∈ S := by
  obtain ⟨A,B,g,hA,hB,h⟩ := shift_box S hr he
  obtain ⟨D,hd,hD⟩ := exists_subset_card_eq (ha.trans hA)
  obtain ⟨C,hc,hC⟩ := exists_subset_card_eq (hn.trans hB.ge)
  let T : Fin (k+1) → Finset (Fin M) :=
    Fin.cons D (fun i => C.image (fun z => z + g i))
  refine ⟨T,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa [T]
    | succ i =>
      simp only [T,Fin.cons_succ]
      rw [card_image_of_injective _ (fun _ _ e => add_right_cancel e),hC]
  intro x hx
  let b : Fin k → Fin M := fun i => x i.succ - g i
  have hb (i : Fin k) : b i ∈ B := by
    have hi := hx i.succ
    simp only [T,Fin.cons_succ] at hi
    obtain ⟨z,hz,he⟩ := mem_image.mp hi
    unfold b
    rw [← he,add_sub_cancel_right]
    exact hc hz
  have h₀ : x 0 ∈ A := hd (by simpa [T] using hx 0)
  have ht : Fin.cons (x 0) (b+g) = x := by
    funext i
    cases i using Fin.cases <;> simp [b]
  exact ht ▸ h (x 0) h₀ b hb

open Lean in
run_cmd do
  for n in #[``symmetric_box] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
