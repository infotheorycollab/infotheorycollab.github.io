import InfoTheory.Core
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A simultaneous translate of any fixed list of messages has average
loss no greater than the full uniform code. The translates are coordinatewise
when the alphabet is a product of additive groups. -/
theorem translate_loss [AddGroup X] (u : Y → X) (loss : X → ℝ) (ε : ℝ)
    (hl : ∑ x, loss x ≤ Fintype.card X * ε) :
    ∃ z : X, ∑ y, loss (u y + z) ≤ Fintype.card Y * ε := by
  by_contra! h
  have hs := sum_lt_sum_of_nonempty (univ_nonempty (α:=X)) (fun z _ => h z)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm (f:=fun z y => loss (u y + z))] at hs
  have hk (y : Y) : ∑ z, loss (u y + z) = ∑ x, loss x :=
    Equiv.sum_comp (Equiv.addLeft (u y)) loss
  simp_rw [hk] at hs
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm] at hs
  exact hs.not_ge (mul_le_mul_of_nonneg_left hl (by positivity))

theorem product_restriction {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, AddGroup (A i)] {M : ℕ}
    (hm : ∀ i, M ≤ Fintype.card (A i)) (loss : (∀ i, A i) → ℝ) (ε : ℝ)
    (hl : ∑ x, loss x ≤ Fintype.card (∀ i, A i) * ε) :
    ∃ f : ∀ i, Fin M ↪ A i,
      ∑ y : ι → Fin M, loss (fun i => f i (y i)) ≤ Fintype.card (ι → Fin M) * ε := by
  let g (i : ι) : Fin M ↪ A i :=
    (Fin.castLEEmb (hm i)).trans (Fintype.equivFin (A i)).symm.toEmbedding
  obtain ⟨z,hz⟩ := translate_loss (fun (y : ι → Fin M) i => g i (y i)) loss ε hl
  exact ⟨fun i => (g i).trans (Equiv.addRight (z i)).toEmbedding,hz⟩

open Lean in
run_cmd do
  for n in #[``translate_loss, ``product_restriction] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
