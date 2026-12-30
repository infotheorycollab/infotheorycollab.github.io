import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Separation
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.PrimHorner
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RootGap

theorem p_magnitude : Primrec magnitude :=
  Primrec.nat_add.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
    (Primrec.nat_sub.comp Primrec.snd Primrec.fst)

theorem p_sums : Primrec sums := by
  let A := Poly × Coeff × ℕ × ℕ
  have hc : Primrec (fun z : A => z.2.1) := Primrec.fst.comp Primrec.snd
  have hs : Primrec (fun z : A => z.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ht : Primrec (fun z : A => z.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hf : Primrec₂ (fun (_ : Poly) (z : Coeff × ℕ × ℕ) =>
      (magnitude z.1 + z.2.1,if z.1.1 = z.1.2 then z.2.2 else z.2.1)) :=
    ((Primrec.nat_add.comp (p_magnitude.comp hc) hs).pair
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hc) (Primrec.snd.comp hc)) ht hs)).to₂
  exact Primrec.list_foldr Primrec.id (Primrec.const (0,0)) hf

theorem p_denominator : Primrec₂ denominator :=
  (Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.snd.comp (p_sums.comp (p_shift.comp Primrec.fst Primrec.snd)))).to₂

/-- A total computable denominator for the positive rational 1/D.
Works also when the center is not a root. -/
theorem computable_gap : ∃ D : Coeff × Poly → ℕ, Primrec D ∧
    (∀ z, 0 < D z) ∧ ∀ k P, Nonzero P → ∀ r : ℝ, r ≠ k.value → evalAt P r = 0 →
    1/(D (k,P):ℝ) ≤ |r-k.value| :=
  ⟨fun z => denominator z.1 z.2,p_denominator,fun _ => denominator_pos _ _,
    fun k P hp _ hn hr => (separation k P hp hn hr).2⟩

end RootGap

open Lean in
run_cmd do
  for n in #[``RootGap.p_magnitude, ``RootGap.p_sums, ``RootGap.p_denominator, ``RootGap.computable_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
