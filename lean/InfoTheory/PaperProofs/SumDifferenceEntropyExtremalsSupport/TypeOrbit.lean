import InfoTheory.Bridge.MethodOfTypes
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}

theorem dist_ext {P Q : ProbDist α} (h : P.pmf = Q.pmf) : P = Q := by
  cases P; cases Q; congr

theorem type_count_card (x : Fin n → α) (a : α) :
    typeCount x a = Fintype.card {i // x i = a} := by
  rw [Fintype.card_subtype]
  unfold typeCount
  congr

theorem type_orbit (hn : 0 < n) {x y : Fin n → α}
    (h : empiricalType hn x = empiricalType hn y) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, y (σ i) = x i := by
  have hc (a : α) : Fintype.card {i // x i = a} = Fintype.card {i // y i = a} := by
    rw [← type_count_card,← type_count_card]
    have he : (typeCount x a:ℝ) / n = (typeCount y a:ℝ) / n :=
      congrArg (fun P : ProbDist α => P.pmf a) h
    exact_mod_cast (div_left_inj' (by positivity : (n:ℝ) ≠ 0)).mp he
  let e := fun a => Fintype.equivOfCardEq (hc a)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

theorem type_perm (hn : 0 < n) (x : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    empiricalType hn (x ∘ σ) = empiricalType hn x := by
  apply dist_ext
  funext a
  change (typeCount (x ∘ σ) a:ℝ) / n = (typeCount x a:ℝ) / n
  rw [type_count_card,type_count_card]
  have e : {i // (x ∘ σ) i = a} ≃ {i // x i = a} :=
    σ.subtypeEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr e]

open Lean in
run_cmd do
  for n in #[``dist_ext, ``type_count_card, ``type_orbit, ``type_perm] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
