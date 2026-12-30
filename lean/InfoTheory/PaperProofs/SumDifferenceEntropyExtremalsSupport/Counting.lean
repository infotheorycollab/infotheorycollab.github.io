import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.FewLabels
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.SmallFibers
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Exceptions
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

variable {A B : Finset G} {ε : ℝ} {s : Bool}

theorem crowded_bad (p : G × G) (h : crowded (A ×ˢ A) (label s) p) :
    ambiguous A s p := by
  by_contra hn
  have hu : ((A ×ˢ A).filter fun y => label s y = label s p) ⊆ {p,p.swap} := by
    intro u hu
    by_contra hh
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hh
    exact hn ⟨u,(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2,hh.1,Or.inr hh.2⟩
  exact (not_le.mpr h) ((Finset.card_le_card hu).trans (by
    simpa using Finset.card_insert_le p ({p.swap} : Finset (G × G))))

theorem pair_log (ha : A.Nonempty) : log (A ×ˢ A).card = 2*log A.card := by
  have h : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  rw [Finset.card_product,Nat.cast_mul,log_mul h.ne' h.ne',two_mul]

theorem error_cost (ha : A.Nonempty) {bad : G × G → Prop} (h : Rare A ε bad) :
    (((A ×ˢ A).filter bad).card : ℝ)/(A ×ˢ A).card*log (A ×ˢ A).card ≤
      ε*(2*log A.card) := by
  have hp : (0:ℝ) < (A ×ˢ A).card := by exact_mod_cast (ha.product ha).card_pos
  rw [pair_log ha]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr (rare_count h))
    (mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast ha.card_pos)))

theorem lower_count (ha : A.Nonempty) (h : Rare A ε (ambiguous A s)) :
    log A.card - log 2 - ε*(2*log A.card) ≤ increment s (flat A ha) := by
  have ht := small_fibers (ha.product ha) (label s)
  have he := error_cost ha (rare_mono h crowded_bad)
  rw [pair_log ha] at ht he
  rw [flat_increment]
  linarith only [he,ht]

theorem upper_count (ha : A.Nonempty) (hb : B.Nonempty)
    (h : Rare A ε (fun p => label s p ∉ B)) :
    increment s (flat A ha) ≤ log 2 + log B.card + ε*(2*log A.card) - log A.card := by
  rw [flat_increment]
  have h₁ := few_labels (ha.product ha) hb (label s)
  have h₂ := error_cost (bad := fun p => label s p ∉ B) ha h
  have he (p : G × G → Prop) (i j : DecidablePred p) :
      @Finset.filter _ p i (A ×ˢ A) = @Finset.filter _ p j (A ×ˢ A) := by
    rw [Subsingleton.elim i j]
  rw [he (fun p => label s p ∉ B) _ (fun p => Classical.propDecidable _)] at h₁
  exact sub_le_sub (h₁.trans (add_le_add le_rfl h₂)) le_rfl

open Lean in
run_cmd do
  for n in #[``crowded_bad, ``pair_log, ``error_cost, ``lower_count, ``upper_count] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
