import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SiteCost

/-! Apply the forest count on exactly the ranks at which two embeddings disagree. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch

variable {n : ℕ}

variable {k : ℕ}

def mismatches (i j : Fin k → Fin n) := univ.filter fun r => i r ≠ j r

theorem collision_card (i j : Fin k ↪o Fin n) :
    (collisions i j).card ≤ 2^(n - (mismatches i j).card) := by
  let u := (mismatches i j).orderEmbOfFin rfl
  have hu (r) : (u.trans i) r ≠ (u.trans j) r :=
    (mem_filter.mp ((mismatches i j).orderEmbOfFin_mem rfl r)).2
  refine le_trans (card_le_card ?_) (forest_bound _ _ hu)
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,fun r => (mem_filter.mp hx).2 (u r)⟩

theorem cost_product (i j : Fin k → Fin n) :
    cost (List.ofFn (fromEnd ∘ i)) (List.ofFn (fromEnd ∘ j)) =
      ∏ r, factor (fromEnd (i r)) (fromEnd (j r)) := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,cost,Fin.prod_univ_succ]
    exact congrArg (factor (fromEnd (i 0)) (fromEnd (j 0)) * ·)
      (ih (fun r => i r.succ) (fun r => j r.succ))

theorem cost_sites (s t : Finset (Fin n)) (hs : s.card = k) (ht : t.card = k) :
    cost (code s) (code t) =
      (1/2:ℝ)^(mismatches (s.orderEmbOfFin hs) (t.orderEmbOfFin ht)).card := by
  rw [code,code,← listMap_orderEmbOfFin_finRange s hs,← listMap_orderEmbOfFin_finRange t ht,
    List.map_map,List.map_map,← List.ofFn_eq_map,← List.ofFn_eq_map,cost_product]
  simp only [factor,fromEnd_anti.injective.eq_iff]
  rw [prod_ite,prod_const,prod_const,one_pow,one_mul]
  rfl

open Lean in
run_cmd do
  for nm in #[``collision_card,``cost_product,``cost_sites] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch
end
