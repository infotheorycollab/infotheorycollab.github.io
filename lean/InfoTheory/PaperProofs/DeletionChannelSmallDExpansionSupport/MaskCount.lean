import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Masks
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Embedding

/-! Count ordered embeddings by splitting the deletion set at the first site. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask

variable {n : ℕ}

def retain (x : Word n) (s E : Finset (Fin n)) := ((s \ E).sort (· ≤ ·)).map x

theorem enum_count (x : Word n) (s : Finset (Fin n)) (y : List Bool) :
    (∑ E ∈ s.powerset, if retain x s E = y then 1 else 0) =
      subseqCount (s.sort.map x) y := by
  induction s using Finset.induction_on_min generalizing y with
  | empty => cases y <;> simp [retain,subseqCount]
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (ha a h).false
    have he (E : Finset (Fin n)) : retain x (insert a s) (insert a E) = retain x s E := by
      have hh : insert a s \ insert a E = s \ E := by
        ext b
        by_cases h : b = a
        · subst b; simp [hn]
        simp [h]
      unfold retain
      rw [hh]
    have ht (E : Finset (Fin n)) (hE : E ∈ s.powerset) :
        retain x (insert a s) E = x a :: retain x s E := by
      have hh : insert a s \ E = insert a (s \ E) := by
        ext b
        by_cases h : b = a
        · subst b; simp [notMem_mono (mem_powerset.mp hE) hn]
        simp [h]
      unfold retain
      rw [hh,sort_insert _ (fun b hb => (ha b (mem_sdiff.mp hb).1).le)
        (fun h => hn (mem_sdiff.mp h).1),List.map_cons]
    rw [sum_powerset_insert hn,sort_insert _ (fun b hb => (ha b hb).le) hn,List.map_cons]
    simp only [he,ih]
    have hs : (∑ E ∈ s.powerset, if retain x (insert a s) E = y then 1 else 0) =
        ∑ E ∈ s.powerset, if x a :: retain x s E = y then 1 else 0 := by
      exact sum_congr rfl (fun E hE => by rw [ht E hE])
    rw [hs]
    cases y with
    | nil => simp [count_empty]
    | cons b y =>
      by_cases h : x a = b
      · simp [h,ih,subseqCount,add_comm]
      simp [h,subseqCount]

theorem enum_card (x : Word n) (s D : Finset (Fin n)) :
    (embeddings x s D).card = subseqCount (s.sort.map x) (retain x s D) := by
  rw [← enum_count,← sum_filter]
  simp only [sum_const,smul_eq_mul,mul_one]
  congr 1
  ext E
  rw [embeddings,mem_filter,mem_powersetCard,mem_filter,mem_powerset]
  unfold retain
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  rintro ⟨he,ht⟩
  refine ⟨⟨he,?_⟩,ht⟩
  have hh := congrArg List.length ht
  simp only [List.length_map,length_sort] at hh
  have ha := card_sdiff_add_card_eq_card he
  have hb := card_sdiff_add_card_inter s D
  omega

open Lean in
run_cmd do
  for nm in #[``enum_count,``enum_card] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask
end
