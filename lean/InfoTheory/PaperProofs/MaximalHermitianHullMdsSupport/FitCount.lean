module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Errors
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Polynomial Module
variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
variable {c : ℕ} {α β : I → F} {i : I} {R S : Finset I} {π ρ : Equiv.Perm I}

omit [Fintype I] [DecidableEq I] in
theorem Fits.determine (ha : Function.Injective α) (hb : Function.Injective β)
    (hπ : Fits α β c i R π) (hρ : Fits α β c i R ρ)
    (hs : S.card = 2*c-1-2*R.card) (hs' : ∀ j ∈ S, j ≠ i ∧ j ∉ R)
    (he : ∀ j ∈ S, π j = ρ j) {j : I} (hj : j ≠ i) (hj' : j ∉ R) :
    π j = ρ j := by
  obtain ⟨P,Q,hp,hq,h1⟩ := hπ
  obtain ⟨T,U,ht,hu,h2⟩ := hρ
  have hh : P*U = T*Q := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (ι := ↥S)
      (f := fun j => β j.val) (hb.comp Subtype.val_injective)
    · intro k
      obtain ⟨hki,hkr⟩ := hs' _ k.prop
      rw [eval_mul,eval_mul,(h1 _ hki hkr).2,(h2 _ hki hkr).2,he _ k.prop]
      ring
    · rw [Fintype.card_coe,hs]
      exact max_lt (natDegree_mul_le.trans_lt (by omega)) (natDegree_mul_le.trans_lt (by omega))
  obtain ⟨hq',h1'⟩ := h1 _ hj hj'
  obtain ⟨hu',h2'⟩ := h2 _ hj hj'
  have hc := congrArg (eval (β j)) hh
  rw [eval_mul,eval_mul,h1',h2',mul_right_comm (α (ρ j))] at hc
  exact ha (mul_right_cancel₀ hq' (mul_right_cancel₀ hu' hc))

def candidates (α β : I → F) (c : ℕ) (i : I) (R : Finset I) : Finset (Equiv.Perm I) := by
  classical
  exact univ.filter (Fits α β c i R)

theorem fits_card (ha : Function.Injective α) (hb : Function.Injective β)
    (hn : 2*c+1 ≤ Fintype.card I) (hr : R.card ≤ c-2) (hc : 2 ≤ c) (hi : i ∉ R) :
    (candidates α β c i R).card ≤ (Fintype.card I).descFactorial (2*c-1-R.card) := by
  classical
  have hu : 2*c-1-2*R.card ≤ (univ \ insert i R).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_insert_of_notMem hi]
    omega
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hu
  have hs' : ∀ j ∈ S, j ≠ i ∧ j ∉ R := by
    intro j hj
    simpa using (mem_sdiff.mp (hS hj)).2
  let A := S ∪ R
  have hA : A.card = 2*c-1-R.card := by
    unfold A
    rw [card_union_of_disjoint (disjoint_left.mpr fun j hj => (hs' j hj).2),hs]
    omega
  let f := fun π : Equiv.Perm I => (⟨fun j : A => π j.val,π.injective.comp Subtype.val_injective⟩ : ↥A ↪ I)
  have hf : Set.InjOn f ↑(candidates α β c i R) := by
    intro π hπ ρ hρ he
    have hh : ∀ j ∈ A, π j = ρ j := fun j hj => DFunLike.congr_fun he ⟨j,hj⟩
    have hπ' := (mem_filter.mp (show π ∈ candidates α β c i R from hπ)).2
    have hρ' := (mem_filter.mp (show ρ ∈ candidates α β c i R from hρ)).2
    have hm : ∀ j, j ≠ i → π j = ρ j := by
      intro j hj
      by_cases h : j ∈ R
      · exact hh j (mem_union_right _ h)
      exact Fits.determine ha hb hπ' hρ' hs hs' (fun j h => hh j (mem_union_left _ h)) hj h
    ext j
    by_cases hj : j = i
    · subst j
      obtain ⟨k,hk⟩ := ρ.surjective (π i)
      by_cases hk' : k = i
      · rwa [hk',eq_comm] at hk
      exact False.elim (hk' (π.injective ((hm k hk').trans hk)))
    exact hm j hj
  have he := card_le_univ ((candidates α β c i R).image f)
  rwa [card_image_of_injOn hf,Fintype.card_embedding_eq,Fintype.card_coe,hA] at he

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
