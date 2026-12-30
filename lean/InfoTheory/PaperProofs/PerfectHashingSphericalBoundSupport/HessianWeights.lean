import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.SymmetricIdentity
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Util.CollectAxioms

/-! Counting ordered anchor symbols and differentiating the elementary symmetric
polynomial give the same weights. -/

open Finset MvPolynomial

open scoped Nat

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Ordered tuples of distinct symbols give each underlying subset factorially
many times. -/
theorem sum_ordered_subsets {V : Type*} [AddCommMonoid V] (j : ℕ) (g : Finset α → V) :
    (∑ t : Fin j ↪ α, g (Finset.univ.map t)) =
      (j)! • ∑ T ∈ (Finset.univ : Finset α).powersetCard j, g T := by
  classical
  induction j generalizing g with
  | zero =>
    letI : Unique (Fin 0 ↪ α) :=
      ⟨⟨Function.Embedding.ofIsEmpty⟩, fun t => DFunLike.ext t _ fun i => Fin.elim0 i⟩
    simp
  | succ j ih =>
    rw [← (Equiv.embeddingFinSucc j α).symm.sum_comp]
    rw [Fintype.sum_sigma]
    have hrange (t : Fin j ↪ α) (a : {i // i ∉ Set.range t}) :
        Finset.univ.map ((Equiv.embeddingFinSucc j α).symm ⟨t,a⟩) = insert a.val (Finset.univ.map t) := by
      ext z
      simp [Finset.mem_map, Equiv.coe_embeddingFinSucc_symm, Fin.exists_fin_succ, eq_comm]
    simp_rw [hrange]
    have hcomp (t : Fin j ↪ α) :
        (∑ a : {i // i ∉ Set.range t}, g (insert a.val (Finset.univ.map t))) =
          ∑ a ∈ Finset.univ \ Finset.univ.map t, g (insert a (Finset.univ.map t)) := by
      let e : {i // i ∉ Set.range t} ≃ ↑(Finset.univ \ Finset.univ.map t) :=
        Equiv.subtypeEquivRight fun i => by simp [Finset.mem_sdiff,Finset.mem_map,Set.mem_range]
      have h := e.sum_comp (fun a => g (insert a.val (Finset.univ.map t)))
      change (∑ a : {i // i ∉ Set.range t}, g (insert a.val (Finset.univ.map t))) = _ at h
      exact h.trans (Finset.sum_coe_sort (Finset.univ \ Finset.univ.map t)
        (fun a => g (insert a (Finset.univ.map t))))
    simp_rw [hcomp]
    rw [ih (fun T => ∑ a ∈ Finset.univ \ T, g (insert a T)),
      sum_insert_marked Finset.univ j (fun T _ => g T)]
    have hs : (∑ T ∈ (Finset.univ : Finset α).powersetCard (j+1), ∑ _a ∈ T, g T) =
        ∑ T ∈ (Finset.univ : Finset α).powersetCard (j+1), (j+1) • g T :=
      Finset.sum_congr rfl fun T ht => by rw [Finset.sum_const, (Finset.mem_powersetCard.mp ht).2]
    rw [hs, ← Finset.smul_sum, smul_smul, Nat.factorial_succ, Nat.mul_comm]

private theorem pderiv_squarefree (a : α) (s : Finset α) :
    MvPolynomial.pderiv a (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial α ℝ)) =
      if a ∈ s then ∏ i ∈ s.erase a, MvPolynomial.X i else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, MvPolynomial.pderiv_mul, ih]
    by_cases hab : b = a
    · subst b
      simp [hb,Finset.erase_insert hb]
    by_cases ha : a ∈ s
    · have He : (insert b s).erase a = insert b (s.erase a) := by
        ext i
        by_cases hi : i = b <;> simp [Finset.mem_erase,hi,hab]
      have hne : b ∉ s.erase a := fun h => hb (Finset.mem_of_mem_erase h)
      simp [hab, ha, He, Finset.prod_insert hne]
    · simp [hab, Ne.symm hab, ha]

private theorem pderiv_elementary (a : α) (s : Finset α) (ha : a ∈ s) (j : ℕ) :
    MvPolynomial.pderiv a (∑ T ∈ s.powersetCard (j+1), ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial α ℝ)) =
      ∑ T ∈ (s.erase a).powersetCard j, ∏ i ∈ T, MvPolynomial.X i := by
  classical
  rw [map_sum]
  simp_rw [pderiv_squarefree]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun T _ => T.erase a) (fun T _ => insert a T) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hTs,hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
    have ha := (Finset.mem_filter.mp hT).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase _ hTs,
      by rw [Finset.card_erase_of_mem ha,hc]; omega⟩
  · intro T hT
    obtain ⟨hTs,hc⟩ := Finset.mem_powersetCard.mp hT
    have han : a ∉ T := fun h => Finset.notMem_erase _ _ (hTs h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset ha (hTs.trans (Finset.erase_subset _ _)),
       by rw [Finset.card_insert_of_notMem han,hc]⟩, Finset.mem_insert_self _ _⟩
  · intro T hT
    exact Finset.insert_erase (Finset.mem_filter.mp hT).2
  · intro T hT
    exact Finset.erase_insert (fun ha => Finset.notMem_erase _ _
      ((Finset.mem_powersetCard.mp hT).1 ha))
  · intro T _
    rfl

theorem elementary_gradient (a : α) (j : ℕ) (f : α → ℝ) :
    MvPolynomial.eval f (MvPolynomial.pderiv a (MvPolynomial.esymm α ℝ (j+1))) =
      elementary (Finset.univ.erase a) j f := by
  unfold MvPolynomial.esymm
  rw [pderiv_elementary a Finset.univ (Finset.mem_univ a) j]
  simp [elementary]

theorem elementary_hessian {a b : α} (hab : a ≠ b) (j : ℕ) (f : α → ℝ) :
    MvPolynomial.eval f (MvPolynomial.pderiv b (MvPolynomial.pderiv a
      (MvPolynomial.esymm α ℝ (j+2)))) =
      elementary ((Finset.univ.erase a).erase b) j f := by
  unfold MvPolynomial.esymm
  rw [pderiv_elementary a Finset.univ (Finset.mem_univ a) (j+1),
    pderiv_elementary b (Finset.univ.erase a) (by simp [hab.symm]) j]
  simp [elementary]

private theorem elementary_subtype (s : Finset α) (j : ℕ) (f : α → ℝ) :
    elementary (Finset.univ : Finset s) j (fun a => f a.val) = elementary s j f := by
  let e : s ↪ α := Function.Embedding.subtype _
  have he : Finset.univ.map e = s := by
    ext a
    simp [e, Finset.mem_map]
  unfold elementary
  conv_rhs => rw [← he, Finset.powersetCard_map, Finset.sum_map]
  exact Finset.sum_congr rfl fun T _ => (Finset.prod_map T e f).symm

/-- The Hessian pair weight, extended by zero on the diagonal. -/
noncomputable def pairWeight (k : ℕ) (f : Fin k → ℝ) (a b : Fin k) : ℝ :=
  if a = b then 0 else
    (((k-3)! : ℕ) : ℝ) * elementary ((Finset.univ.erase a).erase b) (k-3) f

/-- The patterned average in the paper equals the scaled mixed derivative,
including when some symbol masses vanish. Here the number of extra anchor
symbols is j, so the polynomial degree is j+3. -/
theorem ordered_anchor_hessian {a b : α} (hab : a ≠ b) (j : ℕ) (f : α → ℝ)
    (hf : ∑ a, f a = 1) :
    let s := (Finset.univ.erase a).erase b
    (∑ t : Fin j ↪ s, (∏ i, f (t i).val) * (1-f a-f b-∑ i, f (t i).val)) =
      (((j+1)! : ℕ) : ℝ) * MvPolynomial.eval f (MvPolynomial.pderiv b
        (MvPolynomial.pderiv a (MvPolynomial.esymm α ℝ (j+3)))) := by
  classical
  intro s
  let mass : s → ℝ := fun i => f i.val
  let g (T : Finset s) := (∏ i ∈ T, mass i) * (∑ i ∈ Finset.univ \ T, mass i)
  have hs : (∑ i : s, mass i) = 1-f a-f b := by
    have he := Finset.sum_coe_sort s f
    change (∑ i : s,mass i) = _ at he
    rw [he]
    have h₁ := Finset.sum_erase_add (Finset.univ.erase a) f
      (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ _⟩)
    have h₂ := Finset.sum_erase_add Finset.univ f (Finset.mem_univ a)
    change (∑ i ∈ (Finset.univ.erase a).erase b, f i) = _
    linarith only [h₁,h₂,hf]
  have ht (t : Fin j ↪ s) :
      (∏ i, f (t i).val) * (1-f a-f b-∑ i, f (t i).val) =
        g (Finset.univ.map t) := by
    rw [← hs]
    unfold g
    rw [Finset.prod_map, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map t)), Finset.sum_map]
    ring
  simp_rw [ht]
  rw [sum_ordered_subsets]
  unfold g
  rw [elementary_succ_weighted, smul_smul, Nat.factorial_succ, Nat.mul_comm (j)! (j+1),
    nsmul_eq_mul, elementary_subtype]
  rw [elementary_hessian hab (j+1) f]

run_cmd do
  for result in #[``sum_ordered_subsets, ``elementary_gradient, ``elementary_hessian, ``ordered_anchor_hessian] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
