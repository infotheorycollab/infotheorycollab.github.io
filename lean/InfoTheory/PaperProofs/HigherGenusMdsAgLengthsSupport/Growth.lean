module
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
open scoped Pointwise Classical

variable {G : Type*} [Group G] {B : Set G} {m : ℕ}

theorem balls_subset (B : Set G) (m : ℕ) : B^m ⊆ (Subgroup.closure B : Set G) := by
  induction m with
  | zero =>
    intro g hg
    rw [pow_zero, Set.mem_one] at hg
    subst g
    exact (Subgroup.closure B).one_mem
  | succ m ih =>
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hg
    exact (Subgroup.closure B).mul_mem (ih hx) (Subgroup.subset_closure hy)

theorem stable (h1 : (1:G) ∈ B) (hi : ∀ x ∈ B, x⁻¹ ∈ B)
    (hs : B^(m+1) ⊆ B^m) : (Subgroup.closure B : Set G) ⊆ B^m := by
  rw [pow_succ] at hs
  let acts (x : G) := ∀ y ∈ B^m, y*x ∈ B^m
  have both (x : G) (hx : x ∈ Subgroup.closure B) : acts x ∧ acts x⁻¹ := by
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      exact ⟨fun y hy => hs (Set.mul_mem_mul hy hx),
        fun y hy => hs (Set.mul_mem_mul hy (hi x hx))⟩
    | one => simp [acts]
    | mul x y _ _ hx hy =>
      constructor
      · intro z hz
        rw [← mul_assoc]
        exact hy.1 _ (hx.1 z hz)
      · intro z hz
        rw [mul_inv_rev, ← mul_assoc]
        exact hx.2 _ (hy.2 z hz)
    | inv x _ hx => simpa only [inv_inv] using And.intro hx.2 hx.1
  intro x hx
  simpa only [one_mul] using (both x hx).1 1 (Set.one_mem_pow h1)

theorem shell (h1 : (1:G) ∈ B) (hi : ∀ x ∈ B, x⁻¹ ∈ B)
    (h : B^m ≠ (Subgroup.closure B : Set G)) (i : ℕ) (him : i ≤ m) :
    ∃ x ∈ B^i, ∀ j < i, x ∉ B^j := by
  cases i with
  | zero => exact ⟨1, Set.one_mem_pow h1, fun j hj => by omega⟩
  | succ i =>
    have hn : ¬ B^(i+1) ⊆ B^i := fun hsub => h (Set.Subset.antisymm (balls_subset B m)
      (Set.Subset.trans (stable h1 hi hsub) (Set.pow_subset_pow_right h1 (by omega))))
    obtain ⟨x,hx,hnx⟩ := Set.not_subset.mp hn
    exact ⟨x, hx, fun j hj h' => hnx (Set.pow_subset_pow_right h1 (by omega : j ≤ i) h')⟩

theorem packed [Fintype G] (h1 : (1:G) ∈ B) (hi : ∀ x ∈ B, x⁻¹ ∈ B)
    (h : B^m ≠ (Subgroup.closure B : Set G)) :
    ((m+2)/3) * Fintype.card B ≤ Fintype.card ↥(B^m) := by
  let R := Fin ((m+2)/3)
  have hm (i : R) : 3*i.val + 1 ≤ m := by have := i.isLt; omega
  have hs (i : R) := shell h1 hi h (3*i.val) (by have := hm i; omega)
  choose x hx hex using hs
  let f : R × ↥B → ↥(B^m) := fun z =>
    ⟨x z.1 * z.2.val, Set.pow_subset_pow_right h1 (hm z.1) (by
      rw [pow_succ]
      exact Set.mul_mem_mul (hx z.1) z.2.property)⟩
  have sep (i j : R) (a b : ↥B) (hij : i < j)
      (e : x i * a.val = x j * b.val) : False := by
    have hlt : 3*i.val + 1 + 1 < 3*j.val := by
      have : i.val < j.val := hij
      omega
    apply hex j _ hlt
    rw [pow_succ, pow_succ]
    have he : x j = (x i * a.val) * b.val⁻¹ := by rw [e, mul_inv_cancel_right]
    rw [he]
    exact Set.mul_mem_mul (Set.mul_mem_mul (hx i) a.property) (hi _ b.property)
  have hf : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    have e : x i * a.val = x j * b.val := congrArg Subtype.val he
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (sep i j a b hij e).elim
    · subst j
      have : a = b := Subtype.ext (mul_left_cancel e)
      subst b
      rfl
    · exact (sep j i b a hij e.symm).elim
  simpa only [R, Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hf
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
