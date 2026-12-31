module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Normalize
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Error

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Polynomial Finset Module
variable {F : Type*} [Field F] [Fintype F] {q t n : ℕ}

def word (t : ℕ) (v : F → F) (z : F) : F[X] →ₗ[F] ((F → F) × F) where
  toFun f := (fun x => v x * f.eval x, z * f.coeff t)
  map_add' := by
    intro f g
    ext <;> simp [mul_add]
  map_smul' := by
    intro c f
    ext <;> simp [mul_left_comm]

namespace Data
variable (D : Data F q t)

theorem word_dim (v : F → F) (z : F) (hv : ∀ x, D.w x = v x ^ (q+1)) :
    finrank F (D.hull.map (word t v z)) = finrank F D.hull := by
  let h := (word t v z).comp D.hull.subtype
  have hi : Function.Injective h := by
    intro f g he
    apply Subtype.ext
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ D.S _
      ((max_le f.prop.1 g.prop.1).trans_lt D.size)
    intro x hx
    have hw : v x ≠ 0 := by
      intro h0
      apply (D.support x).mpr hx
      rw [hv,h0,zero_pow (Nat.succ_ne_zero _)]
    exact mul_left_cancel₀ hw (congrArg (fun p : (F → F) × F => p.1 x) he)
  have he : LinearMap.range h = D.hull.map (word t v z) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← he]
  exact (LinearEquiv.ofInjective h hi).finrank_eq.symm

def length : ℕ := by classical exact D.S.card + if D.a = 0 then 0 else 1

theorem shorter (hk : t+1 < D.length) (hn : D.length ≤ q*q) :
    ∃ B : Finset (ℕ × ℕ), B.card = finrank F D.hull ∧
      Clique q (t+1) (t+1) D.length false B := by
  classical
  by_cases ha : D.a = 0
  · have he : D.length = D.S.card := by simp [length, ha]
    rw [he] at hk ⊢
    exact D.affine_clique ha hk
  · have he : D.length = D.S.card+1 := by simp [length, ha]
    have hr : ∃ r, r ∉ D.S := by
      by_contra! h
      have hs : D.S = univ := eq_univ_of_forall h
      rw [he, hs, card_univ, D.card] at hn
      omega
    obtain ⟨r,hr⟩ := hr
    rw [← D.normalize_dim hr ha, he, ← D.normalized_card hr]
    rw [he, ← D.normalized_card hr] at hk
    exact (D.normalize hr ha).affine_clique rfl hk

theorem longer (hn : D.length = q*q+1) :
    ∃ B : Finset (ℕ × ℕ), B.card = finrank F D.hull ∧
      Clique q (t+1) t (q*q) true B := by
  apply D.full_clique
  intro ha
  have hs := card_le_univ D.S
  rw [D.card] at hs
  simp [length, ha] at hn
  omega
end Data
end InfoTheory.PaperProofs.MaximalHermitianHullMds
