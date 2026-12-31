module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Descend
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Obstruction
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Elliptic
open Finset Module Relative
variable {F K E : Type*} [Field F] [Field K] [AddCommGroup E] {n : ℕ} [NeZero n]

def idx (n : ℕ) [NeZero n] (i : ℕ) : Fin n := ⟨i%n,Nat.mod_lt _ (NeZero.pos n)⟩

theorem idx_succ (i : ℕ) : idx n (i+1) = idx n i + 1 := by
  apply Fin.ext
  simp [idx,Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod]

def matrixFn (A : Fin n → Fin n → F) (i j : ℕ) := A (idx n i) (idx n j)

theorem shift_coeff (A : Fin n → Fin n → F) (σ : F →+* K)
    (T : (Fin n → K) →ₗ[K] (Fin n → K)) (a b : Fin n → K)
    (hl : ∀ i, T (Pi.single i 1) = a i • Pi.single (i+1) 1)
    (hr : ∀ j, T (fun i => σ (A i j)) = b j • fun i => σ (A i (j+1))) (i j : Fin n) :
    σ (A (i+1) (j+1))*b j = a i * σ (A i j) := by
  have hx : (fun i => σ (A i j)) = ∑ k : Fin n, σ (A k j) • (Pi.single k 1 : Fin n → K) := by
    ext t
    simp [Finset.sum_apply,Pi.single_apply]
  have he := hr j
  rw [hx,map_sum] at he
  have he' := congrFun he (i+1)
  simp only [Finset.sum_apply,map_smul,hl,Pi.smul_apply,smul_eq_mul,Pi.single_apply,
    add_left_inj] at he'
  simpa [mul_comm] using he'.symm

def sysRow (A : Fin n → Fin n → F) (i : Fin n) : Fin n ⊕ Fin n → F :=
  Sum.elim (Pi.single i 1) (A i)

theorem entries_nonzero (C : Code F (Fin n ⊕ Fin n)) (A : Fin n → Fin n → F)
    (hm : IsMDS C) (hd : finrank F C = n) (hrow : ∀ i, sysRow A i ∈ C) :
    ∀ i j, A i j ≠ 0 := by
  intro i j he
  have hne : sysRow A i ≠ 0 := fun h => by
    have := congrFun h (Sum.inl i)
    simp [sysRow] at this
  let U := (univ.erase i).image (Sum.inl : Fin n → Fin n ⊕ Fin n)
  have hh := hm _ (hrow i) hne (insert (Sum.inr j) U) (by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact he
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    simp [sysRow,(mem_erase.mp hk).1])
  have hne' : Sum.inr j ∉ U := by simp [U]
  rw [hd,card_insert_of_notMem hne'] at hh
  unfold U at hh
  rw [card_image_of_injective _ Sum.inl_injective,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin] at hh
  omega

/-- Conditional on the cited elliptic subset-sum criterion and the projective
lift of torsion translations, all subsequent coding and descent steps are
independent of the field of definition of the lift. -/
theorem two_cosets (H : AddSubgroup E) (Q : E) (hQ : Q ∉ H)
    (P : Fin n ⊕ Fin n → E) (hp : ∀ i, P i ∈ H)
    (C : Code F (Fin n ⊕ Fin n)) (hd : finrank F C = n)
    (criterion : (∀ U : Finset (Fin n ⊕ Fin n), U.card = n → ∑ i ∈ U, P i ≠ Q) → IsMDS C)
    (A : Fin n → Fin n → F) (hrow : ∀ i, sysRow A i ∈ C)
    (σ : F →+* K)
    (T : (Fin n → K) →ₗ[K] (Fin n → K)) (a b : Fin n → K)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hl : ∀ i, T (Pi.single i 1) = a i • Pi.single (i+1) 1)
    (hr : ∀ j, T (fun i => σ (A i j)) = b j • fun i => σ (A i (j+1))) :
    IsMDS C ∧ ∃ r s : ℕ → F, (∀ i, r i ≠ 0) ∧ (∀ j, s j ≠ 0) ∧
      ∃ γ : F, γ ≠ 0 ∧ Commutes n γ (fun i j => r i*matrixFn A i j*s j) := by
  have hm : IsMDS C := by
    apply criterion
    intro U _ he
    exact hQ (he ▸ H.sum_mem (fun i _ => hp i))
  have hn := entries_nonzero C A hm hd hrow
  have he : ∀ i j, σ (matrixFn A (i+1) (j+1))*b (idx n j) =
      a (idx n i) * σ (matrixFn A i j) := by
    intro i j
    unfold matrixFn
    rw [idx_succ,idx_succ]
    exact shift_coeff A σ T a b hl hr _ _
  obtain ⟨x,y,hx,hy,ht⟩ := descend (matrixFn A) (fun _ _ => hn _ _) σ (a ∘ idx n) (b ∘ idx n)
    (fun _ => ha _) (fun _ => hb _) he
  have hi : idx n n = idx n 0 := by ext; simp [idx]
  exact ⟨hm,gauge _ (NeZero.pos n) (hn _ _) (fun _ => by simp only [matrixFn,hi])
    (fun _ => by simp only [matrixFn,hi]) hx hy ht⟩

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Elliptic
