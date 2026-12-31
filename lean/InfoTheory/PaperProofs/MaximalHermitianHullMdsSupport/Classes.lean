module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Galois

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Polynomial Module
variable {F I : Type*} [Field F] [Fintype F] [Fintype I]
variable (p e : ℕ) [Fact p.Prime] [CharP F p]

theorem galois_mem (A : Code F I) (x : I → F) :
    x ∈ galoisDual p e A ↔ ∀ y ∈ A, ∑ i, x i * (y i)^(p^e) = 0 := by
  let σ := iterateFrobeniusEquiv F p e
  have he : ∀ z y : I → F, σ (y ⬝ᵥ z) = ∑ i, σ (z i)*(y i)^(p^e) := by
    intro z y
    rw [dotProduct,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,mul_comm]
    rfl
  constructor
  · rintro ⟨z,hz,h⟩ y hy
    have hh : ∀ i, σ (z i) = x i := h
    simpa only [he,hh,map_zero] using congrArg σ (mem_dual.mp hz y hy)
  · intro h
    refine ⟨σ.symm ∘ x,mem_dual.mpr ?_,fun i => σ.apply_symm_apply _⟩
    intro y hy
    apply σ.injective
    rw [he,map_zero]
    simpa only [Function.comp_apply,RingEquiv.apply_symm_apply] using h y hy

def classScores (A C : Code F I) : Set ℕ :=
  {k | ∃ (π ρ : Equiv.Perm I) (r s : I → F) (hr : ∀ i, r i ≠ 0) (hs : ∀ i, s i ≠ 0),
    k = finrank F (A.map (mono π r hr).toLinearMap ⊓
      galoisDual p e (C.map (mono ρ s hs).toLinearMap) : Code F I)}

theorem classes (A C : Code F I) : classScores p e A C = scores A (galoisDual p e C) := by
  ext k
  constructor
  · rintro ⟨π,ρ,r,s,hr,hs,rfl⟩
    let w := fun i => s (ρ.symm i) ^ (p^e)
    have hw : ∀ i, w i ≠ 0 := fun i => pow_ne_zero _ (hs _)
    let L := (mono ρ.symm w hw).toLinearMap
    have hi : Function.Injective L := (mono ρ.symm w hw).injective
    let R := (mono ρ s hs).toLinearMap
    have he : (galoisDual p e (C.map R)).map L = galoisDual p e C := by
      apply Submodule.eq_of_le_of_finrank_le
      · rintro _ ⟨x,hx,rfl⟩
        change x ∈ galoisDual p e (C.map R) at hx
        change L x ∈ galoisDual p e C
        rw [galois_mem] at hx ⊢
        intro y hy
        have h := hx (R y) ⟨y,hy,rfl⟩
        rw [← Equiv.sum_comp ρ]
        refine Eq.trans ?_ h
        apply sum_congr rfl
        intro i _
        change s (ρ.symm (ρ i))^(p^e)*x (ρ.symm (ρ i))*y (ρ i)^(p^e) =
          x i*(s i*y (ρ i))^(p^e)
        rw [ρ.symm_apply_apply,mul_pow]
        ring
      rw [← (Submodule.equivMapOfInjective L hi _).finrank_eq,galois_dim,galois_dim,
        ← (Submodule.equivMapOfInjective R (mono ρ s hs).injective C).finrank_eq]
    let t := fun i => w i * r (ρ.symm i)
    have ht : ∀ i, t i ≠ 0 := fun i => mul_ne_zero (hw i) (hr _)
    let M := (mono π r hr).toLinearMap
    have hc : L.comp M = (mono (ρ.symm.trans π) t ht).toLinearMap := by
      ext x i
      exact (mul_assoc (w i) (r (ρ.symm i)) (x (π (ρ.symm i)))).symm
    refine ⟨ρ.symm.trans π,t,ht,?_⟩
    have h := (Submodule.equivMapOfInjective L hi
      (A.map M ⊓ galoisDual p e (C.map R))).finrank_eq
    rw [Submodule.map_inf L hi,← Submodule.map_comp,hc,he] at h
    exact h
  · rintro ⟨π,r,hr,rfl⟩
    refine ⟨π,Equiv.refl _,r,fun _ => 1,hr,fun _ => one_ne_zero,?_⟩
    have he : (mono (Equiv.refl I) (fun _ => (1:F)) (fun _ => one_ne_zero)).toLinearMap =
        LinearMap.id := by
      ext x i
      exact one_mul (x i)
    rw [he,Submodule.map_id]

theorem class_best (A C : Code F I) :
    sSup (classScores p e A C) = best A (galoisDual p e C) := by rw [classes,best]

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
