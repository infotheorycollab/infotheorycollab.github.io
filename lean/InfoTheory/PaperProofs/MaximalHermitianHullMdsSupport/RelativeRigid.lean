module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.RationalMap
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.GrsDual
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Construct
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Polynomial Module
variable {F I : Type*} [Field F] [Fintype I] {a b d : ℕ} {α β : I → Option F} {u v : I → F}

omit [Fintype I] in
theorem scores_swap (A B : Code F I) : scores A B ⊆ scores B A := by
  rintro _ ⟨π,r,hr,rfl⟩
  let s := fun i => (r (π.symm i))⁻¹
  have hs : ∀ i, s i ≠ 0 := fun i => inv_ne_zero (hr _)
  let f := (mono π r hr).toLinearMap
  let g := (mono π.symm s hs).toLinearMap
  have hg : Function.Injective g := (mono π.symm s hs).injective
  have he : g.comp f = LinearMap.id := by
    ext x i
    exact congrFun ((mono π r hr).symm_apply_apply x) i
  refine ⟨π.symm,s,hs,?_⟩
  have h := (Submodule.equivMapOfInjective g hg (A.map f ⊓ B)).finrank_eq
  rw [Submodule.map_inf g hg,← Submodule.map_comp,he,Submodule.map_id,inf_comm A] at h
  exact h

omit [Fintype I] in
theorem best_swap (A B : Code F I) : best A B = best B A :=
  congrArg sSup (Set.Subset.antisymm (scores_swap A B) (scores_swap B A))

variable [Fintype F]

omit [Field F] in
theorem full_bijective (hβ : Function.Injective β) (hn : Fintype.card I = Fintype.card F+1) :
    Function.Bijective β := (Fintype.bijective_iff_injective_and_card β).mpr
      ⟨hβ,by rw [Fintype.card_option,hn]⟩

theorem avoids_iff (hβ : Function.Injective β) :
    Avoids β d ↔ (Fintype.card I = Fintype.card F+1 → d ≠ 1) := by
  classical
  constructor
  · rintro ⟨U,hu,hw⟩ hn rfl
    have he : ∀ z, point 1 U z ≠ 0 := by
      intro z
      obtain ⟨i,rfl⟩ := (full_bijective hβ hn).2 z
      exact hw i
    obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hu
    have ha : a ≠ 0 := by simpa [point] using he none
    apply he (some (-b/a))
    simp [point,mul_div_cancel₀ _ ha]
  · intro h
    by_cases hn : Fintype.card I = Fintype.card F+1
    · rcases show d = 0 ∨ 1 < d by have := h hn; omega with rfl|hd
      · exact ⟨1,by simp,fun i => by cases β i <;> simp [point]⟩
      obtain ⟨P,hp,he,hz⟩ := rootless (F := F) hd
      refine ⟨P,he.le,?_⟩
      intro i
      cases β i with
      | none => exact (show P.coeff d ≠ 0 by rw [← he,coeff_natDegree,hp.leadingCoeff];exact one_ne_zero)
      | some x => exact hz x
    have hne : ¬Function.Surjective β := by
      intro hs
      exact hn ((Fintype.card_of_bijective ⟨hβ,hs⟩).trans Fintype.card_option)
    unfold Function.Surjective at hne
    push Not at hne
    obtain ⟨x,hx⟩ := hne
    obtain ⟨P,hp,he⟩ := linear_zero x
    refine ⟨P^d,by rw [natDegree_pow]; simpa using Nat.mul_le_mul_left d hp,?_⟩
    intro i
    have hh := point_pow hp d (β i)
    rw [mul_one] at hh
    rw [hh]
    exact pow_ne_zero _ (fun e => hx i ((he _).mp e))

theorem rigid (hα : Function.Injective α) (hβ : Function.Injective β)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (ha : 1 ≤ a) (hab : a ≤ b) (hn : b+b < Fintype.card I) (hd : b < a+a) :
    best (grs α u a) (grs β v b) = finrank F (grs α u a) ↔
      ProjectiveMap α β 1 ∧ (Fintype.card I = Fintype.card F+1 → b-a ≠ 1) := by
  rw [rational_map hα hβ hu hv ha hab hn,← avoids_iff hβ]
  constructor
  · rintro ⟨d,hd',h,hm,hw⟩
    have he : d = 1 := by
      by_contra! he
      have := Nat.mul_le_mul_left a (show 2 ≤ d by omega)
      omega
    simpa [he] using And.intro hm hw
  · rintro ⟨hm,hw⟩
    exact ⟨1,le_rfl,by simpa using hab,hm,by simpa using hw⟩

theorem pgl_symm (hα : Function.Injective α) (hβ : Function.Injective β)
    (hn : 2 < Fintype.card I) :
    ProjectiveMap α β 1 ↔ ProjectiveMap β α 1 := by
  let w := fun _ : I => (1:F)
  have hw : ∀ i, w i ≠ 0 := fun _ => one_ne_zero
  have hh : ∀ {γ δ : I → Option F}, Function.Injective γ → Function.Injective δ →
      (best (grs γ w 1) (grs δ w 1) = 2 ↔ ProjectiveMap γ δ 1) := by
    intro γ δ hγ hδ
    have he := rigid hγ hδ hw hw (a := 1) (b := 1) le_rfl le_rfl hn (by decide)
    simpa [grs_dim hγ hw (by omega : 1 < Fintype.card I)] using he
  rw [← hh hα hβ,← hh hβ hα,best_swap]

theorem dual_rigid (hα : Function.Injective α) (hβ : Function.Injective β)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hab : a ≤ b) (hb : b+3 ≤ Fintype.card I) (hn : Fintype.card I ≤ a+a+3)
    (hd : b+b+3 ≤ Fintype.card I+a) :
    best (grs α u a) (grs β v b) = finrank F (grs α u a) ↔
      ProjectiveMap α β 1 ∧ (Fintype.card I = Fintype.card F+1 → b-a ≠ 1) := by
  let m := Fintype.card I-b-2
  let k := Fintype.card I-a-2
  obtain ⟨x,hx,ex⟩ := grs_dual hα hu (show Fintype.card I = a+k+2 by unfold k;omega)
  obtain ⟨y,hy,ey⟩ := grs_dual hβ hv (show Fintype.card I = b+m+2 by unfold m;omega)
  rw [ceiling_dual_iff,ex,ey,rigid hβ hα hy hx (by unfold m;omega) (by unfold m k;omega)
    (by unfold k;omega) (by unfold k m;omega),pgl_symm hβ hα (by omega),
    show k-m = b-a by unfold k m;omega]

theorem equal_grs (hα : Function.Injective α) (hβ : Function.Injective β)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (ha : 1 ≤ a) (hn : a+3 ≤ Fintype.card I) :
    best (grs α u a) (grs β v a) = finrank F (grs α u a) ↔ ProjectiveMap α β 1 := by
  by_cases h : a+a < Fintype.card I
  · simpa using rigid hα hβ hu hv ha le_rfl h (by omega)
  simpa using dual_rigid hα hβ hu hv (a := a) le_rfl hn (by omega) (by omega)

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
