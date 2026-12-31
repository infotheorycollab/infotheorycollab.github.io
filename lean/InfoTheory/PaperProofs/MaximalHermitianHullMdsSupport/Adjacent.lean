module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Quadratic

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Polynomial Module
variable {F I : Type*} [Field F] [Fintype F] [Fintype I] {α β : I → Option F} {u v : I → F} {a : ℕ}

theorem adjacent_lower (hα : Function.Injective α) (hβ : Function.Injective β)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hn : Fintype.card I = Fintype.card F+1) (ha : a+2 ≤ Fintype.card F) :
    a ≤ best (grs α u a) (grs β v (a+1)) := by
  let f := Equiv.ofBijective α (full_bijective hα hn)
  let g := Equiv.ofBijective β (full_bijective hβ hn)
  let π := g.trans f.symm
  have hπ : ∀ i, α (π i) = β i := fun i => f.apply_symm_apply _
  let r := fun i => v i/u (π i)
  have hr : ∀ i, r i ≠ 0 := fun i => div_ne_zero (hv i) (hu _)
  let T := (encode β v a).comp (degreeLT F a).subtype
  have hd : ∀ p : degreeLT F a, p.val.natDegree ≤ a := by
    intro p
    exact lt_iff.mp (degreeLT_mono (Nat.le_succ a) p.prop)
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    apply Subtype.ext
    exact point_unique hβ (T := univ) (by rw [card_univ];omega : a < univ.card)
      (hd p) (fun i _ => (mul_eq_zero.mp (congrFun hp i)).resolve_left (hv i))
  let A := grs α u a
  let B := grs β v (a+1)
  let L := (mono π r hr).toLinearMap
  have hs : LinearMap.range T ≤ (A.map L ⊓ B : Code F I) := by
    rintro _ ⟨p,rfl⟩
    constructor
    · refine ⟨encode α u a p.val,⟨p.val,lt_iff.mpr (hd p),rfl⟩,?_⟩
      ext i
      change r i * (u (π i) * point a p.val (α (π i))) = v i * point a p.val (β i)
      rw [hπ,← mul_assoc,div_mul_cancel₀ _ (hu _)]
    · refine mem_grs.mpr ⟨p.val,(hd p).trans (by omega),?_⟩
      intro i
      change _ = v i * point a p.val (β i)
      cases β i with
      | some _ => rfl
      | none =>
        have h : p.val.degree < a := mem_degreeLT.mp p.prop
        rw [point,point,coeff_eq_zero_of_degree_lt h,
          coeff_eq_zero_of_degree_lt (h.trans (by exact_mod_cast Nat.lt_succ_self a))]
  have hl := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hi,(degreeLTEquiv F a).finrank_eq,finrank_pi,Fintype.card_fin] at hl
  exact hl.trans (le_csSup (show BddAbove (scores A B) from ⟨finrank F A,fun h hh =>
    scoreBound A B h hh⟩) ⟨π,r,hr,rfl⟩)

theorem adjacent_criterion (hα : Function.Injective α) (hβ : Function.Injective β)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hn : Fintype.card I = Fintype.card F+1) (ha : a+2 ≤ Fintype.card F) (hq : 2 < Fintype.card F) :
    best (grs α u a) (grs β v (a+1)) = finrank F (grs α u a) ↔
      Fintype.card F % 2 = 0 ∧ (a = 1 ∨ a+3 = Fintype.card F) := by
  by_cases he : a = 0 ∨ a+2 = Fintype.card F
  · have hh := full_obstruction (grs_mds hα hu (by omega : a < Fintype.card I))
      (grs_mds hβ hv (by omega : a+1 < Fintype.card I)) hn
      (by rw [grs_dim hα hu (by omega),grs_dim hβ hv (by omega)];omega)
    rw [hh,grs_dim hα hu (by omega)]
    have h3 : Fintype.card F = 3 → Fintype.card F % 2 ≠ 0 := by omega
    omega
  by_cases h : a = 1
  · subst a
    simpa using quadratic hα hβ hu hv hn
  by_cases h' : a+3 = Fintype.card F
  · obtain ⟨x,hx,ex⟩ := grs_dual hα hu (show Fintype.card I = a+2+2 by omega)
    obtain ⟨y,hy,ey⟩ := grs_dual (a := a+1) (b := 1) hβ hv (show Fintype.card I = (a+1)+1+2 by omega)
    rw [ceiling_dual_iff,ex,ey,quadratic hβ hα hy hx hn]
    simp [h']
  by_cases hn' : a+1+(a+1) < Fintype.card I
  · rw [rigid hα hβ hu hv (by omega) (by omega) hn' (by omega)]
    simp [hn,h,h']
  rw [dual_rigid hα hβ hu hv (by omega) (by omega) (by omega) (by omega)]
  simp [hn,h,h']

theorem adjacent (hα : Function.Injective α) (hβ : Function.Injective β)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hn : Fintype.card I = Fintype.card F+1) (ha : a+2 ≤ Fintype.card F) (hq : 2 < Fintype.card F) :
    best (grs α u a) (grs β v (a+1)) =
      if Fintype.card F % 2 = 0 ∧ (a = 1 ∨ a+3 = Fintype.card F) then a+1 else a := by
  have hh := adjacent_criterion hα hβ hu hv hn ha hq
  have hl := adjacent_lower hα hβ hu hv hn ha
  have hu' := scoreBound (grs α u a) (grs β v (a+1)) _ (achieved _ _)
  rw [grs_dim hα hu (by omega)] at hh hu'
  split <;> omega

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
