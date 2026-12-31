module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.AffineSchur
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Galois

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Polynomial Module
variable {F I : Type*} [Field F] [Fintype F] [Fintype I] {α β : I → Option F} {u v : I → F} {a b c : ℕ}

theorem collapse (hα : Function.Injective α) (hβ : Function.Injective β)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hq : Fintype.card I ≤ Fintype.card F) (hn : Fintype.card I = b+1+c)
    (hc : 2 ≤ c) (ht : 2*c+1 ≤ Fintype.card I) (hf : failure (Fintype.card I) c < 1) :
    best (grs α u 1) (grs β v b) = 2 := by
  obtain ⟨w,hw,he⟩ := grs_dual hβ hv (show Fintype.card I = b+(c-1)+2 by omega)
  obtain ⟨x,h,hx,hx',ex⟩ := to_affine hα hu hq (show 1 < Fintype.card I by omega)
  obtain ⟨y,k,hy,hy',ey⟩ := to_affine hβ hw hq (show c-1 < Fintype.card I by omega)
  have hh := affine_collapse hx hy hx' hy' ht hc hf hq
  rw [← ex,← ey,← he,dual_dual,grs_dim hα hu (by omega)] at hh
  exact hh

theorem dual_collapse (hα : Function.Injective α) (hβ : Function.Injective β)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hq : Fintype.card I ≤ Fintype.card F) (hn : Fintype.card I = b+3)
    (ha : 1 ≤ a) (ht : 3*(a+1)+1 ≤ Fintype.card I) :
    best (grs α u a) (grs β v b) = finrank F (grs α u a) := by
  let d := Fintype.card I-a-2
  obtain ⟨x,hx,ex⟩ := grs_dual hα hu (show Fintype.card I = a+d+2 by unfold d;omega)
  obtain ⟨y,hy,ey⟩ := grs_dual hβ hv (show Fintype.card I = b+1+2 by omega)
  rw [ceiling_dual_iff,ex,ey,grs_dim hβ hy (by omega)]
  exact collapse hβ hα hy hx hq (by unfold d;omega) (by omega) (by omega)
    (small_failure (by omega : 2 ≤ a+1) ht)

theorem sharp [DecidableEq I] (hβ : Function.Injective β) (hv : ∀ i, v i ≠ 0)
    (hn : Fintype.card I = Fintype.card F+1) :
    ∃ A B : Code F I, best A B ≠ finrank F A ∧ ∃ π : Equiv.Perm I,
      finrank F (schur A (perp B) π) < Fintype.card I ∧ ∀ i, Pi.single i 1 ∉ schur A (perp B) π := by
  have hq := Fintype.one_lt_card (α := F)
  let w := fun _ : I => (1:F)
  have hw : ∀ i, w i ≠ 0 := fun _ => one_ne_zero
  let A := grs β w 0
  let B := grs β v 1
  have hA := grs_mds hβ hw (by omega : 0 < Fintype.card I)
  have hB := grs_mds hβ hv (by omega : 1 < Fintype.card I)
  have dA : finrank F A = 1 := grs_dim hβ hw (by omega : 0 < Fintype.card I)
  have dB : finrank F B = 2 := grs_dim hβ hv (by omega : 1 < Fintype.card I)
  refine ⟨A,B,no_nesting hA hB dA dB hn,Equiv.refl I,?_⟩
  have hs : schur A (perp B) (Equiv.refl I) ≤ perp B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨f,hf,he⟩ := mem_grs.mp hx
    have hx' : (fun i => x ((Equiv.refl I) i)*y i) = f.coeff 0 • y := by
      ext i
      rw [Equiv.refl_apply,← he,eq_C_of_natDegree_le_zero hf]
      cases β i <;> simp [w,point]
    rw [hx']
    exact (perp B).smul_mem _ hy
  refine ⟨(Submodule.finrank_mono hs).trans_lt (by rw [dual_dim,dB];omega),?_⟩
  intro i hi
  have h := hB.perp _ (hs hi) (fun e => (one_ne_zero (α := F)) (by simpa using congrFun e i))
    (univ.erase i) (fun j hj => Pi.single_eq_of_ne (mem_erase.mp hj).1 _)
  rw [dual_dim,dB,card_erase_of_mem (mem_univ _),card_univ] at h
  omega

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
