module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Orthogonal

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Module
variable {F I : Type*} [Field F] [Fintype I] {A B : Code F I}

theorem scoreLower (A B : Code F I) :
    finrank F A + finrank F B ≤ Fintype.card I + best A B := by
  obtain ⟨π,r,hr,h⟩ := achieved A B
  let f := (mono π r hr).toLinearMap
  have hi : Function.Injective f := (mono π r hr).injective
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (A.map f) B
  rw [← (Submodule.equivMapOfInjective f hi A).finrank_eq] at hh
  rw [h,← hh]
  exact Nat.add_le_add_right (dim_le _) _

variable [Fintype F]

theorem full_obstruction (hA : IsMDS A) (hB : IsMDS B) (hn : Fintype.card I = Fintype.card F+1)
    (hd : (finrank F A = 1 ∧ finrank F B = 2) ∨
      (finrank F A+1 = Fintype.card F ∧ finrank F B = Fintype.card F)) :
    best A B = finrank F A-1 := by
  have hu := scoreBound A B _ (achieved A B)
  rcases hd with hd|hd
  · have := no_nesting hA hB hd.1 hd.2 hn
    omega
  · have hh := no_nesting hB.perp hA.perp (by rw [dual_dim];omega) (by rw [dual_dim];omega) hn
    have h' := mt (dual_ceiling A B) hh
    have := scoreLower A B
    omega

theorem boundary_one (hA : IsMDS A) (hB : IsMDS B) (hn : Fintype.card I ≤ Fintype.card F)
    (ha : finrank F A = 1) (hb : 1 ≤ finrank F B) :
    best A B = finrank F A := by
  classical
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show A ≠ ⊥ by intro h; rw [h,finrank_bot] at ha;omega)
  have hx' := full_one hA ha hx hne
  have hcoord : ∀ i, ∃ y ∈ B, y i ≠ 0 := by
    intro i
    have he : (univ.erase i).card ≥ finrank F B-1 := by
      rw [card_erase_of_mem (mem_univ _),card_univ]
      have := dim_le B
      omega
    obtain ⟨U,hU,hu⟩ := exists_subset_card_eq he
    obtain ⟨y,hy,he⟩ := hB.extend (insert i U)
      (by rw [card_insert_of_notMem (fun h => (mem_erase.mp (hU h)).1 rfl),hu];omega)
      (fun _ => 1)
    exact ⟨y,hy,(he _ (mem_insert_self _ _)).trans_ne one_ne_zero⟩
  obtain ⟨y,hy,hy'⟩ := avoid B hcoord univ (by rwa [card_univ])
  have hspan : A = Submodule.span F {x} := by
    symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem x A).mpr hx)
    rw [ha,finrank_span_singleton hne]
  apply (ceiling _ _).mpr
  refine ⟨Equiv.refl I,fun i => y i/x i,fun i => div_ne_zero (hy' i (mem_univ _)) (hx' _),?_⟩
  intro z hz
  rw [hspan,Submodule.mem_span_singleton] at hz
  obtain ⟨c,rfl⟩ := hz
  have he : (fun i => y i/x i * (c • x) ((Equiv.refl I) i)) = c • y := by
    ext i
    rw [Equiv.refl_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm,
      div_mul_cancel₀ _ (hx' i)]
  rw [he]
  exact B.smul_mem _ hy

theorem boundary (hA : IsMDS A) (hB : IsMDS B) (hn : Fintype.card I ≤ Fintype.card F)
    (hd : (finrank F A = 1 ∧ 1 ≤ finrank F B) ∨
      (finrank F B+1 = Fintype.card I ∧ finrank F A < Fintype.card I)) :
    best A B = finrank F A := by
  rcases hd with hd|hd
  · exact boundary_one hA hB hn hd.1 hd.2
  · exact (ceiling_dual_iff A B).mpr (boundary_one hB.perp hA.perp hn (by rw [dual_dim];omega)
      (by rw [dual_dim];omega))
end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
