module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Schur
public import Mathlib.Data.Fintype.Pigeonhole
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Shorten
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Module
variable {F I : Type*} [Field F] [Fintype I] {A B : Code F I}

def IsMDS (A : Code F I) : Prop :=
  ∀ x ∈ A, x ≠ 0 → ∀ T : Finset I, (∀ i ∈ T, x i = 0) → T.card < finrank F A

theorem dim_le (A : Code F I) : finrank F A ≤ Fintype.card I := by
  simpa using Submodule.finrank_le A

theorem IsMDS.extend (h : IsMDS A) (T : Finset I) (ht : T.card = finrank F A) (z : I → F) :
    ∃ x ∈ A, ∀ i ∈ T, x i = z i := by
  let L : A →ₗ[F] (↥T → F) :=
    LinearMap.pi fun i => (LinearMap.proj i.val).comp A.subtype
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply Subtype.ext
    by_contra hn
    exact (h v.val v.property hn T (fun i h => congrFun hv ⟨i,h⟩)).ne ht
  have he : finrank F A = finrank F (↥T → F) := by rw [finrank_pi,Fintype.card_coe,ht]
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
    (fun i => z i.val)
  exact ⟨x,x.prop,fun i h => congrFun hx ⟨i,h⟩⟩

theorem IsMDS.perp (h : IsMDS A) : IsMDS (Relative.perp A) := by
  classical
  intro y hy hy' T hz
  rw [dual_dim]
  by_contra! hn
  obtain ⟨U,hu,hcard⟩ := exists_subset_card_eq hn
  let V := univ \ U
  have hv : V.card = finrank F A := by
    unfold V
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hcard,Nat.sub_sub_self (dim_le A)]
  apply hy'
  apply dotProduct_eq_zero
  intro z
  obtain ⟨x,hx,he⟩ := h.extend V hv z
  rw [dotProduct_comm]
  apply Eq.trans _ (mem_dual.mp hy _ hx)
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ U
  · rw [hz i (hu hi),mul_zero,mul_zero]
  · rw [he i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)]

theorem dual_ceiling (A B : Code F I) (he : best A B = finrank F A) :
    best (perp B) (perp A) = finrank F (perp B) := by
  obtain ⟨π,r,hr,h⟩ := (ceiling A B).mp he
  apply (ceiling _ _).mpr
  refine ⟨π.symm,fun i => r (π.symm i),fun _ => hr _,?_⟩
  intro y hy
  apply mem_dual.mpr
  intro x hx
  have hh := mem_dual.mp hy _ (h x hx)
  rw [dotProduct,← Equiv.sum_comp π]
  apply Eq.trans _ hh
  apply sum_congr rfl
  intro i _
  simp [mul_comm,mul_left_comm,mul_assoc]

theorem ceiling_dual_iff (A B : Code F I) :
    best A B = finrank F A ↔ best (perp B) (perp A) = finrank F (perp B) := by
  refine ⟨dual_ceiling A B,?_⟩
  intro h
  have he := dual_ceiling _ _ h
  rw [dual_dual,dual_dual] at he
  exact he

omit [Fintype I] in
theorem full_one (h : IsMDS A) (ha : finrank F A = 1) {x : I → F}
    (hx : x ∈ A) (hne : x ≠ 0) : ∀ i, x i ≠ 0 := by
  intro i hi
  have := h _ hx hne {i} (by simpa using hi)
  rw [ha,card_singleton] at this
  omega

variable [Fintype F]

theorem no_full_two (h : IsMDS B) (hb : finrank F B = 2)
    (hn : Fintype.card I = Fintype.card F + 1) {x : I → F} (hx : x ∈ B) (hh : ∀ i, x i ≠ 0) :
    False := by
  classical
  have hsub : B ≤ Submodule.span F {x} := by
    intro y hy
    let f := fun i => y i/x i
    obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by omega)
    have hz : y-f i • x = 0 := by
      by_contra h'
      have hw := h _ (B.sub_mem hy (B.smul_mem (f i) hx)) h' {i,j} (by
        intro k hk
        rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        rcases mem_insert.mp hk with rfl|hk
        · exact sub_eq_zero.mpr (div_mul_cancel₀ _ (hh _)).symm
        rw [mem_singleton.mp hk,he]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ (hh _)).symm)
      rw [hb,card_pair hij] at hw
      omega
    rw [sub_eq_zero.mp hz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have he := (Submodule.finrank_mono hsub).trans (finrank_span_le_card ({x} : Set (I → F)))
  simp [hb] at he

theorem no_nesting (hA : IsMDS A) (hB : IsMDS B) (ha : finrank F A = 1)
    (hb : finrank F B = 2) (hn : Fintype.card I = Fintype.card F + 1) :
    best A B ≠ finrank F A := by
  intro he
  obtain ⟨π,r,hr,h⟩ := (ceiling A B).mp he
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show A ≠ ⊥ by intro h; rw [h,finrank_bot] at ha;omega)
  exact no_full_two hB hb hn (h _ hx) (fun i => mul_ne_zero (hr _) (full_one hA ha hx hne _))

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
