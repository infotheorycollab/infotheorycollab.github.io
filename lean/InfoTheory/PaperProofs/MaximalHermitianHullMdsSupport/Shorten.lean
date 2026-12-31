module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Finset.Card

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Module
namespace LinearCode
variable {F I V : Type*} [Field F] [Fintype I] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {k q : ℕ}

/-- Every nonzero message has fewer than k zero positions. With message
dimension k and blocklength at least k this is the MDS criterion. -/
def MDS (C : V →ₗ[F] (I → F)) (k : ℕ) : Prop :=
  finrank F V = k ∧ k ≤ Fintype.card I ∧
    ∀ v : V, v ≠ 0 → ∀ T : Finset I, (∀ i ∈ T, C v i = 0) → T.card < k

omit [FiniteDimensional F V] in
theorem MDS.injective {C : V →ₗ[F] (I → F)} (h : MDS C k) : Function.Injective C := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hn
  have := h.2.2 v hn univ (by simp [hv])
  rw [card_univ] at this
  exact this.not_ge h.2.1

def entry (C : V →ₗ[F] (Option I → F)) : V →ₗ[F] F := (LinearMap.proj none).comp C

def drop (C : V →ₗ[F] (Option I → F)) : V →ₗ[F] (I → F) :=
  LinearMap.pi fun i => (LinearMap.proj (some i)).comp C

def shorten (C : V →ₗ[F] (Option I → F)) : LinearMap.ker (entry C) →ₗ[F] (I → F) :=
  (drop C).comp (LinearMap.ker (entry C)).subtype

omit [FiniteDimensional F V] in
theorem MDS.entry_ne {C : V →ₗ[F] (Option I → F)} (h : MDS C (k+1)) :
    entry C ≠ 0 := by
  classical
  intro he
  have hn := h.2.1
  rw [Fintype.card_option] at hn
  obtain ⟨T,_,hT⟩ := exists_subset_card_eq (show k ≤ (univ : Finset I).card by rw [card_univ];omega)
  let P : V →ₗ[F] (↥T → F) := LinearMap.pi fun i => (LinearMap.proj (some i.val)).comp C
  have hi : Function.Injective P := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hn
    have hh := h.2.2 v hn (insert none (T.image some)) (by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact DFunLike.congr_fun he v
      obtain ⟨i,hi₁,rfl⟩ := mem_image.mp hi
      exact congrFun hv ⟨i,hi₁⟩)
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective I),hT] at hh
    omega
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rw [h.1,finrank_pi,Fintype.card_coe,hT] at hd
  omega

theorem MDS.shorten {C : V →ₗ[F] (Option I → F)} (h : MDS C (k+1)) :
    MDS (LinearCode.shorten C) k := by
  classical
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero h.entry_ne
  rw [h.1] at hd
  have hn := h.2.1
  rw [Fintype.card_option] at hn
  refine ⟨Nat.add_right_cancel hd, by omega, ?_⟩
  intro v hv T hT
  have hh := h.2.2 v.val (fun he => hv (Subtype.ext he)) (insert none (T.image some)) (by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact v.prop
    obtain ⟨i,hi₁,rfl⟩ := mem_image.mp hi
    exact hT i hi₁)
  rw [card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective I)] at hh
  omega

omit [FiniteDimensional F V] in
theorem MDS.puncture {C : V →ₗ[F] (Option I → F)} (h : MDS C k) (hn : k ≤ Fintype.card I) :
    MDS (drop C) k := by
  classical
  refine ⟨h.1,hn,?_⟩
  intro v hv T hT
  have hh := h.2.2 v hv (T.image some) (by
    intro i hi
    obtain ⟨i,hi₁,rfl⟩ := mem_image.mp hi
    exact hT i hi₁)
  rwa [card_image_of_injective _ (Option.some_injective I)] at hh

def gram (q : ℕ) (C : V →ₗ[F] (I → F)) : V →ₗ[F] (V → F) where
  toFun v w := ∑ i, C v i * C w i ^ q
  map_add' := by
    intro x y
    ext z
    simp [add_mul,sum_add_distrib]
  map_smul' := by
    intro c x
    ext z
    simp [mul_sum,mul_assoc]

omit [FiniteDimensional F V] in
theorem gram_drop {C : V →ₗ[F] (Option I → F)} (h : gram q C = 0) (v w : V) :
    gram q (drop C) v w = -(entry C v * (entry C w)^q) := by
  have hh : ∑ i, C v i * C w i^q = 0 := congrFun (DFunLike.congr_fun h v) w
  rw [Fintype.sum_option] at hh
  exact eq_neg_of_add_eq_zero_right hh

omit [FiniteDimensional F V] in
theorem gram_shorten {C : V →ₗ[F] (Option I → F)} (h : gram q C = 0) :
    gram q (shorten C) = 0 := by
  ext v w
  change gram q (drop C) v.val w.val = 0
  rw [gram_drop h,LinearMap.mem_ker.mp v.prop,zero_mul,neg_zero]

theorem shorten_puncture {C : V →ₗ[F] (Option (Option I) → F)}
    (hn : Fintype.card I = 2*(q+1))
    (h : MDS C (q+2)) (hg : gram q C = 0) :
    let S := shorten C
    let G := drop S
    MDS G (q+1) ∧ Function.Injective G ∧
    (∀ v w, gram q G v w = -(entry S v * (entry S w)^q)) ∧
    finrank F (LinearMap.range (gram q G)) = 1 ∧ finrank F (LinearMap.ker (gram q G)) = q := by
  intro S G
  have hs : MDS S (q+1) := h.shorten
  have hG : MDS G (q+1) := hs.puncture (by omega)
  have hh := gram_drop (gram_shorten hg)
  have he : LinearMap.ker (gram q G) = LinearMap.ker (entry S) := by
    ext v
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro hv
      have h0 : gram q G v v = 0 := congrFun hv v
      rw [hh,neg_eq_zero] at h0
      by_contra hne
      exact mul_ne_zero hne (pow_ne_zero _ hne) h0
    · intro hv
      ext w
      change gram q G v w = 0
      rw [hh,hv,zero_mul,neg_zero]
  have h0 := Module.Dual.finrank_ker_add_one_of_ne_zero hs.entry_ne
  rw [hs.1,← he] at h0
  have hr := (gram q G).finrank_range_add_finrank_ker
  rw [hG.1] at hr
  exact ⟨hG,hG.injective,hh,by omega,by omega⟩

end LinearCode
end InfoTheory.PaperProofs.MaximalHermitianHullMds
