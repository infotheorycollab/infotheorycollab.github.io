module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.GrsDual
public import Mathlib.FieldTheory.Perfect

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Polynomial Module
variable {F I : Type*} [Field F] (σ : F ≃+* F)

def twist (A : Code F I) : Code F I where
  carrier := {x | ∃ y ∈ A, ∀ i, σ (y i) = x i}
  add_mem' := by
    rintro x y ⟨x',hx,ex⟩ ⟨y',hy,ey⟩
    exact ⟨x'+y',A.add_mem hx hy,fun i => by simp [ex,ey]⟩
  zero_mem' := ⟨0,A.zero_mem,by simp⟩
  smul_mem' := by
    rintro a x ⟨y,hy,ey⟩
    exact ⟨σ.symm a • y,A.smul_mem _ hy,fun i => by simp [ey]⟩

variable [Fintype F] [Fintype I] {A : Code F I} {α : I → Option F} {v : I → F} {a b : ℕ}

theorem twist_dim (A : Code F I) : finrank F (twist σ A) = finrank F A := by
  classical
  let f : A → twist σ A := fun x => ⟨σ ∘ x.val,x.val,x.prop,fun _ => rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (funext fun i => σ.injective (congrFun (congrArg Subtype.val h) i))
    · rintro ⟨x,y,hy,e⟩
      exact ⟨⟨y,hy⟩,Subtype.ext (funext e)⟩
  let := Fintype.ofFinite A
  let := Fintype.ofFinite (twist σ A)
  have h := (Fintype.card_congr (Equiv.ofBijective f hf)).symm
  rw [Module.card_eq_pow_finrank (K := F) (V := twist σ A),
    Module.card_eq_pow_finrank (K := F) (V := A)] at h
  exact (Nat.pow_right_injective (Fintype.one_lt_card (α := F))) h

theorem twist_mds (ha : IsMDS A) : IsMDS (twist σ A) := by
  rintro x ⟨y,hy,e⟩ hx T hz
  rw [twist_dim]
  apply ha _ hy
  · intro h
    apply hx
    ext i
    rw [← e,h,Pi.zero_apply,map_zero]
  intro i hi
  exact σ.injective (by rw [e,hz i hi,map_zero])

omit [Fintype F] [Fintype I] in
theorem point_map (x : Option F) (a : ℕ) (f : F[X]) :
    point a (f.map σ.toRingHom) (x.map σ) = σ (point a f x) := by
  cases x with
  | none => exact coeff_map _ _
  | some x => exact eval_map_apply σ.toRingHom x

theorem twist_grs (ha : Function.Injective α) (hv : ∀ i, v i ≠ 0)
    (hn : a < Fintype.card I) :
    twist σ (grs α v a) = grs (Option.map σ ∘ α) (σ ∘ v) a := by
  have he : Function.Injective (Option.map σ) := by
    intro x y h
    cases x <;> cases y <;> simp_all
  apply Submodule.eq_of_le_of_finrank_le
  · rintro x ⟨y,hy,e⟩
    obtain ⟨f,hf,ef⟩ := mem_grs.mp hy
    refine mem_grs.mpr ⟨f.map σ.toRingHom,natDegree_map_le.trans hf,?_⟩
    intro i
    rw [Function.comp_apply,Function.comp_apply,point_map,← map_mul,ef,e]
  rw [twist_dim,grs_dim ha hv hn,grs_dim (he.comp ha) (by simp [hv]) hn]

def galoisDual (p e : ℕ) [Fact p.Prime] [CharP F p] (A : Code F I) :=
  twist (iterateFrobeniusEquiv F p e) (perp A)

theorem galois_dim (p e : ℕ) [Fact p.Prime] [CharP F p] (A : Code F I) :
    finrank F (galoisDual p e A) = Fintype.card I - finrank F A := by
  rw [galoisDual,twist_dim,dual_dim]

theorem galois_mds (p e : ℕ) [Fact p.Prime] [CharP F p] (ha : IsMDS A) :
    IsMDS (galoisDual p e A) := twist_mds _ ha.perp

theorem galois_grs (p e : ℕ) [Fact p.Prime] [CharP F p] (ha : Function.Injective α)
    (hv : ∀ i, v i ≠ 0) (hn : Fintype.card I = a+b+2) :
    ∃ w : I → F, (∀ i, w i ≠ 0) ∧ galoisDual p e (grs α v a) =
      grs (Option.map (fun x : F => x^(p^e)) ∘ α) w b := by
  obtain ⟨w,hw,he⟩ := grs_dual ha hv hn
  rw [galoisDual,he,twist_grs _ ha hw (by omega : b < Fintype.card I)]
  exact ⟨iterateFrobeniusEquiv F p e ∘ w,by simp [hw],rfl⟩

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
