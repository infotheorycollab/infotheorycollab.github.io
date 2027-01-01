module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Realize

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
open Finset Module
open scoped Classical
noncomputable section
variable {J D W F V K : Type*} [AddCommGroup J] [AddCommGroup D]
  [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [Field K] [Algebra F K] {n g k : ℕ}

/-- Divisors and the class map relative to a degree-one divisor. Only
orders of nonzero functions have mathematical content. -/
structure Divisors (J D W K : Type*) [AddCommGroup J] [AddCommGroup D] [Field K] where
  ord : W → D →+ ℤ
  degree : D →+ ℤ
  cls : D →+ J
  principal : K → D
  positive : ∀ E, (∀ w, 0 ≤ ord w E) → 0 ≤ degree E
  principal_iff : ∀ E, degree E = 0 ∧ cls E = 0 ↔ ∃ f ≠ 0, principal f = E

namespace Divisors
variable (A : Divisors J D W K)

def eff (E : D) := ∀ w, 0 ≤ A.ord w E

def theta (g : ℕ) : Set J :=
  {a | ∃ E, A.eff E ∧ A.degree E = (g:ℤ)-1 ∧ A.cls E = a}

lemma sections (G : D) :
    (∃ f ≠ 0, A.eff (G + A.principal f)) ↔
      ∃ E, A.eff E ∧ A.degree E = A.degree G ∧ A.cls E = A.cls G := by
  constructor
  · rintro ⟨f,hf,he⟩
    obtain ⟨hd,hc⟩ := (A.principal_iff _).mpr ⟨f,hf,rfl⟩
    exact ⟨_,he,by rw [map_add,hd,add_zero],by rw [map_add,hc,add_zero]⟩
  rintro ⟨E,he,hd,hc⟩
  obtain ⟨f,hf,h⟩ := (A.principal_iff (E-G)).mp
    ⟨by rw [map_sub,hd,sub_self],by rw [map_sub,hc,sub_self]⟩
  exact ⟨f,hf,by rwa [h,add_sub_cancel]⟩

/-- Coordinates on L(G), local evaluation at degree-one places and
disjoint representatives. The same coordinate vector space is used
for each rational class, with a separate basis choice for each. -/
structure Atlas (F V : Type*) [Field F] [AddCommGroup V] [Module F V] [Algebra F K]
    (rat : Set J) (n g k : ℕ) where
  point : Fin n ↪ W
  atom : Fin n → D
  degree : ∀ i, A.degree (atom i) = 1
  order : ∀ w i, A.ord w (atom i) = if point i = w then 1 else 0
  G : J → D
  deg : ∀ b ∈ rat, A.degree (G b) = (k:ℤ)+g-1
  rep : ∀ b ∈ rat, A.cls (G b) = b
  disjoint : ∀ b ∈ rat, ∀ i, A.ord (point i) (G b) = 0
  rank : finrank F V + g = k+g-1+1
  basis : J → V →ₗ[F] K
  inj : ∀ b ∈ rat, Function.Injective (basis b)
  range : ∀ b ∈ rat, ∀ f ≠ 0, f ∈ LinearMap.range (basis b) ↔ A.eff (G b + A.principal f)
  ev : J → V →ₗ[F] (Fin n → F)
  local_zero : ∀ b ∈ rat, ∀ v ≠ 0, ∀ i, ev b v i = 0 ↔
    0 < A.ord (point i) (A.principal (basis b v))

namespace Atlas
variable {A} {rat : Set J} (T : A.Atlas F V rat n g k) {b : J}

def x (i : Fin n) := A.cls (T.atom i)

def subspace (b : J) (S : Finset (Fin n)) : Submodule F V where
  carrier := {v | ∀ i ∈ S, T.ev b v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv i hi
    rw [map_add,Pi.add_apply,hu i hi,hv i hi,add_zero]
  smul_mem' := by
    intro a v hv i hi
    rw [map_smul,Pi.smul_apply,hv i hi,smul_zero]

def cut (b : J) (S : Finset (Fin n)) := T.G b - ∑ i ∈ S, T.atom i

omit [FiniteDimensional F V] in
lemma deg_cut (hb : b ∈ rat) (S : Finset (Fin n)) :
    A.degree (T.cut b S) = (k:ℤ)+g-1-S.card := by
  simp [cut,map_sum,T.degree,T.deg b hb]

omit [FiniteDimensional F V] in
lemma eff_cut (S : Finset (Fin n)) (E : D) :
    A.eff (E - ∑ i ∈ S, T.atom i) ↔ A.eff E ∧ ∀ i ∈ S, 0 < A.ord (T.point i) E := by
  have he (w : W) : A.ord w (E - ∑ i ∈ S, T.atom i) =
      A.ord w E - (if w ∈ S.map T.point then 1 else 0) := by
    rw [map_sub,map_sum]
    simp_rw [T.order]
    have hh := sum_map S T.point (fun z => if z = w then (1:ℤ) else 0)
    rw [← hh,sum_ite_eq']
  constructor
  · intro h
    constructor
    · intro w
      have hw := h w
      rw [he] at hw
      split at hw <;> omega
    intro i hi
    have hw := h (T.point i)
    rw [he,ite_eq_left (mem_map.mpr ⟨i,hi,rfl⟩)] at hw
    omega
  rintro ⟨h,h'⟩ w
  rw [he]
  split
  · rename_i hw
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
    have := h' i hi
    omega
  simpa using h w

lemma cut_iff (hb : b ∈ rat) (S : Finset (Fin n)) :
    0 < finrank F (T.subspace b S) ↔
      ∃ E, A.eff E ∧ A.degree E = A.degree (T.cut b S) ∧ A.cls E = A.cls (T.cut b S) := by
  rw [← A.sections,finrank_pos_iff_exists_ne_zero]
  have hh (v : V) (hv : v ≠ 0) : A.eff (T.cut b S + A.principal (T.basis b v)) ↔
      A.eff (T.G b + A.principal (T.basis b v)) ∧ v ∈ T.subspace b S := by
    rw [cut,sub_add_eq_add_sub,T.eff_cut]
    refine and_congr Iff.rfl ?_
    change _ ↔ ∀ i ∈ S, T.ev b v i = 0
    simp_rw [map_add,T.disjoint b hb,zero_add,T.local_zero b hb v hv]
  constructor
  · rintro ⟨⟨v,hv⟩,hn⟩
    have hv' : v ≠ 0 := fun h => hn (Subtype.ext h)
    have hf : T.basis b v ≠ 0 := fun h => hv' (T.inj b hb (h.trans (map_zero _).symm))
    exact ⟨_,hf,(hh v hv').mpr ⟨(T.range b hb _ hf).mp ⟨v,rfl⟩,hv⟩⟩
  rintro ⟨f,hf,he⟩
  have hr := he
  rw [cut,sub_add_eq_add_sub,T.eff_cut] at hr
  obtain ⟨v,rfl⟩ := (T.range b hb _ hf).mpr hr.1
  have hv : v ≠ 0 := by intro h; rw [h,map_zero] at hf; contradiction
  exact ⟨⟨v,((hh v hv).mp he).2⟩,fun h => hv (congrArg Subtype.val h)⟩

def toSpaces : DivisorSpaces F V T.x rat (A.theta g) g k where
  eval := T.ev
  sections := T.subspace
  rank := T.rank
  vanish _ _ _ _ := Iff.rfl
  negative b hb S hs := by
    apply Submodule.finrank_eq_zero.mp
    by_contra! hn
    obtain ⟨E,he,hd,_⟩ := (T.cut_iff hb S).mp (Nat.pos_of_ne_zero hn)
    have := A.positive E he
    rw [T.deg_cut hb] at hd
    omega
  effective b hb S hs := by
    rw [T.cut_iff hb,T.deg_cut hb,hs,show (k:ℤ)+g-1-k = g-1 by ring]
    simp only [theta,Set.mem_ofPred_eq,cut,map_sub,map_sum,T.rep b hb,x]
end Atlas
end Divisors
end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
