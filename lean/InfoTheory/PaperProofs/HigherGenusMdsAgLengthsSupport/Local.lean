module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Realize
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Universal
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
open Finset Module
open scoped Classical
noncomputable section
variable {F K L W P J : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Fintype P] [Fintype J] {d g : ℕ}

/-- All places, including those over infinity. Degree of a principal
divisor vanishes on every sufficiently large finite set of places. -/
structure Places (F K W : Type*) [Field F] [Field K] [Algebra F K] where
  ord : W → AddValuation K (WithTop ℤ)
  const : ∀ v a, 0 ≤ ord v (algebraMap F K a)
  deg : W → ℕ
  formula : ∀ f : K, f ≠ 0 → ∃ a : W → ℤ, (∀ v, ord v f = a v) ∧
    ∀ s : Finset W, ∃ t : Finset W, s ⊆ t ∧ ∑ v ∈ t, a v * deg v = 0

namespace Places
variable (C : Places F K W) (H : W → ℕ)

def poles : Poles F K where
  space n :=
    { carrier := {f | ∀ v, ((-((n:ℤ)*H v):ℤ) : WithTop ℤ) ≤ C.ord v f}
      zero_mem' := by intro v; rw [AddValuation.map_zero]; exact le_top
      add_mem' := by
        intro a b ha hb v
        exact (le_min (ha v) (hb v)).trans ((C.ord v).map_add a b)
      smul_mem' := by
        intro a b hb v
        rw [Algebra.smul_def,AddValuation.map_mul]
        exact (hb v).trans (le_add_of_nonneg_left (C.const v a)) }
  one := by intro v; simp [AddValuation.map_one]
  mul := by
    intro n m a b ha hb v
    rw [AddValuation.map_mul,Nat.cast_add,add_mul,neg_add,WithTop.coe_add]
    exact add_le_add (ha v) (hb v)

def regular (v : W) : Subalgebra F K where
  carrier := {f | 0 ≤ C.ord v f}
  algebraMap_mem' := C.const v
  zero_mem' := by change 0 ≤ C.ord v 0; rw [AddValuation.map_zero]; exact le_top
  one_mem' := by change 0 ≤ C.ord v 1; rw [AddValuation.map_one]
  add_mem' {a b} ha hb := (le_min ha hb).trans ((C.ord v).map_add a b)
  mul_mem' {a b} ha hb := by
    change 0 ≤ C.ord v (a*b)
    rw [AddValuation.map_mul]
    exact add_nonneg ha hb

omit [Fintype F] in
lemma regular_at {v : W} (h : H v = 0) {n : ℕ} {f : K} (hf : f ∈ (C.poles H).space n) :
    f ∈ C.regular v := by
  change 0 ≤ C.ord v f
  simpa [h] using hf v

omit [Fintype F] in
lemma zero_degree (budget : ∀ t : Finset W, ∑ v ∈ t, H v * C.deg v ≤ 2*g)
    {f : K} (hne : f ≠ 0) {n : ℕ} (hf : f ∈ (C.poles H).space n)
    (s : Finset W) (hz : ∀ v ∈ s, 0 < C.ord v f) :
    ∑ v ∈ s, C.deg v ≤ n*(2*g) := by
  obtain ⟨a,ha,hs⟩ := C.formula f hne
  obtain ⟨t,ht,he⟩ := hs s
  have hu (v : W) : 0 ≤ a v + (n:ℤ)*H v := by
    have hb := hf v
    rw [ha] at hb
    exact neg_le_iff_add_nonneg.mp (WithTop.coe_le_coe.mp hb)
  have hh : (∑ v ∈ s, (C.deg v:ℤ)) ≤ ∑ v ∈ t, (a v + (n:ℤ)*H v)*C.deg v := by
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg ht
      (fun v _ _ => mul_nonneg (hu v) (by positivity)))
    intro v hv
    have hb := hz v hv
    rw [ha,← WithTop.coe_zero,WithTop.coe_lt_coe] at hb
    exact le_mul_of_one_le_left (by positivity) (by
      have : 0 ≤ (n:ℤ)*H v := by positivity
      omega)
  simp_rw [add_mul,mul_assoc] at hh
  rw [sum_add_distrib,he,zero_add,← mul_sum] at hh
  exact_mod_cast hh.trans (mul_le_mul_of_nonneg_left
    (show (∑ v ∈ t, (H v:ℤ)*C.deg v) ≤ 2*(g:ℤ) by exact_mod_cast budget t) (by positivity))

end Places

lemma map_moore (F : Type*) [Fintype F] {R : Type*} [CommRing R] (φ : R →+* K) (u : Fin d → R) :
    φ (Matrix.of fun i j : Fin d => u j ^ (Fintype.card F ^ i.val)).det =
      moore F (fun i => φ (u i)) := by
  rw [RingHom.map_det,moore]
  congr 1
  ext i j
  simp

namespace Places
variable {C : Places F K W} {H : W → ℕ} {v : W}

def value (φ : C.regular v →ₐ[F] L) (x : K) : L :=
  if h : x ∈ C.regular v then φ ⟨x,h⟩ else 0

def ev (φ : C.regular v →ₐ[F] L) (h : H v = 0) : (C.poles H).space 1 →ₗ[F] L :=
  φ.toLinearMap.comp (Submodule.inclusion (show (C.poles H).space 1 ≤
    (C.regular v).toSubmodule from fun _ hf => C.regular_at H h hf))

lemma specialize (φ : C.regular v →ₐ[F] L) (h : H v = 0)
    (u : Fin d → (C.poles H).space 1) :
    value φ (moore F fun i => (u i : K)) = moore F (fun i => ev φ h (u i)) := by
  let w : Fin d → C.regular v := fun i => ⟨u i, C.regular_at H h (u i).property⟩
  have he := map_moore (F := F) (C.regular v).val.toRingHom w
  change _ = moore F (fun i => (u i:K)) at he
  rw [← he]
  have hh (a : C.regular v) : value φ a = φ a := by simp [value,a.property]
  change value φ (↑((Matrix.of fun i j : Fin d => w j ^ (Fintype.card F ^ i.val)).det) : K) = _
  rw [hh]
  exact map_moore (F := F) φ.toRingHom w

variable (C H) (D : Paths P J g (Fintype.card F)) (l : List P) (d : ℕ)

/-- Local maps are only defined at regular places with residue field
embedding into L. Neither a map from the function field to L nor a
global affine chart is required. -/
structure Chart (L : Type*) [Field L] [Algebra F L] where
  place : P ↪ W
  degree : ∀ u, C.deg (place u) = D.degree u
  finite : FiniteDimensional F ((C.poles H).space 1)
  rr : finrank F ((C.poles H).space 1) + D.weight l = g-1
  budget : ∀ t : Finset W, ∑ v ∈ t, H v * C.deg v ≤ 2*g
  residue : ∀ u ∈ D.placesAt d, H (place u) = 0 → C.regular (place u) →ₐ[F] L
  vanish : ∀ u hu hz, ∀ a, residue u hu hz a = 0 → 0 < C.ord (place u) a
  jump : ∀ u ∈ D.activated l d, ∀ (hu : u ∈ D.placesAt d) (hz : H (place u) = 0),
    g ≤ finrank F (LinearMap.ker (ev (residue u hu hz) hz)) + D.weight l + d

namespace Chart
variable {C H D l d} (A : Chart C H D l d L)
def support := univ.filter fun u => H (A.place u) ≠ 0

lemma outside {u : P} (h : u ∉ A.support) : H (A.place u) = 0 := by
  simpa [support] using h

lemma small : A.support.card ≤ 2*g := by
  have hh := A.budget (A.support.map A.place)
  rw [sum_map] at hh
  calc
    _ = ∑ _u ∈ A.support, 1 := by simp
    _ ≤ _ := (sum_le_sum (fun u hu => Nat.succ_le_of_lt (Nat.mul_pos
      (Nat.pos_of_ne_zero (mem_filter.mp hu).2) (by rw [A.degree]; exact D.pos u)))).trans hh

def toStep : RRStep F K L D l d where
  B := C.poles H
  finite := A.finite
  rr := A.rr
  supp := A.support
  small := A.small
  ev u := if hu : u ∈ D.placesAt d then
    if hz : H (A.place u) = 0 then ev (A.residue u hu hz) hz else 0 else 0
  kernel u hu h := by
    have hm : u ∈ D.placesAt d := (mem_filter.mp hu).1
    rw [dite_eq_left hm,dite_eq_left (A.outside h)]
    exact A.jump u hu hm _
  value f u := if hu : u ∈ D.placesAt d then
    if hz : H (A.place u) = 0 then value (A.residue u hu hz) f else 0 else 0
  specialize u hu h w := by
    simp only [dite_eq_left hu,dite_eq_left (A.outside h)]
    exact specialize _ _ w
  zeros n f hf hn := by
    let s := (D.placesAt d).filter fun u => u ∉ A.support ∧
      (if hu : u ∈ D.placesAt d then
        if hz : H (A.place u) = 0 then value (A.residue u hu hz) f else 0 else 0) = 0
    have hh : ∀ v ∈ s.map A.place, 0 < C.ord v f := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
      obtain ⟨hm,h,hz⟩ := mem_filter.mp hu
      have hr := C.regular_at H (A.outside h) hf
      simp only [dite_eq_left hm,dite_eq_left (A.outside h),value,dite_eq_left hr] at hz
      exact A.vanish u hm (A.outside h) ⟨f,hr⟩ hz
    have he := C.zero_degree H A.budget hn hf _ hh
    rw [sum_map,sum_congr rfl (show ∀ u ∈ s, C.deg (A.place u) = d from
      fun u hu => (A.degree u).trans (mem_filter.mp (mem_filter.mp hu).1).2),
      sum_const,smul_eq_mul,mul_comm] at he
    exact he
end Chart
end Places

variable [AddCommGroup J]

omit [Fintype J] in
/-- Use the degree-two Riemann–Roch equation and the cardinality of a
complete linear system, counting even non-split divisors. It suffices to
bound the split part of each system. -/
theorem canonical_intersection (theta : Finset J) (canonical : J)
    (ell comp : J → ℕ)
    (rr : ∀ z, ell z = 1 + comp (canonical-z))
    (degZero : ∀ z, 0 < comp z → z = 0)
    (sys : J → Finset (Multiset J))
    (split : ∀ a ∈ theta, ∀ b ∈ theta, ({a,b} : Multiset J) ∈ sys (a+b))
    (bound : ∀ z, (sys z).card * (Fintype.card F - 1) ≤ Fintype.card F ^ ell z - 1)
    (δ : J) (hd : δ ≠ 0) : (theta.filter fun a => a+δ ∈ theta).card ≤ 2 := by
  apply genus_two_intersection theta canonical _ δ hd
  intro a ha b hb c hc d hd' he hac had
  by_contra h
  have hzero : comp (canonical-(a+b)) = 0 := by
    by_contra! hn
    exact h (sub_eq_zero.mp (degZero _ (Nat.pos_of_ne_zero hn))).symm
  have hn := bound (a+b)
  rw [rr,hzero,add_zero,pow_one] at hn
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hs : (sys (a+b)).card ≤ 1 := Nat.le_of_mul_le_mul_right
    (by rw [one_mul]; exact hn) (by omega : 0 < Fintype.card F - 1)
  have hh := Finset.card_le_one.mp hs _ (split a ha b hb) ({c,d} : Multiset J) (by rw [he]; exact split c hc d hd')
  have hm : a ∈ ({c,d} : Multiset J) := hh ▸ (by simp : a ∈ ({a,b} : Multiset J))
  simp [hac,had] at hm

namespace Sampling
open Real
variable {X V : Type*} [Fintype X] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {theta : Finset J} {r h : ℕ} {t c : ℝ}

/-- Uniform fixed-dimension packaging, with local chart witnesses required
only at non-live prefixes. -/
theorem from_charts (x : X ↪ J) (Z : ZetaData g t)
    (hg : 2 ≤ g) (ht : 4*(g:ℝ) ≤ t) (ht' : densityCost g ≤ t) (hq : t^2 = Fintype.card F)
    (hJ : Z.classes = Fintype.card J) (hT : theta.card ≤ (univ.image Z.effective).card)
    (C : Places F K W) (D : J → Paths P J g (Fintype.card F))
    (cover : ∀ δ ≠ 0, theta.filter (fun a => a+δ ∈ theta) ⊆ (D δ).ends [] (g-1))
    (step : ∀ δ ≠ 0, ∀ l d, 1 ≤ d → (D δ).weight l + d ≤ g-1 → ¬ (D δ).live l →
      ∃ H, Nonempty (Places.Chart C H (D δ) l d L))
    (hk : g+2 ≤ h+1) (hp : 0 < c) (hr : 2*exp 1 ≤ (r:ℝ))
    (drl : DLR h r c) (hsize : threshold h (sparsity g) ≤ Fintype.card F)
    (hx : Fintype.card F ≤ 2*Fintype.card X)
    (hq' : exp 1 ≤ (Fintype.card F:ℝ))
    (hl : costBound h (sparsity g) r c * ((h+g+3:ℕ):ℝ)^h ≤ Fintype.card F)
    (A : ∀ (n : ℕ) (y : Fin n ↪ X), h+g+3 ≤ n →
      DivisorSpaces F V (fun i => x (y i)) Set.univ (theta : Set J) g (h+1)) :
    ∃ (n : ℕ) (y : Fin n ↪ X) (hn : h+g+3 ≤ n) (b : J),
      (Fintype.card F:ℝ)*log (Fintype.card F) ≤ costBound h (sparsity g) r c * (n:ℝ)^h ∧
      MeetsSingleton (LinearMap.range ((A n y hn).eval b)) (h+1) := by
  have s := sparse_of_zeta (theta := theta) Z hg ht ht' hq hJ hT (by
    intro δ hδ
    apply theta_intersection K L hg (D δ) _ _ (cover δ hδ)
    intro l d hd hw he
    obtain ⟨H,⟨R⟩⟩ := step δ hδ l d hd hw he
    exact ⟨R.toStep⟩)
  exact universal x s hg hk (by unfold sparsity; omega) hp hr drl hsize hx hq' hl
    (fun n y hn => (A n y hn).codes (by omega) (by omega))
end Sampling
end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
