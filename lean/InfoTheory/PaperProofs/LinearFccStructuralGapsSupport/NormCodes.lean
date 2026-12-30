module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.NormLemmas
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Multilinear moments and the cubic and quartic extension codes.
A product of one affine factor per competing location separates a support
of size at most m + 1 once all squarefree conjugate moments are available. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K L Q E A : Type} [Field K] [Field L] [Field Q] [Field E]
    {m : ℕ} {ι : Type} [Fintype ι] [AddCommGroup A] [Module K A]

def checks (K : Type) [Field K] {A : Type} [AddCommGroup A] [Module K A] (H : ι → A) :
    (ι → K) →ₗ[K] A where
  toFun c := ∑ i, c i • H i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' b x := by simp [mul_smul,smul_sum]

def CodeParams (K : Type) [Field K] [DecidableEq K] {A : Type} [AddCommGroup A]
    [Module K A] (H : ι → A) (n ρ d : ℕ) :=
  Fintype.card ι = n ∧
  n ≤ finrank K (LinearMap.ker (checks K H)) + ρ ∧
  ∀ c ∈ LinearMap.ker (checks K H), c ≠ 0 → d ≤ hammingNorm c

theorem check_bound [DecidableEq K] [FiniteDimensional K A]
    {H : ι → A} {n ρ d : ℕ} (hn : Fintype.card ι = n) (hr : finrank K A ≤ ρ)
    (hd : ∀ c, checks K H c = 0 → c ≠ 0 → d ≤ hammingNorm c) : CodeParams K H n ρ d := by
  have h := (checks K H).finrank_range_add_finrank_ker
  rw [finrank_pi,hn] at h
  have hle := (checks K H).range.finrank_le
  exact ⟨hn,by omega,hd⟩

theorem checks_pair {B : Type} [AddCommGroup B] [Module K B] (c : ι → K)
    (f : ι → A) (g : ι → B) :
    checks K (fun i => (f i,g i)) c = (checks K f c,checks K g c) := by
  simp [checks,Prod.fst_sum,Prod.snd_sum,Prod.ext_iff]

variable [Algebra K L]

def vanishes (c : ι → K) (f : ι → L) : Prop := ∑ i, algebraMap K L (c i) * f i = 0

theorem checks_iff (c : ι → K) (f : ι → L) :
    checks K f c = 0 ↔ vanishes c f := by simp [checks,vanishes,Algebra.smul_def]

theorem vanish_prod_sub {c : ι → K} {X : Fin m → ι → L}
    (h : ∀ S : Finset (Fin m), vanishes c (fun y => ∏ i ∈ S, X i y))
    (S : Finset (Fin m)) (b : Fin m → L) :
    vanishes c (fun y => ∏ i ∈ S, (X i y - b i)) := by
  unfold vanishes
  simp_rw [sub_eq_add_neg,Finset.prod_add (fun i => X i _) (fun i => -b i),mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro T _
  simp_rw [←mul_assoc,← sum_mul]
  exact mul_eq_zero_of_left (h T) _

theorem squarefree_distance [DecidableEq K] {c : ι → K} {X : Fin m → ι → L}
    (hi : ∀ i, Function.Injective (X i))
    (h : ∀ S : Finset (Fin m), vanishes c (fun y => ∏ i ∈ S, X i y))
    (hc : c ≠ 0) : m+2 ≤ hammingNorm c := by
  classical
  by_contra! hn
  let T := univ.filter fun i => c i ≠ 0
  have ht : T.card < m+2 := hn
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hc
  change c x ≠ 0 at hx
  have hm : x ∈ T := mem_filter.mpr ⟨mem_univ _,hx⟩
  let U := T.erase x
  have hu : U.card ≤ m := by unfold U; rw [card_erase_of_mem hm]; omega
  let e : ↥U ↪ Fin m := U.equivFin.toEmbedding.trans (Fin.castLEEmb hu)
  let S := U.attach.image e
  let b := Function.extend e (fun y => X (e y) y) (fun _ => 0)
  have hh := vanish_prod_sub h S b
  unfold vanishes at hh
  rw [sum_eq_single x] at hh
  · refine (mul_ne_zero ((map_ne_zero (algebraMap K L)).mpr hx) ?_) hh
    apply prod_ne_zero_iff.mpr
    intro i hmem
    obtain ⟨z,_,rfl⟩ := mem_image.mp hmem
    have hb : b (e z) = X (e z) z := e.injective.extend_apply _ _ _
    rw [hb]
    exact sub_ne_zero.mpr ((hi _).ne (Ne.symm (mem_erase.mp z.property).1))
  · intro y _ hxy
    by_cases hcy : c y = 0
    · simp [hcy]
    let z : ↥U := ⟨y,mem_erase.mpr ⟨hxy,mem_filter.mpr ⟨mem_univ _,hcy⟩⟩⟩
    have hb : b (e z) = X (e z) y := e.injective.extend_apply _ _ _
    dsimp only
    rw [prod_eq_zero (f := fun i => X i y - b i) (mem_image.mpr ⟨z,mem_attach _ _,rfl⟩ : e z ∈ S)
      (show X (e z) y - b (e z) = 0 by rw [hb,sub_self]),mul_zero]
  · simp

section Rotations
variable [Fintype Q] [Fintype L] [Algebra K Q] [Algebra Q L] [IsScalarTower K Q L]

def conjugate (Q L : Type) [Field Q] [Field L] [Fintype Q] [Fintype L] [Algebra Q L]
    (i : ℕ) := FiniteField.frobeniusAlgEquivOfAlgebraic Q L ^ i

theorem conjugate_exp (Q : Type) [Field Q] [Fintype Q] [Algebra Q L] (i : ℕ) (x : L) :
    conjugate Q L i x = x ^ (Fintype.card Q ^ i) := by
  rw [conjugate, AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

def rotated (Q : Type) [Field Q] [Fintype Q] [Algebra Q L] (c : L → K) (S : Finset (Fin m)) :=
  vanishes c (fun x => ∏ i ∈ S, conjugate Q L i.val x)

theorem rotate [NeZero m] (hd : finrank Q L = m) {c : L → K} {S : Finset (Fin m)}
    (h : rotated Q c S) (a : Fin m) : rotated Q c (S.image (a + ·)) := by
  unfold rotated vanishes at *
  have he := congrArg (conjugate Q L a.val) h
  rw [map_zero,map_sum] at he
  refine Eq.trans (sum_congr rfl fun x _ => ?_) he
  dsimp only
  rw [map_mul,map_prod,prod_image (add_right_injective a).injOn]
  have hc : conjugate Q L a.val (algebraMap K L (c x)) = algebraMap K L (c x) := by
    rw [IsScalarTower.algebraMap_apply K Q L,AlgEquiv.commutes]
  rw [hc]
  congr 1
  apply prod_congr rfl
  intro i _
  unfold conjugate
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic Q L
  have ho : orderOf σ = m := (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic Q L).trans hd
  rw [← AlgEquiv.mul_apply, ← pow_add,Fin.val_add]
  exact DFunLike.congr_fun (show σ ^ ((a.val+i.val)%m) = σ ^ (a.val+i.val) from by
    conv => lhs; arg 2; arg 2; rw [← ho]
    exact pow_mod_orderOf _ _) x

theorem norm_moment (hd : finrank Q L = m) {c : L → K}
    (h : checks K (Algebra.norm Q : L → Q) c = 0) :
    rotated Q c (univ : Finset (Fin m)) := by
  have he := congrArg (algebraMap Q L) ((checks_iff _ _).mp h)
  rw [map_zero,map_sum] at he
  unfold rotated vanishes
  refine Eq.trans (sum_congr rfl fun x _ => ?_) he
  simp only [map_mul,FiniteField.algebraMap_norm_eq_prod_pow,hd,Nat.card_eq_fintype_card,
    IsScalarTower.algebraMap_apply K Q L,conjugate_exp,prod_range]

theorem const_moment (Q : Type) [Field Q] [Fintype Q] [Algebra Q L] {c : L → K}
    (h : checks K (fun _ : L => (1:K)) c = 0) :
    rotated Q c (∅ : Finset (Fin m)) := by
  have h' : ∑ x, c x = 0 := by simpa [checks] using h
  simp [rotated,vanishes,←map_sum,h']

theorem norm3_orbit (S : Finset (Fin 3)) : ∃ a : Fin 3, S = ∅ ∨ S = univ ∨
    S = ({0} : Finset (Fin 3)).image (a + ·) ∨
    S = ({0,1} : Finset (Fin 3)).image (a + ·) := by
  revert S
  decide

theorem norm4_orbit (S : Finset (Fin 4)) : ∃ a : Fin 4, S = ∅ ∨ S = univ ∨
    S = ({0} : Finset (Fin 4)).image (a + ·) ∨
    S = ({0,1} : Finset (Fin 4)).image (a + ·) ∨
    S = ({0,2} : Finset (Fin 4)).image (a + ·) ∨
    S = ({0,1,2} : Finset (Fin 4)).image (a + ·) := by
  revert S
  decide

omit [Algebra K Q] [IsScalarTower K Q L] in
theorem norm_distance [DecidableEq K] {c : L → K}
    (h : ∀ S : Finset (Fin m), rotated Q c S) (hn : c ≠ 0) : m+2 ≤ hammingNorm c :=
  squarefree_distance (X := fun i : Fin m => ⇑(conjugate Q L i.val))
    (fun i => (conjugate Q L i.val).injective) h hn

/-- Theorem 4(1), cubic extension checks. -/
theorem cubic_code [Fintype K] [DecidableEq K]
    (Q L : Type) [Field Q] [Field L] [Fintype Q] [Fintype L]
    [Algebra K Q] [Algebra Q L] [Algebra K L] [IsScalarTower K Q L]
    {s : ℕ} (hs : finrank K Q = s) (hd : finrank Q L = 3) :
    CodeParams K (fun x : L => ((1 : K), x, x^(Fintype.card Q+1),Algebra.norm Q x))
      (Fintype.card Q ^ 3) (7*s+1) 5 := by
  have hd' : finrank K L = s*3 := by rw [←finrank_mul_finrank K Q L,hs,hd]
  apply check_bound (by rw [Module.card_eq_pow_finrank (K := Q),hd])
  · simp only [Module.finrank_prod,finrank_self,hd',hs]
    omega
  intro c hc hn
  simp only [checks_pair,Prod.mk.injEq,Prod.zero_eq_mk] at hc
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hc
  apply norm_distance (Q := Q) (m := 3) _ hn
  intro S
  obtain ⟨a,ha⟩ := norm3_orbit S
  rcases ha with rfl|rfl|rfl|rfl
  · exact const_moment Q h₀
  · exact norm_moment hd h₃
  · apply rotate hd _ a
    simpa [rotated,vanishes,conjugate_exp,checks_iff] using h₁
  · apply rotate hd _ a
    simpa [rotated,vanishes,conjugate_exp,checks_iff,pow_add,mul_comm] using h₂

/-- Theorem 4(2). The opposite conjugate pair check is a quadratic norm
into E, the subfield of order Q². -/
theorem quartic_code [Fintype K] [DecidableEq K]
    (Q E L : Type) [Field Q] [Field E] [Field L] [Fintype Q] [Fintype E] [Fintype L]
    [Algebra K Q] [Algebra Q L] [Algebra K L] [IsScalarTower K Q L]
    [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    {s : ℕ} (hs : finrank K Q = s) (hd : finrank Q L = 4) (he : finrank E L = 2) :
    (∀ x : L, algebraMap E L (Algebra.norm E x) = x ^ (Fintype.card Q ^ 2 + 1)) ∧
    CodeParams K (fun x : L => ((1 : K), x, x^(Fintype.card Q+1),
      x^(Fintype.card Q^2+Fintype.card Q+1), Algebra.norm E x, Algebra.norm Q x))
      (Fintype.card Q ^ 4) (15*s+1) 6 := by
  have hd' : finrank K L = s*4 := by rw [←finrank_mul_finrank K Q L,hs,hd]
  have he' : finrank K E = s*2 := by
    have h := finrank_mul_finrank K E L
    rw [hd',he] at h
    omega
  have hq : Fintype.card E = Fintype.card Q ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := K) (V := E),Module.card_eq_pow_finrank (K := K)
      (V := Q),hs,he',pow_mul]
  have hnorm (x : L) : algebraMap E L (Algebra.norm E x) = x ^ (Fintype.card Q ^ 2 + 1) := by
    rw [FiniteField.algebraMap_norm_eq_pow_sum,he,Nat.card_eq_fintype_card,hq]
    simp [sum_range_succ,add_comm]
  refine ⟨hnorm,check_bound (by rw [Module.card_eq_pow_finrank (K := Q),hd]) ?_ ?_⟩
  · simp only [Module.finrank_prod,finrank_self,hd',he',hs]
    omega
  intro c hc hn
  simp only [checks_pair,Prod.mk.injEq,Prod.zero_eq_mk] at hc
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hc
  apply norm_distance (Q := Q) (m := 4) _ hn
  intro S
  obtain ⟨a,ha⟩ := norm4_orbit S
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · exact const_moment Q h₀
  · exact norm_moment hd h₅
  · apply rotate hd _ a
    simpa [rotated,vanishes,conjugate_exp,checks_iff] using h₁
  · apply rotate hd _ a
    simpa [rotated,vanishes,conjugate_exp,checks_iff,pow_add,mul_comm] using h₂
  · apply rotate hd _ a
    have h := congrArg (algebraMap E L) ((checks_iff _ _).mp h₄)
    rw [map_zero,map_sum] at h
    simpa [rotated,vanishes,conjugate_exp,hnorm,IsScalarTower.algebraMap_apply K E L,
      pow_add,mul_comm] using h
  · apply rotate hd _ a
    simpa [rotated,vanishes,conjugate_exp,checks_iff,pow_add,mul_assoc,mul_comm,mul_left_comm]
      using h₃

end Rotations
end InfoTheory.PaperProofs.LinearFccStructuralGaps
end
