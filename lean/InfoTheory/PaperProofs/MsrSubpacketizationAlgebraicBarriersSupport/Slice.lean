module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Groups
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.LeftIdeal

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Transfer
open Module Finset
variable {F V W I R S : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [Ring R] [Ring S] [Algebra F R] [Algebra F S] {s b : ℕ}

structure Slice (s : ℕ) (X : R) where
  P : R
  D : Fin s → R
  proj : Fits P P
  into : ∀ t, Fits P (D t)
  full : ∑ t : Fin s, X^t.val * D t = 1
  split : ∀ t j : Fin s, D t * X^j.val * P = if t = j then P else 0

namespace Slice
variable {X : R} (M : Slice s X)

def lift (φ : R →ₐ[F] S) : Slice s (φ X) where
  P := φ M.P
  D t := φ (M.D t)
  proj := by unfold Fits;rw [← map_mul,M.proj]
  into t := by unfold Fits;rw [← map_mul,M.into]
  full := by simpa using congrArg φ M.full
  split t j := by simpa [apply_ite] using congrArg φ (M.split t j)

theorem cyclic : ∃ D : ℕ → R, (∀ t, Fits M.P (D t)) ∧ value X s D = 1 := by
  let D (t : ℕ) := if ht : t < s then M.D ⟨_,ht⟩ else 0
  refine ⟨D,fun t => ?_,?_⟩
  · unfold D;split;exact M.into _;exact Fits.zero _
  unfold value
  rw [← Fin.sum_univ_eq_sum_range]
  simpa [D] using M.full

theorem rank {A : Module.End F V} (L : Slice s A) :
    s * finrank F (LinearMap.range L.P) = finrank F V := by
  let H := LinearMap.range L.P
  let f : (Fin s → H) →ₗ[F] V :=
    { toFun := fun x => ∑ t, (A^t.val) (x t).val
      map_add' := by intros;simp [sum_add_distrib]
      map_smul' := by intros;simp [smul_sum] }
  let g : V → (Fin s → H) := fun y t => ⟨L.D t y,⟨_,LinearMap.congr_fun (L.into t) y⟩⟩
  have hgf : Function.LeftInverse g f := by
    intro x
    funext t
    apply Subtype.ext
    change L.D t (∑ j, (A^j.val) (x j).val) = (x t).val
    rw [map_sum,sum_eq_single t]
    · obtain ⟨y,hy⟩ := (x t).property
      rw [← hy]
      exact LinearMap.congr_fun (by rw [L.split,ite_eq_left rfl] : L.D t * A^t.val * L.P = L.P) y
    · intro j _ hj
      obtain ⟨y,hy⟩ := (x j).property
      rw [← hy]
      exact LinearMap.congr_fun ((L.split t j).trans (ite_eq_right hj.symm)) y
    simp
  have hfg : Function.RightInverse g f := by
    intro y
    have ht := LinearMap.congr_fun L.full y
    rw [LinearMap.sum_apply] at ht
    exact ht
  have he := (LinearEquiv.ofBijective f ⟨hgf.injective,hfg.surjective⟩).finrank_eq
  simpa [finrank_pi_fintype] using he

end Slice

structure Power (F V I : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (s b : ℕ) extends Family F V I s b where
  X : I → Module.End F V
  unit : ∀ i, IsUnit (X i)
  power : ∀ i t, (A i t).toLinearMap = (X i)^t.val

namespace Power
variable (C : Power F V I s b)

def synthesis (i : I) : (Fin s → C.H i) →ₗ[F] V where
  toFun x := ∑ t, (C.A i t) (x t).val
  map_add' := by intros;simp [sum_add_distrib]
  map_smul' := by intros;simp [smul_sum]

theorem bij (i : I) : Function.Bijective (C.synthesis i) := by
  have hi : Function.Injective (C.synthesis i) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    funext j
    apply Subtype.ext
    apply (C.A i j).injective
    change C.A i j (x j).val = C.A i j 0
    rw [map_zero]
    exact sum_indep_zero (C.split i) (fun t => C.A i t (x t).val)
      (fun t => ⟨_,(x t).property,rfl⟩) hx j
  have hd : finrank F (Fin s → C.H i) = finrank F V := by
    simp [finrank_pi_fintype,C.dimH,C.ambient,mul_comm]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := C.synthesis i) hd).mp hi⟩

def inv (i : I) := (LinearEquiv.ofBijective (C.synthesis i) (C.bij i)).symm
def coeff (i : I) (t : Fin s) : Module.End F V :=
  (C.H i).subtype.comp ((LinearMap.proj t).comp (C.inv i).toLinearMap)

theorem extract (i : I) (j t : Fin s) (v : C.H i) :
    C.coeff i t (((C.X i)^j.val) v.val) = if t = j then v.val else 0 := by
  have he : C.synthesis i (Pi.single j v) = ((C.X i)^j.val) v.val := by
    rw [← C.power]
    change ∑ k, C.A i k ((Pi.single j v : Fin s → C.H i) k).val = _
    rw [sum_eq_single j]
    · simp
    · intro k _ hk;rw [Pi.single_eq_of_ne hk];simp
    simp
  have hi : C.inv i (C.synthesis i (Pi.single j v)) = Pi.single j v :=
    (LinearEquiv.ofBijective (C.synthesis i) (C.bij i)).symm_apply_apply _
  rw [← he]
  change (C.inv i _ t).val = _
  rw [hi]
  by_cases ht : t = j
  · simp [ht]
  simp [ht]

def zeroStep (C : Power F V I s b) : Fin s := ⟨0,by have := C.hs;omega⟩

theorem projection (i : I) (x : V) (hx : x ∈ C.H i) : C.coeff i C.zeroStep x = x := by
  simpa [zeroStep] using C.extract i C.zeroStep C.zeroStep ⟨x,hx⟩

def slice (i : I) : Slice s (C.X i) where
  P := C.coeff i C.zeroStep
  D := C.coeff i
  proj := LinearMap.ext fun x => C.projection i _ (C.inv i x C.zeroStep).property
  into t := LinearMap.ext fun x => C.projection i _ (C.inv i x t).property
  full := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    simp_rw [← C.power]
    exact (LinearEquiv.ofBijective (C.synthesis i) (C.bij i)).apply_symm_apply x
  split t j := by
    apply LinearMap.ext
    intro x
    have he := C.extract i j t (C.inv i x C.zeroStep)
    by_cases ht : t = j
    · rw [ite_eq_left ht];rw [ite_eq_left ht] at he;exact he
    rw [ite_eq_right ht];rw [ite_eq_right ht] at he;exact he

theorem preserve (i j : I) (hij : i ≠ j) : Preserves (C.slice i).P (C.X j) := by
  let t : Fin s := ⟨1,by have := C.hs;omega⟩
  intro Y hy
  apply LinearMap.ext
  intro x
  change C.coeff i C.zeroStep (C.X j (Y x)) = C.X j (Y x)
  apply C.projection
  have hm : Y x ∈ C.H i := by
    rw [← show (C.slice i).P (Y x) = Y x from LinearMap.congr_fun hy x]
    exact (C.inv i (Y x) C.zeroStep).property
  have he : (C.A j t).toLinearMap = C.X j := (C.power j t).trans (pow_one _)
  rw [← he]
  exact (C.fix j i hij.symm t).le (Submodule.mem_map_of_mem hm)

end Power

def plain (I R : Type) [Ring R] : Mode I R where
  P := 1
  Q _ := 1
  w _ := 1
  pp := one_mul _
  qp _ := one_mul _
  qq _ := one_mul _

theorem plain_valid {A : I → R} (h : ∀ i, IsUnit (A i)) :
    (plain I R).valid A := fun i =>
  ⟨h i,fun _ _ => one_mul _,fun _ => 1,fun _ => one_mul _,by simp [plain,value]⟩

namespace Power
variable (C : Power F V I s b) [DecidableEq I]

def failed (i : I) : Mode I (Module.End F V) where
  P := (C.slice i).P
  Q j := if j = i then 1 else (C.slice i).P
  w j := if j = i then s else 1
  pp := (C.slice i).proj
  qp j := by split;exact one_mul _;exact (C.slice i).proj
  qq j := by split;exact one_mul _;exact (C.slice i).proj

theorem failed_valid (i : I) : (C.failed i).valid C.X := by
  intro j
  refine ⟨C.unit j,?_⟩
  by_cases h : j = i
  · subst j
    simp only [failed]
    exact ⟨fun _ _ => one_mul _,(C.slice i).cyclic⟩
  simp only [failed,ite_eq_right h]
  exact ⟨C.preserve i j (Ne.symm h),fun _ => (C.slice i).P,fun _ => (C.slice i).proj,by simp [value]⟩

theorem failed_card (i : I) (T : Finset I) (hi : i ∈ T) :
    (∑ j ∈ T, (C.failed i).w j) = T.card-1+s := by
  rw [← add_sum_erase _ _ hi]
  have he : (∑ j ∈ T.erase i, (C.failed i).w j) = (T.erase i).card := by
    calc
      _ = ∑ _j ∈ T.erase i, (1 : ℕ) := sum_congr rfl (fun j hj => ite_eq_right (mem_erase.mp hj).1)
      _ = _ := by simp
  rw [he,card_erase_of_mem hi,add_comm]
  simp [failed]

def modes : Option I → Mode I (Module.End F V)
  | none => plain _ _
  | some i => C.failed i

theorem ready [Fintype I] [Fintype F]
    (hq : (Fintype.card I + 1) * 2 ^ Fintype.card I *
      (Fintype.card I * s * (finrank F V * finrank F V)) + 1 < Fintype.card F) :
    ∃ A : I → Module.End F V, (∀ i, IsUnit (A i)) ∧
      (∀ T : Finset I, Interp A T T.card 1 (fun _ => 1)) ∧
      (∀ i T, i ∈ T → Interp A T (T.card-1+s) (C.slice i).P (C.failed i).Q) ∧
      (∀ i j, i ≠ j → Preserves (C.slice i).P (A j)) := by
  have hv : ∀ j, (C.modes j).valid C.X := by
    rintro (_ | j)
    · exact plain_valid C.unit
    exact C.failed_valid j
  have hw : ∀ j i, (C.modes j).w i ≤ s := by
    have hs := C.hs
    rintro (_ | j) i
    · change 1 ≤ s;omega
    simp only [modes,failed]
    split <;> omega
  obtain ⟨r,hr,ha⟩ := Mode.simultaneous (F := F) C.X C.modes s hv hw (by
    simpa [Module.End,finrank_linearMap] using hq)
  refine ⟨fun i => r i • C.X i,fun i => ?_,fun T => ?_,fun i T hi => ?_,?_⟩
  · change IsUnit (r i • C.X i)
    rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr (hr i)).map (algebraMap F (Module.End F V))).mul (C.unit i)
  · simpa [Mode.works,modes,plain] using ha none T
  · have he := ha (some i) T
    unfold Mode.works at he
    rw [modes,C.failed_card _ _ hi] at he
    exact he
  intro i j hij Y hy
  rw [smul_mul_assoc]
  exact (C.preserve i j hij Y hy).smul _

