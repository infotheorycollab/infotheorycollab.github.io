module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Local
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Sections
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.Order.WithTop.Untop0

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Places
open scoped Classical
noncomputable section

variable {F K W : Type*} [Field F] [Field K] [Algebra F K] (C : Places F K W)

abbrev Divisor (W : Type*) := W →₀ ℤ

/-- The integer order of a nonzero function. -/
def intOrder (w : W) (f : K) : ℤ := (C.ord w f).untop₀

lemma coe_intOrder (w : W) {f : K} (hf : f ≠ 0) :
    (C.intOrder w f : WithTop ℤ) = C.ord w f := by
  obtain ⟨a, ha, _⟩ := C.formula f hf
  simp [intOrder, ha w]

/-- The degree of a divisor is the sum of its coefficients weighted by residue degree. -/
def divisorDegree : Divisor W →+ ℤ :=
  Finsupp.liftAddHom fun w =>
    { toFun := fun n => n * C.deg w
      map_zero' := zero_mul _
      map_add' := fun _ _ => add_mul _ _ _ }

lemma divisorDegree_apply (D : Divisor W) :
    C.divisorDegree D = ∑ w ∈ D.support, D w * C.deg w :=
  Finsupp.liftAddHom_apply _ _

variable (finiteSupport : ∀ f : K, f ≠ 0 → (Function.support fun w => C.intOrder w f).Finite)

/-- Principal divisors constitute an additive image of the multiplicative group of functions. -/
def principalDivisor : Additive Kˣ →+ Divisor W where
  toFun u := Finsupp.ofSupportFinite (fun w => C.intOrder w (u.toMul : K))
    (finiteSupport _ u.toMul.ne_zero)
  map_zero' := by ext w; simp [intOrder]
  map_add' u v := by
    ext w
    change C.intOrder w ((u.toMul : K) * v.toMul) =
      C.intOrder w (u.toMul : K) + C.intOrder w (v.toMul : K)
    apply WithTop.coe_injective
    rw [WithTop.coe_add, C.coe_intOrder w (mul_ne_zero u.toMul.ne_zero v.toMul.ne_zero),
      C.coe_intOrder w u.toMul.ne_zero, C.coe_intOrder w v.toMul.ne_zero,
      AddValuation.map_mul]

lemma principalDivisor_degree (u : Additive Kˣ) : C.divisorDegree (C.principalDivisor finiteSupport u) = 0 := by
  classical
  let D := C.principalDivisor finiteSupport u
  obtain ⟨a, ha, hs⟩ := C.formula (u.toMul : K) u.toMul.ne_zero
  obtain ⟨t, ht, hsum⟩ := hs D.support
  have happly (w : W) : D w = a w := by
    change C.intOrder w (u.toMul : K) = a w
    simp [intOrder, ha w]
  rw [divisorDegree_apply]
  change (∑ w ∈ D.support, D w * C.deg w) = 0
  rw [Finset.sum_subset ht (fun w _ hw => by rw [Finsupp.notMem_support_iff.mp hw, zero_mul])]
  simpa only [happly] using hsum

def principalDegreeZero : Additive Kˣ →+ C.divisorDegree.ker :=
  (C.principalDivisor finiteSupport).codRestrict _ fun u => C.principalDivisor_degree finiteSupport u

/-- The degree-zero divisor class group, computed as the degree kernel modulo principal divisors. -/
abbrev DivisorClassGroup :=
  C.divisorDegree.ker ⧸ (C.principalDegreeZero finiteSupport).range

variable (B : Divisor W) (hB : C.divisorDegree B = 1)

/-- Subtract `deg D` copies of a fixed degree-one divisor before taking a class. -/
def degreeZeroPart : Divisor W →+ C.divisorDegree.ker where
  toFun D := ⟨D - C.divisorDegree D • B, by
    simp [AddMonoidHom.mem_ker, map_sub, hB]⟩
  map_zero' := by ext; simp
  map_add' D E := by
    apply Subtype.ext
    change D + E - C.divisorDegree (D + E) • B =
      (D - C.divisorDegree D • B) + (E - C.divisorDegree E • B)
    rw [map_add, add_zsmul]
    abel

def divisorClass : Divisor W →+ C.DivisorClassGroup finiteSupport :=
  (QuotientAddGroup.mk' (C.principalDegreeZero finiteSupport).range).comp (C.degreeZeroPart B hB)

lemma degreeZeroPart_of_degree_zero {D : Divisor W} (hD : C.divisorDegree D = 0) :
    (C.degreeZeroPart B hB D : Divisor W) = D := by
  change D - C.divisorDegree D • B = D
  rw [hD, zero_zsmul, sub_zero]

def principalOfFunction (f : K) : Divisor W :=
  if hf : f = 0 then 0 else C.principalDivisor finiteSupport (Additive.ofMul (Units.mk0 f hf))

/-- The divisor interface of the paper realized by finite sums of places and divisor classes. -/
def toDivisors : Divisors (C.DivisorClassGroup finiteSupport) (Divisor W) W K where
  ord w :=
    { toFun := fun D => D w
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  degree := C.divisorDegree
  cls := C.divisorClass finiteSupport B hB
  principal := C.principalOfFunction finiteSupport
  positive D h := by
    rw [divisorDegree_apply]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (h w) (by positivity)
  principal_iff D := by
    change C.divisorDegree D = 0 ∧ C.divisorClass finiteSupport B hB D = 0 ↔
      ∃ f ≠ 0, C.principalOfFunction finiteSupport f = D
    constructor
    · rintro ⟨hd, hc⟩
      obtain ⟨u, hu⟩ := AddMonoidHom.mem_range.mp
        ((QuotientAddGroup.eq_zero_iff _).mp hc)
      refine ⟨(u.toMul : K), u.toMul.ne_zero, ?_⟩
      have he := congrArg Subtype.val hu
      change C.principalDivisor finiteSupport u = (C.degreeZeroPart B hB D : Divisor W) at he
      rw [C.degreeZeroPart_of_degree_zero B hB hd] at he
      simpa [principalOfFunction, u.toMul.ne_zero] using he
    · rintro ⟨f, hf, rfl⟩
      dsimp [principalOfFunction]
      rw [dite_eq_right hf]
      have hd := C.principalDivisor_degree finiteSupport (Additive.ofMul (Units.mk0 f hf))
      refine ⟨hd, (QuotientAddGroup.eq_zero_iff _).mpr (AddMonoidHom.mem_range.mpr ?_)⟩
      refine ⟨Additive.ofMul (Units.mk0 f hf), Subtype.ext ?_⟩
      exact (C.degreeZeroPart_of_degree_zero B hB hd).symm

/-- Every class has a representative of each prescribed integer degree. -/
theorem exists_representative (b : C.DivisorClassGroup finiteSupport) (n : ℤ) :
    ∃ D : Divisor W, C.divisorDegree D = n ∧ C.divisorClass finiteSupport B hB D = b := by
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk'_surjective (C.principalDegreeZero finiteSupport).range b
  let D := (E : Divisor W) + n • B
  have hd : C.divisorDegree D = n := by
    simp [D, AddMonoidHom.mem_ker.mp E.property, hB]
  refine ⟨D, hd, congrArg (QuotientAddGroup.mk' _) (Subtype.ext ?_)⟩
  change D - C.divisorDegree D • B = E.val
  rw [hd]
  exact add_sub_cancel_right E.val (n • B)

lemma divisorDegree_single (w : W) (n : ℤ) :
    C.divisorDegree (Finsupp.single w n) = n * C.deg w :=
  Finsupp.liftAddHom_apply_single _ _ _

lemma principal_order (w : W) {f : K} (hf : f ≠ 0) :
    C.ord w f = ((C.toDivisors finiteSupport B hB).ord w
      ((C.toDivisors finiteSupport B hB).principal f) : WithTop ℤ) := by
  change C.ord w f = ((C.principalOfFunction finiteSupport f w : ℤ) : WithTop ℤ)
  rw [principalOfFunction, dite_eq_right hf]
  exact (C.coe_intOrder w hf).symm

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Places
