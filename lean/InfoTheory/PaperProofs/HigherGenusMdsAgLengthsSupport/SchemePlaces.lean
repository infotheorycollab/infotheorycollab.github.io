module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.LocalGeometry
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.DivisorClasses
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.Topology.KrullDimension
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.AlgebraicGeometry.ResidueField

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths.SchemePlaces
open AlgebraicGeometry Order TopologicalSpace
open scoped Classical
noncomputable section

variable (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X]
abbrev Point := {x : X // coheight x = 1}

/-- On a nontrivial integral scheme of dimension at most one,
the places are exactly the closed points. -/
def pointEquivClosed [Nontrivial X] (hdim : ∀ x : X, coheight x ≤ 1) :
    Point X ≃ {x : X // IsClosed ({x} : Set X)} where
  toFun w := ⟨w.val, by
    rw [← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm ?_ subset_closure
    intro y hy
    have hle : y ≤ w.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)
    by_cases hge : w.val ≤ y
    · exact Set.mem_singleton_iff.mpr
        (((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq)
    have hlt : y < w.val := lt_iff_le_not_ge.mpr ⟨hle, hge⟩
    have hfin : coheight w.val < ⊤ := by simp [w.property]
    have hstrict := coheight_strictAnti hlt hfin
    rw [w.property] at hstrict
    exact (not_lt_of_ge (hdim y) hstrict).elim⟩
  invFun w := ⟨w.val, by
    have hne : w.val ≠ ⊤ := by
      intro he
      have hall (y : X) : y = w.val := by
        have hs : w.val ⤳ y := Scheme.le_iff_specializes.mp (by rw [he]; exact le_top)
        exact (Set.mem_singleton_iff.mp (hs.mem_closed w.property (Set.mem_singleton _)))
      obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      exact hxy ((hall x).trans (hall y).symm)
    have hlt : w.val < ⊤ := lt_iff_le_not_ge.mpr ⟨le_top, fun h =>
      hne (((Scheme.le_iff_specializes.mp h).antisymm
        (Scheme.le_iff_specializes.mp (le_top : w.val ≤ ⊤))).eq)⟩
    exact le_antisymm (hdim w.val)
      (Order.one_le_iff_ne_zero.mpr (ne_of_gt (coheight_pos_of_lt_top hlt)))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A codimension-one stalk of a locally Noetherian integral scheme is a DVR
if it is integrally closed. -/
theorem dvrOfIntegrallyClosed (w : Point X)
    (normal : IsIntegrallyClosed (X.presheaf.stalk w.val)) :
    IsDiscreteValuationRing (X.presheaf.stalk w.val) := by
  let R := X.presheaf.stalk w.val
  have hdim : ringKrullDim R = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, w.property]
    norm_num
  have hnf := (ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mp hdim).1
  have hdim' : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  have : Ring.DimensionLEOne R :=
    ⟨fun hne hp => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim' _ hne hp⟩
  have hd : IsDedekindDomain R := (isDedekindDomain_iff R (FractionRing R)).mpr
    ⟨inferInstance, inferInstance, inferInstance,
      fun {_} => (isIntegrallyClosed_iff (FractionRing R)).mp normal⟩
  exact ((IsDiscreteValuationRing.TFAE R hnf).out 3 1).mp hd

variable (dvr : ∀ w : Point X, IsDiscreteValuationRing (X.presheaf.stalk w.val))

def orderAt (w : Point X) (f : X.functionField) : WithTop ℤ :=
  if f = 0 then ⊤ else (Scheme.ord f w.val : ℤ)

def valuation (w : Point X) : AddValuation X.functionField (WithTop ℤ) := by
  haveI := dvr w
  refine AddValuation.of (orderAt X w) (by simp [orderAt]) (by simp [orderAt]) ?_ ?_
  · intro f h
    by_cases hz : f + h = 0
    · simp [orderAt, hz]
    rcases eq_or_ne f 0 with rfl | hf
    · simp [orderAt]
    rcases eq_or_ne h 0 with rfl | hh
    · simp [orderAt]
    simpa only [orderAt, ite_eq_right hf, ite_eq_right hh, ite_eq_right hz,
      ← WithTop.coe_min, WithTop.coe_le_coe] using Scheme.ord_add (x := w.val) hz
  · intro f h
    rcases eq_or_ne f 0 with rfl | hf
    · simp [orderAt]
    rcases eq_or_ne h 0 with rfl | hh
    · simp [orderAt]
    simp only [orderAt, ite_eq_right hf, ite_eq_right hh, ite_eq_right (mul_ne_zero hf hh),
      Scheme.ord_mul hf hh, WithTop.coe_add]

lemma valuation_surjective (w : Point X) (z : ℤ) :
    ∃ f : X.functionField, valuation X dvr w f = z := by
  have := dvr w
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk w.val)
  have hn := Scheme.algebraMap_functionField_ne_zero (x := w.val) ha.ne_zero
  let f := (algebraMap (X.presheaf.stalk w.val) X.functionField a) ^ z
  refine ⟨f, ?_⟩
  change orderAt X w f = _
  have hf : f ≠ 0 := zpow_ne_zero _ hn
  rw [orderAt, ite_eq_right hf]
  exact congrArg (fun n : ℤ => (n : WithTop ℤ))
    (Scheme.ord_zpow_algebraMap_irreducible (x := w.val) ha z)

/-- A nonzero function has nonzero order at only finitely many codimension-one points. -/
lemma finite_order_support [NoetherianSpace X] (f : X.functionField) (hf : f ≠ 0) :
    (Function.support fun w : Point X => Scheme.ord f w.val).Finite := by
  obtain ⟨U, _, a, hU, rfl, ha⟩ := AlgebraicGeometry.exists_isUnit_germ_eq X f hf
  let _ : Nonempty U := hU
  let p := (U : Set X)ᶜ
  have hclosed : IsClosed p := U.isOpen.isClosed_compl
  let _ : QuasiSober p := hclosed.isClosedEmbedding_subtypeVal.quasiSober
  have hproper : closure p ≠ Set.univ := by
    rw [hclosed.closure_eq]
    obtain ⟨x⟩ := hU
    intro heq
    have hx : x.val ∈ p := by rw [heq]; exact Set.mem_univ _
    exact hx x.property
  have hfin := NoetherianSpace.finite_coheight_one_of_closure_ne_univ hproper
  apply (hfin.preimage Subtype.val_injective.injOn).subset
  intro w hw
  exact ⟨fun hmem => hw (Scheme.ord_of_isUnit ha hmem), w.property⟩

variable {F : Type*} [Field F] [Algebra F X.functionField]

/-- From the usual product formula and constant-field inclusion, the
scheme's codimension-one DVRs supply all the orders used in the argument. -/
def toPlaces
    (degree : Point X → ℕ)
    (const : ∀ w a, 0 ≤ orderAt X w (algebraMap F X.functionField a))
    (product : ∀ (f : X.functionField), f ≠ 0 →
      ∀ s : Finset (Point X), ∃ t : Finset (Point X), s ⊆ t ∧
        ∑ w ∈ t, Scheme.ord f w.val * degree w = 0) :
    Places F X.functionField (Point X) where
  ord := valuation X dvr
  const := const
  deg := degree
  formula f hf := ⟨fun w => Scheme.ord f w.val, fun w => by
    change orderAt X w f = _
    simp [orderAt, hf], product f hf⟩

/-- Constants from the base field have zero order wherever they are nonzero. -/
theorem constants_nonnegative
    (structureMap : F →+* Γ(X, ⊤))
    (compat : ∀ a, algebraMap F X.functionField a = X.germToFunctionField ⊤ (structureMap a))
    (w : Point X) (a : F) : 0 ≤ orderAt X w (algebraMap F X.functionField a) := by
  obtain rfl | ha := eq_or_ne a 0
  · simp [orderAt]
  · have hfa := (map_ne_zero (algebraMap F X.functionField)).mpr ha
    rw [orderAt, ite_eq_right hfa]
    rw [compat, Scheme.ord_of_isUnit (IsUnit.map structureMap (isUnit_iff_ne_zero.mpr ha))
      (show w.val ∈ (⊤ : X.Opens) from trivial)]
    exact le_rfl

/-- Scalar inclusion into the function field, induced by global constant sections. -/
@[instance_reducible] def functionFieldAlgebra (structureMap : F →+* Γ(X, ⊤)) : Algebra F X.functionField :=
  ((X.germToFunctionField ⊤).hom.comp structureMap).toAlgebra

/-- The degree of a point over the field acting by global constant sections. -/
def residueDegree (structureMap : F →+* Γ(X, ⊤)) (w : Point X) : ℕ :=
  letI : Algebra F (X.residueField w.val) :=
    ((X.residue w.val).hom.comp ((X.presheaf.germ ⊤ w.val trivial).hom.comp structureMap)).toAlgebra
  Module.finrank F (X.residueField w.val)

/-- All places of the scheme, with degrees given by its residue fields. -/
def placesOverField (structureMap : F →+* Γ(X, ⊤))
    (product : ∀ (f : X.functionField), f ≠ 0 →
      ∀ s : Finset (Point X), ∃ t : Finset (Point X), s ⊆ t ∧
        ∑ w ∈ t, Scheme.ord f w.val * residueDegree X structureMap w = 0) :
    @Places F X.functionField (Point X) _ _ (functionFieldAlgebra X structureMap) := by
  letI := functionFieldAlgebra X structureMap
  exact toPlaces X dvr (residueDegree X structureMap)
    (constants_nonnegative X structureMap (fun _ => rfl)) product

variable (degree : Point X → ℕ)
  (const : ∀ w a, 0 ≤ orderAt X w (algebraMap F X.functionField a))
  (product : ∀ (f : X.functionField), f ≠ 0 →
      ∀ s : Finset (Point X), ∃ t : Finset (Point X), s ⊆ t ∧
        ∑ w ∈ t, Scheme.ord f w.val * degree w = 0)

/-- The stalk at a codimension-one point is the valuation ring of its order. -/
def stalkEquiv (w : Point X) :
    X.presheaf.stalk w.val ≃+* (toPlaces X dvr degree const product).valuationRing w := by
  have := dvr w
  let C := toPlaces X dvr degree const product
  let f : X.presheaf.stalk w.val →+* C.valuationRing w :=
    { toFun a := ⟨algebraMap _ _ a, by
        change 0 ≤ orderAt X w (algebraMap (X.presheaf.stalk w.val) X.functionField a)
        obtain rfl | ha := eq_or_ne a 0
        · simp [orderAt]
        · rw [orderAt, ite_eq_right (Scheme.algebraMap_functionField_ne_zero ha)]
          exact_mod_cast Scheme.ord_algebraMap_nonneg (x := w.val) ha⟩
      map_zero' := Subtype.ext (map_zero _)
      map_one' := Subtype.ext (map_one _)
      map_add' a b := Subtype.ext (map_add _ a b)
      map_mul' a b := Subtype.ext (map_mul _ a b) }
  refine RingEquiv.ofBijective f ⟨fun a b h =>
    IsFractionRing.injective (X.presheaf.stalk w.val) X.functionField (congrArg Subtype.val h), ?_⟩
  intro b
  obtain h0 | hb := eq_or_ne b.val 0
  · exact ⟨0, Subtype.ext ((map_zero _).trans h0.symm)⟩
  have h := b.property
  change 0 ≤ orderAt X w b.val at h
  rw [orderAt, ite_eq_right hb] at h
  obtain ⟨a, ha⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := w.val) b.val).mpr
    (by exact_mod_cast h)
  exact ⟨a, Subtype.ext ha⟩

/-- The place residue field agrees with the residue field of the scheme point. -/
def residueFieldEquiv (w : Point X) :
    X.residueField w.val ≃+* (toPlaces X dvr degree const product).ResidueField w :=
  IsLocalRing.ResidueField.mapEquiv (stalkEquiv X dvr degree const product w)

/-- The valuation data for a Noetherian scheme have finite support. -/
lemma finite_intOrder_support [NoetherianSpace X] (f : X.functionField) (hf : f ≠ 0) :
    (Function.support fun w => (toPlaces X dvr degree const product).intOrder w f).Finite := by
  simpa [Places.intOrder, toPlaces, valuation, orderAt, hf] using finite_order_support X f hf

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths.SchemePlaces
