module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Local
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Closed
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.Order.WithTop.Untop0

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
open scoped Classical
noncomputable section

namespace Places
variable {F K W : Type*} [Field F] [Field K] [Algebra F K]

def expOrder (t : WithTop ℤ) : ℝ :=
  if t = ⊤ then 0 else Real.exp (-(t.untop₀ : ℝ))

@[simp] lemma expOrder_top : expOrder ⊤ = 0 := by simp [expOrder]
@[simp] lemma expOrder_coe (z : ℤ) : expOrder z = Real.exp (-(z : ℝ)) := by simp [expOrder]

lemma expOrder_nonneg (t : WithTop ℤ) : 0 ≤ expOrder t := by
  by_cases h : t = ⊤ <;> simp [expOrder, h, Real.exp_nonneg]

lemma expOrder_strictAnti : StrictAnti expOrder := by
  intro a b hab
  have ha : a ≠ ⊤ := ne_top_of_lt hab
  rw [← WithTop.coe_untop₀_of_ne_top ha] at hab ⊢
  by_cases hb : b = ⊤
  · simpa [hb] using Real.exp_pos (-(a.untop₀ : ℝ))
  rw [← WithTop.coe_untop₀_of_ne_top hb] at hab ⊢
  simp only [expOrder_coe, Real.exp_lt_exp, neg_lt_neg_iff]
  exact_mod_cast WithTop.coe_lt_coe.mp hab

lemma expOrder_add (a b : WithTop ℤ) : expOrder (a + b) = expOrder a * expOrder b := by
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  rw [← WithTop.coe_untop₀_of_ne_top ha, ← WithTop.coe_untop₀_of_ne_top hb]
  change expOrder ((↑(a.untop₀ + b.untop₀)) : WithTop ℤ) = _
  rw [expOrder_coe, expOrder_coe, expOrder_coe, Int.cast_add, neg_add, Real.exp_add]

/-- Exponentiate the negative additive place order, with value zero at
the zero function. This compares with Mathlib's real weak approximation. -/
def absolute (C : Places F K W) (w : W) : AbsoluteValue K ℝ where
  toFun x := expOrder (C.ord w x)
  map_mul' x y := by rw [AddValuation.map_mul, expOrder_add]
  nonneg' x := expOrder_nonneg _
  eq_zero' x := by
    rw [← expOrder_top, expOrder_strictAnti.injective.eq_iff]
    constructor
    · intro hx
      by_contra hn
      obtain ⟨a,ha,_⟩ := C.formula x hn
      rw [ha] at hx
      exact WithTop.coe_ne_top hx
    · rintro rfl
      exact AddValuation.map_zero _
  add_le' x y := by
    have h := expOrder_strictAnti.antitone ((C.ord w).map_add x y)
    apply h.trans
    rcases le_total (C.ord w x) (C.ord w y) with hxy | hyx
    · rw [min_eq_left hxy]
      exact le_add_of_nonneg_right (expOrder_nonneg _)
    · rw [min_eq_right hyx]
      exact le_add_of_nonneg_left (expOrder_nonneg _)

variable {ι : Type*} [Finite ι] (C : Places F K W) (place : ι → W)

/-- Exact prescribed orders at finitely many pairwise distinct places.
The local hypotheses specify normalization and separation by valuation
rings, so approximation itself is supplied by Mathlib. -/
theorem prescribe_orders
    (normalized : ∀ (i : ι) (z : ℤ), ∃ x : K, C.ord (place i) x = z)
    (separates : Pairwise fun i j =>
      ∃ x : K, 0 < C.ord (place i) x ∧ C.ord (place j) x ≤ 0)
    (z : ι → ℤ) : ∃ b : K, b ≠ 0 ∧ ∀ i, C.ord (place i) b = z i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_ne_zero, fun i => (hι.false i).elim⟩
  let v (i : ι) := C.absolute (place i)
  have hn (i : ι) : (v i).IsNontrivial := by
    obtain ⟨x, hx⟩ := normalized i 1
    refine ⟨x, ?_, ?_⟩
    · rintro rfl
      simp [AddValuation.map_zero] at hx
    change expOrder (C.ord (place i) x) ≠ 1
    rw [hx, expOrder_coe]
    exact ne_of_lt (by exact Real.exp_lt_one_iff.mpr (by norm_num))
  have he : Pairwise fun i j => ¬(v i).IsEquiv (v j) := by
    intro i j hij h
    obtain ⟨x, hi, hj⟩ := separates hij
    have hi' : v i x < 1 := by
      simpa [v, absolute, expOrder] using expOrder_strictAnti hi
    have hj' : 1 ≤ v j x := by
      simpa [v, absolute, expOrder] using expOrder_strictAnti.antitone hj
    exact (not_lt_of_ge hj') (h.lt_one_iff.mp hi')
  choose a ha using fun i => normalized i (z i)
  have hane (i : ι) : a i ≠ 0 := by
    intro hz
    simpa [hz, AddValuation.map_zero] using ha i
  let center (i : ι) : WithAbs (v i) := (WithAbs.equiv (v i)).symm (a i)
  let U := ⋂ i, (fun w : (i : ι) → WithAbs (v i) => w i) ⁻¹'
    Metric.ball (center i) (v i (a i))
  have hopen : IsOpen U :=
    isOpen_iInter_of_finite fun i => Metric.isOpen_ball.preimage (continuous_apply i)
  have hcenter : center ∈ U := by
    refine Set.mem_iInter.mpr fun i => ?_
    exact Metric.mem_ball_self ((v i).pos_iff.mpr (hane i))
  obtain ⟨b, hb⟩ := (AbsoluteValue.denseRange_algebraMap_pi hn he).exists_mem_open
    hopen ⟨center,hcenter⟩
  have horder (i : ι) : C.ord (place i) b = z i := by
    have hi := (Set.mem_iInter.mp hb) i
    change dist ((algebraMap K ((i : ι) → WithAbs (v i)) b) i) (center i) < v i (a i) at hi
    rw [dist_eq_norm] at hi
    change expOrder (C.ord (place i) (b - a i)) < expOrder (C.ord (place i) (a i)) at hi
    rw [← ha i]
    exact (C.ord (place i)).map_eq_of_lt_sub (expOrder_strictAnti.lt_iff_gt.mp hi)
  refine ⟨b, ?_, horder⟩
  intro hr
  obtain ⟨i⟩ := hι
  simpa [hr, AddValuation.map_zero] using horder i

variable (C : Places F K W) (w : W)

abbrev valuationRing := ((C.ord w).toValuation).valuationSubring

def regularEquiv : C.regular w ≃+* C.valuationRing w where
  toFun a := ⟨a.val, a.property⟩
  invFun a := ⟨a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The residue field of the local ring of functions regular at the place. -/
def ResidueField := IsLocalRing.ResidueField (C.valuationRing w)

instance : Field (C.ResidueField w) :=
  inferInstanceAs (Field (IsLocalRing.ResidueField (C.valuationRing w)))

def residueHom : C.regular w →+* C.ResidueField w :=
  (IsLocalRing.residue (C.valuationRing w)).comp (C.regularEquiv w).toRingHom

instance : Algebra F (C.ResidueField w) :=
  ((C.residueHom w).comp (algebraMap F (C.regular w))).toAlgebra

def residueMap : C.regular w →ₐ[F] C.ResidueField w where
  __ := C.residueHom w
  commutes' _ := rfl

/-- Local evaluation is zero exactly on the functions of strictly positive
order, including the zero function. -/
lemma residue_eq_zero_iff (a : C.regular w) :
    C.residueMap w a = 0 ↔ 0 < C.ord w a := by
  change IsLocalRing.residue (C.valuationRing w) (C.regularEquiv w a) = 0 ↔ _
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  rfl

/-- Degree-one places have residue field isomorphic to the constant field. -/
def rationalResidue (h : Module.finrank F (C.ResidueField w) = 1) : C.regular w →ₐ[F] F :=
  (AlgEquiv.ofBijective (Algebra.ofId F (C.ResidueField w))
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h)).symm.toAlgHom.comp (C.residueMap w)

lemma rationalResidue_eq_zero_iff (h : Module.finrank F (C.ResidueField w) = 1) (a : C.regular w) :
    C.rationalResidue w h a = 0 ↔ 0 < C.ord w a := by
  rw [← C.residue_eq_zero_iff w a]
  let e := AlgEquiv.ofBijective (Algebra.ofId F (C.ResidueField w))
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h)
  change e.symm (C.residueMap w a) = 0 ↔ C.residueMap w a = 0
  rw [← map_zero e.symm, e.symm.injective.eq_iff]

/-- Complete sections for an arbitrary signed divisor, represented by its
coefficient function on the places. -/
def signedSpace (H : W → ℤ) : Submodule F K where
  carrier := {f | ∀ v, ((-H v : ℤ) : WithTop ℤ) ≤ C.ord v f}
  zero_mem' := by intro v; rw [AddValuation.map_zero]; exact le_top
  add_mem' := fun hf hg v => (le_min (hf v) (hg v)).trans ((C.ord v).map_add _ _)
  smul_mem' := by
    intro a f hf v
    rw [Algebra.smul_def, AddValuation.map_mul]
    exact (hf v).trans (le_add_of_nonneg_left (C.const v a))

lemma one_le_order_iff (f : K) : 1 ≤ C.ord w f ↔ 0 < C.ord w f := by
  by_cases h : f = 0
  · simp [h, AddValuation.map_zero]
  obtain ⟨a,ha,_⟩ := C.formula f h
  rw [ha, ← WithTop.coe_one, ← WithTop.coe_zero, WithTop.coe_le_coe, WithTop.coe_lt_coe]
  omega

variable {L : Type*} [Field L] [Algebra F L]

/-- Subtracting a place of zero coefficient from a divisor gives exactly
the kernel of its residue evaluation. -/
def residueKernelEquiv (H : W → ℕ) (hH : H w = 0)
    (embed : C.ResidueField w →ₐ[F] L) :
    LinearMap.ker (ev (embed.comp (C.residueMap w)) hH) ≃ₗ[F]
      C.signedSpace (fun v => (H v : ℤ) - if w = v then 1 else 0) := by
  have hev (a : (C.poles H).space 1) :
      ev (embed.comp (C.residueMap w)) hH a = 0 ↔ 0 < C.ord w a.val := by
    let regular : C.regular w := ⟨a.val, C.regular_at H hH a.property⟩
    change embed (C.residueMap w regular) = 0 ↔ 0 < C.ord w regular.val
    have hzero : embed (C.residueMap w regular) = 0 ↔ C.residueMap w regular = 0 := by
      constructor
      · intro h
        exact embed.injective (h.trans (map_zero embed).symm)
      · intro h
        rw [h, map_zero]
    exact hzero.trans (C.residue_eq_zero_iff w regular)
  have hspace (f : K) :
      (∀ v, ((-((H v:ℤ) - if w = v then 1 else 0) : ℤ) : WithTop ℤ) ≤ C.ord v f) ↔
        f ∈ (C.poles H).space 1 ∧ 0 < C.ord w f := by
    change (∀ v, _) ↔ (∀ v, (((-((1:ℤ) * H v)):ℤ):WithTop ℤ) ≤ C.ord v f) ∧ _
    simp_rw [one_mul]
    constructor
    · intro hs
      have hw : 1 ≤ C.ord w f := by simpa [hH] using hs w
      refine ⟨fun v => ?_, (C.one_le_order_iff w f).1 hw⟩
      by_cases h : w = v
      · subst v
        exact (by norm_num [hH] : ((-(H w : ℤ) : ℤ) : WithTop ℤ) ≤ 1).trans hw
      · simpa [h] using hs v
    · rintro ⟨hs,hw⟩ v
      by_cases h : w = v
      · subst v
        simpa [hH] using (C.one_le_order_iff w f).2 hw
      · simpa [h] using hs v
  refine
    { toFun := fun a => ⟨a.val.val, (hspace _).2 ⟨a.val.property, (hev a.val).1 a.property⟩⟩
      invFun := fun a =>
        let h := (hspace _).1 a.property
        ⟨⟨a.val,h.1⟩, (hev ⟨a.val,h.1⟩).2 h.2⟩
      left_inv := fun a => Subtype.ext (Subtype.ext rfl)
      right_inv := fun a => Subtype.ext rfl
      map_add' := fun a b => Subtype.ext rfl
      map_smul' := fun r a => Subtype.ext rfl }

end Places

namespace Closed
variable {F K W P J L : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Fintype P] [AddCommGroup J] {g : ℕ} {C : Places F K W}

/-- The ordinary dimension formula for signed divisors supplies the kernel
rank in the closed-point chart. No extra evaluation-rank identity is needed. -/
def realizeResidues (X : Closed C P J g)
    (finite : ∀ l, FiniteDimensional F ((C.poles (X.poles l)).space 1))
    (dimension : ∀ l, X.deg l ≤ 2*g-2 →
      Module.finrank F ((C.poles (X.poles l)).space 1) = X.ell (X.deg l) (X.cl l))
    (embed : ∀ u, C.ResidueField (X.place u) →ₐ[F] L)
    (signedRank : ∀ l u, X.deg l ≤ 2*g-2 → C.deg (X.place u) ≤ X.deg l →
      Module.finrank F (C.signedSpace (fun v => (X.poles l v : ℤ) - if X.place u = v then 1 else 0)) =
        X.ell (X.deg l-C.deg (X.place u)) (X.cl l-X.cls u)) : X.Realization L where
  finite := finite
  dimension := dimension
  residue u := (embed u).comp (C.residueMap (X.place u))
  vanishes u a h := (C.residue_eq_zero_iff (X.place u) a).1 <|
    (embed u).injective (h.trans (map_zero (embed u)).symm)
  kernel l u hl hu h := (C.residueKernelEquiv (X.place u) (X.poles l) h (embed u)).finrank_eq.trans
    (signedRank l u hl hu)

end Closed

namespace Divisors
variable {F K W I D J : Type*} [Field F] [Field K] [Algebra F K] [Finite I]
  [AddCommGroup D] [AddCommGroup J]

/-- Move a divisor away from the evaluation places using a principal
divisor of prescribed orders, retaining both degree and class. -/
theorem disjointRepresentative (A : Divisors J D W K) (C : Places F K W) (place : I → W)
    (normalized : ∀ (i : I) (z : ℤ), ∃ f : K, C.ord (place i) f = z)
    (separates : Pairwise fun i j =>
      ∃ f : K, 0 < C.ord (place i) f ∧ C.ord (place j) f ≤ 0)
    (compat : ∀ i f, f ≠ 0 → C.ord (place i) f = (A.ord (place i) (A.principal f) : ℤ))
    (G : D) :
    ∃ G', A.degree G' = A.degree G ∧ A.cls G' = A.cls G ∧ ∀ i, A.ord (place i) G' = 0 := by
  obtain ⟨f, hf, horder⟩ := C.prescribe_orders place normalized separates
    (fun i => -A.ord (place i) G)
  obtain ⟨hd,hc⟩ := (A.principal_iff _).mpr ⟨f,hf,rfl⟩
  refine ⟨G + A.principal f, by simp [hd], by simp [hc], fun i => ?_⟩
  have h : A.ord (place i) (A.principal f) = -A.ord (place i) G :=
    WithTop.coe_inj.mp ((compat i f hf).symm.trans (horder i))
  rw [map_add,h,add_neg_cancel]
end Divisors
end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
