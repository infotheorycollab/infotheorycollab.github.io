module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Euler
public import Mathlib.Dynamics.PeriodicPts.Defs

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Euler
open Finset Function
open scoped Classical
noncomputable section

variable {X : Type*} (f : X → X)

/-- The points fixed by the `(m+1)`st power of Frobenius. -/
abbrev Fixed (m : ℕ) := {x : X // IsPeriodicPt f (m+1) x}

/-- A closed orbit is represented by its full set of geometric points. -/
def cycle (x : X) : Finset X :=
  (range (minimalPeriod f x)).image (fun i => f^[i] x)

lemma mem_cycle {x y : X} :
    y ∈ cycle f x ↔ ∃ i < minimalPeriod f x, f^[i] x = y := by
  simp [cycle]

lemma cycle_card (x : X) : (cycle f x).card = minimalPeriod f x := by
  rw [cycle, card_image_of_injOn, card_range]
  exact fun a ha b hb h => iterate_injOn_Iio_minimalPeriod (mem_range.mp ha) (mem_range.mp hb) h

lemma self_mem_cycle {x : X} (h : 0 < minimalPeriod f x) : x ∈ cycle f x :=
  (mem_cycle f).2 ⟨0, h, rfl⟩

lemma cycle_of_mem {x y : X} (hy : y ∈ cycle f x) : cycle f y = cycle f x := by
  obtain ⟨i, hi, rfl⟩ := (mem_cycle f).1 hy
  have hx := minimalPeriod_pos_iff_mem_periodicPts.1 (Nat.zero_lt_of_lt hi)
  have hfy := (isPeriodicPt_minimalPeriod f x).apply_iterate i
  have hy' := mk_mem_periodicPts (Nat.zero_lt_of_lt hi) hfy
  ext z
  have h (u : X) (hu : u ∈ periodicPts f) :
      z ∈ cycle f u ↔ z ∈ periodicOrbit f u := by
    rw [mem_cycle, mem_periodicOrbit_iff hu]
    refine ⟨fun ⟨j, _, hj⟩ => ⟨j, hj⟩, ?_⟩
    rintro ⟨j, rfl⟩
    exact ⟨j % minimalPeriod f u, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hu),
      iterate_mod_minimalPeriod_eq⟩
  rw [h _ hy', h _ hx, periodicOrbit_apply_iterate_eq hx]

variable [∀ m, Fintype (Fixed f m)]

/-- Enumerate all points with positive Frobenius period at most `m+1`.
This includes degrees which do not divide `m+1`, such as degree two
when computing the Euler product through degree three. -/
def shortPoints (m : ℕ) : Finset X :=
  (range (m+1)).biUnion (fun i => univ.image ((↑) : Fixed f i → X))

lemma mem_shortPoints {m : ℕ} {x : X} :
    x ∈ shortPoints f m ↔ 0 < minimalPeriod f x ∧ minimalPeriod f x ≤ m+1 := by
  constructor
  · intro h
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp h
    obtain ⟨p, _, rfl⟩ := mem_image.mp hx
    exact ⟨p.property.minimalPeriod_pos (Nat.succ_pos i),
      (p.property.minimalPeriod_le (Nat.succ_pos i)).trans (mem_range.mp hi)⟩
  · rintro ⟨hp, hm⟩
    have hper : IsPeriodicPt f (minimalPeriod f x - 1 + 1) x := by
      rw [Nat.sub_add_cancel hp]
      exact isPeriodicPt_minimalPeriod f x
    exact mem_biUnion.mpr ⟨_, mem_range.mpr (by omega),
      mem_image.mpr ⟨⟨x, hper⟩, mem_univ _, rfl⟩⟩

abbrev ClosedOrbit (m : ℕ) := ↥((shortPoints f m).image (cycle f))

def representative {m : ℕ} (o : ClosedOrbit f m) : X :=
  (mem_image.mp o.property).choose

lemma representative_mem {m : ℕ} (o : ClosedOrbit f m) :
    representative f o ∈ shortPoints f m :=
  (mem_image.mp o.property).choose_spec.1

lemma representative_cycle {m : ℕ} (o : ClosedOrbit f m) :
    cycle f (representative f o) = o.val :=
  (mem_image.mp o.property).choose_spec.2

def degree {m : ℕ} (o : ClosedOrbit f m) : ℕ := o.val.card

lemma degree_eq {m : ℕ} (o : ClosedOrbit f m) :
    degree f o = minimalPeriod f (representative f o) := by
  rw [degree, ← representative_cycle f o, cycle_card]

lemma degree_pos {m : ℕ} (o : ClosedOrbit f m) : 0 < degree f o := by
  rw [degree_eq]
  exact ((mem_shortPoints f).1 (representative_mem f o)).1

lemma degree_le {m : ℕ} (o : ClosedOrbit f m) : degree f o ≤ m+1 := by
  rw [degree_eq]
  exact ((mem_shortPoints f).1 (representative_mem f o)).2

lemma mem_closedOrbit {m : ℕ} (o : ClosedOrbit f m) {x : X} (hx : x ∈ o.val) :
    cycle f x = o.val := by
  rw [← representative_cycle f o] at hx ⊢
  exact cycle_of_mem f hx

private lemma index_dvd {m : ℕ} (o : ClosedOrbit f m)
    (i : Fin (if degree f o ∣ m+1 then degree f o else 0)) : degree f o ∣ m+1 := by
  by_contra h
  exact Nat.not_lt_zero i.val (by simpa only [ite_eq_right h] using i.isLt)

private lemma index_lt {m : ℕ} (o : ClosedOrbit f m)
    (i : Fin (if degree f o ∣ m+1 then degree f o else 0)) : (i : ℕ) < degree f o := by
  simpa [index_dvd f o i] using i.isLt

def orbitPoint {m : ℕ} (o : ClosedOrbit f m)
    (i : Fin (if degree f o ∣ m+1 then degree f o else 0)) : Fixed f m :=
  ⟨f^[i.val] (representative f o), (isPeriodicPt_iff_minimalPeriod_dvd.mpr
    (by rw [← degree_eq f o]; exact index_dvd f o i)).apply_iterate i.val⟩

private lemma point_mem {m : ℕ} (o : ClosedOrbit f m)
    (i : Fin (if degree f o ∣ m+1 then degree f o else 0)) : (orbitPoint f o i).val ∈ o.val := by
  rw [← representative_cycle f o]
  exact (mem_cycle f).2 ⟨i, (degree_eq f o) ▸ index_lt f o i, rfl⟩

/-- Enumerate exactly the extension-field points. An orbit of degree `d`
contributes `d` points precisely when `d` divides the extension degree. -/
def fixedEquiv (m : ℕ) :
    (Σ o : ClosedOrbit f m, Fin (if degree f o ∣ m+1 then degree f o else 0)) ≃ Fixed f m :=
  Equiv.ofBijective (fun t => orbitPoint f t.1 t.2) <| by
    constructor
    · rintro ⟨o, i⟩ ⟨p, j⟩ h
      have hx : (orbitPoint f o i).val = (orbitPoint f p j).val := congrArg Subtype.val h
      have hop : o = p := Subtype.ext <|
        (mem_closedOrbit f o (point_mem f o i)).symm.trans <|
          (congrArg (cycle f) hx).trans (mem_closedOrbit f p (point_mem f p j))
      subst p
      congr 1
      apply Fin.ext
      have hi : i.val < minimalPeriod f (representative f o) := by
        rw [← degree_eq f o]
        exact index_lt f o i
      have hj : j.val < minimalPeriod f (representative f o) := by
        rw [← degree_eq f o]
        exact index_lt f o j
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp hx
    · intro x
      have hd := x.property.minimalPeriod_dvd
      have hp := x.property.minimalPeriod_pos (Nat.succ_pos m)
      let o : ClosedOrbit f m := ⟨cycle f x.val, mem_image.mpr
        ⟨x.val, (mem_shortPoints f).mpr ⟨hp, Nat.le_of_dvd (Nat.succ_pos m) hd⟩, rfl⟩⟩
      have ho : degree f o = minimalPeriod f x.val := cycle_card f x.val
      have hx : x.val ∈ o.val := self_mem_cycle f hp
      have hb : x.val ∈ cycle f (representative f o) := (representative_cycle f o).symm ▸ hx
      obtain ⟨i, hi, he⟩ := (mem_cycle f).1 hb
      have hdiv : degree f o ∣ m+1 := ho ▸ hd
      refine ⟨⟨o, ⟨i, by rwa [ite_eq_left hdiv, degree_eq f o]⟩⟩, Subtype.ext he⟩

/-- Bound the number of places of degree `d` using points defined over
the degree-`d` extension, independently of the Euler product. -/
lemma degree_count_le {m d : ℕ} (hd : 0 < d) :
    d * Fintype.card {o : ClosedOrbit f m // degree f o = d} ≤
      Fintype.card (Fixed f (d-1)) := by
  let ToDegree (o : {o : ClosedOrbit f m // degree f o = d}) : ClosedOrbit f (d-1) :=
    ⟨o.val.val, by
      refine mem_image.mpr ⟨representative f o.val, (mem_shortPoints f).mpr ?_,
        representative_cycle f o.val⟩
      rw [← degree_eq f o.val, o.property, Nat.sub_add_cancel hd]
      exact ⟨hd, le_rfl⟩⟩
  let embed : ({o : ClosedOrbit f m // degree f o = d} × Fin d) →
      Σ o : ClosedOrbit f (d-1), Fin (if degree f o ∣ d-1+1 then degree f o else 0) :=
    fun ⟨o,i⟩ => ⟨ToDegree o, ⟨i.val, by
      have he : degree f (ToDegree o) = d := o.property
      simp [he, Nat.sub_add_cancel hd]⟩⟩
  have h : Injective embed := by
    rintro ⟨o,i⟩ ⟨p,j⟩ h
    have hop : o = p := Subtype.ext (Subtype.ext
      (congrArg (fun t : Σ o : ClosedOrbit f (d-1), Fin
        (if degree f o ∣ d-1+1 then degree f o else 0) => t.1.val) h))
    subst p
    have hij : i = j := Fin.ext (congrArg (fun t : Σ o : ClosedOrbit f (d-1), Fin
      (if degree f o ∣ d-1+1 then degree f o else 0) => t.2.val) h)
    rw [hij]
  simpa [Fintype.card_prod, Nat.mul_comm] using
    Fintype.card_le_of_injective ((fixedEquiv f (d-1)) ∘ embed)
      ((fixedEquiv f (d-1)).injective.comp h)

/-- The closed points that split into two conjugate points over the
quadratic extension. -/
abbrev DegreeTwo := {o : ClosedOrbit f 1 // degree f o = 2}

def rationalInQuadratic (x : Fixed f 0) : Fixed f 1 :=
  ⟨x.val, by simpa using x.property.mul_const 2⟩

def quadraticPoint (o : DegreeTwo f) (i : Fin 2) : Fixed f 1 :=
  orbitPoint f o.val ⟨i.val, by simpa [o.property] using i.isLt⟩

lemma quadraticPoint_mem (o : DegreeTwo f) (i : Fin 2) :
    (quadraticPoint f o i).val ∈ o.val.val :=
  point_mem f _ _

lemma quadraticPoint_period (o : DegreeTwo f) (i : Fin 2) :
    minimalPeriod f (quadraticPoint f o i).val = 2 := by
  rw [← cycle_card, mem_closedOrbit f o.val (quadraticPoint_mem f o i)]
  exact o.property

/-- A quadratic extension consists of the base-field points and two
conjugates for each degree-two closed point. -/
def quadraticSplit : (Fixed f 0 ⊕ Bool × DegreeTwo f) ≃ Fixed f 1 :=
  Equiv.ofBijective
    (Sum.elim (rationalInQuadratic f) (fun a => quadraticPoint f a.2 (finTwoEquiv.symm a.1))) <| by
    constructor
    · rintro (a|⟨i,o⟩) (b|⟨j,p⟩) h
      · have hval : a.val = b.val := congrArg (fun q : Fixed f 1 => q.val) h
        exact congrArg Sum.inl (Subtype.ext hval)
      · have hp := quadraticPoint_period f p (finTwoEquiv.symm j)
        have hx : a.val = (quadraticPoint f p (finTwoEquiv.symm j)).val := congrArg Subtype.val h
        have ha : minimalPeriod f a.val ∣ 1 := a.property.minimalPeriod_dvd
        rw [hx, hp] at ha
        norm_num at ha
      · have ho := quadraticPoint_period f o (finTwoEquiv.symm i)
        have hx : (quadraticPoint f o (finTwoEquiv.symm i)).val = b.val := congrArg Subtype.val h
        have hb : minimalPeriod f b.val ∣ 1 := b.property.minimalPeriod_dvd
        rw [← hx, ho] at hb
        norm_num at hb
      · have hx := congrArg Subtype.val h
        have heq : o = p := by
          apply Subtype.ext
          apply Subtype.ext
          exact (mem_closedOrbit f o.val (quadraticPoint_mem f o _)).symm.trans <|
            (congrArg (cycle f) hx).trans (mem_closedOrbit f p.val (quadraticPoint_mem f p _))
        subst p
        have hpos (a : Fin 2) : a.val < minimalPeriod f (representative f o.val) := by
          rw [← degree_eq, o.property]
          exact a.isLt
        have hij : finTwoEquiv.symm i = finTwoEquiv.symm j := Fin.ext <|
          (iterate_eq_iterate_iff_of_lt_minimalPeriod (hpos _) (hpos _)).mp hx
        rw [finTwoEquiv.symm.injective hij]
    · intro x
      obtain h | h := (Nat.dvd_prime Nat.prime_two).mp x.property.minimalPeriod_dvd
      · refine ⟨.inl ⟨x.val, ?_⟩, rfl⟩
        rw [isPeriodicPt_iff_minimalPeriod_dvd, h]
      · let o : ClosedOrbit f 1 := ⟨cycle f x.val, mem_image.mpr
          ⟨x.val, (mem_shortPoints f).2 (by rw [h]; decide), rfl⟩⟩
        have ho : degree f o = 2 := (cycle_card f x.val).trans h
        have hx : x.val ∈ o.val := self_mem_cycle f (h.symm ▸ (by decide : 0 < 2))
        have hx' : x.val ∈ cycle f (representative f o) := (representative_cycle f o).symm ▸ hx
        obtain ⟨i, hi, he⟩ := (mem_cycle f).1 hx'
        have hi2 : i < 2 := by rwa [← degree_eq, ho] at hi
        refine ⟨.inr (finTwoEquiv (⟨i,hi2⟩ : Fin 2), ⟨o,ho⟩), ?_⟩
        change quadraticPoint f ⟨o,ho⟩ (finTwoEquiv.symm (finTwoEquiv ⟨i,hi2⟩)) = x
        rw [Equiv.symm_apply_apply]
        exact Subtype.ext he

section Norm

variable {M : Type*} [AddCommGroup M] (φ : M →+ M) (abel : X → M)
  (equivariant : ∀ x, φ (abel x) = abel (f x))

omit [∀ m, Fintype (Fixed f m)] in
lemma cycle_sum (x : X) :
    ∑ y ∈ cycle f x, abel y = ∑ i ∈ range (minimalPeriod f x), abel (f^[i] x) := by
  rw [cycle, sum_image]
  exact fun a ha b hb h => iterate_injOn_Iio_minimalPeriod (mem_range.mp ha) (mem_range.mp hb) h

/-- A norm is the sum over all Frobenius iterates through the actual
extension degree. Its image lies in the fixed subgroup. -/
def pointNorm {m : ℕ} (x : Fixed f m) : φ.eqLocus (AddMonoidHom.id M) :=
  ⟨∑ i ∈ range (m+1), abel (f^[i] x.val), by
    change φ (∑ i ∈ range (m+1), abel (f^[i] x.val)) = _
    rw [map_sum, sum_range_succ (fun i => φ (abel (f^[i] x.val))),
      sum_range_succ' (fun i => abel (f^[i] x.val))]
    simp_rw [equivariant, ← iterate_succ_apply']
    rw [x.property.eq]
    simp [add_comm]⟩

def orbitClass {m : ℕ} (o : ClosedOrbit f m) : φ.eqLocus (AddMonoidHom.id M) :=
  pointNorm f φ abel equivariant
    (m := degree f o - 1) ⟨representative f o, by
      rw [Nat.sub_add_cancel (degree_pos f o), degree_eq]
      exact isPeriodicPt_minimalPeriod f _⟩

include equivariant in
lemma orbitClass_val {m : ℕ} (o : ClosedOrbit f m) :
    (orbitClass f φ abel equivariant o).val = ∑ y ∈ o.val, abel y := by
  change ∑ i ∈ range (degree f o-1+1), abel (f^[i] (representative f o)) = _
  rw [Nat.sub_add_cancel (degree_pos f o), degree_eq, ← cycle_sum, representative_cycle]

omit [∀ m, Fintype (Fixed f m)] in
lemma sum_repeat {x : X} {d : ℕ} (h : IsPeriodicPt f d x) (k : ℕ) :
    ∑ i ∈ range (d*k), abel (f^[i] x) = k • ∑ i ∈ range d, abel (f^[i] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, succ_nsmul]
    simp_rw [Nat.add_comm (d*k), iterate_add_apply, (h.mul_const k).eq]

lemma pointNorm_eq {m : ℕ} (o : ClosedOrbit f m)
    (i : Fin (if degree f o ∣ m+1 then degree f o else 0)) :
    pointNorm f φ abel equivariant (orbitPoint f o i) =
      ((m+1) / degree f o) • orbitClass f φ abel equivariant o := by
  have he := mem_closedOrbit f o (point_mem f o i)
  have hd : minimalPeriod f (orbitPoint f o i).val = degree f o := by
    rw [← cycle_card, he, degree]
  apply Subtype.ext
  change ∑ j ∈ range (m+1), abel (f^[j] (orbitPoint f o i).val) =
    ((m+1) / degree f o) • (orbitClass f φ abel equivariant o).val
  rw [orbitClass_val, ← he, cycle_sum, hd]
  have hperiod : IsPeriodicPt f (degree f o) (orbitPoint f o i).val := by
    rw [← hd]
    exact isPeriodicPt_minimalPeriod f _
  simpa only [Nat.mul_div_cancel' (index_dvd f o i)] using
    sum_repeat f abel hperiod ((m+1)/degree f o)

variable {J : Type*} [AddCommGroup J]

/-- Realize the Euler-product data in the rational Jacobian, identified
with the fixed subgroup of the geometric Jacobian. -/
def ofFrobenius (fixed : φ.eqLocus (AddMonoidHom.id M) ≃+ J) (m : ℕ) :
    Orbits J (Fintype.card (Fixed f m)) m
      (fun i => fixed (pointNorm f φ abel equivariant ((Fintype.equivFin _).symm i))) where
  count := Fintype.card (ClosedOrbit f m)
  d i := degree f ((Fintype.equivFin (ClosedOrbit f m)).symm i)
  pos i := degree_pos f _
  cls i := fixed (orbitClass f φ abel equivariant ((Fintype.equivFin _).symm i))
  pts := (Equiv.sigmaCongrLeft (Fintype.equivFin (ClosedOrbit f m)).symm).trans
    ((fixedEquiv f m).trans (Fintype.equivFin _))
  norm i j := by
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    change fixed (pointNorm f φ abel equivariant
      (orbitPoint f ((Fintype.equivFin (ClosedOrbit f m)).symm i) j)) = _
    rw [pointNorm_eq, map_nsmul]

variable [Fintype J] {n g : ℕ} {r : ℝ}

abbrev normAt (fixed : φ.eqLocus (AddMonoidHom.id M) ≃+ J) (m : ℕ) (i : Fin (Fintype.card (Fixed f m))) :=
  fixed (pointNorm f φ abel equivariant ((Fintype.equivFin _).symm i))

/-- Combine the geometric Frobenius action with the classical polynomial
factorization. The latter supplies one list of inverse roots per character;
no separate norm trace or orbit enumeration is assumed. -/
def ofFrobeniusCurve (fixed : φ.eqLocus (AddMonoidHom.id M) ≃+ J)
    (index : Fin n ↪ Fin (Fintype.card (Fixed f 0))) (start : Fin n)
    (origin : normAt f φ abel equivariant fixed 0 (index start) = 0)
    (positive : 0 ≤ r)
    (hw : ∀ m, |(Fintype.card (Fixed f m):ℝ)-((r^(m+1))^2 + 1)| ≤ 2*g*r^(m+1))
    (jac : (Fintype.card J:ℝ) ≤ (r+1)^(2*g))
    (roots : ∀ p (χ : AddChar J ℂ), χ ≠ 1 →
      ∃ z : Fin (2*g-2) → ℂ, (∀ a, ‖z a‖ = r) ∧
        ∀ m, ∀ j ≤ m+1,
          PowerSeries.coeff j
            ((∏ o : ClosedOrbit f m, factor (degree f o)
              (χ (fixed (orbitClass f φ abel equivariant o) -
                degree f o • normAt f φ abel equivariant fixed 0 (index p)))) *
             (∏ a, factor 1 (z a))) = PowerSeries.coeff j (1 : PowerSeries ℂ)) :
    PointedCurve J n g r := by
  let angles (p : Fin n) (χ : AddChar J ℂ) (i : Fin (2*g-2)) : ℝ :=
    if h : χ ≠ 1 then Complex.arg ((roots p χ h).choose i) else 0
  refine ofEuler _ (normAt f φ abel equivariant fixed) index start origin positive hw jac
    (ofFrobenius f φ abel equivariant fixed) angles ?_
  intro p χ hχ m j hj
  have hz (i : Fin (2*g-2)) :
      (r:ℂ) * Complex.exp (angles p χ i * Complex.I) = (roots p χ hχ).choose i := by
    simpa only [angles, dite_eq_left hχ, (roots p χ hχ).choose_spec.1] using
      Complex.norm_mul_exp_arg_mul_I ((roots p χ hχ).choose i)
  simp_rw [hz]
  let term (o : ClosedOrbit f m) := factor (degree f o)
    (χ (fixed (orbitClass f φ abel equivariant o) -
      degree f o • normAt f φ abel equivariant fixed 0 (index p)))
  change PowerSeries.coeff j
    ((∏ i, term ((Fintype.equivFin (ClosedOrbit f m)).symm i)) *
     (∏ a, factor 1 ((roots p χ hχ).choose a))) = _
  rw [(Fintype.equivFin (ClosedOrbit f m)).symm.prod_comp term]
  exact (roots p χ hχ).choose_spec.2 m j hj

omit [∀ m, Fintype (Fixed f m)] in
lemma pointNorm_zero_val (p : Fixed f 0) :
    (pointNorm f φ abel equivariant p).val = abel p.val := by
  simp [pointNorm]

lemma orbitClass_translate {m : ℕ} (o : ClosedOrbit f m) (p : Fixed f 0) :
    (orbitClass f φ abel equivariant o -
      degree f o • pointNorm f φ abel equivariant p).val =
      ∑ x ∈ o.val, (abel x - abel p.val) := by
  change (orbitClass f φ abel equivariant o).val -
    degree f o • (pointNorm f φ abel equivariant p).val = _
  rw [orbitClass_val, pointNorm_zero_val, sum_sub_distrib, sum_const, degree]

omit [∀ m, Fintype (Fixed f m)] in
lemma rationalNorm (p : Fixed f 0) :
    pointNorm f φ abel equivariant (rationalInQuadratic f p) =
      pointNorm f φ abel equivariant p + pointNorm f φ abel equivariant p := by
  have hp : f p.val = p.val := by
    simpa [IsPeriodicPt, IsFixedPt] using p.property
  apply Subtype.ext
  change (pointNorm f φ abel equivariant (rationalInQuadratic f p)).val =
    (pointNorm f φ abel equivariant p).val + (pointNorm f φ abel equivariant p).val
  rw [pointNorm_zero_val]
  simp [pointNorm, rationalInQuadratic, sum_range_succ, hp]

lemma quadraticNorm (o : DegreeTwo f) (i : Fin 2) :
    pointNorm f φ abel equivariant (quadraticPoint f o i) =
      orbitClass f φ abel equivariant o.val := by
  simpa only [quadraticPoint, o.property, Nat.reduceAdd, Nat.reduceDiv, one_nsmul] using
    pointNorm_eq f φ abel equivariant o.val ⟨i.val, by simpa [o.property] using i.isLt⟩

/-- Use the Frobenius splitting to build the divisor classes behind the
genus-three ordered-pair multiplier. -/
def pairsFromFrobenius (fixed : φ.eqLocus (AddMonoidHom.id M) ≃+ J)
    (Y : PointedCurve J n 3 r)
    (base : Fin (Y.size 0) ≃ Fixed f 0) (quad : Fin (Y.size 1) ≃ Fixed f 1)
    (hbase : ∀ v, Y.N 0 v = fixed (pointNorm f φ abel equivariant (base v)))
    (hquad : ∀ v, Y.N 1 v = fixed (pointNorm f φ abel equivariant (quad v))) :
    PointedCurve.Pairs Y := by
  let e := (quad.trans (quadraticSplit f).symm).trans (Equiv.sumCongr base.symm (Equiv.refl _))
  refine Euler.pairs Y e (fun o : DegreeTwo f => fixed (orbitClass f φ abel equivariant o.val)) ?_
  intro v
  generalize hw : (quadraticSplit f).symm (quad v) = w
  have hv : quad v = quadraticSplit f w := by
    rw [← hw, Equiv.apply_symm_apply]
  rw [hquad, hv]
  cases w with
  | inl a =>
    have he : e v = .inl (base.symm a) := by simp [e, hw]
    rw [he, Sum.elim_inl]
    change fixed (pointNorm f φ abel equivariant (rationalInQuadratic f a)) = _
    rw [rationalNorm, hbase, map_add, base.apply_symm_apply]
  | inr a =>
    have he : e v = .inr a := by simp [e, hw]
    rw [he, Sum.elim_inr]
    change fixed (pointNorm f φ abel equivariant (quadraticPoint f a.2 (finTwoEquiv.symm a.1))) = _
    rw [quadraticNorm]

end Norm
end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Euler
