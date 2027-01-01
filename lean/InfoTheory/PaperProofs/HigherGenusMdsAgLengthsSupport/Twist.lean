module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Quadratic
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Sections
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Twist
open Finset Module Polynomial Quadratic
open scoped Classical
noncomputable section

section FunctionField
variable {K : Type*} [Field K] {g : ℕ}

/-- Coordinate embedding `K[X] →ₐ[K] AdjoinRoot (equation b p)` into the concrete
quadratic function field. -/
def coord (b : K) (p : K[X]) :
    K[X] →ₐ[K] AdjoinRoot (equation (RatFunc.C b) (algebraMap K[X] (RatFunc K) p)) :=
  ((Algebra.ofId (RatFunc K) (AdjoinRoot (equation (RatFunc.C b) (algebraMap K[X] (RatFunc K) p)))).restrictScalars K).comp
    (IsScalarTower.toAlgHom K K[X] (RatFunc K))

/-- Hyperelliptic deck involution on the concrete quadratic function field. -/
def deck (b : K) (p : K[X]) :
    AdjoinRoot (equation (RatFunc.C b) (algebraMap K[X] (RatFunc K) p)) →ₐ[K]
      AdjoinRoot (equation (RatFunc.C b) (algebraMap K[X] (RatFunc K) p)) :=
  (Quadratic.swap (RatFunc.C b) (algebraMap K[X] (RatFunc K) p)).restrictScalars K

lemma deck_coord (b : K) (p : K[X]) (a : K[X]) :
    deck b p (coord b p a) = coord b p a :=
  AlgHom.commutes (Quadratic.swap _ _) (algebraMap K[X] (RatFunc K) a)

lemma deck_involutive (b : K) (p : K[X]) : Function.Involutive (deck b p) :=
  Quadratic.involution (RatFunc.C b) (algebraMap K[X] (RatFunc K) p)

lemma coord_injective {b : K} {p : K[X]} (hb : b = 0 ∨ b = 1) (hp : p.natDegree = 2*g+1) :
    Function.Injective (coord b p) := by
  have hb' : RatFunc.C b = 0 ∨ RatFunc.C b = 1 := by
    rcases hb with rfl | rfl
    · exact .inl (map_zero _)
    · exact .inr (map_one _)
  have : Fact (Irreducible (equation (RatFunc.C b) (algebraMap K[X] (RatFunc K) p))) :=
    ⟨Quadratic.irreducible hp hb'⟩
  have hinj1 : Function.Injective
      (algebraMap (RatFunc K) (AdjoinRoot (equation (RatFunc.C b) (algebraMap K[X] (RatFunc K) p)))) :=
    RingHom.injective _
  have hinj2 : Function.Injective (algebraMap K[X] (RatFunc K)) :=
    IsFractionRing.injective K[X] (RatFunc K)
  exact hinj1.comp hinj2

/-- Concrete function-field geometry for `y² + b y = p(x)` with `deg p = 2g + 1`:
the function field `AdjoinRoot`, coordinate map `coord`, its injectivity, and the
deck involution `deck` are supplied directly rather than assumed as inputs. -/
structure FunctionGeometry (b : K) (p : K[X]) (J : Type*) [AddCommGroup J] (g : ℕ) where
  hb : b = 0 ∨ b = 1
  hp : p.natDegree = 2*g+1
  fr : K →+* K
  fb : fr b = b
  ff : ∀ a, fr (p.eval a) = p.eval (fr a)
  j : Model b (fun x => p.eval x) → J
  origin : j none = 0
  phi : J →+ J
  frobenius : ∀ x, j (Model.frob fr fb ff x) = phi (j x)
  conjugate : ∀ x, j (Model.flip x) = -j x
  lang : Function.Surjective (fun a => a - phi a)
  ord : AdjoinRoot (equation (RatFunc.C b) (algebraMap K[X] (RatFunc K) p)) →
    Model b (fun x => p.eval x) → ℤ
  covariant : ∀ h, h ≠ 0 → ∀ x, ord h (Model.flip x) = ord (deck b p h) x
  rr : Model b (fun x => p.eval x) →
    Submodule K (AdjoinRoot (equation (RatFunc.C b) (algebraMap K[X] (RatFunc K) p)))
  finiteRR : ∀ q, FiniteDimensional K (rr q)
  poles : ∀ q, ∀ a ∈ degreeLT K (g-1), coord b p a ∈ rr q
  dimension : ∀ q, q ≠ none → finrank K (rr q) ≤ g-1
  principal : ∀ (q : Model b (fun x => p.eval x)) (E : Multiset (Model b (fun x => p.eval x))),
    E.card = 2*g-2 → (E.map j).sum = j q →
    ∃ h ∈ rr q, h ≠ 0 ∧ ∀ x, x ≠ none →
      (@Multiset.count (Model b (fun x => p.eval x)) (fun a c => Classical.propDecidable (a = c)) x E : ℤ) =
        (@ite ℤ (x = q) (Classical.propDecidable _) 1 0) + ord h x

def FunctionGeometry.toHyperelliptic {b : K} {p : K[X]} {J : Type*} [AddCommGroup J]
    (D : FunctionGeometry b p J g) :
    Hyperelliptic (Model b (fun x => p.eval x)) J K
      (AdjoinRoot (equation (RatFunc.C b) (algebraMap K[X] (RatFunc K) p))) g := by
  have hb' : RatFunc.C b = 0 ∨ RatFunc.C b = 1 := by
    rcases D.hb with rfl | rfl
    · exact .inl (map_zero _)
    · exact .inr (map_one _)
  haveI : Fact (Irreducible (equation (RatFunc.C b) (algebraMap K[X] (RatFunc K) p))) :=
    ⟨Quadratic.irreducible D.hp hb'⟩
  let G : Model.Geometry b (fun x => p.eval x) J
      (AdjoinRoot (equation (RatFunc.C b) (algebraMap K[X] (RatFunc K) p))) g := {
    fr := D.fr
    fb := D.fb
    ff := D.ff
    j := D.j
    origin := D.origin
    phi := D.phi
    frobenius := D.frobenius
    conjugate := D.conjugate
    lang := D.lang
    coord := coord b p
    inj := coord_injective D.hb D.hp
    deck := deck b p
    base := deck_coord b p
    ord := D.ord
    covariant := D.covariant
    rr := D.rr
    finiteRR := D.finiteRR
    poles := D.poles
    dimension := D.dimension
    principal := D.principal }
  exact G.toHyperelliptic
end FunctionField

section CharTwo
variable {E K : Type*} [Field E] [Fintype E] [CharP E 2] [Algebra (ZMod 2) E]
  [Field K] [Fintype K] [CharP K 2] [Algebra E K] [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) E K]

omit [Fintype K] [Algebra (ZMod 2) K] in
/-- In characteristic 2, `none` is the unique Weierstrass point (fixed point of `flip`)
on `y² + y = f(x)`. -/
lemma flip_fixed_char2 (f : K → K) (x : Model (1 : K) f) :
    Model.flip x = x ↔ x = none := by
  cases x with
  | none => simp [Model.flip]
  | some p =>
    simp only [Model.flip, Option.some.injEq, reduceCtorEq, iff_false]
    intro h
    have hy : -1 - p.val.2 = p.val.2 := congrArg (fun r => r.val.2) h
    have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
    have h1 : (1 : K) = 0 := by linear_combination -hy - p.val.2 * h2
    exact one_ne_zero h1

omit [Fintype K] [Algebra (ZMod 2) K] in
lemma weierstrass_card_char2 (f : K → K) (W : Finset (Model (1 : K) f)) :
    (W.filter fun x => Model.flip x = x).card ≤ 1 := by
  have hsub : (W.filter fun x => Model.flip x = x) ⊆ {none} := by
    intro x hx
    exact mem_singleton.mpr ((flip_fixed_char2 f x).mp (mem_filter.mp hx).2)
  exact (card_le_card hsub).trans (by simp)

omit [Fintype K] [Algebra (ZMod 2) K] in
/-- Telescoping Artin–Schreier Frobenius sum in characteristic 2:
`y^(2^m) + y = ∑_{i < m} (y² + y)^(2^i)`. -/
lemma as_pow_two_sum (y : K) (m : ℕ) :
    y ^ (2 ^ m) + y = ∑ i ∈ range m, (y ^ 2 + y) ^ (2 ^ i) := by
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  induction m with
  | zero => simp [← two_mul, h2]
  | succ m ih =>
    rw [sum_range_succ, ← ih, pow_succ 2 m, pow_mul, add_pow_char_pow]
    have hsq : (y ^ 2) ^ (2 ^ m) = (y ^ (2 ^ m)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hsq]
    linear_combination -(y ^ (2 ^ m)) * h2

omit [CharP E 2] [CharP K 2] in
/-- Over a quadratic extension `K/E` in characteristic 2, any `a ∈ E` has
`Tr_{K/F₂}(a) = 0`, so `y² + y = a` has exactly two solutions in `K`. -/
lemma trace_base_zero_char2 (hr : finrank E K = 2) (a : E) :
    Algebra.trace (ZMod 2) K (algebraMap E K a) = 0 := by
  rw [← Algebra.trace_trace (R := ZMod 2) (S := E) (T := K),
    Algebra.trace_algebraMap, hr, map_nsmul, two_smul]
  exact CharTwo.add_self_eq_zero _

omit [CharP E 2] in
lemma as_fiber_base_char2 (hr : finrank E K = 2) (a : E) :
    (univ.filter fun y : K => Fibers.AS y = algebraMap E K a).card = 2 := by
  have h := Fibers.fiber (F := K) (algebraMap E K a)
  unfold Fibers.count Families.sign at h
  rw [trace_base_zero_char2 hr a, ite_eq_left rfl] at h
  have : ((univ.filter fun y : K => Fibers.AS y = algebraMap E K a).card : ℝ) = 2 := by linarith
  exact_mod_cast this

omit [CharP E 2] [Fintype K] in
/-- Frobenius action on an Artin–Schreier solution `y ∈ K` over `a ∈ E`:
`y^|E| + y = Tr_{E/F₂}(a)` inside `K`. -/
lemma as_frob_shift_char2 {a : E} {y : K} (hy : y ^ 2 + y = algebraMap E K a) :
    y ^ (Fintype.card E) + y = algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) E a) := by
  have hcard : Fintype.card E = 2 ^ finrank (ZMod 2) E := by
    have := Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
    simpa [ZMod.card] using this
  rw [hcard, as_pow_two_sum, hy]
  have htr := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) E a
  have hmap := congrArg (algebraMap E K) htr
  rw [← IsScalarTower.algebraMap_apply (ZMod 2) E K] at hmap
  rw [hmap, map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_pow, Nat.card_eq_fintype_card, ZMod.card]

omit [CharP E 2] [Algebra (ZMod 2) E] [CharP K 2] [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) E K] in
/-- Elements of `K` fixed by the `|E|`-th power Frobenius are precisely the image of `E`. -/
lemma fixed_by_frob_iff_mem_base (x : K) :
    x ^ (Fintype.card E) = x ↔ ∃ x₀ : E, algebraMap E K x₀ = x := by
  let S : Finset K := univ.filter fun z : K => z ^ (Fintype.card E) = z
  let img : Finset K := univ.image (algebraMap E K)
  have hsub : img ⊆ S := by
    intro z hz
    obtain ⟨x₀, _, rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _, by rw [← map_pow, FiniteField.pow_card]⟩
  have hcard_le : S.card ≤ Fintype.card E := by
    have hsub' : S ⊆ (X ^ Fintype.card E - X : K[X]).roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots]
      · simp [IsRoot.def, (mem_filter.mp hz).2]
      · intro h0
        have hdeg : (X ^ Fintype.card E - X : K[X]).natDegree = Fintype.card E := by
          rw [natDegree_sub_eq_left_of_natDegree_lt]
          · simp
          · simp [Fintype.one_lt_card]
        rw [h0, natDegree_zero] at hdeg
        exact (Fintype.card_pos (α := E)).ne hdeg
    refine (card_le_card hsub').trans ((Multiset.toFinset_card_le _).trans ?_)
    have hdeg : (X ^ Fintype.card E - X : K[X]).natDegree = Fintype.card E := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp [Fintype.one_lt_card]
    exact (Polynomial.card_roots' _).trans_eq hdeg
  have hcard_img : img.card = Fintype.card E := by
    rw [card_image_of_injective _ (algebraMap E K).injective, card_univ]
  have heq : img = S := eq_of_subset_of_card_le hsub (hcard_le.trans_eq hcard_img.symm)
  have hmem : x ∈ S ↔ x ∈ img := by rw [heq]
  simpa [S, img] using hmem

omit [CharP E 2] in
/-- Exact count of `τ`-fixed points on `y² + y = p(x)` over a quadratic extension `K/E`
in characteristic 2. -/
theorem card_fix_tau_char2 (hr : finrank E K = 2) (p : E[X]) :
    let fr : K →+* K := (FiniteField.frobeniusAlgEquivOfAlgebraic E K).toRingHom
    let f : K → K := fun x => p.eval₂ (algebraMap E K) x
    let ff : ∀ a, fr (f a) = f (fr a) := fun a => by
      dsimp only [f, fr]
      rw [Polynomial.hom_eval₂]
      congr 1
      ext c
      exact (FiniteField.frobeniusAlgEquivOfAlgebraic E K).commutes c
    ((univ.filter fun q : Model (1 : K) f =>
        Model.flip (Model.frob fr (map_one fr) ff q) = q).card : ℝ) =
      (Fintype.card E : ℝ) + 1 - ∑ x : E, Families.sign (p.eval x) := by
  intro fr f ff
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have hfr_apply : ∀ z : K, fr z = z ^ (Fintype.card E) := fun _ => rfl
  let W := univ.filter fun q : Model (1 : K) f =>
    Model.flip (Model.frob fr (map_one fr) ff q) = q
  let Waff := univ.filter fun q : {r : K × K // r.2 ^ 2 + 1 * r.2 = f r.1} =>
    fr q.val.1 = q.val.1 ∧ -1 - fr q.val.2 = q.val.2
  have hWcard : W.card = Waff.card + 1 := by
    have hsplit : W = insert none (Waff.image Option.some) := by
      ext q
      cases q with
      | none =>
        simp only [W, mem_filter, mem_univ, true_and, mem_insert, true_or, iff_true]
        rfl
      | some r =>
        simp only [W, Waff, mem_filter, mem_univ, true_and, mem_insert, reduceCtorEq, false_or,
          mem_image, Option.some.injEq, exists_eq_right]
        simp [Model.frob, Model.flip, Subtype.ext_iff, Prod.ext_iff]
    rw [hsplit, card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _)]
  have hWaff : (Waff.card : ℝ) = ∑ x₀ : E, (1 - Families.sign (p.eval x₀)) := by
    let fiber (x₀ : E) := univ.filter fun y : K => Fibers.AS y = algebraMap E K (p.eval x₀)
    have hbij : Waff.card = ∑ x₀ : E, if Algebra.trace (ZMod 2) E (p.eval x₀) = 1 then (fiber x₀).card else 0 := by
      let T := (univ.filter fun x₀ : E => Algebra.trace (ZMod 2) E (p.eval x₀) = 1).sigma fiber
      have hcardT : T.card = ∑ x₀ : E, if Algebra.trace (ZMod 2) E (p.eval x₀) = 1 then (fiber x₀).card else 0 := by
        rw [card_sigma, ← sum_filter]
      rw [← hcardT]
      refine Finset.card_bij (fun (q : {r : K × K // r.2 ^ 2 + 1 * r.2 = f r.1}) (hq : q ∈ Waff) =>
        ⟨(fixed_by_frob_iff_mem_base (E := E) q.val.1).mp (mem_filter.mp hq).2.1 |>.choose, q.val.2⟩) ?_ ?_ ?_
      · intro q hq
        have hx := (fixed_by_frob_iff_mem_base (E := E) q.val.1).mp (mem_filter.mp hq).2.1
        set x₀ := hx.choose
        have hx₀ : algebraMap E K x₀ = q.val.1 := hx.choose_spec
        have hy : q.val.2 ^ 2 + q.val.2 = algebraMap E K (p.eval x₀) := by
          have hp := q.property
          rw [one_mul, ← hx₀] at hp
          simpa [f, Polynomial.eval₂_at_apply, Polynomial.eval_map] using hp
        have hshift := as_frob_shift_char2 hy
        have htau := (mem_filter.mp hq).2.2
        rw [hfr_apply] at htau
        have hsum1 : q.val.2 ^ (Fintype.card E) + q.val.2 = 1 := by
          linear_combination -htau - h2
        rw [hsum1] at hshift
        have htr1 : Algebra.trace (ZMod 2) E (p.eval x₀) = 1 := by
          apply (algebraMap (ZMod 2) K).injective
          rw [map_one]
          exact hshift.symm
        exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, htr1⟩,
          mem_filter.mpr ⟨mem_univ _, hy⟩⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        have h1 := congrArg Sigma.fst heq
        have h2' := congrArg Sigma.snd heq
        dsimp at h1 h2'
        have hx1 := ((fixed_by_frob_iff_mem_base (E := E) q₁.val.1).mp (mem_filter.mp hq₁).2.1).choose_spec
        have hx2 := ((fixed_by_frob_iff_mem_base (E := E) q₂.val.1).mp (mem_filter.mp hq₂).2.1).choose_spec
        exact Subtype.ext (Prod.ext (by rw [← hx1, ← hx2, h1]) h2')
      · intro ⟨x₀, y⟩ hxy
        obtain ⟨hx₀, hy⟩ := mem_sigma.mp hxy
        have htr1 : Algebra.trace (ZMod 2) E (p.eval x₀) = 1 := (mem_filter.mp hx₀).2
        have hy' : y ^ 2 + y = algebraMap E K (p.eval x₀) := (mem_filter.mp hy).2
        let q : {r : K × K // r.2 ^ 2 + 1 * r.2 = f r.1} :=
          ⟨(algebraMap E K x₀, y), by
            rw [one_mul, hy']
            simp [f, Polynomial.eval₂_at_apply]⟩
        refine ⟨q, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
        · rw [hfr_apply, ← map_pow, FiniteField.pow_card]
        · rw [hfr_apply]
          have hshift := as_frob_shift_char2 hy'
          rw [htr1, map_one] at hshift
          linear_combination -hshift - h2
        · apply Sigma.ext
          · apply (algebraMap E K).injective
            exact ((fixed_by_frob_iff_mem_base (E := E) (algebraMap E K x₀)).mp
              (by rw [← map_pow, FiniteField.pow_card])).choose_spec
          · exact HEq.rfl
    rw [hbij, Nat.cast_sum]
    apply sum_congr rfl
    intro x₀ _
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz2 (Algebra.trace (ZMod 2) E (p.eval x₀)) with h0 | h1
    · simp [h0, Families.sign]
    · have hne : (1 : ZMod 2) ≠ 0 := by decide
      simp [h1, hne, Families.sign, fiber, as_fiber_base_char2 hr (p.eval x₀)]
      norm_num
  rw [hWcard, Nat.cast_add, Nat.cast_one, hWaff, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one]
  ring

/-- Concrete non-Weierstrass `τ`-fixed point on the maximal curve `y² + y = x^(2g+1)`
over `K/E` with `|E| = |F|²`, `(2g+1) ∣ (|F| + 1)`, and `2g < |F|`. -/
theorem maximal_twist_point_char2 {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Algebra (ZMod 2) F] [Algebra F E] [IsScalarTower (ZMod 2) F E]
    {g : ℕ} (hFE : finrank F E = 2) (hEcard : Fintype.card E = Fintype.card F ^ 2)
    (hEK : finrank E K = 2) (hd : 2*g+1 ∣ Fintype.card F + 1) (hs : 2*g < Fintype.card F) :
    let fr : K →+* K := (FiniteField.frobeniusAlgEquivOfAlgebraic E K).toRingHom
    let p : E[X] := X ^ (2*g+1)
    let f : K → K := fun x => p.eval₂ (algebraMap E K) x
    let ff : ∀ a, fr (f a) = f (fr a) := fun a => by
      dsimp only [f, fr]
      rw [Polynomial.hom_eval₂]
      congr 1
      ext c
      exact (FiniteField.frobeniusAlgEquivOfAlgebraic E K).commutes c
    ∃ q : Model (1 : K) f,
      Model.flip (Model.frob fr (map_one fr) ff q) = q ∧ Model.flip q ≠ q := by
  intro fr p f ff
  let W := univ.filter fun q : Model (1 : K) f =>
    Model.flip (Model.frob fr (map_one fr) ff q) = q
  have hcard := card_fix_tau_char2 (E := E) (K := K) hEK p
  have hsum : ∑ x : E, Families.sign (p.eval x) = 2 * g * (Fintype.card F : ℝ) := by
    simpa [p] using Binary.maximal_sum (F := F) (E := E) hFE hEcard hd
  have hW : (W.card : ℝ) = (Fintype.card F : ℝ) ^ 2 + 1 - 2 * g * (Fintype.card F : ℝ) := by
    rw [hcard, hsum, hEcard, Nat.cast_pow]
  have hgt : 1 < W.card := by
    have h1 : (1 : ℝ) < (W.card : ℝ) := by
      rw [hW]
      have hs' : (2 * (g : ℝ)) < (Fintype.card F : ℝ) := by exact_mod_cast hs
      have hF : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
      nlinarith
    exact_mod_cast h1
  have hlt : (W.filter fun q => Model.flip q = q).card < W.card :=
    (weierstrass_card_char2 f W).trans_lt hgt
  obtain ⟨q, hqW, hqne⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨q, (mem_filter.mp hqW).2, ?_⟩
  intro heq
  exact hqne (mem_filter.mpr ⟨hqW, heq⟩)

/-- Concrete non-Weierstrass `τ`-fixed point on the genus-3 curve `y² + y = x⁷`
over `K/E` with `|E| = 2^(6t)` (`t ≥ 1`) whenever `|X(E)| ≤ 2^(6t) + 1 + 6·2^(3t)`. -/
theorem genus_three_twist_point_char2 {t : ℕ} (ht : 1 ≤ t)
    (hEcard : Fintype.card E = 2 ^ (6 * t)) (hEK : finrank E K = 2)
    (hupper : Fibers.points Fibers.AS (fun x : E => x ^ 7) ≤ (2 : ℝ) ^ (6 * t) + 1 + 6 * 2 ^ (3 * t)) :
    let fr : K →+* K := (FiniteField.frobeniusAlgEquivOfAlgebraic E K).toRingHom
    let p : E[X] := X ^ 7
    let f : K → K := fun x => p.eval₂ (algebraMap E K) x
    let ff : ∀ a, fr (f a) = f (fr a) := fun a => by
      dsimp only [f, fr]
      rw [Polynomial.hom_eval₂]
      congr 1
      ext c
      exact (FiniteField.frobeniusAlgEquivOfAlgebraic E K).commutes c
    ∃ q : Model (1 : K) f,
      Model.flip (Model.frob fr (map_one fr) ff q) = q ∧ Model.flip q ≠ q := by
  intro fr p f ff
  let W := univ.filter fun q : Model (1 : K) f =>
    Model.flip (Model.frob fr (map_one fr) ff q) = q
  have hcard := card_fix_tau_char2 (E := E) (K := K) hEK p
  have heven := Fibers.even (F := E) (fun x : E => x ^ 7)
  rw [hEcard, Nat.cast_pow, Nat.cast_ofNat] at heven hcard
  have hsum : ∑ x : E, Families.sign (p.eval x) ≤ 6 * (2 : ℝ) ^ (3 * t) := by
    have : ∑ x : E, Families.sign (x ^ 7) ≤ 6 * (2 : ℝ) ^ (3 * t) := by linarith
    simpa [p] using this
  have hpow : (2 : ℝ) ^ (6 * t) = ((2 : ℝ) ^ (3 * t)) ^ 2 := by
    rw [← pow_mul, show 3 * t * 2 = 6 * t by ring]
  have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (3 * t) := by
    have : 3 ≤ 3 * t := by omega
    calc
      (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ (3 * t) := pow_le_pow_right₀ (by norm_num) this
  have hgt : 1 < W.card := by
    have h1 : (1 : ℝ) < (W.card : ℝ) := by
      have hW : (W.card : ℝ) = (2 : ℝ) ^ (6 * t) + 1 - ∑ x : E, Families.sign (p.eval x) := hcard
      nlinarith
    exact_mod_cast h1
  have hlt : (W.filter fun q => Model.flip q = q).card < W.card :=
    (weierstrass_card_char2 f W).trans_lt hgt
  obtain ⟨q, hqW, hqne⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨q, (mem_filter.mp hqW).2, ?_⟩
  intro heq
  exact hqne (mem_filter.mpr ⟨hqW, heq⟩)

end CharTwo

section OddChar
variable {E K : Type*} [Field E] [Fintype E] [Field K] [Fintype K] [Algebra E K]

omit [Fintype K] in
/-- In odd characteristic, `y² = p(x)` has at most `deg p + 1` Weierstrass points. -/
lemma weierstrass_card_odd (ho : ringChar K ≠ 2) {p : K[X]} (hp : p ≠ 0)
    (W : Finset (Model (0 : K) (fun x => p.eval x))) :
    (W.filter fun q => Model.flip q = q).card ≤ p.natDegree + 1 := by
  let S := W.filter fun q => Model.flip q = q
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have := CharP.cast_eq_zero_iff K (ringChar K) 2 |>.mp (by simpa using h)
    have hp' : Nat.Prime (ringChar K) ∨ ringChar K = 0 := CharP.char_is_prime_or_zero K (ringChar K)
    rcases hp' with hpr | h0
    · have := (Nat.dvd_prime Nat.prime_two).mp this
      rcases this with h1 | h2'
      · exact hpr.ne_one h1
      · exact ho h2'
    · rw [h0] at this; exact absurd (Nat.eq_zero_of_zero_dvd this) (by decide)
  let emb : S → Option {x : K // x ∈ p.roots.toFinset} := fun ⟨q, hq⟩ =>
    match q with
    | none => none
    | some r => some ⟨r.val.1, by
        have hfl := (mem_filter.mp hq).2
        simp only [Model.flip, Option.some.injEq] at hfl
        have hy : -0 - r.val.2 = r.val.2 := congrArg (fun z => z.val.2) hfl
        have hy0 : r.val.2 = 0 := by
          have : (2 : K) * r.val.2 = 0 := by linear_combination -hy
          exact (mul_eq_zero.mp this).resolve_left h2
        have hpx : p.eval r.val.1 = 0 := by
          have := r.property
          rw [hy0] at this
          simpa using this.symm
        rw [Multiset.mem_toFinset, mem_roots hp]
        exact hpx⟩
  have hinj : Function.Injective emb := by
    rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
    cases q₁ with
    | none =>
      cases q₂ with
      | none => rfl
      | some _ => simp [emb] at heq
    | some r₁ =>
      cases q₂ with
      | none => simp [emb] at heq
      | some r₂ =>
        simp only [emb, Option.some.injEq, Subtype.mk.injEq] at heq
        have hy1 : r₁.val.2 = 0 := by
          have hfl := (mem_filter.mp hq₁).2
          simp only [Model.flip, Option.some.injEq] at hfl
          have hy := congrArg (fun z => z.val.2) hfl
          exact (mul_eq_zero.mp (by linear_combination -hy)).resolve_left h2
        have hy2 : r₂.val.2 = 0 := by
          have hfl := (mem_filter.mp hq₂).2
          simp only [Model.flip, Option.some.injEq] at hfl
          have hy := congrArg (fun z => z.val.2) hfl
          exact (mul_eq_zero.mp (by linear_combination -hy)).resolve_left h2
        exact Subtype.ext (congrArg Option.some (Subtype.ext (Prod.ext heq (hy1.trans hy2.symm))))
  have hcard := Fintype.card_le_of_injective emb hinj
  simp only [Fintype.card_coe, Fintype.card_option] at hcard
  exact hcard.trans (Nat.add_le_add_right ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)) 1)

end OddChar

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Twist
