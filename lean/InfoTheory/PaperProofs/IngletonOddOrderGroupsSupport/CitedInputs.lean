import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Util.CollectAxioms

/-!
# Cited Literature Inputs

Following Manuscript Standards §1.6, published theorems from the external literature that are
invoked in the proofs of Theorem 7 (`thm:commutator-cover`) and Theorem 8 (`thm:2engel`) are
packaged as explicit hypothesis structures rather than Lean axioms:

1. `PaajanenInput` — Paajanen (2014), Corollary 2.13: every finite `p`-group of nilpotency class
   strictly less than `p` satisfies the group Ingleton inequality.
2. `GreenMacaulayInput` — Green (1989), Theorem 1 and Macaulay (1927) / Bruns–Herzog (1993),
   Theorem 4.2.10: for a standard graded Artinian Gorenstein algebra over `𝔽₃` with Hilbert
   function `(1, n, h, n, 1)` and deficit `u = n - h ≥ 1`, passing to a general hyperplane
   section over the algebraic closure yields an integer `q = dim Ā₃` satisfying
   `u ≤ q ≤ g₃(n)` and `q ≤ (q - u)^{\langle 2 \rangle}`.

Both structures are accompanied by explicit non-vacuity witnesses.
-/

namespace InfoTheory.PaperProofs.IngletonOddOrderGroups

open InfoTheory.Problems.IngletonOddOrderGroups
open scoped commutatorElement

/-! ### Paajanen (2014), Corollary 2.13 -/

/-- Published theorem of Paajanen (2014), Corollary 2.13: every finite `p`-group of nilpotency
    class `< p` satisfies the group Ingleton inequality. -/
structure PaajanenInput : Prop where
  ingleton_of_class_lt_prime :
    ∀ {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G],
      IsPGroup p G → [Group.IsNilpotent G] → Group.nilpotencyClass G < p →
        GroupSatisfiesIngleton G

/-- Non-vacuity sanity check: for `p = 2`, a finite `2`-group of nilpotency class `< 2` is
    abelian, and abelian groups satisfy the group Ingleton inequality. -/
theorem paajanen_nonvacuous_p2 {G : Type} [Group G] [Finite G]
    [Group.IsNilpotent G] (hclass : Group.nilpotencyClass G < 2) :
    GroupSatisfiesIngleton G := by
  intro G₁ G₂ G₃ G₄
  have hcomm : (⊤ : Subgroup G).lowerCentralSeries 1 = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (Nat.lt_succ_iff.mp hclass)
  have hN : G₂.Normal := by
    constructor
    intro n hn g
    have hmem' : ⁅g, n⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 1 := by
      rw [Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.subset_closure ⟨g, Subgroup.mem_top _, n, Subgroup.mem_top _, rfl⟩
    rw [hcomm, Subgroup.mem_bot] at hmem'
    have hgn : g * n * g⁻¹ = n := by
      have h1 : g * n * g⁻¹ * n⁻¹ = 1 := by
        simpa [commutatorElement_def] using hmem'
      calc g * n * g⁻¹ = (g * n * g⁻¹ * n⁻¹) * n := by group
        _ = 1 * n := by rw [h1]
        _ = n := one_mul n
    rw [hgn]
    exact hn
  exact InfoTheory.Known.Certificates.IngletonOddOrderGroups.satisfiesGroupIngleton_of_normal_right
    G₁ G₂ G₃ G₄

/-! ### Macaulay binomial expansion and Green–Macaulay functions -/

/-- Find the largest `a ≥ d` with `Nat.choose a d ≤ m` (assuming `m ≥ 1` and `d ≥ 1`).
    Structurally recursive so kernel reduction (`decide`) computes it directly. -/
def maxBinomBaseGo (m d : ℕ) : ℕ → ℕ
  | 0 => d
  | k + 1 => if Nat.choose (k + 1) d ≤ m then k + 1 else maxBinomBaseGo m d k

def maxBinomBase (m d : ℕ) : ℕ :=
  maxBinomBaseGo m d (m + d)

/-- Macaulay `d`-binomial expansion of `m`: returns the list of pairs `(a_i, i)` in descending
    order of `i` such that `m = ∑ (a_i.choose i)` with `a_d > a_{d-1} > ... ≥ j ≥ 1`. -/
def macaulayExpand : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | m, d' + 1 =>
    if m = 0 then []
    else
      let d := d' + 1
      let a := maxBinomBase m d
      let c := Nat.choose a d
      (a, d) :: macaulayExpand (m - c) d'

/-- Green's lower-shift function `g_d(m) = ∑ choose (a_i - 1) i`. -/
def greenLower (m d : ℕ) : ℕ :=
  (macaulayExpand m d).foldl (fun acc p => acc + Nat.choose (p.1 - 1) p.2) 0

/-- Macaulay's upper-shift function `m^{\langle d \rangle} = ∑ choose (a_i + 1) (i + 1)`,
    with `0^{\langle d \rangle} = 0`. -/
def macaulayUpper (m d : ℕ) : ℕ :=
  (macaulayExpand m d).foldl (fun acc p => acc + Nat.choose (p.1 + 1) (p.2 + 1)) 0

/-- The homogeneous presentation of a standard graded Artinian Gorenstein algebra over
`F` with Hilbert function `(1, n, h, n, 1)`. Degree zero and degree four are copies of
`F`, degree-zero multiplication acts by scalars, and products of total degree above four
vanish. The graded commutativity and associativity laws concern all remaining cases:
degree one times degree one, degree two times degree two, and positive-degree triples
of types `(1, 1, 1)` and `(1, 1, 2)`. The spanning conditions give generation in degrees
two and three. Positive degree-one dimension and the nondegenerate degree `(1, 3)` pairing
give generation of the one-dimensional degree-four socle. -/
structure StandardGradedArtinianGorenstein4 (F : Type) [Field F] (n h : ℕ) where
  /-- Degree-1 space of dimension `n`. -/
  A₁ : Type
  [instAdd1 : AddCommGroup A₁]
  [instMod1 : Module F A₁]
  [instFin1 : Module.Finite F A₁]
  dim1 : Module.finrank F A₁ = n
  dim1_pos : 0 < n
  /-- Degree-2 space of dimension `h`. -/
  A₂ : Type
  [instAdd2 : AddCommGroup A₂]
  [instMod2 : Module F A₂]
  [instFin2 : Module.Finite F A₂]
  dim2 : Module.finrank F A₂ = h
  /-- Degree-3 space of dimension `n`. -/
  A₃ : Type
  [instAdd3 : AddCommGroup A₃]
  [instMod3 : Module F A₃]
  [instFin3 : Module.Finite F A₃]
  dim3 : Module.finrank F A₃ = n
  /-- Degree-1 × Degree-1 → Degree-2 multiplication, surjective (standard graded). -/
  mul11 : A₁ →ₗ[F] A₁ →ₗ[F] A₂
  mul11_surj : ∀ y : A₂, y ∈ Submodule.span F {z | ∃ a b : A₁, mul11 a b = z}
  /-- Degree-1 × Degree-2 → Degree-3 multiplication, surjective (standard graded). -/
  mul12 : A₁ →ₗ[F] A₂ →ₗ[F] A₃
  mul12_surj : ∀ y : A₃, y ∈ Submodule.span F {z | ∃ a : A₁, ∃ b : A₂, mul12 a b = z}
  /-- Nondegenerate Gorenstein pairing `A₁ × A₃ → F`. -/
  pair13 : A₁ →ₗ[F] A₃ →ₗ[F] F
  pair13_left_nondeg : ∀ a : A₁, (∀ b : A₃, pair13 a b = 0) → a = 0
  pair13_right_nondeg : ∀ b : A₃, (∀ a : A₁, pair13 a b = 0) → b = 0
  /-- Nondegenerate Gorenstein pairing `A₂ × A₂ → F`. -/
  pair22 : A₂ →ₗ[F] A₂ →ₗ[F] F
  pair22_nondeg : ∀ a : A₂, (∀ b : A₂, pair22 a b = 0) → a = 0
  /-- Commutativity in degree two. -/
  mul11_comm : ∀ a b : A₁, mul11 a b = mul11 b a
  /-- Independence of bracketing for three degree-one factors. -/
  mul12_assoc : ∀ a b c : A₁, mul12 a (mul11 b c) = mul12 b (mul11 a c)
  /-- Commutativity of complementary degree-two factors. -/
  pair22_comm : ∀ a b : A₂, pair22 a b = pair22 b a
  /-- Independence of bracketing for degree-one, degree-one, degree-two factors. -/
  pair_assoc : ∀ (a b : A₁) (c : A₂), pair13 a (mul12 b c) = pair22 (mul11 a b) c

/-- The homogeneous pieces of `F[X]/(X^5)` give a model of the graded laws. -/
theorem standardGradedArtinianGorenstein4_nonempty_1_1 (F : Type) [Field F] :
    Nonempty (StandardGradedArtinianGorenstein4 F 1 1) := by
  let mult : F →ₗ[F] F →ₗ[F] F :=
    LinearMap.mk₂ F (· * ·) add_mul
      (fun c a b => by simp only [smul_eq_mul, mul_assoc])
      (fun a b c => mul_add a b c)
      (fun c a b => by simp only [smul_eq_mul, mul_left_comm])
  refine ⟨{
    A₁ := F
    dim1 := Module.finrank_self F
    dim1_pos := Nat.zero_lt_one
    A₂ := F
    dim2 := Module.finrank_self F
    A₃ := F
    dim3 := Module.finrank_self F
    mul11 := mult
    mul11_surj := ?_
    mul12 := mult
    mul12_surj := ?_
    pair13 := mult
    pair13_left_nondeg := ?_
    pair13_right_nondeg := ?_
    pair22 := mult
    pair22_nondeg := ?_
    mul11_comm := mul_comm
    mul12_assoc := mul_left_comm
    pair22_comm := mul_comm
    pair_assoc := fun a b c => (mul_assoc a b c).symm
  }⟩
  · intro y
    exact Submodule.subset_span ⟨1, y, one_mul y⟩
  · intro y
    exact Submodule.subset_span ⟨1, y, one_mul y⟩
  · intro a ha
    simpa only [mul_one] using (show a * 1 = 0 from ha 1)
  · intro b hb
    simpa only [one_mul] using (show 1 * b = 0 from hb 1)
  · intro a ha
    simpa only [mul_one] using (show a * 1 = 0 from ha 1)

/-- A Hilbert function `(1, 2, 1, 2, 1)` is incompatible with the graded
associativity and generation laws. In degree two, any nonzero product spans.
Multiplication by it would have to be bijective from degree one to degree
three, but a nonzero kernel vector for one factor also annihilates the product. -/
theorem not_nonempty_standardGradedArtinianGorenstein4_2_1 (F : Type) [Field F] :
    ¬ Nonempty (StandardGradedArtinianGorenstein4 F 2 1) := by
  rintro ⟨A⟩
  let := A.instAdd1
  let := A.instMod1
  let := A.instFin1
  let := A.instAdd2
  let := A.instMod2
  let := A.instFin2
  let := A.instAdd3
  let := A.instMod3
  let := A.instFin3
  have hDim2 : 0 < Module.finrank F A.A₂ := by rw [A.dim2]; exact Nat.zero_lt_one
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hDim2
  obtain ⟨a, b, hab⟩ : ∃ a b : A.A₁, A.mul11 a b ≠ 0 := by
    by_contra h
    have hbot : Submodule.span F {z | ∃ a b : A.A₁, A.mul11 a b = z} ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro z ⟨a, b, rfl⟩
      apply (Submodule.mem_bot F).mpr
      by_contra hab
      exact h ⟨a, b, hab⟩
    exact hw ((Submodule.mem_bot F).mp (hbot (A.mul11_surj w)))
  let u := A.mul11 a b
  have hu : u ≠ 0 := hab
  have hSpan : Submodule.span F ({u} : Set A.A₂) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hu, A.dim2]
  let T : A.A₁ →ₗ[F] A.A₃ := A.mul12.flip u
  have hRange : LinearMap.range T = ⊤ := by
    apply top_unique
    intro y _
    refine (Submodule.span_le.mpr ?_) (A.mul12_surj y)
    rintro z ⟨x, v, rfl⟩
    have hv : v ∈ Submodule.span F ({u} : Set A.A₂) := by rw [hSpan]; exact Submodule.mem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    refine ⟨c • x, ?_⟩
    change A.mul12 (c • x) u = A.mul12 x (c • u)
    simp
  have hT : Function.Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) (by rw [A.dim1, A.dim3])).mpr
      (LinearMap.range_eq_top.mp hRange)
  have hNoInj : ¬ Function.Injective (A.mul11 a) := by
    intro h
    have hDim := LinearMap.finrank_le_finrank_of_injective h
    rw [A.dim1, A.dim2] at hDim
    omega
  obtain ⟨x, hx, hax⟩ : ∃ x : A.A₁, x ≠ 0 ∧ A.mul11 a x = 0 := by
    by_contra h
    apply hNoInj
    apply (injective_iff_map_eq_zero (A.mul11 a)).mpr
    intro x hax
    by_contra hx
    exact h ⟨x, hx, hax⟩
  have hTx : T x = 0 := by
    change A.mul12 x (A.mul11 a b) = 0
    rw [A.mul11_comm a b, A.mul12_assoc x b a, A.mul11_comm x a, hax, map_zero]
  exact hx (hT (hTx.trans T.map_zero.symm))

/-- Published characteristic-free theorems of Green (1989, Theorem 1) and Macaulay (1927) /
    Bruns–Herzog (1993, Theorem 4.2.10), applied to a standard graded Artinian Gorenstein
    algebra of socle degree `4` and Hilbert function `(1, n, h, n, 1)` with `n > h`:
    passing to a general hyperplane section over the algebraic closure yields an integer
    `q = dim Ā₃` satisfying `n - h ≤ q ≤ g₃(n)` and `q ≤ (q - (n - h))^{\langle 2 \rangle}`. -/
structure GreenMacaulayInput : Prop where
  hyperplane_bound :
    ∀ {F : Type} [Field F] {n h : ℕ},
      Nonempty (StandardGradedArtinianGorenstein4 F n h) →
      h < n →
      ∃ q : ℕ, n - h ≤ q ∧ q ≤ greenLower n 3 ∧ q ≤ macaulayUpper (q - (n - h)) 2

/-- The numerical Green–Macaulay inequalities are attained at `(n, h) = (20, 16)`
with `q = 10`. This is a witness for the inequalities. -/
theorem greenMacaulay_satisfiable_20_16 :
    ∃ q : ℕ, 20 - 16 ≤ q ∧ q ≤ greenLower 20 3 ∧ q ≤ macaulayUpper (q - (20 - 16)) 2 :=
  ⟨10, by decide⟩

end InfoTheory.PaperProofs.IngletonOddOrderGroups

open Lean InfoTheory.PaperProofs.IngletonOddOrderGroups in
run_cmd do
  for decl in [``standardGradedArtinianGorenstein4_nonempty_1_1,
      ``not_nonempty_standardGradedArtinianGorenstein4_2_1,
      ``greenMacaulay_satisfiable_20_16] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
