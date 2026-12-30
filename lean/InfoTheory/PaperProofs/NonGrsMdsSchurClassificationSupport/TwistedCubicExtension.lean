import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.ExternalHypotheses
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Theorem 1: Fan-Free `R_{r-1}` Extension Bound (Conditional only on (HR3))

Proves:
1. Quadratic field extension `QuadExt F δ` (for nonsquare `δ ∈ F` over odd `F`), its norm-one
   subgroup `QuadExt.NormOne F δ` of order `q + 1`, and Möbius bijection `Option F ≃ NormOne F δ`.
2. Hyperplane orthogonality obstruction for `IsArc F`.
3. The three singular plane-cubic reductions in `PG(3, F)` (cusp, split node, non-split node)
   in arbitrary odd characteristic (including `p = 3`).
4. **Theorem 1** (`fan_free_rnc_extension_bound`): combining Lemma 1 (`secant_avoidance_projection`)
   with the `PG(3, F)` bound under Hypothesis `(HR3)` alone gives `|T| ≤ (q + 1) / 2 + r - 4`
   for all odd `q ≥ 205` and `r ≥ 4`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

universe u

/-- In any finite field of odd cardinality, `2 ≠ 0`. -/
theorem two_ne_zero_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : (2 : F) ≠ 0 := by
  intro h2
  have heven : Even (Fintype.card F) := by
    classical
    have hadd : ∀ x : F, x + x = 0 := fun x => by
      rw [← two_mul, h2, zero_mul]
    let H : AddSubgroup F :=
      { carrier := {0, 1}
        zero_mem' := Or.inl rfl
        add_mem' := by
          rintro a b (rfl | rfl) (rfl | rfl)
          · exact Or.inl (add_zero 0)
          · exact Or.inr (zero_add 1)
          · exact Or.inr (add_zero 1)
          · exact Or.inl (hadd 1)
        neg_mem' := by
          rintro a (rfl | rfl)
          · exact Or.inl neg_zero
          · exact Or.inr (neg_eq_iff_add_eq_zero.mpr (hadd 1)) }
    have hHcard : Nat.card H = 2 := by
      rw [Nat.card_eq_fintype_card]
      have heq : (Finset.univ : Finset H).map ⟨Subtype.val, Subtype.val_injective⟩ = {0, 1} := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨y, hy⟩, rfl⟩; exact hy
        · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
      have hc := congrArg Finset.card heq
      rw [Finset.card_map, Finset.card_univ, Finset.card_pair zero_ne_one] at hc
      exact hc
    have hmul := H.index_mul_card
    rw [hHcard, Nat.card_eq_fintype_card] at hmul
    exact ⟨H.index, by omega⟩
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- In any finite field of odd cardinality, the 2-torsion of `(F, +)` has size `1`. -/
theorem twoTorsion_add_field_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : Nat.card (twoTorsion F) = 1 := by
  have h2 := two_ne_zero_of_odd_card hodd
  have hsub : twoTorsion F = {0} := by
    ext x
    simp only [twoTorsion, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hx
      have : (2 : F) * x = 0 := by rw [two_mul]; exact hx
      exact (mul_eq_zero.mp this).resolve_left h2
    · rintro rfl; simp
  rw [hsub, Nat.card_unique]

/-- In any field, the 2-torsion of `Additive Fˣ` has size at most `2`. -/
theorem twoTorsion_units_card_le_two {F : Type*} [Field F] [Fintype F] :
    Nat.card (twoTorsion (Additive Fˣ)) ≤ 2 := by
  classical
  let s : Finset (Additive Fˣ) := {Additive.ofMul (1 : Fˣ), Additive.ofMul (-1 : Fˣ)}
  let f : twoTorsion (Additive Fˣ) → s := fun x =>
    ⟨x.1, by
      have hx : x.1 + x.1 = 0 := x.2
      have hmul : Additive.toMul x.1 * Additive.toMul x.1 = 1 := hx
      have hval : ((Additive.toMul x.1 : Fˣ) : F) ^ 2 = 1 := by
        rw [sq]; exact congrArg Units.val hmul
      simp only [s, Finset.mem_insert, Finset.mem_singleton]
      rcases sq_eq_one_iff.mp hval with h1 | hm1
      · left; exact Additive.toMul.injective (Units.ext h1)
      · right; exact Additive.toMul.injective (Units.ext hm1)⟩
  have hinj : Function.Injective f := fun x y hxy =>
    Subtype.ext (congrArg (fun z : s => z.1) hxy)
  calc Nat.card (twoTorsion (Additive Fˣ))
      ≤ Nat.card s := Nat.card_le_card_of_injective f hinj
    _ = s.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ 2 := Finset.card_le_two

/-! ### Quadratic Extension `F[√δ]` and Norm-One Subgroup `U` -/

/-- Elements of `F[√δ]` represented as pairs `re + im * √δ`. -/
@[ext]
structure QuadExt (F : Type*) (δ : F) where
  re : F
  im : F
  deriving DecidableEq

namespace QuadExt

variable {F : Type*} [Field F] {δ : F}

instance : Zero (QuadExt F δ) := ⟨⟨0, 0⟩⟩
instance : One (QuadExt F δ) := ⟨⟨1, 0⟩⟩
instance : Add (QuadExt F δ) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (QuadExt F δ) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (QuadExt F δ) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul (QuadExt F δ) := ⟨fun x y => ⟨x.re * y.re + δ * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] theorem zero_re : (0 : QuadExt F δ).re = 0 := rfl
@[simp] theorem zero_im : (0 : QuadExt F δ).im = 0 := rfl
@[simp] theorem one_re : (1 : QuadExt F δ).re = 1 := rfl
@[simp] theorem one_im : (1 : QuadExt F δ).im = 0 := rfl
@[simp] theorem add_re (x y : QuadExt F δ) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : QuadExt F δ) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : QuadExt F δ) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : QuadExt F δ) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : QuadExt F δ) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : QuadExt F δ) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : QuadExt F δ) : (x * y).re = x.re * y.re + δ * x.im * y.im := rfl
@[simp] theorem mul_im (x y : QuadExt F δ) : (x * y).im = x.re * y.im + x.im * y.re := rfl

/-- Embedding `F → QuadExt F δ`. -/
def ofF (a : F) : QuadExt F δ := ⟨a, 0⟩

/-- Galois conjugation `a + b√δ ↦ a - b√δ`. -/
def conj (x : QuadExt F δ) : QuadExt F δ := ⟨x.re, -x.im⟩

/-- Norm `N(a + b√δ) = a² - δ b²`. -/
def norm (x : QuadExt F δ) : F := x.re ^ 2 - δ * x.im ^ 2

@[simp] theorem conj_conj (x : QuadExt F δ) : x.conj.conj = x := by ext <;> simp [conj]
@[simp] theorem conj_ofF (a : F) : (ofF (δ := δ) a).conj = ofF a := by ext <;> simp [ofF, conj]
@[simp] theorem conj_zero : (0 : QuadExt F δ).conj = 0 := by ext <;> simp [conj]
@[simp] theorem conj_one : (1 : QuadExt F δ).conj = 1 := by ext <;> simp [conj]

theorem conj_add (x y : QuadExt F δ) : (x + y).conj = x.conj + y.conj := by
  ext <;> simp [conj]; ring

theorem conj_sub (x y : QuadExt F δ) : (x - y).conj = x.conj - y.conj := by
  ext <;> simp [conj]; ring

theorem conj_neg (x : QuadExt F δ) : (-x).conj = -x.conj := by
  ext <;> simp [conj]

theorem conj_mul (x y : QuadExt F δ) : (x * y).conj = x.conj * y.conj := by
  ext <;> simp [conj] <;> ring

theorem mul_conj (x : QuadExt F δ) : x * x.conj = ofF (x.norm) := by
  ext <;> simp [conj, norm, ofF] <;> ring

theorem norm_mul (x y : QuadExt F δ) : (x * y).norm = x.norm * y.norm := by
  simp only [norm, mul_re, mul_im]
  ring

theorem norm_eq_zero_iff (hns : ¬ IsSquare δ) (x : QuadExt F δ) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases him : x.im = 0
    · simp only [norm, him, sq, mul_zero, sub_zero, mul_eq_zero, or_self] at h
      ext <;> assumption
    · exfalso
      apply hns
      refine ⟨x.re / x.im, ?_⟩
      have h' : x.re ^ 2 = δ * x.im ^ 2 := sub_eq_zero.mp h
      field_simp
      linear_combination -h'
  · rintro rfl
    simp [norm]

instance : CommRing (QuadExt F δ) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Ring homomorphism `F →+* QuadExt F δ`. -/
def ofFHom : F →+* QuadExt F δ where
  toFun := ofF
  map_one' := rfl
  map_mul' a b := by ext <;> simp [ofF]
  map_zero' := rfl
  map_add' a b := by ext <;> simp [ofF]

@[simp] theorem ofFHom_apply (a : F) : ofFHom (δ := δ) a = ofF a := rfl
@[simp] theorem ofF_zero : ofF (δ := δ) 0 = 0 := rfl
@[simp] theorem ofF_one : ofF (δ := δ) 1 = 1 := rfl
theorem ofF_add (a b : F) : ofF (δ := δ) (a + b) = ofF a + ofF b := by ext <;> simp [ofF]
theorem ofF_sub (a b : F) : ofF (δ := δ) (a - b) = ofF a - ofF b := by ext <;> simp [ofF]
theorem ofF_mul (a b : F) : ofF (δ := δ) (a * b) = ofF a * ofF b := by ext <;> simp [ofF]
theorem ofF_pow (a : F) (n : ℕ) : ofF (δ := δ) (a ^ n) = (ofF a) ^ n := by
  induction n with
  | zero => simp [ofF]; rfl
  | succ n ih => rw [pow_succ, pow_succ, ofF_mul, ih]

theorem conj_pow (x : QuadExt F δ) (n : ℕ) : (x ^ n).conj = x.conj ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, conj_mul, ih]

/-- Field instance on `QuadExt F δ` when `δ` is not a square in `F`. -/
@[instance_reducible]
noncomputable def fieldInst (hns : ¬ IsSquare δ) : Field (QuadExt F δ) :=
  { (inferInstance : CommRing (QuadExt F δ)) with
    inv := fun x => ⟨x.re / x.norm, -x.im / x.norm⟩
    exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg QuadExt.re h)⟩
    mul_inv_cancel := fun x hx => by
      have hn : x.norm ≠ 0 := fun h => hx ((norm_eq_zero_iff hns x).mp h)
      ext
      · simp only [mul_re, one_re]
        have : x.re * (x.re / x.norm) + δ * x.im * (-x.im / x.norm) =
            (x.re ^ 2 - δ * x.im ^ 2) / x.norm := by ring
        rw [this, ← norm, div_self hn]
      · simp only [mul_im, one_im]
        ring
    inv_zero := by ext <;> simp [norm]
    nnqsmul := _
    qsmul := _ }

instance [Fintype F] : Fintype (QuadExt F δ) :=
  Fintype.ofEquiv (F × F)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.re, x.im)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The norm-one subgroup `U = {u ∈ QuadExt F δ : u.norm = 1}`. -/
def NormOne (F : Type*) [Field F] (δ : F) := {u : QuadExt F δ // u.norm = 1}

namespace NormOne

instance [DecidableEq F] : DecidableEq (NormOne F δ) := Subtype.instDecidableEq

instance [Fintype F] [DecidableEq F] : Fintype (NormOne F δ) := Subtype.fintype _

instance : CommGroup (NormOne F δ) where
  mul u v := ⟨u.1 * v.1, by rw [norm_mul, u.2, v.2, mul_one]⟩
  one := ⟨1, by simp [norm]⟩
  inv u := ⟨u.1.conj, by simp [norm, conj, ← u.2]⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  mul_comm a b := Subtype.ext (mul_comm a.1 b.1)
  inv_mul_cancel a := Subtype.ext (by
    change a.1.conj * a.1 = 1
    rw [mul_comm, mul_conj, a.2]; rfl)

/-- Möbius bijection `φ_z : Option F ≃ NormOne F δ` for `z` with `z.im ≠ 0` in odd characteristic. -/
noncomputable def mobiusEquiv [DecidableEq F] (hns : ¬ IsSquare δ) (h2 : (2 : F) ≠ 0)
    (z : QuadExt F δ) (hz : z.im ≠ 0) : Option F ≃ NormOne F δ := by
  letI : Field (QuadExt F δ) := fieldInst hns
  have hden : ∀ x : F, ofF x - z.conj ≠ 0 := by
    intro x h
    have him := congrArg QuadExt.im h
    simp [ofF, conj] at him
    exact hz him
  have hnorm_eq : ∀ x : F, ((ofF x - z) / (ofF x - z.conj)).norm = 1 := by
    intro x
    have hne : (ofF x - z.conj).norm ≠ 0 := fun h => hden x ((norm_eq_zero_iff hns _).mp h)
    have hmul := norm_mul ((ofF x - z) / (ofF x - z.conj)) (ofF x - z.conj)
    have hdiv : (ofF x - z) / (ofF x - z.conj) * (ofF x - z.conj) = ofF x - z :=
      div_mul_cancel₀ _ (hden x)
    rw [hdiv] at hmul
    have hcn : (ofF x - z).norm = (ofF x - z.conj).norm := by simp [norm, ofF, conj]
    rw [hcn] at hmul
    exact mul_right_cancel₀ hne (by simpa [one_mul] using hmul.symm)
  have hconj_div : ∀ u : NormOne F δ, u.1 ≠ 1 →
      ((z - u.1 * z.conj) / (1 - u.1)).im = 0 := by
    intro u hu
    have h1u : 1 - u.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
    have huc : u.1 * u.1.conj = 1 := by rw [mul_conj, u.2]; rfl
    set w := (z - u.1 * z.conj) / (1 - u.1)
    have hw_eq : w * (1 - u.1) = z - u.1 * z.conj := div_mul_cancel₀ _ h1u
    have hw_conj : w.conj * (1 - u.1.conj) = z.conj - u.1.conj * z := by
      have := congrArg QuadExt.conj hw_eq
      simpa [conj_mul, conj_sub, conj_conj] using this
    have hcross : (w.conj - w) * ((1 - u.1) * (1 - u.1.conj)) = 0 := by
      calc (w.conj - w) * ((1 - u.1) * (1 - u.1.conj))
          = (w.conj * (1 - u.1.conj)) * (1 - u.1) - (w * (1 - u.1)) * (1 - u.1.conj) := by ring
        _ = (z.conj - u.1.conj * z) * (1 - u.1) - (z - u.1 * z.conj) * (1 - u.1.conj) := by
            rw [hw_conj, hw_eq]
        _ = (z - z.conj) * (u.1 * u.1.conj - 1) := by ring
        _ = 0 := by rw [huc, sub_self, mul_zero]
    have h1uc : 1 - u.1.conj ≠ 0 := by
      intro h
      have := congrArg QuadExt.conj h
      simp [conj_sub, conj_conj] at this
      exact h1u this
    have hwc : w.conj = w := sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_right (mul_ne_zero h1u h1uc))
    have him := congrArg QuadExt.im hwc
    simp only [conj] at him
    have : (2 : F) * w.im = 0 := by rw [two_mul]; linear_combination -him
    exact (mul_eq_zero.mp this).resolve_left h2
  exact
    { toFun := fun
        | none => 1
        | some x => ⟨(ofF x - z) / (ofF x - z.conj), hnorm_eq x⟩
      invFun := fun u =>
        if hu : u.1 = 1 then none
        else some (((z - u.1 * z.conj) / (1 - u.1)).re)
      left_inv := by
        intro x
        cases x with
        | none =>
          change (if (1 : QuadExt F δ) = 1 then none else _) = none
          rw [if_pos rfl]
        | some t =>
          have hne1 : (ofF t - z) / (ofF t - z.conj) ≠ 1 := by
            intro h
            have h1 := (div_eq_one_iff_eq (hden t)).mp h
            have him := congrArg QuadExt.im h1
            simp only [sub_im, ofF, conj] at him
            have : (2 : F) * z.im = 0 := by rw [two_mul]; linear_combination -him
            exact hz ((mul_eq_zero.mp this).resolve_left h2)
          change (if (ofF t - z) / (ofF t - z.conj) = 1 then none else _) = some t
          rw [if_neg hne1]
          congr 1
          have h1u : 1 - (ofF t - z) / (ofF t - z.conj) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
          have hcalc : (z - (ofF t - z) / (ofF t - z.conj) * z.conj) /
              (1 - (ofF t - z) / (ofF t - z.conj)) = ofF t := by
            rw [div_eq_iff h1u]
            have hdn := hden t
            apply mul_right_cancel₀ hdn
            calc (z - (ofF t - z) / (ofF t - z.conj) * z.conj) * (ofF t - z.conj)
                = z * (ofF t - z.conj) - ((ofF t - z) / (ofF t - z.conj) * (ofF t - z.conj)) * z.conj := by ring
              _ = z * (ofF t - z.conj) - (ofF t - z) * z.conj := by rw [div_mul_cancel₀ _ hdn]
              _ = ofF t * ((ofF t - z.conj) - (ofF t - z)) := by ring
              _ = ofF t * (1 * (ofF t - z.conj) - (ofF t - z) / (ofF t - z.conj) * (ofF t - z.conj)) := by
                  rw [one_mul, div_mul_cancel₀ _ hdn]
              _ = ofF t * (1 - (ofF t - z) / (ofF t - z.conj)) * (ofF t - z.conj) := by ring
          rw [hcalc]
          rfl
      right_inv := by
        intro u
        by_cases hu : u.1 = 1
        · dsimp only
          rw [dite_eq_left hu]
          exact Subtype.ext hu.symm
        · dsimp only
          rw [dite_eq_right (fun h => (hu h).elim)]
          apply Subtype.ext
          dsimp only
          set w := (z - u.1 * z.conj) / (1 - u.1)
          have hw_ofF : ofF w.re = w := by
            ext
            · rfl
            · exact (hconj_div u hu).symm
          rw [hw_ofF]
          have h1u : 1 - u.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
          have hwd : w - z.conj ≠ 0 := by
            intro h
            have h1 : w = z.conj := sub_eq_zero.mp h
            have hw2 : w * (1 - u.1) = z - u.1 * z.conj := div_mul_cancel₀ _ h1u
            rw [h1] at hw2
            have hzz : z - z.conj = 0 := by linear_combination -hw2
            have him := congrArg QuadExt.im hzz
            simp [conj] at him
            have : (2 : F) * z.im = 0 := by rw [two_mul]; exact him
            exact hz ((mul_eq_zero.mp this).resolve_left h2)
          rw [div_eq_iff hwd]
          apply mul_right_cancel₀ h1u
          have hw2 : w * (1 - u.1) = z - u.1 * z.conj := div_mul_cancel₀ _ h1u
          calc (w - z) * (1 - u.1)
              = w * (1 - u.1) - z * (1 - u.1) := by ring
            _ = (z - u.1 * z.conj) - z * (1 - u.1) := by rw [hw2]
            _ = u.1 * (z - z.conj) := by ring
            _ = u.1 * ((z - u.1 * z.conj) - z.conj * (1 - u.1)) := by ring
            _ = u.1 * (w * (1 - u.1) - z.conj * (1 - u.1)) := by rw [hw2]
            _ = u.1 * (w - z.conj) * (1 - u.1) := by ring }

theorem card_eq [Fintype F] [DecidableEq F] (hns : ¬ IsSquare δ) (h2 : (2 : F) ≠ 0) :
    Fintype.card (NormOne F δ) = Fintype.card F + 1 := by
  let z : QuadExt F δ := ⟨0, 1⟩
  have e := mobiusEquiv hns h2 z one_ne_zero
  rw [← Fintype.card_congr e, Fintype.card_option]

theorem twoTorsion_card_le_two [Fintype F] [DecidableEq F] (hns : ¬ IsSquare δ) :
    Nat.card (twoTorsion (Additive (NormOne F δ))) ≤ 2 := by
  classical
  let : Field (QuadExt F δ) := fieldInst hns
  let u1 : NormOne F δ := 1
  let um1 : NormOne F δ := ⟨-1, by simp [norm]⟩
  let s : Finset (Additive (NormOne F δ)) := {Additive.ofMul u1, Additive.ofMul um1}
  let f : twoTorsion (Additive (NormOne F δ)) → s := fun x =>
    ⟨x.1, by
      have hx : x.1 + x.1 = 0 := x.2
      have hmul : Additive.toMul x.1 * Additive.toMul x.1 = 1 := hx
      have hval : (Additive.toMul x.1).1 ^ 2 = 1 := by
        rw [sq]; exact congrArg Subtype.val hmul
      simp only [s, Finset.mem_insert, Finset.mem_singleton]
      rcases sq_eq_one_iff.mp hval with h1 | hm1
      · left; exact Additive.toMul.injective (Subtype.ext h1)
      · right; exact Additive.toMul.injective (Subtype.ext hm1)⟩
  have hinj : Function.Injective f := fun x y hxy =>
    Subtype.ext (congrArg (fun z : s => z.1) hxy)
  calc Nat.card (twoTorsion (Additive (NormOne F δ)))
      ≤ Nat.card s := Nat.card_le_card_of_injective f hinj
    _ = s.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ 2 := Finset.card_le_two

end NormOne
end QuadExt

/-! ### Hyperplane Orthogonality Obstruction for Arcs in `PG(3, F)` -/

/-- If 4 vectors in `F⁴` are all orthogonal to a nonzero vector `w ∈ K⁴` (where `f : F →+* K`),
they cannot be `F`-linearly independent. -/
theorem not_linearIndependent_of_orthogonal {F K : Type*} [Field F] [CommRing K]
    (f : F →+* K) {U : Finset (Fin 4 → F)} (hcard : U.card = 4)
    (w : Fin 4 → K) (hw : w ≠ 0)
    (horth : ∀ u ∈ U, ∑ j : Fin 4, w j * f (u j) = 0) :
    ¬ LinearIndependent F (fun x : U => (x : Fin 4 → F)) := by
  intro hli
  have hspan : Submodule.span F (Set.range (fun x : U => (x : Fin 4 → F))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_coe, hcard, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  apply hw
  funext k
  have hk : (Pi.single k (1 : F) : Fin 4 → F) ∈ Submodule.span F (U : Set (Fin 4 → F)) := by
    have : Set.range (fun x : U => (x : Fin 4 → F)) = (U : Set (Fin 4 → F)) := by
      ext v; simp
    rw [← this, hspan]
    trivial
  -- Use LinearMap φ(v) = ∑ j, w j * f (v j)
  have hmem : ∀ v ∈ Submodule.span F (U : Set (Fin 4 → F)), ∑ j : Fin 4, w j * f (v j) = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact horth x hx
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul a x _ hx =>
      have : ∑ j : Fin 4, w j * f ((a • x) j) = f a * ∑ j : Fin 4, w j * f (x j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      rw [this, hx, mul_zero]
  have h0 := hmem (Pi.single k 1) hk
  have h1 : ∑ j : Fin 4, w j * f ((Pi.single k (1 : F) : Fin 4 → F) j) = w k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Pi.single_eq_of_ne hjk]
    · intro hk'; exact (hk' (Finset.mem_univ k)).elim
  rwa [h1] at h0

/-- Helper: if `x₁, x₂, x₃ ∈ T` are pairwise distinct and `Q ∉ R_3`, then `{c(x₁), c(x₂), c(x₃), Q}`
has cardinality 4 and is a subset of `T.image (rncPoint F 4) ∪ {Q}`. -/
private theorem arc_quadruple_card {F : Type*} [Field F] [DecidableEq F]
    {Q : Fin 4 → F} (hQ : Q ∉ rationalNormalCone 3)
    {x₁ x₂ x₃ : Option F} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ({rncPoint F 4 x₁, rncPoint F 4 x₂, rncPoint F 4 x₃, Q} : Finset (Fin 4 → F)).card = 4 := by
  have hinj := rncPoint_injective (F := F) (r := 4) (by omega)
  have hQne : ∀ x : Option F, rncPoint F 4 x ≠ Q := fun x h => hQ (h ▸ rncPoint_mem_rationalNormalCone 3 x)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hQne]
  · simp [hQne, hinj.ne h23]
  · simp [hQne, hinj.ne h12, hinj.ne h13]

/-- Explicit catalecticant right-kernel vector for `Q ∈ F⁴ \ rationalNormalCone 3`. -/
private theorem exists_catalecticant_kernel {F : Type*} [Field F]
    {Q : Fin 4 → F} (hQ : Q ∉ rationalNormalCone 3) :
    ∃ c₀ c₁ c₂ : F, (c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
      c₀ * Q 0 + c₁ * Q 1 + c₂ * Q 2 = 0 ∧
      c₀ * Q 1 + c₁ * Q 2 + c₂ * Q 3 = 0 := by
  refine ⟨Q 1 * Q 3 - Q 2 * Q 2, Q 1 * Q 2 - Q 0 * Q 3, Q 0 * Q 2 - Q 1 * Q 1, ?_, by ring, by ring⟩
  by_contra h
  push Not at h
  obtain ⟨h0, h1, h2⟩ := h
  apply hQ
  by_cases hQ0 : Q 0 = 0
  · right
    have hQ1 : Q 1 = 0 := by
      rw [hQ0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h2
      exact h2.elim id id
    have hQ2 : Q 2 = 0 := by
      rw [hQ1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h0
      exact h0.elim id id
    intro i hi
    fin_cases i
    · exact hQ0
    · exact hQ1
    · exact hQ2
    · exfalso; exact Nat.lt_irrefl 3 hi
  · left
    refine ⟨Q 0, Q 1 / Q 0, fun i => ?_⟩
    fin_cases i
    · simp
    · simp; field_simp
    · change Q 2 = Q 0 * (Q 1 / Q 0) ^ 2
      field_simp
      linear_combination h2
    · change Q 3 = Q 0 * (Q 1 / Q 0) ^ 3
      field_simp
      linear_combination -(Q 0 * h1 - Q 1 * h2)

/-- Helper: in an arc in `PG(3, F)`, a linear combination `Q = α • c(r₁) + β • c(r₂)` prevents
both `r₁` and `r₂` from lying in `T`. -/
private theorem at_most_one_secant_endpoint {F : Type*} [Field F] [DecidableEq F]
    {T : Finset (Option F)} {Q : Fin 4 → F} (hQ : Q ∉ rationalNormalCone 3)
    (harc : IsArc F (T.image (rncPoint F 4) ∪ {Q}))
    {r₁ r₂ : Option F} (hr : r₁ ≠ r₂) {α β : F}
    (hcomb : Q = α • rncPoint F 4 r₁ + β • rncPoint F 4 r₂) :
    ¬ (r₁ ∈ T ∧ r₂ ∈ T) := by
  rintro ⟨h1, h2⟩
  let W : Finset (Fin 4 → F) := {rncPoint F 4 r₁, rncPoint F 4 r₂, Q}
  have hWsub : W ⊆ T.image (rncPoint F 4) ∪ {Q} := by
    intro y hy
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h1)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h2)
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hWcard : W.card ≤ 4 := Finset.card_le_three.trans (by decide)
  have hli := harc W hWsub hWcard
  have hinj := rncPoint_injective (F := F) (r := 4) (by omega)
  have hQne : ∀ x, rncPoint F 4 x ≠ Q := fun x h => hQ (h ▸ rncPoint_mem_rationalNormalCone 3 x)
  let f : W → F := fun w =>
    if w.1 = rncPoint F 4 r₁ then α
    else if w.1 = rncPoint F 4 r₂ then β
    else -1
  have hsum : ∑ w : W, f w • (w : Fin 4 → F) = 0 := by
    rw [Finset.univ_eq_attach]
    have h1' : rncPoint F 4 r₁ ∉ insert (rncPoint F 4 r₂) ({Q} : Finset _) := by
      simp [hinj.ne hr, hQne]
    have h2' : rncPoint F 4 r₂ ∉ ({Q} : Finset _) := by simp [hQne]
    calc ∑ w ∈ W.attach, f w • (w : Fin 4 → F)
        = ∑ w ∈ W, (if w = rncPoint F 4 r₁ then α
            else if w = rncPoint F 4 r₂ then β else -1) • w :=
          Finset.sum_attach W (fun w => (if w = rncPoint F 4 r₁ then α
            else if w = rncPoint F 4 r₂ then β else -1) • w)
      _ = α • rncPoint F 4 r₁ + β • rncPoint F 4 r₂ + (-1 : F) • Q := by
          rw [show W = insert (rncPoint F 4 r₁) (insert (rncPoint F 4 r₂) {Q}) from rfl,
            Finset.sum_insert h1', Finset.sum_insert h2', Finset.sum_singleton]
          simp [hinj.ne hr.symm, (hQne _).symm, add_assoc]
      _ = 0 := by rw [hcomb]; simp [neg_smul]; abel
  have hf0 := Fintype.linearIndependent_iff.mp hli f hsum ⟨Q, by simp [W]⟩
  simp [f, (hQne _).symm] at hf0

private theorem unpack3 {G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset G}
    (hS : S.card = 3) :
    ∃ a b c : G, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∑ x ∈ S, x = a + b + c := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
  refine ⟨a, b, c, by simp, by simp, by simp, hab, hac, hbc, ?_⟩
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

/-! ### Base Case `r = 4` of Theorem 1 (All Three Plane-Cubic Cases) -/

set_option maxHeartbeats 800000 in
/-- For odd `q ≥ 205` under Hypothesis `(HR3)`, any arc `T ∪ {Q}` in `PG(3, F)` with
`T ⊆ R_3(F)` and `Q ∉ R_3` satisfies `|T| ≤ (q + 1) / 2`. -/
theorem twisted_cubic_extension_bound {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (hq : 205 ≤ Fintype.card F)
    (hHR3 : HypothesisHR3.{u})
    (T : Finset (Option F)) (Q : Fin 4 → F)
    (hQ : Q ∉ rationalNormalCone 3)
    (harc : IsArc F (T.image (rncPoint F 4) ∪ {Q})) :
    T.card ≤ (Fintype.card F + 1) / 2 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  by_contra hbig
  have hTge : (Fintype.card F + 3) / 2 ≤ T.card := by
    obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨c₀, c₁, c₂, hc_ne, heq1, heq2⟩ := exists_catalecticant_kernel hQ
  let Δ : F := c₁ ^ 2 - 4 * c₀ * c₂
  by_cases hΔ0 : Δ = 0
  · -- ========================================================================
    -- CASE 1: CUSP (Δ = 0), group U = (F, +) of odd order q
    -- ========================================================================
    by_cases hc2 : c₂ = 0
    · -- Subcase 1a: double root at ∞, so c₁ = 0, c₀ ≠ 0, Q 0 = Q 1 = 0, Q 2 ≠ 0
      have hc1 : c₁ = 0 := by
        have : c₁ ^ 2 = 0 := by dsimp [Δ] at hΔ0; rw [hc2, mul_zero, sub_zero] at hΔ0; exact hΔ0
        exact eq_zero_of_pow_eq_zero this
      have hc0 : c₀ ≠ 0 := hc_ne.resolve_right (by push Not; exact ⟨hc1, hc2⟩)
      have hQ0 : Q 0 = 0 := by
        rw [hc1, hc2, zero_mul, zero_mul, add_zero, add_zero] at heq1
        exact (mul_eq_zero.mp heq1).resolve_left hc0
      have hQ1 : Q 1 = 0 := by
        rw [hc1, hc2, zero_mul, zero_mul, add_zero, add_zero] at heq2
        exact (mul_eq_zero.mp heq2).resolve_left hc0
      have hQ2 : Q 2 ≠ 0 := by
        intro h2z; apply hQ; right
        intro i hi; fin_cases i
        · exact hQ0
        · exact hQ1
        · exact h2z
        · exfalso; exact Nat.lt_irrefl 3 hi
      let target : F := Q 3 / Q 2
      let T₀ : Finset F := (T.erase none).image (Option.getD · 0)
      have hinj : Set.InjOn (Option.getD · (0 : F)) (T.erase none : Set (Option F)) := by
        intro x hx y hy hxy
        cases x with
        | none => exact ((Finset.mem_erase.mp hx).1 rfl).elim
        | some a => cases y with
          | none => exact ((Finset.mem_erase.mp hy).1 rfl).elim
          | some b => exact congrArg some hxy
      have hT₀card : T.card - 1 ≤ T₀.card := by
        rw [Finset.card_image_of_injOn hinj]
        exact Finset.pred_card_le_card_erase
      have hHR := hHR3 F (by rw [twoTorsion_add_field_card hodd]; omega) T₀
        (by
          have hq' : (205 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
          have hle : ((Fintype.card F + 1) / 2 : ℕ) ≤ T₀.card := by
            obtain ⟨k, hk⟩ := hodd; omega
          have hle' : ((Fintype.card F : ℝ) + 1) / 2 ≤ (T₀.card : ℝ) := by
            obtain ⟨k, hk⟩ := hodd
            have h1 : (k + 1 : ℕ) ≤ T₀.card := by omega
            have h2' : ((k + 1 : ℕ) : ℝ) ≤ T₀.card := by exact_mod_cast h1
            have h3 : (Fintype.card F : ℝ) = 2 * k + 1 := by exact_mod_cast hk
            push_cast at h2'
            linarith
          linarith)
        (by obtain ⟨k, hk⟩ := hodd; omega)
      have hcov : restrictedTripleSums T₀ = Set.univ :=
        hHR.resolve_right (not_inIndexTwoCoset_of_odd_card hodd T₀)
      have hmem : target ∈ restrictedTripleSums T₀ := by rw [hcov]; trivial
      obtain ⟨S, hST₀, hScard, hSsum⟩ := hmem
      obtain ⟨t₁, t₂, t₃, ht1, ht2, ht3, h12, h13, h23, hsum⟩ := unpack3 hScard
      have hmemT : ∀ t ∈ T₀, some t ∈ T := by
        intro t ht
        obtain ⟨P, hP, hPt⟩ := Finset.mem_image.mp ht
        cases P with
        | none => exact ((Finset.mem_erase.mp hP).1 rfl).elim
        | some a =>
          simp only [Option.getD_some] at hPt
          subst hPt
          exact (Finset.mem_erase.mp hP).2
      let e₁ := t₁ + t₂ + t₃
      let e₂ := t₁ * t₂ + t₁ * t₃ + t₂ * t₃
      let e₃ := t₁ * t₂ * t₃
      let w : Fin 4 → F := ![ -e₃, e₂, -e₁, 1 ]
      have hw : w ≠ 0 := fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [w] using congrFun h (3 : Fin 4))
      let W : Finset (Fin 4 → F) :=
        {rncPoint F 4 (some t₁), rncPoint F 4 (some t₂), rncPoint F 4 (some t₃), Q}
      have hWcard : W.card = 4 :=
        arc_quadruple_card hQ (fun h => h12 (Option.some.inj h))
          (fun h => h13 (Option.some.inj h)) (fun h => h23 (Option.some.inj h))
      have hWsub : W ⊆ T.image (rncPoint F 4) ∪ {Q} := by
        intro y hy
        simp only [W, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hmemT t₁ (hST₀ ht1)))
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hmemT t₂ (hST₀ ht2)))
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hmemT t₃ (hST₀ ht3)))
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      refine not_linearIndependent_of_orthogonal (RingHom.id F) hWcard w hw ?_
        (harc W hWsub (le_of_eq hWcard))
      intro u hu
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · simp [Fin.sum_univ_four, w, rncPoint, e₁, e₂, e₃]; ring
      · simp [Fin.sum_univ_four, w, rncPoint, e₁, e₂, e₃]; ring
      · simp [Fin.sum_univ_four, w, rncPoint, e₁, e₂, e₃]; ring
      · simp only [Fin.sum_univ_four, RingHom.id_apply, w, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, hQ0, hQ1, mul_zero, zero_add]
        have he1 : e₁ = target := by dsimp [e₁]; rw [← hsum, hSsum]
        rw [he1]
        dsimp [target]
        field_simp
        ring
    · -- Subcase 1b: c₂ ≠ 0 and Δ = 0, double root t₀ = -c₁ / (2 * c₂)
      let t₀ : F := -c₁ / (2 * c₂)
      have hc1_eq : c₁ = -2 * c₂ * t₀ := by dsimp [t₀]; field_simp
      have hc0_eq : c₀ = c₂ * t₀ ^ 2 := by
        have hΔ' : c₁ ^ 2 = 4 * c₀ * c₂ := sub_eq_zero.mp hΔ0
        rw [hc1_eq] at hΔ'
        apply mul_right_cancel₀ (mul_ne_zero h4 hc2)
        linear_combination -hΔ'
      let α : F := Q 0
      let β : F := Q 1 - t₀ * Q 0
      have hQ2_eq : Q 2 = α * t₀ ^ 2 + 2 * β * t₀ := by
        rw [hc0_eq, hc1_eq] at heq1
        have : c₂ * (Q 2 - (α * t₀ ^ 2 + 2 * β * t₀)) = 0 := by
          dsimp [α, β]; linear_combination heq1
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc2)
      have hQ3_eq : Q 3 = α * t₀ ^ 3 + 3 * β * t₀ ^ 2 := by
        rw [hc0_eq, hc1_eq] at heq2
        have : c₂ * (Q 3 - (α * t₀ ^ 3 + 3 * β * t₀ ^ 2)) = 0 := by
          rw [hQ2_eq] at heq2; dsimp [α, β]; linear_combination heq2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc2)
      have hβ : β ≠ 0 := by
        intro hβ0; apply hQ; left
        refine ⟨α, t₀, fun i => ?_⟩
        fin_cases i
        · simp [α]
        · change Q 1 = α * t₀ ^ 1
          rw [pow_one]
          dsimp [α, β] at hβ0 ⊢
          linear_combination hβ0
        · change Q 2 = α * t₀ ^ 2
          rw [hQ2_eq, hβ0]; ring
        · change Q 3 = α * t₀ ^ 3
          rw [hQ3_eq, hβ0]; ring
      let target : F := α / β
      let toU : Option F → F
        | none => 0
        | some t => (t - t₀)⁻¹
      let T₀ : Finset F := (T.erase (some t₀)).image toU
      have hinj : Set.InjOn toU (T.erase (some t₀) : Set (Option F)) := by
        intro x hx y hy hxy
        have hxne : x ≠ some t₀ := (Finset.mem_erase.mp hx).1
        have hyne : y ≠ some t₀ := (Finset.mem_erase.mp hy).1
        cases x with
        | none =>
          cases y with
          | none => rfl
          | some b =>
            have hb : b - t₀ ≠ 0 := sub_ne_zero.mpr (fun h => hyne (congrArg some h))
            exact (inv_ne_zero hb hxy.symm).elim
        | some a =>
          have ha : a - t₀ ≠ 0 := sub_ne_zero.mpr (fun h => hxne (congrArg some h))
          cases y with
          | none => exact (inv_ne_zero ha hxy).elim
          | some b =>
            have hab : a - t₀ = b - t₀ := inv_injective hxy
            exact congrArg some (sub_left_inj.mp hab)
      have hT₀card : T.card - 1 ≤ T₀.card := by
        rw [Finset.card_image_of_injOn hinj]
        exact Finset.pred_card_le_card_erase
      have hHR := hHR3 F (by rw [twoTorsion_add_field_card hodd]; omega) T₀
        (by
          have hq' : (205 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
          have hle' : ((Fintype.card F : ℝ) + 1) / 2 ≤ (T₀.card : ℝ) := by
            obtain ⟨k, hk⟩ := hodd
            have h1 : (k + 1 : ℕ) ≤ T₀.card := by omega
            have h2' : ((k + 1 : ℕ) : ℝ) ≤ T₀.card := by exact_mod_cast h1
            have h3 : (Fintype.card F : ℝ) = 2 * k + 1 := by exact_mod_cast hk
            push_cast at h2'
            linarith
          linarith)
        (by obtain ⟨k, hk⟩ := hodd; omega)
      have hcov : restrictedTripleSums T₀ = Set.univ :=
        hHR.resolve_right (not_inIndexTwoCoset_of_odd_card hodd T₀)
      obtain ⟨S, hST₀, hScard, hSsum⟩ := show target ∈ restrictedTripleSums T₀ by rw [hcov]; trivial
      obtain ⟨u₁, u₂, u₃, hu1, hu2, hu3, h12, h13, h23, hsum⟩ := unpack3 hScard
      have hpre_pt : ∀ u ∈ T₀, ∃ P ∈ T, P ≠ some t₀ ∧ toU P = u := by
        intro u hu
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hu
        exact ⟨P, (Finset.mem_erase.mp hP).2, (Finset.mem_erase.mp hP).1, rfl⟩
      obtain ⟨P₁, hP1T, hP1ne, hP1u⟩ := hpre_pt u₁ (hST₀ hu1)
      obtain ⟨P₂, hP2T, hP2ne, hP2u⟩ := hpre_pt u₂ (hST₀ hu2)
      obtain ⟨P₃, hP3T, hP3ne, hP3u⟩ := hpre_pt u₃ (hST₀ hu3)
      have hP12 : P₁ ≠ P₂ := fun h => h12 (by rw [← hP1u, ← hP2u, h])
      have hP13 : P₁ ≠ P₃ := fun h => h13 (by rw [← hP1u, ← hP3u, h])
      have hP23 : P₂ ≠ P₃ := fun h => h23 (by rw [← hP2u, ← hP3u, h])
      let W : Finset (Fin 4 → F) := {rncPoint F 4 P₁, rncPoint F 4 P₂, rncPoint F 4 P₃, Q}
      have hWcard : W.card = 4 := arc_quadruple_card hQ hP12 hP13 hP23
      have hWsub : W ⊆ T.image (rncPoint F 4) ∪ {Q} := by
        intro y hy
        simp only [W, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP1T)
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP2T)
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP3T)
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      -- Helper for a triple of points where either all 3 are finite or one is none:
      have hfin3 : ∀ (a b c : F), a ≠ t₀ → b ≠ t₀ → c ≠ t₀ →
          (a - t₀)⁻¹ + (b - t₀)⁻¹ + (c - t₀)⁻¹ = target →
          ∃ w : Fin 4 → F, w ≠ 0 ∧
            (∑ j : Fin 4, w j * rncPoint F 4 (some a) j = 0) ∧
            (∑ j : Fin 4, w j * rncPoint F 4 (some b) j = 0) ∧
            (∑ j : Fin 4, w j * rncPoint F 4 (some c) j = 0) ∧
            (∑ j : Fin 4, w j * Q j = 0) := by
        intro a b c ha hb hc hsum_abc
        let w : Fin 4 → F := ![ -(a * b * c), a * b + a * c + b * c, -(a + b + c), 1 ]
        refine ⟨w, fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [w] using congrFun h (3 : Fin 4)),
          by simp [Fin.sum_univ_four, w, rncPoint]; ring,
          by simp [Fin.sum_univ_four, w, rncPoint]; ring,
          by simp [Fin.sum_univ_four, w, rncPoint]; ring, ?_⟩
        simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hQ1_eq : Q 1 = α * t₀ + β := by dsimp [α, β]; ring
        rw [show Q 0 = α from rfl, hQ1_eq, hQ2_eq, hQ3_eq]
        have ha' : a - t₀ ≠ 0 := sub_ne_zero.mpr ha
        have hb' : b - t₀ ≠ 0 := sub_ne_zero.mpr hb
        have hc' : c - t₀ ≠ 0 := sub_ne_zero.mpr hc
        have hrel : (a - t₀) * (b - t₀) * (c - t₀) * α =
            β * ((b - t₀) * (c - t₀) + (a - t₀) * (c - t₀) + (a - t₀) * (b - t₀)) := by
          dsimp [target] at hsum_abc
          have h1 := congrArg (fun x => x * (β * (a - t₀) * (b - t₀) * (c - t₀))) hsum_abc
          field_simp at h1
          linear_combination -h1
        linear_combination -hrel
      have hfin2 : ∀ (a b : F), a ≠ t₀ → b ≠ t₀ →
          (a - t₀)⁻¹ + (b - t₀)⁻¹ = target →
          ∃ w : Fin 4 → F, w ≠ 0 ∧
            (∑ j : Fin 4, w j * rncPoint F 4 (some a) j = 0) ∧
            (∑ j : Fin 4, w j * rncPoint F 4 (some b) j = 0) ∧
            (∑ j : Fin 4, w j * rncPoint F 4 none j = 0) ∧
            (∑ j : Fin 4, w j * Q j = 0) := by
        intro a b ha hb hsum_ab
        let w : Fin 4 → F := ![ a * b, -(a + b), 1, 0 ]
        refine ⟨w, fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [w] using congrFun h (2 : Fin 4)),
          by simp [Fin.sum_univ_four, w, rncPoint]; ring,
          by simp [Fin.sum_univ_four, w, rncPoint]; ring,
          by simp [Fin.sum_univ_four, w, rncPoint], ?_⟩
        simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hQ1_eq : Q 1 = α * t₀ + β := by dsimp [α, β]; ring
        rw [show Q 0 = α from rfl, hQ1_eq, hQ2_eq]
        have ha' : a - t₀ ≠ 0 := sub_ne_zero.mpr ha
        have hb' : b - t₀ ≠ 0 := sub_ne_zero.mpr hb
        have hrel : (a - t₀) * (b - t₀) * α = β * ((b - t₀) + (a - t₀)) := by
          dsimp [target] at hsum_ab
          have h1 := congrArg (fun x => x * (β * (a - t₀) * (b - t₀))) hsum_ab
          field_simp at h1
          linear_combination -h1
        linear_combination hrel
      have htot : toU P₁ + toU P₂ + toU P₃ = target := by rw [hP1u, hP2u, hP3u, ← hsum, hSsum]
      cases P₁ with
      | none =>
        cases P₂ with
        | none => exact (hP12 rfl).elim
        | some b =>
          cases P₃ with
          | none => exact (hP13 rfl).elim
          | some c =>
            have hb : b ≠ t₀ := fun h => hP2ne (congrArg some h)
            have hc : c ≠ t₀ := fun h => hP3ne (congrArg some h)
            obtain ⟨w, hw, hwb, hwc, hwn, hwQ⟩ := hfin2 b c hb hc (by simpa [toU] using htot)
            refine not_linearIndependent_of_orthogonal (RingHom.id F) hWcard w hw ?_
              (harc W hWsub (le_of_eq hWcard))
            intro u hu
            simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl <;> simpa using ‹_›
      | some a =>
        cases P₂ with
        | none =>
          cases P₃ with
          | none => exact (hP23 rfl).elim
          | some c =>
            have ha : a ≠ t₀ := fun h => hP1ne (congrArg some h)
            have hc : c ≠ t₀ := fun h => hP3ne (congrArg some h)
            obtain ⟨w, hw, hwa, hwc, hwn, hwQ⟩ := hfin2 a c ha hc (by
              simp only [toU, add_zero] at htot; exact htot)
            refine not_linearIndependent_of_orthogonal (RingHom.id F) hWcard w hw ?_
              (harc W hWsub (le_of_eq hWcard))
            intro u hu
            simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl <;> simpa using ‹_›
        | some b =>
          cases P₃ with
          | none =>
            have ha : a ≠ t₀ := fun h => hP1ne (congrArg some h)
            have hb : b ≠ t₀ := fun h => hP2ne (congrArg some h)
            obtain ⟨w, hw, hwa, hwb, hwn, hwQ⟩ := hfin2 a b ha hb (by
              simp only [toU, add_zero] at htot; exact htot)
            refine not_linearIndependent_of_orthogonal (RingHom.id F) hWcard w hw ?_
              (harc W hWsub (le_of_eq hWcard))
            intro u hu
            simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl <;> simpa using ‹_›
          | some c =>
            have ha : a ≠ t₀ := fun h => hP1ne (congrArg some h)
            have hb : b ≠ t₀ := fun h => hP2ne (congrArg some h)
            have hc : c ≠ t₀ := fun h => hP3ne (congrArg some h)
            obtain ⟨w, hw, hwa, hwb, hwc, hwQ⟩ := hfin3 a b c ha hb hc (by simpa [toU] using htot)
            refine not_linearIndependent_of_orthogonal (RingHom.id F) hWcard w hw ?_
              (harc W hWsub (le_of_eq hWcard))
            intro u hu
            simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl <;> simpa using ‹_›
  · -- ========================================================================
    -- CASE 2 & CASE 3: Δ ≠ 0 (Split node if IsSquare Δ, Non-split node otherwise)
    -- ========================================================================
    by_cases hsq : IsSquare Δ
    · -- CASE 2: SPLIT NODE (IsSquare Δ, Δ ≠ 0), group U = Additive Fˣ of order q - 1
      have hcard_units : Fintype.card (Additive Fˣ) = Fintype.card F - 1 := by
        rw [Fintype.card_congr Additive.toMul, Fintype.card_units]
      -- Common helper for HR3 in Additive Fˣ when |T₀| ≥ T.card - 1 ≥ (q + 1) / 2:
      have hHR_units : ∀ T₀ : Finset (Additive Fˣ), T.card - 1 ≤ T₀.card →
          restrictedTripleSums T₀ = Set.univ := by
        intro T₀ hT₀card
        have hgt_half : Fintype.card (Additive Fˣ) < 2 * T₀.card := by
          rw [hcard_units]; obtain ⟨k, hk⟩ := hodd; omega
        have hHR := hHR3 (Additive Fˣ)
          (by have := twoTorsion_units_card_le_two (F := F); omega) T₀
          (by
            rw [hcard_units]
            have hq' : (205 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
            have hle' : ((Fintype.card F : ℝ) + 1) / 2 ≤ (T₀.card : ℝ) := by
              obtain ⟨k, hk⟩ := hodd
              have h1 : (k + 1 : ℕ) ≤ T₀.card := by omega
              have h2' : ((k + 1 : ℕ) : ℝ) ≤ T₀.card := by exact_mod_cast h1
              have h3 : (Fintype.card F : ℝ) = 2 * k + 1 := by exact_mod_cast hk
              push_cast at h2'
              linarith
            have hsub : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F)]; simp
            rw [hsub]; linarith)
          (by obtain ⟨k, hk⟩ := hodd; omega)
        exact hHR.resolve_right (not_inIndexTwoCoset_of_card_gt_half hgt_half)
      by_cases hc2 : c₂ = 0
      · -- Subcase 2a: roots r₁ = -c₀ / c₁ and ∞
        have hc1 : c₁ ≠ 0 := by
          intro h1; apply hΔ0; dsimp [Δ]; rw [h1, hc2]; ring
        let r₁ : F := -c₀ / c₁
        have hc0_eq : c₀ = -c₁ * r₁ := by dsimp [r₁]; field_simp
        let α : F := Q 0
        let β : F := Q 3 - α * r₁ ^ 3
        have hQ1_eq : Q 1 = α * r₁ := by
          rw [hc0_eq, hc2, zero_mul, add_zero] at heq1
          have : c₁ * (Q 1 - α * r₁) = 0 := by dsimp [α]; linear_combination heq1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc1)
        have hQ2_eq : Q 2 = α * r₁ ^ 2 := by
          rw [hc0_eq, hc2, zero_mul, add_zero, hQ1_eq] at heq2
          have : c₁ * (Q 2 - α * r₁ ^ 2) = 0 := by linear_combination heq2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc1)
        have hcomb : Q = α • rncPoint F 4 (some r₁) + β • rncPoint F 4 none := by
          funext i; fin_cases i
          · simp [rncPoint, α]
          · simp [rncPoint, hQ1_eq]
          · simp [rncPoint, hQ2_eq]
          · simp [rncPoint, β]
        have hα : α ≠ 0 := by
          intro hα0; apply hQ; right
          intro i hi; fin_cases i <;> simp [hcomb, hα0, rncPoint] at * <;> omega
        have hβ : β ≠ 0 := by
          intro hβ0; apply hQ; left
          refine ⟨α, r₁, fun i => ?_⟩
          fin_cases i <;> simp [hcomb, hβ0, rncPoint]
        have hnotboth := at_most_one_secant_endpoint hQ harc (r₁ := some r₁) (r₂ := none)
          (by simp) hcomb
        let T' := (T.erase (some r₁)).erase none
        have hT'card : T.card - 1 ≤ T'.card := by
          dsimp [T']
          by_cases h1 : some r₁ ∈ T
          · have h2n : none ∉ T := fun h => hnotboth ⟨h1, h⟩
            have h2' : none ∉ T.erase (some r₁) := fun h => h2n (Finset.mem_of_mem_erase h)
            rw [Finset.erase_eq_of_notMem h2', Finset.card_erase_of_mem h1]
          · rw [Finset.erase_eq_of_notMem h1]
            exact Finset.pred_card_le_card_erase
        let toU : Option F → Additive Fˣ := fun P =>
          match P with
          | none => 0
          | some t => if ht : t - r₁ = 0 then 0 else Additive.ofMul (Units.mk0 (t - r₁) ht)
        let T₀ : Finset (Additive Fˣ) := T'.image toU
        have hinj : Set.InjOn toU (T' : Set (Option F)) := by
          intro x hx y hy hxy
          have hx1 : x ≠ none := (Finset.mem_erase.mp hx).1
          have hx2 : x ≠ some r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hy1 : y ≠ none := (Finset.mem_erase.mp hy).1
          have hy2 : y ≠ some r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          cases x with
          | none => exact (hx1 rfl).elim
          | some a =>
            cases y with
            | none => exact (hy1 rfl).elim
            | some b =>
              have ha : a - r₁ ≠ 0 := sub_ne_zero.mpr (fun h => hx2 (congrArg some h))
              have hb : b - r₁ ≠ 0 := sub_ne_zero.mpr (fun h => hy2 (congrArg some h))
              simp only [toU, dite_eq_right (fun h => (ha h).elim),
                dite_eq_right (fun h => (hb h).elim)] at hxy
              have hval : a - r₁ = b - r₁ :=
                congrArg Units.val (Additive.ofMul.injective hxy)
              exact congrArg some (sub_left_inj.mp hval)
        have hT₀card : T.card - 1 ≤ T₀.card := by
          rw [Finset.card_image_of_injOn hinj]; exact hT'card
        have hcov := hHR_units T₀ hT₀card
        let target : Additive Fˣ := Additive.ofMul (Units.mk0 (β / α) (div_ne_zero hβ hα))
        obtain ⟨S, hST₀, hScard, hSsum⟩ := show target ∈ restrictedTripleSums T₀ by rw [hcov]; trivial
        obtain ⟨u₁, u₂, u₃, hu1, hu2, hu3, h12, h13, h23, hsum⟩ := unpack3 hScard
        have hpre_pt : ∀ u ∈ T₀, ∃ t : F, some t ∈ T ∧ t ≠ r₁ ∧ toU (some t) = u := by
          intro u hu
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hu
          cases P with
          | none => exact ((Finset.mem_erase.mp hP).1 rfl).elim
          | some t =>
            have ht1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).1
            have ht2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).2
            exact ⟨t, ht2, fun h => ht1 (congrArg some h), rfl⟩
        obtain ⟨t₁, ht1T, ht1ne, ht1u⟩ := hpre_pt u₁ (hST₀ hu1)
        obtain ⟨t₂, ht2T, ht2ne, ht2u⟩ := hpre_pt u₂ (hST₀ hu2)
        obtain ⟨t₃, ht3T, ht3ne, ht3u⟩ := hpre_pt u₃ (hST₀ hu3)
        have ht12 : t₁ ≠ t₂ := fun h => h12 (by rw [← ht1u, ← ht2u, h])
        have ht13 : t₁ ≠ t₃ := fun h => h13 (by rw [← ht1u, ← ht3u, h])
        have ht23 : t₂ ≠ t₃ := fun h => h23 (by rw [← ht2u, ← ht3u, h])
        have hprod : (t₁ - r₁) * (t₂ - r₁) * (t₃ - r₁) = β / α := by
          have hadd : toU (some t₁) + toU (some t₂) + toU (some t₃) = target := by
            rw [ht1u, ht2u, ht3u, ← hsum, hSsum]
          have h1 : t₁ - r₁ ≠ 0 := sub_ne_zero.mpr ht1ne
          have h2' : t₂ - r₁ ≠ 0 := sub_ne_zero.mpr ht2ne
          have h3 : t₃ - r₁ ≠ 0 := sub_ne_zero.mpr ht3ne
          simp only [toU, dite_eq_right (fun h => (h1 h).elim),
            dite_eq_right (fun h => (h2' h).elim), dite_eq_right (fun h => (h3 h).elim), target] at hadd
          have hmul := congrArg (fun x : Additive Fˣ => ((Additive.toMul x : Fˣ) : F)) hadd
          simpa using hmul
        let w : Fin 4 → F := ![ -(t₁ * t₂ * t₃), t₁ * t₂ + t₁ * t₃ + t₂ * t₃, -(t₁ + t₂ + t₃), 1 ]
        have hw : w ≠ 0 := fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [w] using congrFun h (3 : Fin 4))
        let W : Finset (Fin 4 → F) :=
          {rncPoint F 4 (some t₁), rncPoint F 4 (some t₂), rncPoint F 4 (some t₃), Q}
        have hWcard : W.card = 4 :=
          arc_quadruple_card hQ (fun h => ht12 (Option.some.inj h))
            (fun h => ht13 (Option.some.inj h)) (fun h => ht23 (Option.some.inj h))
        have hWsub : W ⊆ T.image (rncPoint F 4) ∪ {Q} := by
          intro y hy
          simp only [W, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht1T)
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht2T)
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht3T)
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        refine not_linearIndependent_of_orthogonal (RingHom.id F) hWcard w hw ?_
          (harc W hWsub (le_of_eq hWcard))
        intro u hu
        simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | huQ
        · simp [Fin.sum_univ_four, w, rncPoint]; ring
        · simp [Fin.sum_univ_four, w, rncPoint]; ring
        · simp [Fin.sum_univ_four, w, rncPoint]; ring
        · rw [huQ]
          simp only [Fin.sum_univ_four, RingHom.id_apply, w, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          have hQ0 : Q 0 = α := rfl
          have hQ3 : Q 3 = α * r₁ ^ 3 + β := by dsimp [β]; ring
          rw [hQ0, hQ1_eq, hQ2_eq, hQ3]
          have hrel : α * ((t₁ - r₁) * (t₂ - r₁) * (t₃ - r₁)) = β := by
            rw [hprod, mul_div_cancel₀ _ hα]
          linear_combination -hrel
      · -- Subcase 2b: c₂ ≠ 0, two distinct finite roots r₁ ≠ r₂ ∈ F
        obtain ⟨s, hs⟩ := hsq
        have hs0 : s ≠ 0 := fun h => hΔ0 (by rw [hs, h, mul_zero])
        let r₁ : F := (-c₁ + s) / (2 * c₂)
        let r₂ : F := (-c₁ - s) / (2 * c₂)
        have hr12 : r₁ ≠ r₂ := by
          intro h
          have h1 : (2 * c₂) * (r₁ - r₂) = 2 * s := by dsimp [r₁, r₂]; field_simp; ring
          rw [h, sub_self, mul_zero] at h1
          exact mul_ne_zero h2 hs0 h1.symm
        have hc1_eq : c₁ = -c₂ * (r₁ + r₂) := by dsimp [r₁, r₂]; field_simp; ring
        have hc0_eq : c₀ = c₂ * (r₁ * r₂) := by
          have hΔ' : s * s = c₁ ^ 2 - 4 * c₀ * c₂ := hs.symm
          have hprod : (2 * c₂) ^ 2 * (r₁ * r₂) = c₁ ^ 2 - s * s := by dsimp [r₁, r₂]; field_simp; ring
          rw [hΔ'] at hprod
          apply mul_right_cancel₀ (mul_ne_zero h4 hc2)
          linear_combination -hprod
        let α : F := (Q 1 - r₂ * Q 0) / (r₁ - r₂)
        let β : F := (r₁ * Q 0 - Q 1) / (r₁ - r₂)
        have hdiff : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr12
        have hQ0_eq : Q 0 = α + β := by dsimp [α, β]; field_simp; ring
        have hQ1_eq : Q 1 = α * r₁ + β * r₂ := by dsimp [α, β]; field_simp; ring
        have hQ2_eq : Q 2 = α * r₁ ^ 2 + β * r₂ ^ 2 := by
          rw [hc0_eq, hc1_eq, hQ0_eq, hQ1_eq] at heq1
          have : c₂ * (Q 2 - (α * r₁ ^ 2 + β * r₂ ^ 2)) = 0 := by linear_combination heq1
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc2)
        have hQ3_eq : Q 3 = α * r₁ ^ 3 + β * r₂ ^ 3 := by
          rw [hc0_eq, hc1_eq, hQ1_eq, hQ2_eq] at heq2
          have : c₂ * (Q 3 - (α * r₁ ^ 3 + β * r₂ ^ 3)) = 0 := by linear_combination heq2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc2)
        have hcomb : Q = α • rncPoint F 4 (some r₁) + β • rncPoint F 4 (some r₂) := by
          funext i; fin_cases i <;> simp [rncPoint, hQ0_eq, hQ1_eq, hQ2_eq, hQ3_eq]
        have hα : α ≠ 0 := by
          intro hα0; apply hQ; left
          refine ⟨β, r₂, fun i => ?_⟩; fin_cases i <;> simp [hcomb, hα0, rncPoint]
        have hβ : β ≠ 0 := by
          intro hβ0; apply hQ; left
          refine ⟨α, r₁, fun i => ?_⟩; fin_cases i <;> simp [hcomb, hβ0, rncPoint]
        have hnotboth := at_most_one_secant_endpoint hQ harc (r₁ := some r₁) (r₂ := some r₂)
          (fun h => hr12 (Option.some.inj h)) hcomb
        let T' := (T.erase (some r₁)).erase (some r₂)
        have hT'card : T.card - 1 ≤ T'.card := by
          dsimp [T']
          by_cases h1 : some r₁ ∈ T
          · have h2n : some r₂ ∉ T := fun h => hnotboth ⟨h1, h⟩
            have h2' : some r₂ ∉ T.erase (some r₁) := fun h => h2n (Finset.mem_of_mem_erase h)
            rw [Finset.erase_eq_of_notMem h2', Finset.card_erase_of_mem h1]
          · rw [Finset.erase_eq_of_notMem h1]
            exact Finset.pred_card_le_card_erase
        let toU : Option F → Additive Fˣ := fun P =>
          match P with
          | none => 0
          | some t =>
            if ht : (t - r₁) / (t - r₂) = 0 then 0
            else Additive.ofMul (Units.mk0 ((t - r₁) / (t - r₂)) ht)
        let T₀ : Finset (Additive Fˣ) := T'.image toU
        have htoU_ne1 : ∀ t : F, t ≠ r₁ → t ≠ r₂ → (t - r₁) / (t - r₂) ≠ 1 := by
          intro t _ ht2 h
          have := (div_eq_one_iff_eq (sub_ne_zero.mpr ht2)).mp h
          exact hr12 (by linear_combination -this)
        have hinj : Set.InjOn toU (T' : Set (Option F)) := by
          intro x hx y hy hxy
          have hx2 : x ≠ some r₂ := (Finset.mem_erase.mp hx).1
          have hx1 : x ≠ some r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hy2 : y ≠ some r₂ := (Finset.mem_erase.mp hy).1
          have hy1 : y ≠ some r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          cases x with
          | none =>
            cases y with
            | none => rfl
            | some b =>
              have hb1 : b ≠ r₁ := fun h => hy1 (congrArg some h)
              have hb2 : b ≠ r₂ := fun h => hy2 (congrArg some h)
              have hb : (b - r₁) / (b - r₂) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hb1) (sub_ne_zero.mpr hb2)
              simp only [toU, dite_eq_right (fun h => (hb h).elim)] at hxy
              have hval : (1 : F) = (b - r₁) / (b - r₂) :=
                congrArg (fun z : Additive Fˣ => ((Additive.toMul z : Fˣ) : F)) hxy
              exact (htoU_ne1 b hb1 hb2 hval.symm).elim
          | some a =>
            have ha1 : a ≠ r₁ := fun h => hx1 (congrArg some h)
            have ha2 : a ≠ r₂ := fun h => hx2 (congrArg some h)
            have ha : (a - r₁) / (a - r₂) ≠ 0 := div_ne_zero (sub_ne_zero.mpr ha1) (sub_ne_zero.mpr ha2)
            cases y with
            | none =>
              simp only [toU, dite_eq_right (fun h => (ha h).elim)] at hxy
              have hval : (a - r₁) / (a - r₂) = 1 :=
                congrArg (fun z : Additive Fˣ => ((Additive.toMul z : Fˣ) : F)) hxy
              exact (htoU_ne1 a ha1 ha2 hval).elim
            | some b =>
              have hb1 : b ≠ r₁ := fun h => hy1 (congrArg some h)
              have hb2 : b ≠ r₂ := fun h => hy2 (congrArg some h)
              have hb : (b - r₁) / (b - r₂) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hb1) (sub_ne_zero.mpr hb2)
              simp only [toU, dite_eq_right (fun h => (ha h).elim),
                dite_eq_right (fun h => (hb h).elim)] at hxy
              have hval : (a - r₁) / (a - r₂) = (b - r₁) / (b - r₂) :=
                congrArg (fun z : Additive Fˣ => ((Additive.toMul z : Fˣ) : F)) hxy
              have hcross : (a - r₁) * (b - r₂) = (b - r₁) * (a - r₂) :=
                (div_eq_div_iff (sub_ne_zero.mpr ha2) (sub_ne_zero.mpr hb2)).mp hval
              have : (a - b) * (r₁ - r₂) = 0 := by linear_combination hcross
              exact congrArg some (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hdiff))
        have hT₀card : T.card - 1 ≤ T₀.card := by
          rw [Finset.card_image_of_injOn hinj]; exact hT'card
        have hcov := hHR_units T₀ hT₀card
        let target : Additive Fˣ := Additive.ofMul (Units.mk0 (-β / α) (div_ne_zero (neg_ne_zero.mpr hβ) hα))
        obtain ⟨S, hST₀, hScard, hSsum⟩ := show target ∈ restrictedTripleSums T₀ by rw [hcov]; trivial
        obtain ⟨u₁, u₂, u₃, hu1, hu2, hu3, h12, h13, h23, hsum⟩ := unpack3 hScard
        have hpre_pt : ∀ u ∈ T₀, ∃ P ∈ T, P ≠ some r₁ ∧ P ≠ some r₂ ∧ toU P = u := by
          intro u hu
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hu
          exact ⟨P, (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).2,
            (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).1,
            (Finset.mem_erase.mp hP).1, rfl⟩
        obtain ⟨P₁, hP1T, hP1ne1, hP1ne2, hP1u⟩ := hpre_pt u₁ (hST₀ hu1)
        obtain ⟨P₂, hP2T, hP2ne1, hP2ne2, hP2u⟩ := hpre_pt u₂ (hST₀ hu2)
        obtain ⟨P₃, hP3T, hP3ne1, hP3ne2, hP3u⟩ := hpre_pt u₃ (hST₀ hu3)
        have hP12 : P₁ ≠ P₂ := fun h => h12 (by rw [← hP1u, ← hP2u, h])
        have hP13 : P₁ ≠ P₃ := fun h => h13 (by rw [← hP1u, ← hP3u, h])
        have hP23 : P₂ ≠ P₃ := fun h => h23 (by rw [← hP2u, ← hP3u, h])
        let W : Finset (Fin 4 → F) := {rncPoint F 4 P₁, rncPoint F 4 P₂, rncPoint F 4 P₃, Q}
        have hWcard : W.card = 4 := arc_quadruple_card hQ hP12 hP13 hP23
        have hWsub : W ⊆ T.image (rncPoint F 4) ∪ {Q} := by
          intro y hy
          simp only [W, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP1T)
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP2T)
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP3T)
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        have htot_mul : ((Additive.toMul (toU P₁) : Fˣ) : F) * ((Additive.toMul (toU P₂) : Fˣ) : F) *
            ((Additive.toMul (toU P₃) : Fˣ) : F) = -β / α := by
          have hadd : toU P₁ + toU P₂ + toU P₃ = target := by
            rw [hP1u, hP2u, hP3u, ← hsum, hSsum]
          have := congrArg (fun x : Additive Fˣ => ((Additive.toMul x : Fˣ) : F)) hadd
          simpa [target] using this
        have htoU_some : ∀ t : F, t ≠ r₁ → t ≠ r₂ →
            ((Additive.toMul (toU (some t)) : Fˣ) : F) = (t - r₁) / (t - r₂) := by
          intro t h1 h2'
          simp [toU, sub_ne_zero.mpr h1, sub_ne_zero.mpr h2']
        have hfin3 : ∀ (a b c : F), a ≠ r₁ → a ≠ r₂ → b ≠ r₁ → b ≠ r₂ → c ≠ r₁ → c ≠ r₂ →
            ((a - r₁) / (a - r₂)) * ((b - r₁) / (b - r₂)) * ((c - r₁) / (c - r₂)) = -β / α →
            ∃ w : Fin 4 → F, w ≠ 0 ∧
              (∑ j : Fin 4, w j * rncPoint F 4 (some a) j = 0) ∧
              (∑ j : Fin 4, w j * rncPoint F 4 (some b) j = 0) ∧
              (∑ j : Fin 4, w j * rncPoint F 4 (some c) j = 0) ∧
              (∑ j : Fin 4, w j * Q j = 0) := by
          intro a b c _ ha2 _ hb2 _ hc2' hprod
          let w : Fin 4 → F := ![ -(a * b * c), a * b + a * c + b * c, -(a + b + c), 1 ]
          refine ⟨w, fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [w] using congrFun h (3 : Fin 4)),
            by simp [Fin.sum_univ_four, w, rncPoint]; ring,
            by simp [Fin.sum_univ_four, w, rncPoint]; ring,
            by simp [Fin.sum_univ_four, w, rncPoint]; ring, ?_⟩
          simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [hQ0_eq, hQ1_eq, hQ2_eq, hQ3_eq]
          have ha2' : a - r₂ ≠ 0 := sub_ne_zero.mpr ha2
          have hb2' : b - r₂ ≠ 0 := sub_ne_zero.mpr hb2
          have hc2'' : c - r₂ ≠ 0 := sub_ne_zero.mpr hc2'
          have hrel : α * ((a - r₁) * (b - r₁) * (c - r₁)) = -β * ((a - r₂) * (b - r₂) * (c - r₂)) := by
            have h1 := congrArg (fun x => x * (α * (a - r₂) * (b - r₂) * (c - r₂))) hprod
            field_simp at h1
            linear_combination h1
          linear_combination -hrel
        have hfin2 : ∀ (a b : F), a ≠ r₁ → a ≠ r₂ → b ≠ r₁ → b ≠ r₂ →
            ((a - r₁) / (a - r₂)) * ((b - r₁) / (b - r₂)) = -β / α →
            ∃ w : Fin 4 → F, w ≠ 0 ∧
              (∑ j : Fin 4, w j * rncPoint F 4 (some a) j = 0) ∧
              (∑ j : Fin 4, w j * rncPoint F 4 (some b) j = 0) ∧
              (∑ j : Fin 4, w j * rncPoint F 4 none j = 0) ∧
              (∑ j : Fin 4, w j * Q j = 0) := by
          intro a b _ ha2 _ hb2 hprod
          let w : Fin 4 → F := ![ a * b, -(a + b), 1, 0 ]
          refine ⟨w, fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [w] using congrFun h (2 : Fin 4)),
            by simp [Fin.sum_univ_four, w, rncPoint]; ring,
            by simp [Fin.sum_univ_four, w, rncPoint]; ring,
            by simp [Fin.sum_univ_four, w, rncPoint], ?_⟩
          simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [hQ0_eq, hQ1_eq, hQ2_eq]
          have ha2' : a - r₂ ≠ 0 := sub_ne_zero.mpr ha2
          have hb2' : b - r₂ ≠ 0 := sub_ne_zero.mpr hb2
          have hrel : α * ((a - r₁) * (b - r₁)) = -β * ((a - r₂) * (b - r₂)) := by
            have h1 := congrArg (fun x => x * (α * (a - r₂) * (b - r₂))) hprod
            field_simp at h1
            linear_combination h1
          linear_combination hrel
        cases P₁ with
        | none =>
          cases P₂ with
          | none => exact (hP12 rfl).elim
          | some b =>
            cases P₃ with
            | none => exact (hP13 rfl).elim
            | some c =>
              have hb1 : b ≠ r₁ := fun h => hP2ne1 (congrArg some h)
              have hb2 : b ≠ r₂ := fun h => hP2ne2 (congrArg some h)
              have hc1' : c ≠ r₁ := fun h => hP3ne1 (congrArg some h)
              have hc2' : c ≠ r₂ := fun h => hP3ne2 (congrArg some h)
              rw [show ((Additive.toMul (toU none) : Fˣ) : F) = 1 from rfl, one_mul,
                htoU_some b hb1 hb2, htoU_some c hc1' hc2'] at htot_mul
              obtain ⟨w, hw, hwb, hwc, hwn, hwQ⟩ := hfin2 b c hb1 hb2 hc1' hc2' htot_mul
              refine not_linearIndependent_of_orthogonal (RingHom.id F) hWcard w hw ?_
                (harc W hWsub (le_of_eq hWcard))
              intro u hu
              simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl | rfl <;> simpa using ‹_›
        | some a =>
          cases P₂ with
          | none =>
            cases P₃ with
            | none => exact (hP23 rfl).elim
            | some c =>
              have ha1 : a ≠ r₁ := fun h => hP1ne1 (congrArg some h)
              have ha2 : a ≠ r₂ := fun h => hP1ne2 (congrArg some h)
              have hc1' : c ≠ r₁ := fun h => hP3ne1 (congrArg some h)
              have hc2' : c ≠ r₂ := fun h => hP3ne2 (congrArg some h)
              rw [show ((Additive.toMul (toU none) : Fˣ) : F) = 1 from rfl, mul_one,
                htoU_some a ha1 ha2, htoU_some c hc1' hc2'] at htot_mul
              obtain ⟨w, hw, hwa, hwc, hwn, hwQ⟩ := hfin2 a c ha1 ha2 hc1' hc2' htot_mul
              refine not_linearIndependent_of_orthogonal (RingHom.id F) hWcard w hw ?_
                (harc W hWsub (le_of_eq hWcard))
              intro u hu
              simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl | rfl <;> simpa using ‹_›
          | some b =>
            cases P₃ with
            | none =>
              have ha1 : a ≠ r₁ := fun h => hP1ne1 (congrArg some h)
              have ha2 : a ≠ r₂ := fun h => hP1ne2 (congrArg some h)
              have hb1 : b ≠ r₁ := fun h => hP2ne1 (congrArg some h)
              have hb2 : b ≠ r₂ := fun h => hP2ne2 (congrArg some h)
              rw [show ((Additive.toMul (toU none) : Fˣ) : F) = 1 from rfl, mul_one,
                htoU_some a ha1 ha2, htoU_some b hb1 hb2] at htot_mul
              obtain ⟨w, hw, hwa, hwb, hwn, hwQ⟩ := hfin2 a b ha1 ha2 hb1 hb2 htot_mul
              refine not_linearIndependent_of_orthogonal (RingHom.id F) hWcard w hw ?_
                (harc W hWsub (le_of_eq hWcard))
              intro u hu
              simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl | rfl <;> simpa using ‹_›
            | some c =>
              have ha1 : a ≠ r₁ := fun h => hP1ne1 (congrArg some h)
              have ha2 : a ≠ r₂ := fun h => hP1ne2 (congrArg some h)
              have hb1 : b ≠ r₁ := fun h => hP2ne1 (congrArg some h)
              have hb2 : b ≠ r₂ := fun h => hP2ne2 (congrArg some h)
              have hc1' : c ≠ r₁ := fun h => hP3ne1 (congrArg some h)
              have hc2' : c ≠ r₂ := fun h => hP3ne2 (congrArg some h)
              rw [htoU_some a ha1 ha2, htoU_some b hb1 hb2, htoU_some c hc1' hc2'] at htot_mul
              obtain ⟨w, hw, hwa, hwb, hwc, hwQ⟩ := hfin3 a b c ha1 ha2 hb1 hb2 hc1' hc2' htot_mul
              refine not_linearIndependent_of_orthogonal (RingHom.id F) hWcard w hw ?_
                (harc W hWsub (le_of_eq hWcard))
              intro u hu
              simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl | rfl <;> simpa using ‹_›
    · -- ========================================================================
      -- CASE 3: NON-SPLIT NODE (¬ IsSquare Δ), group U = Additive (NormOne F Δ) of order q + 1
      -- ========================================================================
      have hc2 : c₂ ≠ 0 := by
        intro h0; apply hsq; refine ⟨c₁, ?_⟩; dsimp [Δ]; rw [h0]; ring
      letI : Field (QuadExt F Δ) := QuadExt.fieldInst hsq
      let z : QuadExt F Δ := ⟨-c₁ / (2 * c₂), 1 / (2 * c₂)⟩
      have hzim : z.im ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero h2 hc2)
      have hz_diff : z - z.conj ≠ 0 := by
        intro h
        have him := congrArg QuadExt.im h
        simp only [QuadExt.sub_im, QuadExt.conj, QuadExt.zero_im, sub_neg_eq_add] at him
        have : (2 : F) * z.im = 0 := by rw [two_mul]; exact him
        exact hzim ((mul_eq_zero.mp this).resolve_left h2)
      have hz_sum : z + z.conj = QuadExt.ofF (-c₁ / c₂) := by
        ext
        · simp [z, QuadExt.conj, QuadExt.ofF]; field_simp; ring
        · simp [z, QuadExt.conj, QuadExt.ofF]
      have hz_prod : z * z.conj = QuadExt.ofF (c₀ / c₂) := by
        ext
        · simp only [z, QuadExt.mul_re, QuadExt.conj, QuadExt.ofF]
          dsimp [Δ]; field_simp; ring
        · simp only [z, QuadExt.mul_im, QuadExt.conj, QuadExt.ofF]; ring
      let α : QuadExt F Δ := (QuadExt.ofF (Q 1) - z.conj * QuadExt.ofF (Q 0)) / (z - z.conj)
      have hα_conj : α.conj = (z * QuadExt.ofF (Q 0) - QuadExt.ofF (Q 1)) / (z - z.conj) := by
        have h1 : α * (z - z.conj) = QuadExt.ofF (Q 1) - z.conj * QuadExt.ofF (Q 0) :=
          div_mul_cancel₀ _ hz_diff
        have h2' := congrArg QuadExt.conj h1
        simp only [QuadExt.conj_mul, QuadExt.conj_sub, QuadExt.conj_conj, QuadExt.conj_ofF] at h2'
        rw [eq_div_iff hz_diff]
        linear_combination -h2'
      have hQ0_eq : QuadExt.ofF (Q 0) = α + α.conj := by
        rw [hα_conj]; dsimp [α]; field_simp; ring
      have hQ1_eq : QuadExt.ofF (Q 1) = α * z + α.conj * z.conj := by
        rw [hα_conj]; dsimp [α]; field_simp; ring
      have hc2K : QuadExt.ofF (δ := Δ) c₂ ≠ 0 := fun h => hc2 (congrArg QuadExt.re h)
      have heq1K : QuadExt.ofF (δ := Δ) c₀ * QuadExt.ofF (Q 0) +
          QuadExt.ofF c₁ * QuadExt.ofF (Q 1) + QuadExt.ofF c₂ * QuadExt.ofF (Q 2) = 0 := by
        rw [← QuadExt.ofF_mul, ← QuadExt.ofF_mul, ← QuadExt.ofF_mul,
          ← QuadExt.ofF_add, ← QuadExt.ofF_add, heq1]; rfl
      have heq2K : QuadExt.ofF (δ := Δ) c₀ * QuadExt.ofF (Q 1) +
          QuadExt.ofF c₁ * QuadExt.ofF (Q 2) + QuadExt.ofF c₂ * QuadExt.ofF (Q 3) = 0 := by
        rw [← QuadExt.ofF_mul, ← QuadExt.ofF_mul, ← QuadExt.ofF_mul,
          ← QuadExt.ofF_add, ← QuadExt.ofF_add, heq2]; rfl
      have hc1K : QuadExt.ofF (δ := Δ) c₁ = -(QuadExt.ofF c₂ * (z + z.conj)) := by
        rw [hz_sum, ← QuadExt.ofF_mul]
        ext <;> simp [QuadExt.ofF]; field_simp
      have hc0K : QuadExt.ofF (δ := Δ) c₀ = QuadExt.ofF c₂ * (z * z.conj) := by
        rw [hz_prod, ← QuadExt.ofF_mul]
        ext <;> simp [QuadExt.ofF]; field_simp
      have hQ2_eq : QuadExt.ofF (δ := Δ) (Q 2) = α * z ^ 2 + α.conj * z.conj ^ 2 := by
        rw [hc0K, hc1K, hQ0_eq, hQ1_eq] at heq1K
        have : QuadExt.ofF (δ := Δ) c₂ * (QuadExt.ofF (Q 2) - (α * z ^ 2 + α.conj * z.conj ^ 2)) = 0 := by
          linear_combination heq1K
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc2K)
      have hQ3_eq : QuadExt.ofF (δ := Δ) (Q 3) = α * z ^ 3 + α.conj * z.conj ^ 3 := by
        rw [hc0K, hc1K, hQ1_eq, hQ2_eq] at heq2K
        have : QuadExt.ofF (δ := Δ) c₂ * (QuadExt.ofF (Q 3) - (α * z ^ 3 + α.conj * z.conj ^ 3)) = 0 := by
          linear_combination heq2K
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc2K)
      have hα : α ≠ 0 := by
        intro hα0
        have hQ0z : Q 0 = 0 := by
          have := hQ0_eq; rw [hα0, QuadExt.conj_zero, add_zero] at this
          exact congrArg QuadExt.re this
        have hQ1z : Q 1 = 0 := by
          have := hQ1_eq; rw [hα0, QuadExt.conj_zero, zero_mul, zero_mul, add_zero] at this
          exact congrArg QuadExt.re this
        have hQ2z : Q 2 = 0 := by
          have := hQ2_eq; rw [hα0, QuadExt.conj_zero, zero_mul, zero_mul, add_zero] at this
          exact congrArg QuadExt.re this
        apply hQ; right
        intro i hi; fin_cases i
        · exact hQ0z
        · exact hQ1z
        · exact hQ2z
        · exfalso; exact Nat.lt_irrefl 3 hi
      have htarget_norm : (-α.conj / α).norm = 1 := by
        have hne : α.norm ≠ 0 := fun h => hα ((QuadExt.norm_eq_zero_iff hsq _).mp h)
        have hmul := QuadExt.norm_mul (-α.conj / α) α
        have hdiv : -α.conj / α * α = -α.conj := div_mul_cancel₀ _ hα
        rw [hdiv] at hmul
        have hcn : (-α.conj).norm = α.norm := by simp [QuadExt.norm, QuadExt.conj]
        rw [hcn] at hmul
        exact mul_right_cancel₀ hne (by simpa [one_mul] using hmul.symm)
      let target : Additive (QuadExt.NormOne F Δ) := Additive.ofMul ⟨-α.conj / α, htarget_norm⟩
      let e := QuadExt.NormOne.mobiusEquiv hsq h2 z hzim
      let T₀ : Finset (Additive (QuadExt.NormOne F Δ)) := T.image (fun P => Additive.ofMul (e P))
      have hT₀card : T₀.card = T.card := by
        apply Finset.card_image_of_injective
        intro x y hxy
        exact e.injective (Additive.ofMul.injective hxy)
      have hcardU : Fintype.card (Additive (QuadExt.NormOne F Δ)) = Fintype.card F + 1 := by
        rw [Fintype.card_congr Additive.toMul, QuadExt.NormOne.card_eq hsq h2]
      have hgt_half : Fintype.card (Additive (QuadExt.NormOne F Δ)) < 2 * T₀.card := by
        rw [hcardU, hT₀card]; obtain ⟨k, hk⟩ := hodd; omega
      have hHR := hHR3 (Additive (QuadExt.NormOne F Δ))
        (by have := QuadExt.NormOne.twoTorsion_card_le_two (F := F) hsq; omega) T₀
        (by
          rw [hcardU, hT₀card]
          have hq' : (205 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
          have hle' : ((Fintype.card F : ℝ) + 3) / 2 ≤ (T.card : ℝ) := by
            obtain ⟨k, hk⟩ := hodd
            have h1 : (k + 2 : ℕ) ≤ T.card := by omega
            have h2' : ((k + 2 : ℕ) : ℝ) ≤ T.card := by exact_mod_cast h1
            have h3 : (Fintype.card F : ℝ) = 2 * k + 1 := by exact_mod_cast hk
            push_cast at h2'
            linarith
          push_cast; linarith)
        (by rw [hT₀card]; obtain ⟨k, hk⟩ := hodd; omega)
      have hcov : restrictedTripleSums T₀ = Set.univ :=
        hHR.resolve_right (not_inIndexTwoCoset_of_card_gt_half hgt_half)
      obtain ⟨S, hST₀, hScard, hSsum⟩ := show target ∈ restrictedTripleSums T₀ by rw [hcov]; trivial
      obtain ⟨u₁, u₂, u₃, hu1, hu2, hu3, h12, h13, h23, hsum⟩ := unpack3 hScard
      have hpre_pt : ∀ u ∈ T₀, ∃ P ∈ T, Additive.ofMul (e P) = u := by
        intro u hu
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hu
        exact ⟨P, hP, rfl⟩
      obtain ⟨P₁, hP1T, hP1u⟩ := hpre_pt u₁ (hST₀ hu1)
      obtain ⟨P₂, hP2T, hP2u⟩ := hpre_pt u₂ (hST₀ hu2)
      obtain ⟨P₃, hP3T, hP3u⟩ := hpre_pt u₃ (hST₀ hu3)
      have hP12 : P₁ ≠ P₂ := fun h => h12 (by rw [← hP1u, ← hP2u, h])
      have hP13 : P₁ ≠ P₃ := fun h => h13 (by rw [← hP1u, ← hP3u, h])
      have hP23 : P₂ ≠ P₃ := fun h => h23 (by rw [← hP2u, ← hP3u, h])
      let W : Finset (Fin 4 → F) := {rncPoint F 4 P₁, rncPoint F 4 P₂, rncPoint F 4 P₃, Q}
      have hWcard : W.card = 4 := arc_quadruple_card hQ hP12 hP13 hP23
      have hWsub : W ⊆ T.image (rncPoint F 4) ∪ {Q} := by
        intro y hy
        simp only [W, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP1T)
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP2T)
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP3T)
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have htot_mul : (e P₁).1 * (e P₂).1 * (e P₃).1 = -α.conj / α := by
        have hadd : Additive.ofMul (e P₁) + Additive.ofMul (e P₂) + Additive.ofMul (e P₃) = target := by
          rw [hP1u, hP2u, hP3u, ← hsum, hSsum]
        exact congrArg (fun x : Additive (QuadExt.NormOne F Δ) => (Additive.toMul x).1) hadd
      have hdenK : ∀ x : F, QuadExt.ofF x - z.conj ≠ 0 := by
        intro x h
        have him := congrArg QuadExt.im h
        simp [QuadExt.ofF, QuadExt.conj] at him
        exact hzim him
      have he_none : (e none).1 = 1 := rfl
      have he_some : ∀ x : F, (e (some x)).1 = (QuadExt.ofF x - z) / (QuadExt.ofF x - z.conj) :=
        fun _ => rfl
      have hfin3 : ∀ (a b c : F),
          ((QuadExt.ofF a - z) / (QuadExt.ofF a - z.conj)) *
          ((QuadExt.ofF b - z) / (QuadExt.ofF b - z.conj)) *
          ((QuadExt.ofF c - z) / (QuadExt.ofF c - z.conj)) = -α.conj / α →
          ∃ w : Fin 4 → QuadExt F Δ, w ≠ 0 ∧
            (∑ j : Fin 4, w j * QuadExt.ofFHom (rncPoint F 4 (some a) j) = 0) ∧
            (∑ j : Fin 4, w j * QuadExt.ofFHom (rncPoint F 4 (some b) j) = 0) ∧
            (∑ j : Fin 4, w j * QuadExt.ofFHom (rncPoint F 4 (some c) j) = 0) ∧
            (∑ j : Fin 4, w j * QuadExt.ofFHom (Q j) = 0) := by
        intro a b c hprod
        let aK := QuadExt.ofF (δ := Δ) a
        let bK := QuadExt.ofF (δ := Δ) b
        let cK := QuadExt.ofF (δ := Δ) c
        let w : Fin 4 → QuadExt F Δ := ![ -(aK * bK * cK), aK * bK + aK * cK + bK * cK, -(aK + bK + cK), 1 ]
        refine ⟨w, fun h => (one_ne_zero : (1 : QuadExt F Δ) ≠ 0) (by simpa [w] using congrFun h (3 : Fin 4)),
          by simp [Fin.sum_univ_four, w, rncPoint, QuadExt.ofF_pow, aK]; ring,
          by simp [Fin.sum_univ_four, w, rncPoint, QuadExt.ofF_pow, bK]; ring,
          by simp [Fin.sum_univ_four, w, rncPoint, QuadExt.ofF_pow, cK]; ring, ?_⟩
        simp only [Fin.sum_univ_four, QuadExt.ofFHom_apply, w, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        rw [hQ0_eq, hQ1_eq, hQ2_eq, hQ3_eq]
        have ha' := hdenK a; have hb' := hdenK b; have hc' := hdenK c
        have hrel : α * ((aK - z) * (bK - z) * (cK - z)) =
            -α.conj * ((aK - z.conj) * (bK - z.conj) * (cK - z.conj)) := by
          have h1 := congrArg (fun x => x * (α * (aK - z.conj) * (bK - z.conj) * (cK - z.conj))) hprod
          dsimp [aK, bK, cK] at h1 ⊢
          field_simp at h1
          linear_combination h1
        linear_combination -hrel
      have hfin2 : ∀ (a b : F),
          ((QuadExt.ofF a - z) / (QuadExt.ofF a - z.conj)) *
          ((QuadExt.ofF b - z) / (QuadExt.ofF b - z.conj)) = -α.conj / α →
          ∃ w : Fin 4 → QuadExt F Δ, w ≠ 0 ∧
            (∑ j : Fin 4, w j * QuadExt.ofFHom (rncPoint F 4 (some a) j) = 0) ∧
            (∑ j : Fin 4, w j * QuadExt.ofFHom (rncPoint F 4 (some b) j) = 0) ∧
            (∑ j : Fin 4, w j * QuadExt.ofFHom (rncPoint F 4 none j) = 0) ∧
            (∑ j : Fin 4, w j * QuadExt.ofFHom (Q j) = 0) := by
        intro a b hprod
        let aK := QuadExt.ofF (δ := Δ) a
        let bK := QuadExt.ofF (δ := Δ) b
        let w : Fin 4 → QuadExt F Δ := ![ aK * bK, -(aK + bK), 1, 0 ]
        refine ⟨w, fun h => (one_ne_zero : (1 : QuadExt F Δ) ≠ 0) (by simpa [w] using congrFun h (2 : Fin 4)),
          by simp [Fin.sum_univ_four, w, rncPoint, QuadExt.ofF_pow, aK]; ring,
          by simp [Fin.sum_univ_four, w, rncPoint, QuadExt.ofF_pow, bK]; ring,
          by simp [Fin.sum_univ_four, w, rncPoint], ?_⟩
        simp only [Fin.sum_univ_four, QuadExt.ofFHom_apply, w, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        rw [hQ0_eq, hQ1_eq, hQ2_eq]
        have ha' := hdenK a; have hb' := hdenK b
        have hrel : α * ((aK - z) * (bK - z)) = -α.conj * ((aK - z.conj) * (bK - z.conj)) := by
          have h1 := congrArg (fun x => x * (α * (aK - z.conj) * (bK - z.conj))) hprod
          dsimp [aK, bK] at h1 ⊢
          field_simp at h1
          linear_combination h1
        linear_combination hrel
      cases P₁ with
      | none =>
        cases P₂ with
        | none => exact (hP12 rfl).elim
        | some b =>
          cases P₃ with
          | none => exact (hP13 rfl).elim
          | some c =>
            rw [he_none, one_mul, he_some, he_some] at htot_mul
            obtain ⟨w, hw, hwb, hwc, hwn, hwQ⟩ := hfin2 b c htot_mul
            refine not_linearIndependent_of_orthogonal QuadExt.ofFHom hWcard w hw ?_
              (harc W hWsub (le_of_eq hWcard))
            intro u hu
            simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl <;> assumption
      | some a =>
        cases P₂ with
        | none =>
          cases P₃ with
          | none => exact (hP23 rfl).elim
          | some c =>
            rw [he_none, mul_one, he_some, he_some] at htot_mul
            obtain ⟨w, hw, hwa, hwc, hwn, hwQ⟩ := hfin2 a c htot_mul
            refine not_linearIndependent_of_orthogonal QuadExt.ofFHom hWcard w hw ?_
              (harc W hWsub (le_of_eq hWcard))
            intro u hu
            simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl <;> assumption
        | some b =>
          cases P₃ with
          | none =>
            rw [he_none, mul_one, he_some, he_some] at htot_mul
            obtain ⟨w, hw, hwa, hwb, hwn, hwQ⟩ := hfin2 a b htot_mul
            refine not_linearIndependent_of_orthogonal QuadExt.ofFHom hWcard w hw ?_
              (harc W hWsub (le_of_eq hWcard))
            intro u hu
            simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl <;> assumption
          | some c =>
            rw [he_some, he_some, he_some] at htot_mul
            obtain ⟨w, hw, hwa, hwb, hwc, hwQ⟩ := hfin3 a b c htot_mul
            refine not_linearIndependent_of_orthogonal QuadExt.ofFHom hWcard w hw ?_
              (harc W hWsub (le_of_eq hWcard))
            intro u hu
            simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl <;> assumption

/-! ### Theorem 1: Fan-Free `R_{r-1}` Extension Bound -/

/-- **Theorem 1 (Fan-Free `R_{r-1}` Extension Bound; Conditional only on (HR3)).**
For any odd finite field `F` of order `q ≥ 205`, any `d ≥ 3` (`r = d + 1 ≥ 4`), any
`T ⊆ R_d(F)`, and any off-curve point `Q ∉ R_d`, if `T ∪ {Q}` is an arc in `PG(d, F)`, then
`|T| ≤ (q + 1) / 2 + d - 3 = (q + 1) / 2 + r - 4`. -/
theorem fan_free_rnc_extension_bound {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (hq : 205 ≤ Fintype.card F)
    (hHR3 : HypothesisHR3.{u})
    {d : ℕ} (hd : 3 ≤ d)
    (T : Finset (Option F)) (Q : Fin (d + 1) → F)
    (hQ : Q ∉ rationalNormalCone d)
    (harc : IsArc F (T.image (rncPoint F (d + 1)) ∪ {Q})) :
    T.card ≤ (Fintype.card F + 1) / 2 + (d - 3) := by
  by_cases hsmall : T.card < d - 1
  · omega
  · have hTge : d - 1 ≤ T.card := by omega
    obtain ⟨S, Q', _, _, hcard_sdiff, hQ'cone, harc'⟩ :=
      secant_avoidance_projection hd T Q hTge hQ harc
    have hbound := twisted_cubic_extension_bound hodd hq hHR3 (T \ S) Q' hQ'cone harc'
    omega

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification
