module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Clique
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial Module
variable {F : Type*} [Field F] {q t : ℕ}

/-- Homogeneous change of coordinates taking the omitted point r to infinity. -/
def changePoint (r : F) (t : ℕ) : F[X] ≃ₗ[F] F[X] where
  toFun f := reflect t (taylor r f)
  invFun f := taylor (-r) (reflect t f)
  left_inv := by intro f; simp [taylor_taylor]
  right_inv := by intro f; simp [taylor_taylor]
  map_add' := by intro f g; simp [reflect_add]
  map_smul' := by
    intro c f
    rw [map_smul, RingHom.id_apply, ← C_mul', ← C_mul', reflect_C_mul]

theorem changePoint_deg (r : F) {f : F[X]} (hf : f.natDegree ≤ t) :
    (changePoint r t f).natDegree ≤ t := by
  exact natDegree_reflect_le.trans (max_le le_rfl (by simpa [natDegree_taylor] using hf))

theorem changePoint_symm_deg (r : F) {f : F[X]} (hf : f.natDegree ≤ t) :
    ((changePoint r t).symm f).natDegree ≤ t := by
  change (taylor (-r) (reflect t f)).natDegree ≤ t
  rw [natDegree_taylor]
  exact natDegree_reflect_le.trans (max_le le_rfl hf)

theorem changePoint_zero (r : F) {f : F[X]} (hf : f.natDegree ≤ t) :
    (changePoint r t f).eval 0 = f.coeff t := by
  change (reflect t (taylor r f)).eval 0 = _
  rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero]
  rcases hf.eq_or_lt with h|h
  · rw [← h, coeff_taylor_natDegree, coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact h :
      (taylor r f).natDegree < t), coeff_eq_zero_of_natDegree_lt h]

theorem changePoint_eval (r : F) {f : F[X]} (hf : f.natDegree ≤ t) {y : F} (hy : y ≠ 0) :
    (changePoint r t f).eval y * (y⁻¹)^t = f.eval (y⁻¹+r) := by
  let := invertibleOfNonzero (inv_ne_zero hy)
  have e := eval₂_reflect_mul_pow (RingHom.id F) y⁻¹ t (taylor r f)
    (by rw [natDegree_taylor]; exact hf)
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, taylor_eval] at e
  exact e

def affinePerm (r : F) : Equiv.Perm F where
  toFun y := y⁻¹+r
  invFun x := (x-r)⁻¹
  left_inv := by intro y; simp
  right_inv := by intro x; simp

namespace Data
variable [Fintype F] (D : Data F q t)
open scoped Classical

def normalizedSupport (r : F) : Finset F :=
  insert 0 (D.S.map (affinePerm r).symm.toEmbedding)

theorem normalized_mem (r y : F) :
    y ∈ D.normalizedSupport r ↔ y = 0 ∨ y⁻¹+r ∈ D.S := by
  rw [normalizedSupport, mem_insert, mem_map]
  apply or_congr_right
  constructor
  · rintro ⟨x,hx,e⟩
    change (affinePerm r).symm x = y at e
    rw [Equiv.symm_apply_eq] at e
    rw [e] at hx
    exact hx
  · intro hy; exact ⟨affinePerm r y, hy, (affinePerm r).symm_apply_apply y⟩

theorem normalized_card {r : F} (hr : r ∉ D.S) :
    (D.normalizedSupport r).card = D.S.card+1 := by
  rw [normalizedSupport, card_insert_of_notMem, card_map]
  intro h
  obtain ⟨x,hx,e⟩ := mem_map.mp h
  change (affinePerm r).symm x = 0 at e
  rw [Equiv.symm_apply_eq] at e
  simp [e,affinePerm,hr] at hx

def normalize {r : F} (hr : r ∉ D.S) (ha : D.a ≠ 0) : Data F q t where
  card := D.card
  frob := D.frob
  power := D.power
  S := D.normalizedSupport r
  a := 0
  w := fun y => if y = 0 then D.a else D.w (y⁻¹+r) * ((y⁻¹)^t)^(q+1)
  support := by
    intro y
    rw [D.normalized_mem]
    by_cases hy : y = 0
    · simp [hy,ha]
    · simp [hy, D.support]
  fixed := by
    intro y
    split
    · exact D.infFixed
    · rw [mul_pow, D.fixed, norm_fixed D.card]
  infFixed := zero_pow D.pos.ne'
  size := by rw [D.normalized_card hr]; exact D.size.trans (Nat.lt_succ_self _)

theorem normalize_pair {r : F} (hr : r ∉ D.S) (ha : D.a ≠ 0)
    {f g : F[X]} (hf : f.natDegree ≤ t) (hg : g.natDegree ≤ t) :
    (D.normalize hr ha).pairing (changePoint r t f) (changePoint r t g) = D.pairing f g := by
  let e := affinePerm r
  let w := fun x => D.w x * f.eval x * g.eval x ^ q
  have he : ∑ x, w x = ∑ y, w (e y) := (Equiv.sum_comp e w).symm
  have hw : D.w r = 0 := by
    by_contra h
    exact hr ((D.support r).mp h)
  have hz : w (e 0) = 0 := by simp [w,e,affinePerm,hw]
  rw [pairing, pairing, he, ← sum_erase_add _ _ (mem_univ (0 : F)),
    ← sum_erase_add _ (fun y => w (e y)) (mem_univ (0 : F)), hz, add_zero]
  simp only [normalize, zero_mul, add_zero, ↓reduceIte, changePoint_zero r hf, changePoint_zero r hg]
  congr 1
  apply sum_congr rfl
  intro y hy
  have hy' := (mem_erase.mp hy).1
  simp only [hy', ↓reduceIte, w,e,affinePerm,Equiv.coe_fn_mk]
  rw [← changePoint_eval r hf hy', ← changePoint_eval r hg hy', mul_pow, pow_succ]
  ring

theorem normalize_dim {r : F} (hr : r ∉ D.S) (ha : D.a ≠ 0) :
    finrank F (D.normalize hr ha).hull = finrank F D.hull := by
  let e := changePoint r t
  let E := D.normalize hr ha
  have he : D.hull.map e.toLinearMap = E.hull := by
    ext f
    constructor
    · rintro ⟨g,hg,rfl⟩
      change D.InHull g at hg
      apply (E.hull_pairing (changePoint_deg r hg.1)).mpr
      intro u hu
      have hu' := changePoint_symm_deg r hu
      have h := D.normalize_pair hr ha hg.1 hu'
      rw [LinearEquiv.apply_symm_apply] at h
      exact h.trans ((D.hull_pairing hg.1).mp hg _ hu')
    · intro hf
      change E.InHull f at hf
      refine ⟨e.symm f, ?_, e.apply_symm_apply _⟩
      apply (D.hull_pairing (changePoint_symm_deg r hf.1)).mpr
      intro g hg
      rw [← D.normalize_pair hr ha (changePoint_symm_deg r hf.1) hg,
        LinearEquiv.apply_symm_apply]
      exact (E.hull_pairing hf.1).mp hf _ (changePoint_deg r hg)
  rw [← he]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective D.hull).finrank_eq.symm
end Data
end InfoTheory.PaperProofs.MaximalHermitianHullMds
