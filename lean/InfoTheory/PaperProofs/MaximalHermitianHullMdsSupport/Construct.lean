module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Active
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Polynomial Finset Module
variable {F : Type*} [Field F] [Fintype F] {q t m d : ℕ}

/-- X^d-X takes the same value at 0 and 1, so a translate has no field root. -/
theorem rootless (hd : 1 < d) :
    ∃ P : F[X], P.Monic ∧ P.natDegree = d ∧ ∀ x, P.eval x ≠ 0 := by
  have h : ¬ Function.Surjective (fun x : F => x^d-x) := by
    intro h
    apply zero_ne_one (α := F)
    exact Finite.injective_iff_surjective.mpr h (by simp [zero_pow (by omega : d ≠ 0)])
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨a,ha⟩ := h
  have hd' : (X+C a).natDegree < d := by rw [natDegree_X_add_C]; exact hd
  refine ⟨X^d-(X+C a),monic_X_pow_sub (degree_le_natDegree.trans_lt ?_),?_,?_⟩
  · exact_mod_cast hd'
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact hd'),
      natDegree_X_pow]
  · intro x
    rw [eval_sub,eval_pow,eval_add,eval_X,eval_C,sub_ne_zero]
    exact fun he => ha x (by rw [he,add_sub_cancel_left])

theorem prescribe (A : Finset F) (had : A.card ≤ d)
    (hex : A.card = 0 → d ≠ 1) :
    ∃ P : F[X], P.Monic ∧ P.natDegree = d ∧ ∀ x, P.eval x = 0 ↔ x ∈ A := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · specialize hex rfl
    by_cases he : d = 0
    · exact ⟨1,monic_one,by simp [he],fun x => by simp⟩
    obtain ⟨P,hP,hd,h⟩ := rootless (F := F) (show 1 < d by omega)
    exact ⟨P,hP,hd,fun x => by simp [h]⟩
  · have hM : (Lagrange.nodal A id).Monic := Lagrange.nodal_monic
    have hM' := (monic_X_sub_C a).pow (d-A.card)
    refine ⟨Lagrange.nodal A id * (X-C a)^(d-A.card), hM.mul hM', ?_, ?_⟩
    · rw [natDegree_mul hM.ne_zero hM'.ne_zero, Lagrange.natDegree_nodal,
        natDegree_pow, natDegree_X_sub_C, mul_one, Nat.add_sub_of_le had]
    · intro x
      rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C]
      constructor
      · intro he
        by_contra hx
        have hx' : x-a ≠ 0 := sub_ne_zero.mpr (by intro e; exact hx (e.symm ▸ ha))
        have hn : (Lagrange.nodal A id).eval x ≠ 0 :=
          Lagrange.eval_nodal_not_at_node fun y hy he => hx (he.symm ▸ hy)
        exact mul_ne_zero hn (pow_ne_zero _ hx') he
      · intro hx
        rw [show (Lagrange.nodal A id).eval x = 0 from
          Lagrange.eval_nodal_at_node (v := id) hx, zero_mul]

namespace Data
variable (D : Data F q t)

theorem multiplier_hull (hm : m < q) (hdt : d+t = peak q m)
    (P : F[X]) (hP : P.natDegree ≤ d)
    (hw : ∀ x, D.w x = P.eval x^(q+1)) (ha : D.a = 1)
    {f : F[X]} (hf : f.natDegree ≤ t)
    (hz : ∀ i ∈ active q m, (P*f).coeff i = 0)
    (hmatch : P.coeff d = 1 ∨ f.coeff t = 0) :
    D.InHull f := by
  have hpf : (P*f).natDegree ≤ peak q m :=
    (natDegree_mul_le.trans (Nat.add_le_add hP hf)).trans hdt.le
  obtain ⟨hd,hc⟩ := active_drop hm hpf hz
  have he : q*q-1-t = d+(q*q-1-peak q m) := by have := peak_lt hm; omega
  apply (D.characterization hf).mpr
  have hW : D.Witness f (P*twisted q (P*f)) := by
    rw [Witness,he]
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add hP hd), ?_, ?_⟩
    · intro x
      rw [eval_mul,twisted_eval D.card D.frob D.power (hpf.trans_lt (peak_lt hm)),hw,
        eval_mul,mul_pow,pow_succ]
      ring
    · rw [coeff_mul_add_eq_of_natDegree_le hP hd, hc, ← hdt, coeff_mul_add_eq_of_natDegree_le hP hf, ha]
      rcases hmatch with h|h
      · rw [h,one_mul,one_mul,one_mul]
      · rw [h,mul_zero,zero_pow D.pos.ne',mul_zero,mul_zero]
  exact ⟨_,hW, fun _ h => (D.unique h).trans (D.unique hW).symm⟩

theorem lower_of_tests {ι : Type*} [Fintype ι] (tests : F[X] →ₗ[F] (ι → F))
    (ht : ∀ f : F[X], f.natDegree ≤ t → tests f = 0 → D.InHull f) :
    t+1 ≤ finrank F D.hull + Fintype.card ι := by
  let V := degreeLT F (t+1)
  let T := tests.comp V.subtype
  have hd : finrank F V = t+1 := by
    rw [(degreeLTEquiv F (t+1)).finrank_eq, finrank_pi, Fintype.card_fin]
  have hR : finrank F (LinearMap.range T) ≤ Fintype.card ι := by
    simpa using Submodule.finrank_le (LinearMap.range T)
  have hle : D.hull ≤ V := by
    intro f hf
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hf.1)
  let : Module.Finite F D.hull := Module.Finite.of_injective
    (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hK : (LinearMap.ker T).map V.subtype ≤ D.hull := by
    rintro _ ⟨f,hf,rfl⟩
    apply ht _ _ (LinearMap.mem_ker.mp hf)
    by_cases he : (f : F[X]) = 0
    · change (f : F[X]).natDegree ≤ t
      simp [he]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt he).mpr (mem_degreeLT.mp f.prop))
  have hK' := Submodule.finrank_mono hK
  rw [← (Submodule.equivMapOfInjective V.subtype V.subtype_injective (LinearMap.ker T)).finrank_eq] at hK'
  have he := T.finrank_range_add_finrank_ker
  omega

end Data
end InfoTheory.PaperProofs.MaximalHermitianHullMds
