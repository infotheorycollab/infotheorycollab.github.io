module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Exact
public import Mathlib.FieldTheory.Finiteness

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Data
open Finset Polynomial Module
variable {F : Type*} [Field F] [Fintype F] {q t u s : ℕ} (D : Data F q t) (E : Data F q u)

instance finiteHull : Module.Finite F D.hull := by
  have hle : D.hull ≤ degreeLT F (t+1) := by
    intro f hf
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hf.1)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

theorem dual_transfer (ht : s+t+u = q*q-1)
    (Z : F[X]) (hZ : Z.Monic) (hd : Z.natDegree = s)
    (ha : D.a = 1) (hb : E.a = 1)
    (hw : ∀ x, E.w x * D.w x = Z.eval x ^ (q+1))
    (hz : ∀ x, Z.eval x = 0 → E.w x = 0)
    (hdiv : ∀ f, Z ∣ D.phi f) :
    finrank F D.hull ≤ finrank F E.hull := by
  classical
  have transfer : ∀ f : D.hull, ∃ g : E.hull, D.phi f.val = Z*g.val := by
    intro f
    have hf : D.InHull f.val := f.prop
    obtain ⟨g,hg⟩ := hdiv f.val
    obtain ⟨hd',hc⟩ := (D.hull_iff hf.1).mp hf
    have hgu : g.natDegree ≤ u := by
      by_cases h0 : g = 0
      · simp [h0]
      rw [hg, natDegree_mul hZ.ne_zero h0, hd] at hd'
      omega
    have hg' : E.InHull g := by
      apply (E.characterization hgu).mpr
      have hW : E.Witness g (Z*f.val) := by
        rw [Witness,show q*q-1-u = s+t by omega]
        refine ⟨natDegree_mul_le.trans (Nat.add_le_add hd.le hf.1), ?_, ?_⟩
        · intro x
          rw [eval_mul]
          by_cases hx : Z.eval x = 0
          · rw [hz x hx,hx,zero_mul,zero_mul]
          have he := D.phi_eval f.val x
          rw [hg,eval_mul] at he
          have hpow : (f.val.eval x ^ q)^q = f.val.eval x := by
            rw [← pow_mul, ← D.card, FiniteField.pow_card]
          apply mul_left_cancel₀ (pow_ne_zero q hx)
          rw [← mul_assoc, ← pow_succ, ← hw, mul_left_comm (Z.eval x^q),
            ← mul_pow, he, mul_pow, D.fixed, hpow, mul_assoc]
        · rw [hg, show q*q-1-t = s+u by omega, coeff_mul_add_eq_of_natDegree_le hd.le hgu,
            ← hd,coeff_natDegree,hZ.leadingCoeff,one_mul,ha,one_mul] at hc
          rw [coeff_mul_add_eq_of_natDegree_le hd.le hf.1,hb,hc,← pow_mul,← D.card,
            FiniteField.pow_card, ← hd, coeff_natDegree, hZ.leadingCoeff]
      exact ⟨_, hW, fun _ h => (E.unique h).trans (E.unique hW).symm⟩
    exact ⟨⟨g,hg'⟩,hg⟩
  choose G hG using transfer
  have hi : Function.Injective G := by
    intro f g he
    apply Subtype.ext
    apply D.phi_inj f.prop.1 g.prop.1
    rw [hG,hG,he]
  have : Finite D.hull := Module.finite_of_finite F
  have : Finite E.hull := Module.finite_of_finite F
  let := Fintype.ofFinite D.hull
  let := Fintype.ofFinite E.hull
  have h := Fintype.card_le_of_injective G hi
  rw [Module.card_eq_pow_finrank (K := F) (V := D.hull), Module.card_eq_pow_finrank (K := F) (V := E.hull)] at h
  exact (Nat.pow_le_pow_iff_right (Fintype.one_lt_card (α := F))).mp h

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Data
