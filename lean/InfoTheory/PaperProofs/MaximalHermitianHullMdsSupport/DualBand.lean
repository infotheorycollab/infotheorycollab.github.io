module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Inverse
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Polynomial Module Finset
variable {F : Type*} [Field F] [Fintype F] {q t m b s u : ℕ}
variable {p r : ℕ} [Fact p.Prime] [CharP F p]

theorem inverse_multiplier (hc : Fintype.card F = p^r*p^r)
    (hm : 1 ≤ m) (hm' : m ≤ p^r/2)
    (he : t+1 = m*p^r+b) (hs : s+t+u = p^r*p^r-1)
    (P : F[X]) (hP : P.Monic) (hd : P.natDegree = m+b-1+s)
    (S : Finset F) (hv : ∀ x, P.eval x ≠ 0 ↔ x ∈ S) (hS : S.card = t+u+1) :
    ∃ E : Data F (p^r) t, E.Realized ∧ E.length = p^r*p^r+1-s ∧
      t+1+1 ≤ finrank F E.hull + m*m + 2*b + s ∧ E.a = 1 ∧
      (S = univ → ∀ x, E.w x = (P.eval x)⁻¹^(p^r+1)) := by
  classical
  let D := ofGRS p r hc S (fun x => P.eval x) 1 hv (show u < S.card by omega)
  have ha : D.a = 1 := one_pow _
  have hsq := Nat.mul_pos (show 0 < p^r by omega) (show 0 < p^r by omega)
  have hmq : m*p^r ≤ p^r*p^r := Nat.mul_le_mul_right _ (by omega)
  have hdt : m+b-1+s+u = peak (p^r) (p^r-m) := by
    unfold peak
    rw [Nat.sub_mul]
    omega
  have hlow := D.multiplier_lower (by omega) hdt P hP hd (fun _ => rfl) ha
  obtain ⟨E,hE,hSE,haE,hDE,hw⟩ := D.dual_exists (show u+t+1 = D.S.card by
    change u+t+1 = S.card; omega) ha (fun x => P.eval x) (fun _ => rfl)
  refine ⟨E,hE,?_,?_,haE,hw⟩
  · rw [Data.length,hSE,haE]
    simp only [one_ne_zero,↓reduceIte]
    change S.card+1 = _
    omega
  · have hsub : p^r-m+m = p^r := by omega
    have he' : (p^r-m)*(p^r-m) + 2*(m*p^r) = p^r*p^r + m*m := by
      have h1 := congrArg (· * (p^r-m)) hsub
      have h2 := congrArg (· * p^r) hsub
      have h3 := congrArg (m * ·) hsub
      linarith only [h1,h2,h3]
    omega

theorem inverse_lower (hc : Fintype.card F = p^r*p^r) (_hq : 3 ≤ p^r)
    (hm : 1 ≤ m) (hm' : m ≤ p^r/2)
    (he : t+1 = m*p^r+b) (hs : s+t+1 ≤ p^r*p^r)
    (hex : s = 0 → m+b-1 ≠ 1) :
    Attains F (p^r) t (p^r*p^r+1-s) (t+1+1-(m*m+2*b+s)) := by
  classical
  obtain ⟨A,_,hA⟩ := Finset.exists_subset_card_eq
    (show s ≤ (univ : Finset F).card by rw [card_univ,hc]; omega)
  obtain ⟨P,hP,hd,hz⟩ := prescribe A (show A.card ≤ m+b-1+s by omega)
    (by rw [hA]; intro h; specialize hex h; omega)
  let S := univ \ A
  have hS : S.card = p^r*p^r-s := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hc, hA]
  have hv : ∀ x, P.eval x ≠ 0 ↔ x ∈ S := by simp [S,hz]
  let u := p^r*p^r-1-s-t
  obtain ⟨E,hE,hlen,hbound,_⟩ := inverse_multiplier hc hm hm' he
    (show s+t+u = p^r*p^r-1 by unfold u; omega) P hP hd S hv (by unfold u; omega)
  exact ⟨E,hE,hlen,by omega⟩

theorem inverse_explicit (hc : Fintype.card F = p^r*p^r) (hq : 7 ≤ p^r)
    (hm : 3 ≤ m) (hm' : m ≤ p^r/2)
    (P : F[X]) (hp : P.Monic) (hi : Irreducible P) (hd : P.natDegree = m-1) :
    ∃ E : Data F (p^r) (m*p^r-1), E.Realized ∧ E.length = p^r*p^r+1 ∧
      m*p^r+1 ≤ finrank F E.hull + m*m ∧ E.a = 1 ∧
      ∀ x, E.w x = ((P.map (iterateFrobenius F p r)).eval x)⁻¹^(p^r+1) := by
  let σ := iterateFrobenius F p r
  have hv : ∀ x, (P.map σ).eval x ≠ 0 ↔ x ∈ (univ : Finset F) := by
    intro x
    obtain ⟨y,rfl⟩ := Finite.injective_iff_surjective.mp σ.injective x
    rw [eval_map_apply]
    have hn : P.eval y ≠ 0 := hi.not_isRoot_of_natDegree_ne_one (by omega)
    simp [hn]
  have hm1 := Nat.mul_le_mul_right (p^r) (show m ≤ p^r by omega)
  have hm2 := Nat.mul_le_mul_right (p^r) (show 1 ≤ m by omega)
  rw [one_mul] at hm2
  let u := p^r*p^r-m*p^r
  obtain ⟨E,hE,hlen,hb,ha,hw⟩ :=
    inverse_multiplier hc (by omega : 1 ≤ m) hm'
      (show m*p^r-1+1 = m*p^r+0 by omega)
      (show 0+(m*p^r-1)+u = p^r*p^r-1 by unfold u; omega)
      (P.map σ) (hp.map σ) (by rw [natDegree_map,hd]; omega) univ hv
      (by rw [card_univ,hc]; unfold u; omega)
  exact ⟨E,hE,hlen,by omega,ha,hw rfl⟩

end InfoTheory.PaperProofs.MaximalHermitianHullMds
