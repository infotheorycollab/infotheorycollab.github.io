module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Systematic

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Elliptic
open Finset Module Relative
variable {F K E : Type*} [Field F] [Field K] [AddCommGroup E] {n : ℕ} [NeZero n]

def support (Q : E) (P : Pair n → E) : Prop :=
  Function.Injective P ∧ ∀ i, P i ≠ 0 ∧ P i ≠ Q

/-- Li–Wan–Zhang's elliptic-code dimension and subset-sum criterion for
the evaluation divisor P and pole divisor (n-1)O+Q. -/
def SubsetCriterion (Q : E) (AG : (Pair n → E) → Code F (Pair n)) : Prop :=
  ∀ P, support Q P → finrank F (AG P) = n ∧
    ((∀ U : Finset (Pair n), U.card = n → ∑ i ∈ U, P i ≠ Q) → IsMDS (AG P))

/-- Fisher's torsion translation in systematic projective coordinates.
The ambient extension K may be the algebraic closure. -/
def TranslationLift (Q : E) (AG : (Pair n → E) → Code F (Pair n)) (σ : F →+* K) : Prop :=
  ∀ P, support Q P → ∀ A, AG P = systematic A → ∀ R : E, n • R = 0 →
    (∀ i, P (Sum.inl (i+1)) = P (Sum.inl i) + R) →
    (∀ j, P (Sum.inr (j+1)) = P (Sum.inr j) + R) →
    ∃ (T : (Fin n → K) →ₗ[K] (Fin n → K)) (a b : Fin n → K),
      (∀ i, a i ≠ 0) ∧ (∀ j, b j ≠ 0) ∧
      (∀ i, T (Pi.single i 1) = a i • Pi.single (i+1) 1) ∧
      ∀ j, T (fun i => σ (A i j)) = b j • fun i => σ (A i (j+1))

def orbits (φ : Fin n →+ E) (X Y : E) : Pair n → E :=
  Sum.elim (fun i => X + φ i) (fun j => Y + φ j)

/-- φ parametrizes the cyclic subgroup. No optimality or supersingularity
of the ambient curve is needed once the two disjoint cosets exist. -/
theorem elliptic_cosets (H : AddSubgroup E) (Q : E) (hQ : Q ∉ H)
    (φ : Fin n →+ E) (hi : Function.Injective φ) (hk : ∀ i, φ i ∈ H)
    (X Y : E) (hx : X ∈ H) (hy : Y ∈ H) (hx' : X ∉ φ.range) (hy' : Y ∉ φ.range)
    (hxy : X-Y ∉ φ.range) (AG : (Pair n → E) → Code F (Pair n)) (σ : F →+* K)
    (hd : SubsetCriterion Q AG) (ht : TranslationLift Q AG σ) :
    finrank F (AG (orbits φ X Y)) = n ∧ IsMDS (AG (orbits φ X Y)) ∧
    ∃ w : Pair n → F, ∃ hw : ∀ i, w i ≠ 0, ∃ B : Fin n → Fin n → F,
      (AG (orbits φ X Y)).map (mono (Equiv.refl _) w hw).toLinearMap = systematic B ∧
      ∃ γ : F, γ ≠ 0 ∧ Commutes n γ (matrixFn B) := by
  let P := orbits φ X Y
  have hp : ∀ i, P i ∈ H := by
    rintro (i|j)
    · exact H.add_mem hx (hk i)
    · exact H.add_mem hy (hk j)
  have hdis : ∀ i j, X+φ i ≠ Y+φ j := by
    intro i j h
    apply hxy
    exact ⟨j-i,by rw [map_sub]; exact (sub_eq_sub_iff_add_eq_add.mpr (by rw [h,add_comm Y]))⟩
  have hs : support Q P := by
    constructor
    · rintro (i|i) (j|j) he
      · exact congrArg Sum.inl (hi (add_left_cancel (show X+φ i = X+φ j from he)))
      · exact (hdis i j he).elim
      · exact (hdis j i he.symm).elim
      · exact congrArg Sum.inr (hi (add_left_cancel (show Y+φ i = Y+φ j from he)))
    · intro i
      refine ⟨?_,fun e => hQ (e ▸ hp i)⟩
      cases i with
      | inl i =>
        intro he
        exact hx' ⟨-i,by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left (show X+φ i = 0 from he)).symm⟩
      | inr i =>
        intro he
        exact hy' ⟨-i,by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left (show Y+φ i = 0 from he)).symm⟩
  obtain ⟨hd',hc⟩ := hd P hs
  have hm : IsMDS (AG P) := hc (fun U _ he => hQ (he ▸ H.sum_mem (fun i _ => hp i)))
  obtain ⟨A,he⟩ := sys_exists _ hd' hm
  have hφ : n • φ 1 = 0 := by
    have hh : n • (1 : Fin n) = 0 := by simpa using (card_nsmul_eq_zero : Fintype.card (Fin n) • (1 : Fin n) = 0)
    rw [← map_nsmul,hh,map_zero]
  obtain ⟨T,a,b,ha,hb,hl,hr⟩ := ht P hs A he (φ 1) hφ
    (by simp [P,orbits,map_add,add_assoc]) (by simp [P,orbits,map_add,add_assoc])
  obtain ⟨_,r,s,hr',hs',γ,hγ,hg⟩ := two_cosets H Q hQ P hp (AG P) hd' hc A
    (by rw [he];exact sys_mem A) σ T a b ha hb hl hr
  obtain ⟨w,hw,B,ew,hB⟩ := scaled_commuting A r s hr' hs' γ hg
  exact ⟨hd',hm,w,hw,B,by change (AG P).map _ = _;rw [he];exact ew,γ,hγ,hB⟩

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Elliptic
