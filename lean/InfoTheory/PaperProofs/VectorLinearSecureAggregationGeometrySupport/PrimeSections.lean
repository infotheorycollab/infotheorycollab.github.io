import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Classification

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ThreeUsers
open VLSAInstance
open scoped BigOperators Matrix IntermediateField
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    {I : VLSAInstance F 1 1 3} {a : F} {h0 : a ≠ 0} {h1 : a ≠ 1}

def primeWitness (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (I : VLSAInstance F 1 1 3)
    (L : ℕ) : Prop :=
  ∃ s : DetSection I L, (∀ u v, s.toFun (u+v) = s.toFun u+s.toFun v) ∧
    (∀ c : ZMod p, ∀ u, s.toFun (c • u) = c • s.toFun u) ∧
    ∀ k, s.coordEntropyVec k ≤ 1/2

lemma push_additive (e : Scaling (instK3 a h0 h1) I) {L : ℕ}
    (s : DetSection (instK3 a h0 h1) L) (hs : ∀ u v, s.toFun (u+v) = s.toFun u+s.toFun v)
    (he : ∀ k, s.coordEntropyVec k ≤ 1/2) : primeWitness p I L := by
  have hadd (u v) : (e.send s).toFun (u+v) = (e.send s).toFun u+(e.send s).toFun v := by
    ext i j; simp [Scaling.send,hs,mul_add]
  refine ⟨e.send s,hadd,?_,by rw [e.entropy];exact he⟩
  intro c u
  have h := (AddMonoidHom.mk' (e.send s).toFun hadd).map_nsmul c.val u
  rw [← ZMod.natCast_zmod_val c,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
  exact h

theorem prime_sections (e : Scaling (instK3 a h0 h1) I) (ha : a ∉ (⊥ : Subfield F)) :
    primeWitness p I 2 ∧
      (Even (Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) ({a} : Set F))) →
        primeWitness p I 1) := by
  obtain ⟨s,hs,he⟩ := frobenius_section a h0 h1 p ha
  refine ⟨push_additive e s hs he,fun hh => ?_⟩
  let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ZMod p) a)
  have hd : Even pb.dim := by rw [← pb.finrank];exact hh
  obtain ⟨s',ha',_,he'⟩ := even_section a h0 h1 pb rfl hd
  exact push_additive e s' ha' he'
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ThreeUsers
