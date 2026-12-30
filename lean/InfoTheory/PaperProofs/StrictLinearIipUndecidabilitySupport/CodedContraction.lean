import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.CodedBarycenter
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.SliceContraction
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.EffectiveHausdorff

/-! The inward contraction as a primitive recursive map of rational tables. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open InfoTheory.Problems.LinearInformationInequalityDecidability

def correctedEntry (a : ℕ) (v : RationalEntropyCode) (m : ℕ) : SignedCode :=
  if m = 0 then (0, 0) else if m = 2 ^ (a + 1) - 1 then (v.2 + 1, 0)
  else v.1.atMask m

def contractCode (a L : ℕ) (v : RationalEntropyCode) : RationalEntropyCode :=
  let d := entropySliceDimension (a+1)
  let D := v.2 + 1
  (IneqCode.table a (fun m =>
    (SignedCode.scale (L * d) (correctedEntry a v m)).add (D * baryNum (a+1) m, 0)),
    (L+1) * d * D - 1)

theorem prim_contractCode :
    Primrec₂ (fun (p : ℕ × ℕ) v => contractCode p.1 p.2 v) := by
  let A := (ℕ × ℕ) × RationalEntropyCode
  have ha : Primrec (fun p : A => p.1.1) := Primrec.fst.comp Primrec.fst
  have hL : Primrec (fun p : A => p.1.2) := Primrec.snd.comp Primrec.fst
  have hd : Primrec (fun p : A => entropySliceDimension (p.1.1+1)) :=
    Primrec.nat_sub.comp (prim_pow2.comp (Primrec.succ.comp ha)) (Primrec.const 1)
  have hD : Primrec (fun p : A => p.2.2+1) := Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  have hc : Primrec₂ (fun (p : A) m => correctedEntry p.1.1 p.2 m) :=
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const (0, 0))
      (Primrec.ite (Primrec.eq.comp Primrec.snd (hd.comp Primrec.fst))
        ((hD.comp Primrec.fst).pair (Primrec.const 0))
        (IneqCode.prim_atMask.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          Primrec.snd))).to₂
  have hN := prim_baryNum.comp ((Primrec.succ.comp ha).comp Primrec.fst) Primrec.snd
  change Primrec (fun x : A => contractCode x.1.1 x.1.2 x.2)
  unfold contractCode
  refine Primrec.pair (IneqCode.prim_table (α := A) ha ?_)
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.succ.comp hL) hd) hD) (Primrec.const 1))
  exact (SignedCode.prim_add.comp
    (SignedCode.prim_scale.comp ((Primrec.nat_mul.comp hL hd).comp Primrec.fst) hc)
    ((Primrec.nat_mul.comp (hD.comp Primrec.fst) hN).pair (Primrec.const 0))).to₂

private theorem correctedEntry_spec (a : ℕ) (v : RationalEntropyCode) (m : Fin (2 ^ (a+1))) :
    fixEndpoints (codePoint a v) (maskSubset (a+1) m.val) =
      ((v.2 + 1 : ℕ) : ℝ)⁻¹ * (correctedEntry a v m.val).value := by
  let e : Fin (2 ^ (a+1)) ≃ Finset (Fin (a+1)) :=
    Equiv.ofBijective _ (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective _)
  have ht : 1 < 2 ^ (a+1) := Nat.one_lt_two_pow (Nat.succ_ne_zero _)
  have hempty : maskSubset (a+1) m.val = ∅ ↔ m.val = 0 := by
    have he : e ⟨0, by omega⟩ = ∅ := by
      change maskSubset (a+1) 0 = ∅
      ext; simp [maskSubset]
    change e m = ∅ ↔ _
    rw [← he, e.injective.eq_iff, Fin.ext_iff]
  have hfull : maskSubset (a+1) m.val = Finset.univ ↔ m.val = 2 ^ (a+1)-1 := by
    have he : e ⟨2 ^ (a+1)-1, by omega⟩ = Finset.univ := maskSubset_top _
    change e m = Finset.univ ↔ _
    rw [← he, e.injective.eq_iff, Fin.ext_iff]
  have hD : (0 : ℝ) < (v.2+1 : ℕ) := by positivity
  simp only [fixEndpoints, hempty, hfull, correctedEntry]
  split_ifs
  · simp [SignedCode.value]
  · simp only [SignedCode.value, Nat.cast_zero, sub_zero, Int.cast_natCast, inv_mul_cancel₀ hD.ne']
  · change ((v.2 + 1 : ℕ) : ℝ)⁻¹ * ((IneqCode.coefficients (a, v.1.2)
      (e.symm (e m))) : ℝ) = _
    rw [e.symm_apply_apply]
    rfl

theorem contractCode_spec (a L : ℕ) (v : RationalEntropyCode) :
    codePoint a (contractCode a L v) = contractPoint L (codePoint a v) := by
  let e : Fin (2 ^ (a+1)) ≃ Finset (Fin (a+1)) :=
    Equiv.ofBijective _ (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective _)
  let d := entropySliceDimension (a+1)
  let D := v.2 + 1
  have hd : 0 < d := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero _))
  have hD : 0 < D := Nat.succ_pos _
  have hs : (L+1)*d*D-1+1 = (L+1)*d*D := Nat.sub_add_cancel (show 0 < (L+1)*d*D from by positivity)
  ext S
  obtain ⟨m, rfl⟩ := e.surjective S
  change ((((L+1)*d*D-1+1 : ℕ) : ℝ)⁻¹) *
    ((contractCode a L v).1.coefficients (e.symm (e m)) : ℝ) =
    contractPoint L (codePoint a v) (maskSubset (a+1) m.val)
  rw [hs, e.symm_apply_apply]
  simp only [IneqCode.coefficients, contractCode, IneqCode.atMask_table _ m.isLt,
    SignedCode.value_add, SignedCode.value_scale, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    contractPoint, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    correctedEntry_spec, baryNum_spec]
  simp only [SignedCode.value, Nat.cast_zero, sub_zero, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, d, D]
  have hd' : (0 : ℝ) < entropySliceDimension (a+1) := by exact_mod_cast hd
  push_cast
  field_simp

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.prim_contractCode,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.contractCode_spec] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
