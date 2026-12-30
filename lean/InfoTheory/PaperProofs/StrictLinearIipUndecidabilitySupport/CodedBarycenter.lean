import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.MarkedGrid

/-! A uniform integer numerator table for the relative-interior witness. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Problems.LinearInformationInequalityDecidability

def hitsMask (n a b : ℕ) : Bool :=
  (List.range n).any fun i => a.testBit i && b.testBit i

theorem hitsMask_iff (n a b : ℕ) :
    hitsMask n a b = true ↔ ¬Disjoint (maskSubset n a) (maskSubset n b) := by
  simp only [hitsMask, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Finset.not_disjoint_iff, maskSubset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, ha, hb⟩
    exact ⟨⟨i, hi⟩, ha, hb⟩
  · rintro ⟨i, ha, hb⟩
    exact ⟨i, i.isLt, ha, hb⟩

private theorem prim_testBit : Primrec₂ Nat.testBit :=
  (Primrec.eq.decide.comp (Primrec.nat_mod.comp
    (Primrec.nat_div.comp Primrec.fst (prim_pow2.comp Primrec.snd))
    (Primrec.const 2)) (Primrec.const 1)).to₂.of_eq fun _ _ =>
      Nat.testBit_eq_decide_div_mod_eq.symm

def baryNum (n m : ℕ) : ℕ :=
  ((List.range (2 ^ n)).map fun u => if hitsMask n u m then 1 else 0).sum

theorem prim_baryNum : Primrec₂ baryNum := by
  let A := (ℕ × ℕ) × ℕ
  have hn : Primrec (fun x : A => x.1.1) := Primrec.fst.comp Primrec.fst
  have hm : Primrec (fun x : A => x.1.2) := Primrec.snd.comp Primrec.fst
  have hh : Primrec (fun x : A => hitsMask x.1.1 x.2 x.1.2) :=
    Primrec.list_any (Primrec.list_range.comp hn)
      (Primrec.and.comp (prim_testBit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (prim_testBit.comp (hm.comp Primrec.fst) Primrec.snd)).to₂
  exact (Primrec.list_sum (Primrec.list_map
    (Primrec.list_range.comp (prim_pow2.comp Primrec.fst))
    (Primrec.ite (Primrec.eq.comp hh (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)).to₂)).to₂

theorem baryNum_spec (n m : ℕ) :
    entropyBarycenter n (maskSubset n m) =
      (entropySliceDimension n : ℝ)⁻¹ * (baryNum n m : ℝ) := by
  have he : (List.finRange (2 ^ n)).map Fin.val = List.range (2 ^ n) := by
    apply List.ext_getElem <;> simp
  rw [baryNum, ← he, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn,
    Nat.cast_sum, Finset.mul_sum]
  let e : Fin (2 ^ n) ≃ Finset (Fin n) := Equiv.ofBijective _
    (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective n)
  change (∑ U : Finset (Fin n), (if U = ∅ then 0 else (entropySliceDimension n : ℝ)⁻¹) *
      fairBitRay U (maskSubset n m)) = _
  rw [← e.sum_comp (fun U => (if U = ∅ then 0 else (entropySliceDimension n : ℝ)⁻¹) *
      fairBitRay U (maskSubset n m))]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if maskSubset n i.val = ∅ then 0 else (entropySliceDimension n : ℝ)⁻¹) *
    fairBitRay (maskSubset n i.val) (maskSubset n m) = _
  by_cases hu : maskSubset n i.val = ∅
  · simp [Function.comp_apply, fairBitRay, hitsMask_iff, hu]
  · by_cases hd : Disjoint (maskSubset n i.val) (maskSubset n m) <;>
      simp [Function.comp_apply, fairBitRay, hitsMask_iff, hu, hd]

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.prim_baryNum,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.baryNum_spec] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
