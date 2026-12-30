import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RadialGrid
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.NetDistance
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability Finset Metric
namespace Radial
variable {n : ℕ} {B : ℝ}
open InfoTheory.Problems.LinearInformationInequalityDecidability
abbrev Point := RationalEntropyCode

abbrev Request := ℕ × ℕ × ℕ × ℕ

def HCG : Prop :=
  ∃ out : Request → List Point, Computable out ∧ ∀ a p q k,
    let F := codePoint a '' {v | v ∈ out (a,p,q,k)}
    F.Nonempty ∧ hausdorffDist (truncation (a+1) ((p:ℝ)/(q+1:ℝ))) F ≤ 1/(k+1:ℝ)

lemma mask (a : ℕ) (v : Point) (m : Fin (2^(a+1))) :
    codePoint a v (maskSubset (a+1) m.val) =
      ((v.1.atMask m.val).value : ℝ) / (v.2+1 : ℕ) := by
  let e : Fin (2 ^ (a+1)) ≃ Finset (Fin (a+1)) :=
    Equiv.ofBijective _ (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective _)
  change ((v.2 + 1 : ℕ) : ℝ)⁻¹ * ((IneqCode.coefficients (a, v.1.2)
      (e.symm (e m))) : ℝ) = _
  rw [e.symm_apply_apply, div_eq_inv_mul]
  rfl

def stretch (a m j : ℕ) (v : Point) : Point :=
  (IneqCode.table a (fun i => SignedCode.scale j (v.1.atMask i)),m*(v.2+1)-1)

lemma decode {a m j : ℕ} (hm : 0 < m) (v : Point) :
    codePoint a (stretch a m j v) = ((j:ℝ)/m) • codePoint a v := by
  funext S
  obtain ⟨i,rfl⟩ := (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective
    (a+1)).2 S
  rw [mask a _ i,Pi.smul_apply,smul_eq_mul,mask a _ i]
  have he : m*(v.2+1)-1+1 = m*(v.2+1) := Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos hm (Nat.succ_pos _)))
  simp only [stretch,IneqCode.atMask_table _ i.isLt,SignedCode.value_scale,he,
    Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  ring

def render (a m p : ℕ) (xs : List Point) :=
  xs.flatMap fun v => (List.range (p+1)).map fun j => stretch a m j v

lemma rendered (a m p : ℕ) (hm : 0 < m) (xs : List Point) :
    codePoint a '' {v | v ∈ render a m p xs} =
      grid m p (codePoint a '' {v | v ∈ xs}) := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact ⟨_,⟨u,hu,rfl⟩,j,Nat.le_of_lt_succ (List.mem_range.mp hj),decode hm _⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,j,hj,rfl⟩
    refine ⟨stretch a m j v,?_,decode hm v⟩
    exact List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr
      ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩⟩

end Radial

open Lean in
run_cmd do
  for n in #[``Radial.mask, ``Radial.decode, ``Radial.rendered] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
