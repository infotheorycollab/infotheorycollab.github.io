import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RadialCode
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability Finset Metric
namespace Radial
variable {n : ℕ} {B : ℝ}

open InfoTheory.Problems.LinearInformationInequalityDecidability
def budget (v : Point) := (v.1.atMask (2^v.1.arity-1)).1

lemma prim_budget : Primrec budget :=
  Primrec.fst.comp (IneqCode.prim_atMask.comp Primrec.fst
    (Primrec.nat_sub.comp (prim_pow2.comp (IneqCode.prim_arity.comp Primrec.fst)) (Primrec.const 1)))

lemma cap_test (v : Point) :
    AMEM v ↔ codePoint v.1.1 v ∈ truncation v.1.arity (budget v) := by
  refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
  let i : Fin (2 ^ v.1.arity) := ⟨2^v.1.arity-1,Nat.sub_lt (by positivity) (by decide)⟩
  have he : maskSubset v.1.arity i.val = univ := maskSubset_top _
  rw [← he,mask _ v i]
  unfold budget
  rw [div_le_iff₀ (by positivity)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (by simp))
  simp [SignedCode.value,i]

def probes (out : Request → List Point) (v : Point) (k : ℕ) :=
  out (v.1.1,budget v,0,k+1)

def passed (out : Request → List Point) (v : Point) (k : ℕ) :=
  Cutoff.covers v.1.1 k [v] (probes out v k)

set_option maxHeartbeats 1600000 in
lemma computable_test {out : Request → List Point} (ho : Computable out) :
    Computable₂ (passed out) := by
  let X := (ℕ × ℕ) × Point × List Point
  have h : Primrec (fun x : X => Cutoff.covers x.1.1 x.1.2 [x.2.1] x.2.2) :=
    Cutoff.prim_covers (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
      (Primrec.snd.comp Primrec.snd)
  have ha : Computable (fun x : Point × ℕ => x.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hc := h.to_comp.comp ((ha.pair Computable.snd).pair (Computable.fst.pair
    (ho.comp (ha.pair ((prim_budget.to_comp.comp Computable.fst).pair
      ((Computable.const 0).pair (Computable.succ.comp Computable.snd)))))))
  apply Computable₂.mk
  exact hc.of_eq (fun x => rfl)

lemma passed_iff (out : Request → List Point) (v : Point) (k : ℕ) :
    passed out v k = true ↔ ∃ y ∈ codePoint v.1.1 '' {x | x ∈ probes out v k},
      dist (codePoint v.1.1 v) y < 1/((k+1:ℕ):ℝ) := by
  simp [passed,Cutoff.covers_iff]

end Radial

open Lean in
run_cmd do
  for n in #[``Radial.prim_budget, ``Radial.cap_test, ``Radial.computable_test, ``Radial.passed_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
