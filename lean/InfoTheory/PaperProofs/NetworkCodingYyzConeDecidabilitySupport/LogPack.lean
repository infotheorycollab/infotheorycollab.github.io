import Mathlib.Analysis.SpecialFunctions.Log.Base
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CodeAt
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Scaling
variable {V K : ℕ} {N : MultiSourceDAG V K}
namespace Code
variable (C : Code N) {k M t : ℕ}

lemma source_fit {R : ℝ} (i : Fin K)
    (h : t*R ≤ k * logb 2 (Fintype.card (C.A i))) :
    Cert.size t R ≤ Fintype.card (C.A i) ^ k := by
  have ha : 0 < (Fintype.card (C.A i):ℝ) := by positivity
  rw [← logb_pow,le_logb_iff_rpow_le (by norm_num) (pow_pos ha _)] at h
  apply max_le (Nat.one_le_iff_ne_zero.mpr (by positivity))
  exact Nat.floor_le_of_le (by push_cast; exact h)

lemma edge_fit (h : k * logb 2 C.b ≤ t) : C.b ^ k ≤ 2^t := by
  have ha : 0 < (C.b:ℝ) := by exact_mod_cast C.pos
  rw [← logb_pow,logb_le_iff_le_rpow (by norm_num) (pow_pos ha _),Real.rpow_natCast] at h
  exact_mod_cast h

theorem fit {R ε : ℝ} (hm : ∀ i, t*R ≤ k * logb 2 (Fintype.card (C.A i)))
    (hb : k * logb 2 C.b ≤ t) (hp : k * C.probability ≤ ε) : Cert.CodeAt N R ε t :=
  C.block_code (fun i => C.source_fit i (hm i)) (C.edge_fit hb) hp

end Code
end Scaling

open Lean in
run_cmd do
  for n in #[``Scaling.Code.source_fit, ``Scaling.Code.edge_fit, ``Scaling.Code.fit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
