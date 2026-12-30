import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.OracleBound
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.OracleQuery
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertGadget CertGadget.Enum CertIso
namespace Render

open InfoTheory.Known.Certificates.IndexCodingSingleLetter

def correct (zero : Bool) (f : Output → Bool) :=
  ∀ g, admissible g → ∀ p q k : ℕ,
    ((p:ℝ)/(q+1:ℝ) + 1/(k+1:ℝ) ≤ cost zero g → f (g,p,q,k) = true) ∧
    (cost zero g ≤ (p:ℝ)/(q+1:ℝ) - 1/(k+1:ℝ) → f (g,p,q,k) = false)

def decides (a : Input → Bool) :=
  ∀ g (p q k : ℕ),
    (indexCodingBroadcastRate (inst g) ≤ (p:ℝ)/(q+1:ℝ) - 1/(k+1:ℝ) →
      a (g,p,q,k) = true) ∧
    ((p:ℝ)/(q+1:ℝ) + 1/(k+1:ℝ) ≤ indexCodingBroadcastRate (inst g) →
      a (g,p,q,k) = false)

/-- The index query has the opposite Boolean convention from a capacity
query. For zero numerator there is no call. Otherwise we use exactly the
rendered DAG, numerator and precision specified in the reduction. -/
theorem single_query (zero : Bool) (f : Output → Bool) (hf : Computable f)
    (hc : correct zero f) : Computable (answer f) ∧ decides (answer f) := by
  refine ⟨computable_answer hf,?_⟩
  intro g p q k
  by_cases hp : p = 0
  · subst p
    refine ⟨fun h => ?_,fun _ => rfl⟩
    have hl := one_le_beta (inst g) (Nat.succ_pos _)
    have hm : (0:ℝ) < 1/(k+1:ℝ) := by positivity
    rw [Nat.cast_zero,zero_div] at h
    linarith
  let D := Precision.scale (count g) (k+1)
  have hd : 1 ≤ D := Nat.succ_le_of_lt (by unfold D Precision.scale count; positivity)
  have he : (↑(D-1):ℝ)+1 = D := by rw [Nat.cast_sub hd,Nat.cast_one]; ring
  have ha := hc _ (legal (g,p,q+1)) ((q+1)*(D-1)) (D-1) (D-1)
  rw [he] at ha
  have hb := Precision.transfer (cost_range zero g p (q+1) (Nat.succ_pos _))
    (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos k)
  simp only [Nat.cast_succ] at hb
  simp only [answer,if_neg hp]
  exact ⟨fun h => ha.1 (hb.1 h),fun h => ha.2 (hb.2 h)⟩

end Render

open Lean in
run_cmd do
  for n in #[``Render.correct, ``Render.decides, ``Render.single_query] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
