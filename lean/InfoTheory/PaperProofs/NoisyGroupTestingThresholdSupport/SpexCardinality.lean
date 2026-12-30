import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedProgram
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexRecovery

/-! A final cardinality check always returns a legal support and never
changes a correct answer. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
variable {n T k : ℕ}

def fallback (hk : k ≤ n) := univ.image (Fin.castLE hk)
def repair (hk : k ≤ n) (E : Finset (Fin n)) := if E.card = k then E else fallback hk

theorem repair_card (hk : k ≤ n) (E : Finset (Fin n)) : (repair hk E).card = k := by
  unfold repair
  split
  · assumption
  · rw [fallback,card_image_of_injective _ (Fin.castLE_injective hk),card_univ,Fintype.card_fin]

def sizeExpr (n T : ℕ) : Expr n T := .total n fun i => .prev i

def repairBit (T : ℕ) (hk : k ≤ n) (i : Fin n) : Expr n T :=
  let f := Expr.const (n := n) (T := T) (if i ∈ fallback hk then 1 else 0)
  .zeroCase (.less (sizeExpr n T) (.const k))
    (.zeroCase (.less (.const k) (sizeExpr n T)) (.prev i) f) f

theorem repair_cost (hk : k ≤ n) :
    (∑ i : Fin n, ((repairBit T hk i).cost+1)) = n*(12+4*n) := by
  simp [repairBit,sizeExpr,Expr.cost]
  ring
  simp

theorem repair_eval (hk : k ≤ n) (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (E : Finset (Fin n)) :
    (univ.filter fun i => (repairBit T hk i).eval pool b univ E = 1) = repair hk E := by
  have hs : (sizeExpr n T).eval pool b univ E = E.card := by
    rw [sizeExpr,Expr.eval]
    simp only [Expr.eval,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  ext i
  rcases lt_trichotomy E.card k with h|h|h
  · simp [repairBit,Expr.eval,hs,repair,h,h.ne]
  · simp [repairBit,Expr.eval,hs,repair,h]
  · simp [repairBit,Expr.eval,hs,repair,h,h.ne',not_lt_of_ge h.le]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``repair_card,``repair_cost,``repair_eval] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
