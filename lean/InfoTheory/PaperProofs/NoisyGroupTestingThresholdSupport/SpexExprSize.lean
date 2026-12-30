import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedProgram

/-! Cost including a unary charge for all integer literals. Each
intermediate result and partial sum fits within the same bound. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.Expr

open Finset
variable {n T : ℕ}

def volume : Expr n T → ℕ
  | .const z => 1+z.natAbs
  | .less x y => 1+x.volume+y.volume
  | .zeroCase x y z => 1+x.volume+y.volume+z.volume
  | .total k f => 1+k+∑ i, (f i).volume
  | _ => 1

theorem cost_le (a : Expr n T) : a.cost ≤ a.volume := by
  induction a with
  | total k f ih =>
    rw [cost,volume]
    exact Nat.add_le_add_left (sum_le_sum (fun i _ => ih i)) _
  | zeroCase x y z ih jh kh => rw [cost,volume]; omega
  | less x y ih jh => rw [cost,volume]; omega
  | _ => simp [cost,volume]

theorem eval_le (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (active E : Finset (Fin n)) (a : Expr n T) :
    (a.eval pool b active E).natAbs ≤ a.volume := by
  induction a with
  | total k f ih =>
    rw [eval,volume]
    refine le_trans ?_ (Nat.le_add_left _ _)
    have h := abs_sum_le_sum_abs (fun i => (f i).eval pool b active E) univ
    exact le_trans (by rw [← Nat.cast_le (α := ℤ)]; simpa only [Nat.cast_sum,Int.natCast_natAbs] using h : (∑ i, (f i).eval pool b active E).natAbs ≤
      ∑ i, ((f i).eval pool b active E).natAbs) (sum_le_sum (fun i _ => ih i))
  | zeroCase x y z ih jh kh => rw [eval,volume]; split <;> omega
  | const z => simp [eval,volume]
  | _ => simp only [eval,volume]; split <;> simp <;> omega

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.Expr

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.Expr in
run_cmd do
  for result in [``cost_le,``eval_le] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
