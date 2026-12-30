import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexIntegerWeights
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedProgram

/-! A synchronous integer program for all prefix steps. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
variable {n T : ℕ}

def weightedRow (i : Fin n) (j : Fin T) (u : Bool → ℤ) : Expr n T :=
  .zeroCase (.matrix j i) (.const 0) (.zeroCase (others i j)
    (.zeroCase (.output j) (.const (u false)) (.const (u true))) (.const 0))

def initBit (u : Fin n → Fin T → Bool → ℤ) (z : ℤ) (g : Fin n → ℕ)
    (t : ℕ) (i : Fin n) : Expr n T :=
  .zeroCase (.prev i)
    (.zeroCase (.const (if g i = t then 0 else 1))
      (.less (.const z) (.total T fun j => weightedRow i j (u i j))) (.const 0))
    (.const 1)

def initRun (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (u : Fin n → Fin T → Bool → ℤ) (z : ℤ) (g : Fin n → ℕ) : ℕ → Finset (Fin n)
  | 0 => ∅
  | t+1 => univ.filter fun i =>
      (initBit u z g t i).eval pool b univ (initRun pool b u z g t) = 1

theorem init_cost (u : Fin n → Fin T → Bool → ℤ) (z : ℤ) (g : Fin n → ℕ) (L : ℕ) :
    (∑ t : Fin L, ∑ i, ((initBit u z g t.val i).cost + 1)) =
      L*n*(10 + T*(11+8*n)) := by
  simp [initBit,weightedRow,others,Expr.cost]
  ring

theorem weighted_eval (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (E : Finset (Fin n)) (i : Fin n) (j : Fin T) (u : Bool → ℤ) :
    (weightedRow i j u).eval pool b univ E = if j ∈ clean pool E i then u (b j) else 0 := by
  by_cases hi : i ∈ pool j <;> by_cases hd : Disjoint ((pool j).erase i) E <;>
    cases hb : b j <;> simp [weightedRow, Expr.eval, eval_others, clean, hi, hd, hb]

theorem init_correct (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (w : Fin n → Fin T → Bool → ℚ) (τ : ℚ) (g : Fin n → ℕ)
    (u : Fin n → Fin T → Bool → ℤ) (z : ℤ)
    {d : ℕ} (hd : 0 < d) (hu : ∀ i j y, (u i j y : ℚ) = d*w i j y)
    (hz : (z:ℚ) = d*τ) (L : ℕ) :
    initRun pool b u z g L = prefixDecode pool b w g τ L := by
  induction L with
  | zero => rfl
  | succ t ih =>
    rw [initRun,prefixDecode,ih]
    let E := prefixDecode pool b w g τ t
    ext i
    have h : ((∑ j, (weightedRow i j (u i j)).eval pool b univ E : ℤ):ℚ) =
        d*score pool b w E i := by
      simp_rw [weighted_eval]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,Int.cast_sum,score,mul_sum]
      exact sum_congr rfl (fun j _ => hu _ _ _)
    have he : z < (∑ j, (weightedRow i j (u i j)).eval pool b univ E) ↔
        τ < score pool b w E i := by
      rw [← Int.cast_lt (R := ℚ),h,hz,mul_lt_mul_iff_right₀ (by positivity : (0:ℚ) < d)]
    change i ∈ (univ.filter fun k => (initBit u z g t k).eval pool b univ E = 1) ↔
      i ∈ E ∪ (univ.filter fun k => g k = t ∧ τ < score pool b w E k)
    by_cases hi : i ∈ E <;> by_cases ht : g i = t <;>
      simp [initBit, Expr.eval,hi,ht,he]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``init_cost,``init_correct] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
