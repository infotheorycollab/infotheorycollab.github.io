import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedUpdate

/-!
# Integer computation of the signed cleanup round

Each expression is evaluated on four read-only bit arrays (the matrix,
displayed bits, active mask, previous estimate). Tabulating one output bit
per item makes a separate next array. Sums carry a charge for every
addition and every subexpression. Even unselected branches are charged.
-/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

variable {n T : ℕ}

inductive Expr (n T : ℕ) where
  | const (z : ℤ)
  | matrix (j : Fin T) (k : Fin n)
  | output (j : Fin T)
  | mutableBit (k : Fin n)
  | prev (k : Fin n)
  | less (a b : Expr n T)
  | zeroCase (a b c : Expr n T)
  | total (k : ℕ) (f : Fin k → Expr n T)

def Expr.eval (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (active E : Finset (Fin n)) : Expr n T → ℤ
  | .const z => z
  | .matrix j k => if k ∈ pool j then 1 else 0
  | .output j => if b j then 1 else 0
  | .mutableBit k => if k ∈ active then 1 else 0
  | .prev k => if k ∈ E then 1 else 0
  | .less x y => if x.eval pool b active E < y.eval pool b active E then 1 else 0
  | .zeroCase x y z => if x.eval pool b active E = 0 then y.eval pool b active E
                       else z.eval pool b active E
  | .total _ f => ∑ i, (f i).eval pool b active E

def Expr.cost : Expr n T → ℕ
  | .less x y => 1 + x.cost + y.cost
  | .zeroCase x y z => 1 + x.cost + y.cost + z.cost
  | .total k f => 1 + k + ∑ i, (f i).cost
  | _ => 1

def others (i : Fin n) (j : Fin T) : Expr n T :=
  .total n fun k => .zeroCase (.matrix j k) (.const 0)
    (.zeroCase (.const (if k = i then 0 else 1)) (.const 0) (.prev k))

def rowValue (i : Fin n) (j : Fin T) (d : ℕ) : Expr n T :=
  .zeroCase (.matrix j i) (.const 0) (.zeroCase (others i j)
    (.zeroCase (.output j) (.const (-(d:ℤ))) (.const d)) (.const 0))

def roundBit (T D : ℕ) (c : ℚ) (i : Fin n) : Expr n T :=
  .zeroCase (.mutableBit i) (.prev i)
    (.less (.const (c.num * D)) (.total T fun j => rowValue i j c.den))

def runRound (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (active : Finset (Fin n)) (D : ℕ) (c : ℚ) (E : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => (roundBit T D c i).eval pool b active E = 1

theorem round_cost (D : ℕ) (c : ℚ) (i : Fin n) :
    (roundBit T D c i).cost = 6 + T * (11+8*n) := by
  simp [roundBit, rowValue, others, Expr.cost]
  ring

theorem run_cost (r D : ℕ) (c : ℚ) :
    (∑ _step : Fin r, ∑ i : Fin n, ((roundBit T D c i).cost + 1)) =
      r*n*(7 + T*(11+8*n)) := by
  simp [round_cost]
  ring

theorem eval_others (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (active E : Finset (Fin n)) (i : Fin n) (j : Fin T) :
    (others i j).eval pool b active E = 0 ↔ Disjoint ((pool j).erase i) E := by
  have he : (others i j).eval pool b active E = (((pool j).erase i ∩ E).card:ℤ) := by
    calc
      _ = ∑ k : Fin n, if k ∈ (pool j).erase i ∩ E then (1:ℤ) else 0 := by
        rw [others, Expr.eval]
        apply sum_congr rfl
        intro k _
        by_cases hi : k = i <;> by_cases hp : k ∈ pool j <;> by_cases hk : k ∈ E <;>
          simp [Expr.eval, mem_erase, hi, hp, hk]
      _ = _ := by rw [← sum_filter, filter_mem_eq_inter, univ_inter]; simp
  rw [he]
  simp [Finset.disjoint_iff_inter_eq_empty]

theorem eval_rowValue (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (active E : Finset (Fin n)) (i : Fin n) (j : Fin T) (d : ℕ) :
    (rowValue i j d).eval pool b active E =
      if j ∈ clean pool E i then (if b j then (1:ℤ) else -1) * d else 0 := by
  by_cases hi : i ∈ pool j <;> by_cases hd : Disjoint ((pool j).erase i) E <;>
    cases hb : b j <;> simp [rowValue, Expr.eval, eval_others, clean, hi, hd, hb]

private theorem cutoff (d : ℤ) (D : ℕ) (c : ℚ) :
    c.num * D < d * c.den ↔ c * D < (d:ℚ) := by
  have h : (0:ℚ) < c.den := by exact_mod_cast c.den_pos
  have hc : (c.num:ℚ)*D < (d:ℚ)*c.den ↔ c * D < (d:ℚ) := by
    rw [← div_lt_iff₀ h, mul_div_right_comm, Rat.num_div_den]
  exact_mod_cast hc

theorem runRound_eq (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (active : Finset (Fin n)) (D : ℕ) (c : ℚ) :
    runRound pool b active D c = update pool b active D c := by
  funext E
  ext i
  have he : (∑ j, (rowValue i j c.den).eval pool b active E) =
      signedCount pool b E i * c.den := by
    simp_rw [eval_rowValue]
    rw [← sum_filter]
    simp [signedCount, sum_mul]
  by_cases hi : i ∈ active <;>
    simp [runRound, update, roundBit, Expr.eval, hi, he, cutoff]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``run_cost, ``runRound_eq] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
