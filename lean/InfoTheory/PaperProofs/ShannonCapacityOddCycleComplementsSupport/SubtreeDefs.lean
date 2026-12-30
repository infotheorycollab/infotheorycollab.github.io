import Mathlib

/-!
# Zhu's expansion tree, ordinary lists and subtree-freeing patterns (definitions)

Fix `k ≥ 3` (the graph is `C̄_{2k+1}`) and a leaf-reflection predicate `R : ℕ → Bool`.
Letters are natural numbers in `[1, 2k]` (the zero word uses `0`); a star is `none`.
All recursions carry a structural fuel argument `f`; the invariants are proved for every fuel
with `k ≤ m + f`, and `d k m := dF k k m` is the paper's leaf count `d_k(m)`.

* `dF k f m` — number of leaves below side `m` (`d_k(m) = d_k(m+1) + d_k(2m)` for `m < k`).
* `LF k R f m x i` — ordinary list `L(m, x, i)`.
* `QF k R f m x i cov` — subtree-freeing pattern family `Q(m, x, i, cov)`.
* `family k R` — `{0^{r_k}} ∪ Q(1,1,0,false) ∪ Q(1,2,0,false)`.
-/

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree

/-- Leaf count with fuel. -/
def dF (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, m => if k ≤ m then 1 else dF k f (m + 1) + dF k f (2 * m)

/-- The paper's `d_k(m)`. -/
def d (k m : ℕ) : ℕ := dF k k m

/-- Zhu's dimension `r_k = d_k(1)`. -/
def r (k : ℕ) : ℕ := d k 1

/-- The standard folding map `f(x) = x` (`x ≤ 2k`), `2k - (x mod 2)` (`x > 2k`). -/
def fold (k x : ℕ) : ℕ := if x ≤ 2 * k then x else 2 * k - x % 2

/-- Leaf letter at offset `i` for a leaf of side `m`: reflected fold when `R i`. -/
def leafVal (k : ℕ) (R : ℕ → Bool) (m x i : ℕ) : ℕ :=
  if R i then 2 * k + 1 - fold k (2 * m + 1 - x) else fold k x

/-- Concatenation product of two word lists. -/
def prod (A B : List (List (Option ℕ))) : List (List (Option ℕ)) :=
  A.flatMap fun u => B.map fun v => u ++ v

/-- Ordinary list `L(m, x, i)`. -/
def LF (k : ℕ) (R : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → List (List (Option ℕ))
  | 0, m, x, i => [[some (leafVal k R m x i)]]
  | f + 1, m, x, i =>
    if k ≤ m then [[some (leafVal k R m x i)]] else
      prod (LF k R f (m + 1) x i) (LF k R f (2 * m) (2 * x) (i + dF k f (m + 1))) ++
      prod (LF k R f (m + 1) (x + 2) i) (LF k R f (2 * m) (2 * x - 1) (i + dF k f (m + 1)))

/-- A word contains a hit letter `1` or `2k`. -/
def hit (k : ℕ) (w : List (Option ℕ)) : Bool :=
  w.any fun c => c == some 1 || c == some (2 * k)

/-- Extremal input `x ∈ {1, 2m}`. -/
def ext (m x : ℕ) : Bool := x == 1 || x == 2 * m

/-- One branch `(a, b)` of an unfreed node: the extremal child carries `Q`, the other `L`. -/
def branch (k : ℕ) (R : ℕ → Bool) (f m a b i : ℕ)
    (Qr : ℕ → ℕ → ℕ → Bool → List (List (Option ℕ))) : List (List (Option ℕ)) :=
  if ext (m + 1) a then
    (LF k R f (2 * m) b (i + dF k f (m + 1))).flatMap fun w =>
      (Qr (m + 1) a i (hit k w)).map fun v => v ++ w
  else
    (LF k R f (m + 1) a i).flatMap fun w =>
      (Qr (2 * m) b (i + dF k f (m + 1)) (hit k w)).map fun v => w ++ v

/-- Subtree-freeing family `Q(m, x, i, cov)`. -/
def QF (k : ℕ) (R : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool → List (List (Option ℕ))
  | 0, m, x, i, _ => [[some (leafVal k R m x i)]]
  | f + 1, m, x, i, cov =>
    if k ≤ m then [[some (leafVal k R m x i)]] else
    if cov then
      (LF k R f (m + 1) (if x = 1 then 3 else 2 * m) i).map
        fun w => w ++ List.replicate (dF k f (2 * m)) none
    else
      branch k R f m x (2 * x) i (QF k R f) ++ branch k R f m (x + 2) (2 * x - 1) i (QF k R f)

/-- The full pattern family `P_k`. -/
def family (k : ℕ) (R : ℕ → Bool) : List (List (Option ℕ)) :=
  [List.replicate (r k) (some 0)] ++ QF k R k 1 1 0 false ++ QF k R k 1 2 0 false

/-- Number of stars. -/
def stars (w : List (Option ℕ)) : ℕ := w.count none

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree
