import Mathlib

/-!
# Cover-free families: definitions

Definitions for the paper *Weight-Monotone Upper Bounds on the Rate of Cover-Free Families and
Disjunct Matrices*.

* `IsDisjunctFam m H` : a family `H` of subsets of `Fin N` is `m`-disjunct (Definition 1):
  no member is contained in the union of `m` other (distinct) members.
* `IsDisjunctMat d c` : an `N × T` binary matrix, given by its column supports `c`, is
  `d`-disjunct: no column support is contained in the union of `d` other columns.
* `Tcw N m w` : `T(N,m,w)`, the largest `m`-disjunct family of `w`-subsets of `[N]`.
* `Tmax N d` : `T(N,d)`, the largest number of columns of an `N × T` `d`-disjunct matrix.
* `rate d` : `R(d) = limsup_N log₂ T(N,d) / N`.
* `h2`, `b1` : binary entropy in bits and `b₁(m,p) = h₂(p/m) - p h₂(1/m)`.
* `Phi d`, `PhiStar d` : the weight-monotone recursion (8) and its maximum.
* `Runw d` : the weight-unconstrained D'yachkov–Rykov recursion (6).
* `Ubound d` : the explicit bound `U(d)` of Theorem 3.
-/

namespace InfoTheory.PaperProofs.CoverFreeFamilyRateBounds

open Real Set Filter

/-- An `m`-disjunct (`m`-cover-free) family of subsets of `Fin N`, as in Definition 1:
no member `A` is contained in the union of `m` other members of the family. -/
def IsDisjunctFam {N : ℕ} (m : ℕ) (H : Finset (Finset (Fin N))) : Prop :=
  ∀ A ∈ H, ∀ S ⊆ H.erase A, S.card = m → ¬ A ⊆ S.sup id

/-- A binary `N × T` matrix, given by the supports `c j ⊆ [N]` of its columns, is `d`-disjunct:
no column support is contained in the union of the supports of `d` other columns. -/
def IsDisjunctMat {N T : ℕ} (d : ℕ) (c : Fin T → Finset (Fin N)) : Prop :=
  ∀ j : Fin T, ∀ S : Finset (Fin T), j ∉ S → S.card = d → ¬ c j ⊆ S.biUnion c

/-- A binary `N × T` matrix is `d̄`-separable: the unions (bitwise ORs) of at most `d` distinct
columns are pairwise distinct. -/
def IsBarSeparable {N T : ℕ} (d : ℕ) (c : Fin T → Finset (Fin N)) : Prop :=
  ∀ S S' : Finset (Fin T), S.card ≤ d → S'.card ≤ d → S.biUnion c = S'.biUnion c → S = S'

/-- `T(N,m,w)`: the maximum cardinality of an `m`-disjunct family of `w`-subsets of `[N]`. -/
noncomputable def Tcw (N m w : ℕ) : ℕ :=
  sSup {k | ∃ H : Finset (Finset (Fin N)), (∀ A ∈ H, A.card = w) ∧ IsDisjunctFam m H ∧
    H.card = k}

/-- `T(N,d)`: the maximum number of columns of an `N × T` binary `d`-disjunct matrix. -/
noncomputable def Tmax (N d : ℕ) : ℕ :=
  sSup {T | ∃ c : Fin T → Finset (Fin N), IsDisjunctMat d c}

/-- Maximum number of columns of an `N × T` binary `d̄`-separable matrix. -/
noncomputable def TsepMax (N d : ℕ) : ℕ :=
  sSup {T | ∃ c : Fin T → Finset (Fin N), IsBarSeparable d c}

/-- `R(d) = limsup_{N → ∞} log₂ T(N,d) / N`. -/
noncomputable def rate (d : ℕ) : ℝ :=
  limsup (fun N : ℕ => Real.logb 2 (Tmax N d) / N) atTop

/-- Optimal rate of `d̄`-separable matrices. -/
noncomputable def rateSep (d : ℕ) : ℝ :=
  limsup (fun N : ℕ => Real.logb 2 (TsepMax N d) / N) atTop

/-- Binary entropy in bits. -/
noncomputable def h2 (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

/-- `b₁(m,p) = h₂(p/m) - p · h₂(1/m)` (eq. (3)). -/
noncomputable def b1 (m : ℕ) (p : ℝ) : ℝ := h2 (p / m) - p * h2 (1 / m)

/-- Running maximum `max_{0 ≤ p' ≤ t} f(p')` (as a supremum). -/
noncomputable def runMax (f : ℝ → ℝ) (t : ℝ) : ℝ := sSup (f '' Icc 0 t)

/-- The weight-monotone recursion (8): `Φ₁ = h₂` and
`Φ_d(p) = min(b₁(d,p), (1-p) max_{0 ≤ p' ≤ p} Φ_{d-1}(p'))` for `d ≥ 2`.
(`Phi 0` is an unused junk value.) -/
noncomputable def Phi : ℕ → ℝ → ℝ
  | 0 => h2
  | 1 => h2
  | (d + 2) => fun p => min (b1 (d + 2) p) ((1 - p) * runMax (Phi (d + 1)) p)

/-- `Φ_d^* = max_{p ∈ [0,1]} Φ_d(p)`. -/
noncomputable def PhiStar (d : ℕ) : ℝ := sSup (Phi d '' Icc 0 1)

/-- The `δ`-relaxed recursion (11) used in the proof of Theorem 1. -/
noncomputable def PhiD (δ : ℝ) : ℕ → ℝ → ℝ
  | 0 => h2
  | 1 => h2
  | (d + 2) => fun p => min (b1 (d + 2) p) ((1 - p) * runMax (PhiD δ (d + 1)) (min 1 (p + δ)))

/-- The weight-unconstrained D'yachkov–Rykov recursion (6):
`R_unw(1) = 1`, `R_unw(d) = max_{p ∈ [0,1]} min(b₁(d,p), (1-p) R_unw(d-1))`. -/
noncomputable def Runw : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | (d + 2) => sSup ((fun p => min (b1 (d + 2) p) ((1 - p) * Runw (d + 1))) '' Icc 0 1)

/-- `U(d) = 4/(e (d-1)²) · (log₂(d-1) + 1/((d-1) ln 2))` (Theorem 3). -/
noncomputable def Ubound (d : ℕ) : ℝ :=
  4 / (exp 1 * ((d : ℝ) - 1) ^ 2) * (Real.logb 2 ((d : ℝ) - 1) + 1 / (((d : ℝ) - 1) * Real.log 2))

/-- `a_m = (m-1)^{m-1} / m^m` (eq. (4)). -/
noncomputable def aCoef (m : ℕ) : ℝ := ((m : ℝ) - 1) ^ (m - 1) / (m : ℝ) ^ m

/-- `p_max(m) = m a_m / (1 + a_m)` (eq. (4)). -/
noncomputable def pMax (m : ℕ) : ℝ := m * aCoef m / (1 + aCoef m)

lemma Phi_succ {d : ℕ} (hd : 1 ≤ d) (p : ℝ) :
    Phi (d + 1) p = min (b1 (d + 1) p) ((1 - p) * runMax (Phi d) p) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rfl

lemma PhiD_succ (δ : ℝ) {d : ℕ} (hd : 1 ≤ d) (p : ℝ) :
    PhiD δ (d + 1) p = min (b1 (d + 1) p) ((1 - p) * runMax (PhiD δ d) (min 1 (p + δ))) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rfl

lemma Runw_succ {d : ℕ} (hd : 1 ≤ d) :
    Runw (d + 1) = sSup ((fun p => min (b1 (d + 1) p) ((1 - p) * Runw d)) '' Icc 0 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rfl

lemma Phi_one : Phi 1 = h2 := rfl
lemma PhiD_one (δ : ℝ) : PhiD δ 1 = h2 := rfl
lemma Runw_one : Runw 1 = 1 := rfl

end InfoTheory.PaperProofs.CoverFreeFamilyRateBounds
