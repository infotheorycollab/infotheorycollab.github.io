import InfoTheory.Core
import InfoTheory.Bridge.MethodOfTypes
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Problems.SlepianWolfErrorExponent
import InfoTheory.Known.Certificates.SlepianWolfErrorExponent

/-!
# Definitions for the High-Rate Corner Error Exponent of Slepian–Wolf Coding

Core definitions matching Sections I–VI of
`paper/slepian-wolf-high-rate-corner/main.tex`:
- High-rate corner limit `swCornerLimit` (`E_↗(P)`) and one-sided side-information
  exponent `siErrorExponent` (`E_SI(P, R₁)`) and corner limit `siCornerLimit`.
- Conditional channels `condChannelYgivenX`, `condChannelXgivenY`, and `swapDist`.
- Bhattacharyya kernels, distances, quadratic forms, and upper concave envelope `concaveEnvelope`.
- Plain and concave-envelope corner functionals `E1Star`, `E2Star`, `hatE1`, `hatE2`.
- Classical random-binning `swRandomBinningExp` (`E_r^SW`) and sphere-packing
  `swSpherePackingExp` (`E_sp^SW`) exponents.
- Constant-composition channel reliability `upperCCReliability` (`Ē_cc`) and
  sphere-packing `ccSpherePackingExp` (`E_sp,cc`).
- Entropic optimal-transport functional `E12Star` (`E₁₂*(P)`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.SlepianWolfErrorExponent
open InfoTheory.Known.Certificates.SlepianWolfErrorExponent

namespace InfoTheory.PaperProofs.SlepianWolfHighRateCorner

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-! ### Basic distribution & channel helpers -/

/-- Swap the coordinates of a joint distribution on `X × Y`. -/
def swapDist (P : ProbDist (X × Y)) : ProbDist (Y × X) where
  pmf := fun yx => P.pmf (yx.2, yx.1)
  nonneg := fun yx => P.nonneg (yx.2, yx.1)
  sum_one := by
    rw [Fintype.sum_equiv (Equiv.prodComm Y X) (fun yx => P.pmf (yx.2, yx.1)) P.pmf (fun ⟨_, _⟩ => rfl)]
    exact P.sum_one

@[simp] lemma swapDist_fst (P : ProbDist (X × Y)) : (swapDist P).fst = P.snd := by
  cases P; rfl

@[simp] lemma swapDist_snd (P : ProbDist (X × Y)) : (swapDist P).snd = P.fst := by
  cases P; rfl

@[simp] lemma swapDist_swapDist (P : ProbDist (X × Y)) : swapDist (swapDist P) = P := by
  cases P; rfl

/-- Row distribution `W(· | x)` of a DMC `W`. -/
def dmcRow (W : DMC X Y) (x : X) : ProbDist Y where
  pmf := fun y => W.trans x y
  nonneg := fun y => W.nonneg x y
  sum_one := W.sum_one x

/-- Conditional channel `P_{Y|X}` extracted from a strictly positive joint source `P`. -/
noncomputable def condChannelYgivenX [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) : DMC X Y where
  trans := fun x y => P.pmf (x, y) / P.fst.pmf x
  nonneg := fun x y => div_nonneg (P.nonneg (x, y)) (P.fst.nonneg x)
  sum_one := fun x => by
    have hpx : 0 < P.fst.pmf x := by
      change 0 < ∑ y : Y, P.pmf (x, y)
      exact Finset.sum_pos (fun y _ => hpos x y) Finset.univ_nonempty
    rw [← Finset.sum_div]
    exact div_self hpx.ne'

/-- Conditional channel `P_{X|Y}` extracted from a strictly positive joint source `P`. -/
noncomputable def condChannelXgivenY [Nonempty X] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) : DMC Y X :=
  condChannelYgivenX (swapDist P) (fun y x => hpos x y)

/-- Binary relative entropy `D₂(q ‖ p)` in bits. -/
noncomputable def binaryKL (q p : ℝ) : ℝ :=
  q * log2 (q / p) + (1 - q) * log2 ((1 - q) / (1 - p))

/-! ### High-rate corner limit and one-sided side-information exponent -/

/-- High-rate corner Slepian–Wolf error exponent `E_↗(P)`. -/
noncomputable def swCornerLimit [DecidableEq X] [DecidableEq Y]
    (P : ProbDist (X × Y)) : ℝ :=
  sSup { E : ℝ | ∃ R₁ R₂ : ℝ,
    0 ≤ R₁ ∧ R₁ < log2 (Fintype.card X : ℝ) ∧
    0 ≤ R₂ ∧ R₂ < log2 (Fintype.card Y : ℝ) ∧
    E = slepianWolfErrorExponent P R₁ R₂ }

/-- Block error probability for one-sided source coding with full decoder side information `Y^n`. -/
noncomputable def siCodeError [DecidableEq X]
    (P : ProbDist (X × Y)) (n M₁ : ℕ)
    (f : (Fin n → X) → Fin M₁) (dec : Fin M₁ × (Fin n → Y) → (Fin n → X)) : ℝ :=
  ∑ x : Fin n → X, ∑ y : Fin n → Y,
    if dec (f x, y) ≠ x then (∏ i : Fin n, P.pmf (x i, y i)) else 0

/-- Optimal one-sided block error probability `P_e^SI(P, n, M₁)`. -/
noncomputable def siMinError [DecidableEq X]
    (P : ProbDist (X × Y)) (n M₁ : ℕ) : ℝ :=
  sInf { e : ℝ | ∃ (f : (Fin n → X) → Fin M₁) (dec : Fin M₁ × (Fin n → Y) → (Fin n → X)),
    e = siCodeError P n M₁ f dec }

/-- Optimal one-sided error exponent `E_SI(P, R₁)` with full decoder side information `Y^n`. -/
noncomputable def siErrorExponent [DecidableEq X]
    (P : ProbDist (X × Y)) (R₁ : ℝ) : ℝ :=
  sSup { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    siMinError P n M₁ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }

/-- One-sided high-rate corner limit `lim_{R₁ ↑ log₂ |X|} E_SI(P, R₁)`. -/
noncomputable def siCornerLimit [DecidableEq X]
    (P : ProbDist (X × Y)) : ℝ :=
  sSup { E : ℝ | ∃ R₁ : ℝ, 0 ≤ R₁ ∧ R₁ < log2 (Fintype.card X : ℝ) ∧
    E = siErrorExponent P R₁ }

/-! ### Bhattacharyya kernels, quadratic forms, and upper concave envelope -/

/-- Source Bhattacharyya kernel `K_X(x, x') = ∑_y √(P(x, y) P(x', y))`. -/
noncomputable def bhattKernelX (P : ProbDist (X × Y)) (x x' : X) : ℝ :=
  ∑ y : Y, Real.sqrt (P.pmf (x, y) * P.pmf (x', y))

/-- Symmetric source Bhattacharyya kernel `K_Y(y, y') = ∑_x √(P(x, y) P(x, y'))`. -/
noncomputable def bhattKernelY (P : ProbDist (X × Y)) (y y' : Y) : ℝ :=
  bhattKernelX (swapDist P) y y'

/-- Source Bhattacharyya distance `d_P(x, x') = -log₂ K_X(x, x')`. -/
noncomputable def sourceBhattDistX (P : ProbDist (X × Y)) (x x' : X) : ℝ :=
  -log2 (bhattKernelX P x x')

/-- Channel Bhattacharyya coefficient `BC_W(x, x') = ∑_y √(W(y|x) W(y|x'))`. -/
noncomputable def bhattCoeff (W : DMC X Y) (x x' : X) : ℝ :=
  ∑ y : Y, Real.sqrt (W.trans x y * W.trans x' y)

/-- Channel Bhattacharyya distance `d_W(x, x') = -log₂ BC_W(x, x')`. -/
noncomputable def channelBhattDist (W : DMC X Y) (x x' : X) : ℝ :=
  -log2 (bhattCoeff W x x')

/-- Source Bhattacharyya quadratic form `f_P(q) = ∑_{x, x'} q(x) q(x') d_P(x, x')`. -/
noncomputable def sourceQuadFormX (P : ProbDist (X × Y)) (q : ProbDist X) : ℝ :=
  ∑ x : X, ∑ x' : X, q.pmf x * q.pmf x' * sourceBhattDistX P x x'

/-- Channel Bhattacharyya quadratic form `f_W(q) = ∑_{x, x'} q(x) q(x') d_W(x, x')`. -/
noncomputable def channelQuadForm (W : DMC X Y) (q : ProbDist X) : ℝ :=
  ∑ x : X, ∑ x' : X, q.pmf x * q.pmf x' * channelBhattDist W x x'

/-- Upper concave envelope `C[f](q)` of a function `f : ProbDist X → ℝ` on the simplex. -/
noncomputable def concaveEnvelope (f : ProbDist X → ℝ) (q : ProbDist X) : ℝ :=
  sSup { v : ℝ | ∃ (K : ℕ) (lam : Fin K → ℝ) (qs : Fin K → ProbDist X),
    0 < K ∧ (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin K, lam j = 1) ∧
    (∀ x : X, ∑ j : Fin K, lam j * (qs j).pmf x = q.pmf x) ∧
    v = ∑ j : Fin K, lam j * f (qs j) }

/-- Plain Bhattacharyya corner functional `E₁*(P) = -log₂ |X| + f_P(U_X)`. -/
noncomputable def E1Star [Nonempty X] (P : ProbDist (X × Y)) : ℝ :=
  -log2 (Fintype.card X : ℝ) + sourceQuadFormX P ProbDist.uniform

/-- Symmetric plain Bhattacharyya corner functional `E₂*(P)`. -/
noncomputable def E2Star [Nonempty Y] (P : ProbDist (X × Y)) : ℝ :=
  E1Star (swapDist P)

/-- Concave-envelope corner functional `Ê₁(P) = -log₂ |X| + C[f_P](U_X)`. -/
noncomputable def hatE1 [Nonempty X] (P : ProbDist (X × Y)) : ℝ :=
  -log2 (Fintype.card X : ℝ) + concaveEnvelope (sourceQuadFormX P) ProbDist.uniform

/-- Symmetric concave-envelope corner functional `Ê₂(P)`. -/
noncomputable def hatE2 [Nonempty Y] (P : ProbDist (X × Y)) : ℝ :=
  hatE1 (swapDist P)

/-! ### Classical Slepian–Wolf random-binning and sphere-packing exponents -/

/-- Classical Slepian–Wolf random-binning lower bound `E_r^SW(P, R₁, R₂)`. -/
noncomputable def swRandomBinningExp (P : ProbDist (X × Y)) (R₁ R₂ : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ Q : ProbDist (X × Y),
    v = klDivergence Q P +
      min (max (R₁ - condEntropy Q) 0)
        (min (max (R₂ - condEntropy (swapDist Q)) 0)
          (max (R₁ + R₂ - shannonEntropy Q) 0)) }

/-- Classical three-term Slepian–Wolf sphere-packing upper bound `E_sp^SW(P, R₁, R₂)`. -/
noncomputable def swSpherePackingExp (P : ProbDist (X × Y)) (R₁ R₂ : ℝ) : ℝ :=
  min
    (sInf { v : ℝ | ∃ Q : ProbDist (X × Y), R₁ ≤ condEntropy Q ∧ v = klDivergence Q P })
    (min
      (sInf { v : ℝ | ∃ Q : ProbDist (X × Y), R₂ ≤ condEntropy (swapDist Q) ∧ v = klDivergence Q P })
      (sInf { v : ℝ | ∃ Q : ProbDist (X × Y), R₁ + R₂ ≤ shannonEntropy Q ∧ v = klDivergence Q P }))

/-! ### Entropic optimal-transport functional `E₁₂*(P)` -/

/-- Entropic optimal-transport corner functional
    `E₁₂*(P) = inf_{Q : Q_X = U_X, Q_Y = U_Y} [I_Q(X; Y) + D(Q ‖ P)]`. -/
noncomputable def E12Star [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y)) : ℝ :=
  sInf { v : ℝ | ∃ Q : ProbDist (X × Y),
    Q.fst = ProbDist.uniform ∧ Q.snd = ProbDist.uniform ∧
    v = mutualInfo Q + klDivergence Q P }

/-! ### Constant-composition channel reliability and sphere-packing -/

/-- Conditional relative entropy `D(V ‖ W | Q) = ∑_x Q(x) D(V(·|x) ‖ W(·|x))`. -/
noncomputable def condKLDivergence (V W : DMC X Y) (Q : ProbDist X) : ℝ :=
  ∑ x : X, Q.pmf x * klDivergence (dmcRow V x) (dmcRow W x)

/-- Constant-composition sphere-packing exponent `E_sp,cc(W, Q, r)`. -/
noncomputable def ccSpherePackingExp (W : DMC X Y) (Q : ProbDist X) (r : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ V : DMC X Y, V.mutualInfo Q ≤ r ∧ v = condKLDivergence V W Q }

/-- Minimum average error probability `P_{e,cc}*(W, n, Q, M)` over `M`-message codes
    in the type class `T_n(Q)` (allowing repeated codewords). -/
noncomputable def ccMinError [DecidableEq X] [DecidableEq Y]
    (W : DMC X Y) (n : ℕ) (Q : ProbDist X) (M : ℕ) : ℝ :=
  sInf { e : ℝ | ∃ (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Fin M),
    (∀ m : Fin M, ∀ x : X, (typeCount (enc m) x : ℝ) = (n : ℝ) * Q.pmf x) ∧
    e = dmcAvgError W n M enc dec }

/-- Upper constant-composition reliability function `Ē_cc(W, Q, r)`. -/
noncomputable def upperCCReliability [DecidableEq X] [DecidableEq Y]
    (W : DMC X Y) (Q : ProbDist X) (r : ℝ) : ℝ :=
  sSup { E : ℝ | ∃ (Qn : ℕ → ProbDist X),
    (∀ x : X, Filter.Tendsto (fun n => (Qn n).pmf x) Filter.atTop (nhds (Q.pmf x))) ∧
    ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ hn : 0 < n,
      Qn n ∈ typesSet X hn ∧
      ccMinError W n (Qn n) (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }

end InfoTheory.PaperProofs.SlepianWolfHighRateCorner
