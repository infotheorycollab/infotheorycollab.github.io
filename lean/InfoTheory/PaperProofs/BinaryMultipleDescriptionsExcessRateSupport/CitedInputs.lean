import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.FiniteKL
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.InfoMaps

/-!
# Cited (assumed) published inputs

Each input is a named `Prop` stated in its published generality, about general objects, and is used
only as an explicit hypothesis of the Lean theorems that need it.  None is an `axiom`.

## `LowerEnvelopeAttained` (Appendix B of the paper)

For a finite set `S` and a continuous function `φ` on `ℝ^S`, the lower convex envelope of `φ` on the
probability simplex is attained, at every law `P`, by a decomposition of `P` into at most `|S| + 1`
laws.  Equivalently: the infimum of `Σ_t μ_t φ(R_t)` over all finite decompositions
`P = Σ_t μ_t R_t` into laws is a minimum, attained with `|S| + 1` parts.

Source: Carathéodory's theorem for convex hulls together with compactness of the convex hull of the
(compact) graph of `φ` over the simplex; see R. T. Rockafellar, *Convex Analysis*, Princeton Univ.
Press, 1970 (the sections on Carathéodory's theorem and on convex hulls of functions).  The graph
lies in an affine subspace of dimension `|S|`, which gives the bound `|S| + 1`.

Sanity check: `lowerEnvelopeAttained_unit` proves the conclusion for `S = Unit`.

## `ZBInnerBound` (Section II-B of the paper; used only for Proposition 1, the lower bound of
Theorem 2 and Corollary 1(c))

The Zhang–Berger inner bound: for a finite auxiliary `U` jointly distributed with the source `X`
and reconstructions `(Y₀, Y₁, Y₂)` with `E d(X, Y_j) ≤ D_j`, every rate pair with
`R₁ ≥ I(X; U Y₁)`, `R₂ ≥ I(X; U Y₂)` and `R₁ + R₂ ≥ 2 I(X; U) + I(X; Y₀ Y₁ Y₂ | U) + I(Y₁; Y₂ | U)`
(bits) is achievable up to an arbitrary rate slack: for every `ε > 0` and all large `n` there are
codes with `K_j ≤ 2^{n(R_j+ε)}` and average distortions at most `D_j + ε`.

Source: Z. Zhang and T. Berger, "New results in binary multiple descriptions," *IEEE Trans. Inf.
Theory* 33(4):502–521, 1987 (abstract read; full text closed access); the form used is the one in
A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v1,
Lecture 14, Theorem 4 (read 2026-12-22), where the rate inequalities are strict and the
auxiliary satisfies `|U| ≤ |X| + 5`; for the binary source this is `|U| ≤ 7`, a condition kept
here although the achievability proof does not use it.  Achievability there means a sequence of
`(2^{nR₁}, 2^{nR₂}, n)` codes, one for each `n`, with `limsup_n E d_j ≤ D_j`.  Strict inequalities and the rate slack `ε` are equivalent here:
if `R_j ≥ I`, then `R_j + ε/2 > I`, and the published achievability at rates `R_j + ε/2` gives
codes of every large length with `K_j ≤ 2^{n(R_j+ε)}` and distortions within `ε`.
We state the special case of the published theorem that is used: the binary uniform i.i.d.
source, binary reconstructions and Hamming distortion (the published theorem holds for every
finite-alphabet memoryless source and bounded distortion measures).  The joint law is given as a
law `p` on a finite sample space `Ω` with random variables `X, Y₀, Y₁, Y₂ : Ω → Bool` and
`W : Ω → V` (the auxiliary), which is equivalent to giving the law of `(X, W, Y₀, Y₁, Y₂)`.

Sanity check: `achievableSlack_of_rate_ge_one` proves the conclusion whenever `R₁, R₂ ≥ 1` and the
distortions are nonnegative (by the identity code), so the conclusion is satisfiable; the
hypotheses are satisfiable as well: `zb_point` (Proposition 1) verifies all of them for the lifted
ZB code.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

/-- The conclusion of the envelope-attainment theorem for one finite set `S`, one function `φ` and
one law `P`. -/
def EnvelopeAttainedAt (S : Type) [Fintype S] (φ : (S → ℝ) → ℝ) (P : S → ℝ) : Prop :=
  ∃ (lam : Fin (Fintype.card S + 1) → ℝ) (R : Fin (Fintype.card S + 1) → S → ℝ),
    (∀ u, 0 ≤ lam u) ∧ ∑ u, lam u = 1 ∧ (∀ u, IsLaw (R u)) ∧
    (∀ s, P s = ∑ u, lam u * R u s) ∧
    ∀ (ι : Type) [Fintype ι] (μ : ι → ℝ) (R' : ι → S → ℝ), (∀ t, 0 ≤ μ t) → ∑ t, μ t = 1 →
      (∀ t, IsLaw (R' t)) → (∀ s, P s = ∑ t, μ t * R' t s) →
      ∑ u, lam u * φ (R u) ≤ ∑ t, μ t * φ (R' t)

/-- **Cited input (Carathéodory + compactness).** The lower convex envelope of a continuous function
on the probability simplex over a finite set is attained by a decomposition into at most `|S|+1`
laws. -/
def LowerEnvelopeAttained : Prop :=
  ∀ (S : Type) [Fintype S] (φ : (S → ℝ) → ℝ), Continuous φ → ∀ P : S → ℝ, IsLaw P →
    EnvelopeAttainedAt S φ P

/-- Non-vacuity check: the conclusion holds for the one-point set. -/
theorem lowerEnvelopeAttained_unit (φ : (Unit → ℝ) → ℝ) (P : Unit → ℝ) (hP : IsLaw P) :
    EnvelopeAttainedAt Unit φ P := by
  have hP1 : P () = 1 := by simpa using hP.2
  have hlaw : ∀ R : Unit → ℝ, IsLaw R → R = P := fun R hR => by
    funext u; cases u; rw [hP1]; simpa using hR.2
  have hc : ∑ _u : Fin (Fintype.card Unit + 1), (1 / ((Fintype.card Unit : ℝ) + 1)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
  refine ⟨fun _ => 1 / ((Fintype.card Unit : ℝ) + 1), fun _ => P, fun _ => by positivity, hc,
    fun _ => hP, fun s => by rw [← Finset.sum_mul, hc, one_mul], ?_⟩
  intro ι _ μ R' _ hμ1 hR' _
  have : ∀ t, R' t = P := fun t => hlaw _ (hR' t)
  simp only [this]
  rw [← Finset.sum_mul, ← Finset.sum_mul, hμ1, hc]

/-- Achievability with rate slack: for every `ε > 0` and every large `n` there is a code with
`K_j ≤ 2^{n(R_j+ε)}` and distortions at most `D_j + ε`. -/
def AchievableSlack (R1 R2 D0 D1 D2 : ℝ) : Prop :=
  ∀ ε > 0, ∃ N0 : ℕ, ∀ n ≥ N0, ∃ (K1 K2 : ℕ) (C : MDCode n K1 K2),
    (K1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R1 + ε)) ∧ (K2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R2 + ε)) ∧
    C.dist0 ≤ D0 + ε ∧ C.dist1 ≤ D1 + ε ∧ C.dist2 ≤ D2 + ε

/-- **Cited input (Zhang–Berger inner bound), binary uniform source, Hamming distortion.**
Information quantities are in bits (`MIf`, `CMIf` are in nats and are divided by `ln 2`). -/
def ZBInnerBound : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (V : Type) [Fintype V] [DecidableEq V], Fintype.card V ≤ 7 →
    ∀ p : Ω → ℝ, IsLaw p →
    ∀ (X Y0 Y1 Y2 : Ω → Bool) (W : Ω → V), (∀ b, push X p b = 1 / 2) →
    ∀ R1 R2 D0 D1 D2 : ℝ,
      MIf p X (fun ω => (W ω, Y1 ω)) / Real.log 2 ≤ R1 →
      MIf p X (fun ω => (W ω, Y2 ω)) / Real.log 2 ≤ R2 →
      (2 * MIf p X W + CMIf p X (fun ω => (Y0 ω, Y1 ω, Y2 ω)) W + CMIf p Y1 Y2 W) / Real.log 2
        ≤ R1 + R2 →
      ∑ ω, p ω * ind (X ω) (Y0 ω) ≤ D0 → ∑ ω, p ω * ind (X ω) (Y1 ω) ≤ D1 →
      ∑ ω, p ω * ind (X ω) (Y2 ω) ≤ D2 →
      AchievableSlack R1 R2 D0 D1 D2

/-- The identity code: both descriptions carry the whole source block. -/
noncomputable def idCode (n : ℕ) : MDCode n (2 ^ n) (2 ^ n) :=
  let e : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
  { f1 := e, f2 := e, g1 := e.symm, g2 := e.symm, g0 := fun m _ => e.symm m }

/-- Non-vacuity check for `ZBInnerBound`: its conclusion holds whenever both rates are at least
one bit and the distortions are nonnegative. -/
theorem achievableSlack_of_rate_ge_one (R1 R2 D0 D1 D2 : ℝ) (h1 : 1 ≤ R1) (h2 : 1 ≤ R2)
    (h0 : 0 ≤ D0) (h1' : 0 ≤ D1) (h2' : 0 ≤ D2) : AchievableSlack R1 R2 D0 D1 D2 := by
  intro ε hε
  refine ⟨0, fun n _ => ⟨2 ^ n, 2 ^ n, idCode n, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℝ) * 1) := by
      rw [mul_one, Real.rpow_natCast]; push_cast; ring
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))
  · have : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℝ) * 1) := by
      rw [mul_one, Real.rpow_natCast]; push_cast; ring
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))
  · have : (idCode n).dist0 = 0 := by simp [MDCode.dist0, idCode, ind]
    linarith
  · have : (idCode n).dist1 = 0 := by simp [MDCode.dist1, idCode, ind]
    linarith
  · have : (idCode n).dist2 = 0 := by simp [MDCode.dist2, idCode, ind]
    linarith

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
