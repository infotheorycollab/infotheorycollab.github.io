import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Cited External Published Theorems (Section 1.6 Compliant)

Packages ONLY the three external published theorems explicitly marked `CITED` in `REVIEW.md`
as explicit hypothesis structures (never global `axiom` declarations), together with
non-vacuity sanity checks:

1. `JansonRenewalInput` — S. Janson, *Renewal theory in the analysis of tries and strings*,
   Theor. Comput. Sci. 416 (2012), pp. 33–54 (author version Sep. 21, 2011, Appendix A,
   Theorem A.7, Eqs. (A.12), (A.14)–(A.15)): key renewal theorem for Markov renewal equations
   with exponentially decaying continuous rewards in both the nonlattice and lattice regimes.
2. `DemaillyAnalyticSetInput` — J.-P. Demailly, *Complex Analytic and Differential Geometry*
   (June 21, 2012), Chapter II, §§2, 4, 5, 7, 8: Weierstrass preparation (2.1), local
   parametrization/normalization (4.19, 7.12), irreducible components (5.3), finiteness of
   compact analytic sets (5.9), and Remmert's proper mapping theorem (8.8).
3. `DumasContinuationInput` — D. Dumas, *Skinning maps are finite-to-one*, Acta Math. 215
   (2015), §7.4, p. 110, Theorem 7.5 (Chirka–Alexander continuation of an analytic curve
   across a closed, totally real, real-analytic submanifold `(i ℝ)^m`).

ZERO paper-specific arguments (parser recurrences, balance contraction, concentration,
Fourier weights, strip continuation, Laplace extraction, quotient reduction, harmonic
barriers, algebraic phase recurrences, or five-state elimination) appear here.
-/

noncomputable section

open Finset Filter Topology Set MeasureTheory Complex
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-! ### 1. Janson (2012, Appendix A, Theorem A.7): Key Renewal Theorem -/

/-- The Markov renewal operator `(K g)_i(x) = ∑_j p_{ij} g_j(x - a_{ij})`. -/
def renewalOp {s : ℕ} (M : PosMarkov s) (g : Fin s → ℝ → ℝ) : Fin s → ℝ → ℝ :=
  fun i x => ∑ j, M.P i j * g j (x - M.cost i j)

/-- A continuous reward function `f : Fin s → ℝ → ℝ` with two-sided exponential decay
(hence directly Riemann integrable on `ℝ`). -/
def IsExpDecayReward {s : ℕ} (f : Fin s → ℝ → ℝ) : Prop :=
  (∀ i, Continuous (f i)) ∧
  ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ i x, |f i x| ≤ C * Real.exp (-c * |x|)

/-- Renewal series `U(x)_i = ∑_{k=0}^∞ (K^k f)_i(x)`. -/
def renewalSeries {s : ℕ} (M : PosMarkov s) (f : Fin s → ℝ → ℝ) (i : Fin s) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (renewalOp M)^[k] f i x

/-- Nonlattice renewal limit `(1 / h) ∑_j π_j ∫_ℝ f_j(v) dv`. -/
def nonlatticeRenewalLimit {s : ℕ} (M : PosMarkov s) (f : Fin s → ℝ → ℝ) : ℝ :=
  (1 / M.entropyRate) * ∑ j, M.pi j * ∫ v : ℝ, f j v

/-- Lattice renewal limit `(d / h) ∑_j π_j ∑_{l ∈ ℤ} f_j(x + c_i - c_j + l d)`. -/
def latticeRenewalLimit {s : ℕ} (M : PosMarkov s) (d : ℝ) (f : Fin s → ℝ → ℝ)
    (i : Fin s) (x : ℝ) : ℝ :=
  (d / M.entropyRate) * ∑ j, M.pi j *
    ∑' l : ℤ, f j (x + M.potential i - M.potential j + (l : ℝ) * d)

/-- Periodicity of `latticeRenewalLimit` holds unconditionally for every `f`. -/
lemma latticeRenewalLimit_periodic {s : ℕ} (M : PosMarkov s) (d : ℝ) (f : Fin s → ℝ → ℝ)
    (i : Fin s) (x : ℝ) :
    latticeRenewalLimit M d f i (x + d) = latticeRenewalLimit M d f i x := by
  unfold latticeRenewalLimit
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hshift : (fun l : ℤ => f j (x + d + M.potential i - M.potential j + (l : ℝ) * d)) =
      fun l : ℤ => f j (x + M.potential i - M.potential j + ((l + 1 : ℤ) : ℝ) * d) := by
    ext l; congr 1; push_cast; ring
  rw [hshift]
  exact Equiv.tsum_eq (Equiv.addRight (1 : ℤ))
    (fun l : ℤ => f j (x + M.potential i - M.potential j + (l : ℝ) * d))

/-- **Cited Input 1 (Janson, TCS 2012 / author version Sep. 21, 2011, App. A, Thm. A.7):**
Key renewal theorem for Markov renewal equations with exponentially decaying continuous rewards. -/
def JansonRenewalInput : Prop :=
  ∀ {s : ℕ} (M : PosMarkov s) (f : Fin s → ℝ → ℝ),
    IsExpDecayReward f →
    (M.IsNonlattice →
      ∀ i, Tendsto (fun x => renewalSeries M f i x) atTop (𝓝 (nonlatticeRenewalLimit M f))) ∧
    (∀ d, M.IsLattice d →
      (∀ i, Continuous (latticeRenewalLimit M d f i)) ∧
      (∀ i, Tendsto (fun x => renewalSeries M f i x - latticeRenewalLimit M d f i x)
        atTop (𝓝 0)))

/-- Non-vacuity check for `JansonRenewalInput`: the zero reward satisfies `IsExpDecayReward`
and both conclusions of Janson's renewal theorem unconditionally. -/
lemma janson_nonvacuity_zero {s : ℕ} (M : PosMarkov s) :
    IsExpDecayReward (fun (_ : Fin s) (_ : ℝ) => (0 : ℝ)) ∧
    (∀ i, Tendsto (fun x => renewalSeries M (fun _ _ => 0) i x) atTop
      (𝓝 (nonlatticeRenewalLimit M (fun _ _ => 0)))) ∧
    (∀ d i, Continuous (latticeRenewalLimit M d (fun _ _ => 0) i) ∧
      Tendsto (fun x => renewalSeries M (fun _ _ => 0) i x -
        latticeRenewalLimit M d (fun _ _ => 0) i x) atTop (𝓝 0)) := by
  have hiter : ∀ k : ℕ, (renewalOp M)^[k] (fun _ _ => (0 : ℝ)) = fun _ _ => 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext i x; simp [renewalOp]
  have hser : ∀ i x, renewalSeries M (fun _ _ => 0) i x = 0 := by
    intro i x; simp [renewalSeries, hiter]
  have hnl : nonlatticeRenewalLimit M (fun _ _ => 0) = 0 := by
    simp [nonlatticeRenewalLimit]
  have hlat : ∀ d i x, latticeRenewalLimit M d (fun _ _ => 0) i x = 0 := by
    intro d i x; simp [latticeRenewalLimit]
  refine ⟨⟨fun _ => continuous_const, 0, 1, le_refl 0, one_pos, fun _ _ => by simp⟩, ?_, ?_⟩
  · intro i; simp [hser, hnl]
  · intro d i
    have hfun : latticeRenewalLimit M d (fun _ _ => 0) i = fun _ => 0 := by ext x; exact hlat d i x
    rw [hfun]
    exact ⟨continuous_const, by simp [hser]⟩

/-! ### 2. Demailly (2012, Chapter II): Complex Analytic Sets and Proper Mapping -/

/-- Open right half-plane `ℍ = { z ∈ ℂ | Re z > 0 }`. -/
def RightHalfPlane : Set ℂ := { z : ℂ | 0 < z.re }

/-- Product of open right half-planes `ℍ^m`. -/
def RightHalfPlanePow (m : ℕ) : Set (Fin m → ℂ) := { z | ∀ i, 0 < (z i).re }

/-- Totally real imaginary subspace `(i ℝ)^m ⊂ ℂ^m`. -/
def ImagSubspace (m : ℕ) : Set (Fin m → ℂ) := { z | ∀ i, (z i).re = 0 }

lemma isOpen_rightHalfPlanePow (m : ℕ) : IsOpen (RightHalfPlanePow m) := by
  have : RightHalfPlanePow m = ⋂ i : Fin m, { z : Fin m → ℂ | 0 < (z i).re } := by
    ext z; simp [RightHalfPlanePow]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply i))

/-- Holomorphicity on an open set `U ⊂ ℂ^n` (complex Fréchet differentiability). -/
def HolomorphicOn {n m : ℕ} (F : (Fin n → ℂ) → (Fin m → ℂ)) (U : Set (Fin n → ℂ)) : Prop :=
  DifferentiableOn ℂ F U

/-- Holomorphicity of a scalar function on an open set `U ⊂ ℂ^n`. -/
def ScalarHolomorphicOn {n : ℕ} (g : (Fin n → ℂ) → ℂ) (U : Set (Fin n → ℂ)) : Prop :=
  DifferentiableOn ℂ g U

/-- **Cited Input 2 (Demailly, Complex Analytic and Differential Geometry, Ch. II §§2, 4, 5, 7, 8):**
Standard properties of complex analytic sets, irreducible analytic curves, Weierstrass
preparation, finiteness of compact analytic sets, and Remmert's proper mapping theorem. -/
structure DemaillyAnalyticSetInput where
  /-- `IsAnalyticSet U X` means `X` is a closed complex analytic subset of the open set `U ⊂ ℂ^n`. -/
  IsAnalyticSet : ∀ {n : ℕ}, Set (Fin n → ℂ) → Set (Fin n → ℂ) → Prop
  /-- `IsAnalyticCurve U C` means `C` is a closed analytic set of complex dimension one in `U`. -/
  IsAnalyticCurve : ∀ {n : ℕ}, Set (Fin n → ℂ) → Set (Fin n → ℂ) → Prop
  /-- All analytic components have complex dimension at most one. -/
  HasAnalyticDimensionAtMostOne : ∀ {n : ℕ}, Set (Fin n → ℂ) → Set (Fin n → ℂ) → Prop
  /-- `IsIrredCurve U C` means `C` is a 1-dimensional irreducible analytic subset of open `U ⊂ ℂ^n`. -/
  IsIrredCurve : ∀ {n : ℕ}, Set (Fin n → ℂ) → Set (Fin n → ℂ) → Prop
  irredCurve_subset : ∀ {n : ℕ} {U C : Set (Fin n → ℂ)}, IsIrredCurve U C → C ⊆ U
  irredCurve_isAnalytic : ∀ {n : ℕ} {U C : Set (Fin n → ℂ)}, IsIrredCurve U C → IsAnalyticSet U C
  irredCurve_uncountable : ∀ {n : ℕ} {U C : Set (Fin n → ℂ)}, IsIrredCurve U C → ¬ C.Countable
  analytic_subset : ∀ {n : ℕ} {U X : Set (Fin n → ℂ)}, IsAnalyticSet U X → X ⊆ U
  /-- Zero set of a holomorphic map on an open set is an analytic set. -/
  zeroSet_analytic : ∀ {n k : ℕ} {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → (Fin k → ℂ)},
    IsOpen U → HolomorphicOn F U → IsAnalyticSet U { z ∈ U | F z = 0 }
  /-- Finite intersection of analytic sets is an analytic set. -/
  inter_analytic : ∀ {n : ℕ} {U X Y : Set (Fin n → ℂ)},
    IsAnalyticSet U X → IsAnalyticSet U Y → IsAnalyticSet U (X ∩ Y)
  /-- Demailly II.5.9: Compact analytic subsets of open sets in `ℂ^n` are finite. -/
  compact_analytic_finite : ∀ {n : ℕ} {U X : Set (Fin n → ℂ)},
    IsOpen U → IsAnalyticSet U X → IsCompact X → X.Finite
  /-- Demailly II.8.8 (Remmert's Proper Mapping Theorem): proper holomorphic images of
  analytic sets are analytic sets. -/
  proper_image_analytic : ∀ {n m : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin m → ℂ)}
    {X : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → (Fin m → ℂ)},
    IsOpen U → IsOpen V → IsAnalyticSet U X → HolomorphicOn f U →
    (∀ K ⊆ V, IsCompact K → IsCompact (X ∩ f ⁻¹' K)) →
    IsAnalyticSet V (f '' X ∩ V)
  /-- Demailly II.5.3: Every uncountable analytic set in `U` (of dimension `≤ 1`) contains an
  irreducible curve meeting any given uncountable subset in uncountably many points. -/
  uncountable_contains_irredCurve : ∀ {n : ℕ} {U X S : Set (Fin n → ℂ)},
    IsOpen U → IsAnalyticSet U X → HasAnalyticDimensionAtMostOne U X → S ⊆ X → ¬ S.Countable →
    ∃ C : Set (Fin n → ℂ), IsIrredCurve U C ∧ C ⊆ X ∧ ¬ (C ∩ S).Countable
  /-- Demailly II.5.3 (Identity Theorem on Irreducible Curves): a holomorphic function on `U`
  vanishing on an uncountable subset of an irreducible curve `C` vanishes identically on `C`. -/
  irredCurve_identity : ∀ {n : ℕ} {U C : Set (Fin n → ℂ)} {g : (Fin n → ℂ) → ℂ},
    IsOpen U → IsIrredCurve U C → ScalarHolomorphicOn g U →
    ¬ { z ∈ C | g z = 0 }.Countable → ∀ z ∈ C, g z = 0
  /-- Demailly II.4.19 & II.7.12 (Local Parametrization & Minimum/Maximum Principle):
  if a nonconstant holomorphic function `g` on `U` has `Re ∘ g` attaining a global minimum on
  an irreducible curve `C`, then `g` is constant on `C`. -/
  irredCurve_re_min_const : ∀ {n : ℕ} {U C : Set (Fin n → ℂ)} {g : (Fin n → ℂ) → ℂ},
    IsOpen U → IsIrredCurve U C → ScalarHolomorphicOn g U →
    (∃ z0 ∈ C, ∀ z ∈ C, (g z0).re ≤ (g z).re) →
    ∃ c : ℂ, ∀ z ∈ C, g z = c
  /-- Demailly II.2.1 (Weierstrass Preparation): if `X` is an analytic set in `U × V ⊂ ℂ^m × ℂ`
  whose vertical fiber over `a₀` is isolated at `w₀`, then near `(a₀, w₀)` the set `X` is
  contained in the zero locus of a monic polynomial in `w` with holomorphic coefficients in `z`. -/
  weierstrass_prep : ∀ {m : ℕ} {U : Set (Fin m → ℂ)} {V : Set ℂ}
    {X : Set ((Fin m → ℂ) × ℂ)} {a0 : Fin m → ℂ} {w0 : ℂ},
    IsOpen U → IsOpen V → a0 ∈ U → w0 ∈ V →
    (∃ (n : ℕ) (e : ((Fin m → ℂ) × ℂ) ≃L[ℂ] (Fin n → ℂ)),
      IsAnalyticSet (e '' (U ×ˢ V)) (e '' X)) →
    (∀ w ∈ V, (a0, w) ∈ X → w = w0) →
    ∃ (r : ℝ) (hr : 0 < r) (d : ℕ) (hd : 1 ≤ d) (coeff : Fin d → (Fin m → ℂ) → ℂ),
      (∀ k, ScalarHolomorphicOn (coeff k) (Metric.ball a0 r)) ∧
      (∀ z w, z ∈ Metric.ball a0 r → w ∈ Metric.ball w0 r → (z, w) ∈ X →
        w ^ d + ∑ k : Fin d, coeff k z * w ^ (k.val) = 0)

/-! ### 3. Dumas (Acta Math. 2015, Theorem 7.5): Continuation Across a Totally Real Plane -/

/-- A parametrized holomorphic half-disc emerging from an imaginary boundary point `p ∈ (i ℝ)^m`
into `ℍ^m`, extending holomorphically across an imaginary diameter with strictly positive
real derivatives along that diameter (Appendix C). -/
structure BoundaryHalfDisc (m : ℕ) (p : Fin m → ℂ) where
  ζ0 : ℂ
  hζ0_re : ζ0.re = 0
  r : ℝ
  hr : 0 < r
  f : ℂ → (Fin m → ℂ)
  holo : ∀ i, DifferentiableOn ℂ (fun ζ => f ζ i) (Metric.ball ζ0 r)
  at_center : f ζ0 = p
  imag_on_diam : ∀ ζ ∈ Metric.ball ζ0 r, ζ.re = 0 → ∀ i, (f ζ i).re = 0
  deriv_pos_on_diam : ∀ ζ ∈ Metric.ball ζ0 r, ζ.re = 0 → ∀ i,
    0 < (deriv (fun w => f w i) ζ).re ∧ (deriv (fun w => f w i) ζ).im = 0
  in_rhp : ∀ ζ ∈ Metric.ball ζ0 r, 0 < ζ.re → ∀ i, 0 < (f ζ i).re

/-- **Cited Input 3 (Dumas, Acta Math. 215, 2015, §7.4, Theorem 7.5).**
An analytic curve off the totally real imaginary plane is locally contained in
an analytic curve across that plane. The boundary half-disc requires a separate
local parametrization and boundary argument. -/
def DumasContinuationInput (D : DemaillyAnalyticSetInput) : Prop :=
  ∀ {m : ℕ} {U C : Set (Fin m → ℂ)} {p : Fin m → ℂ},
    IsOpen U → p ∈ U → p ∈ ImagSubspace m →
    D.IsAnalyticCurve (U \ ImagSubspace m) C →
    p ∈ closure C →
    ∃ (V C' : Set (Fin m → ℂ)), IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      D.IsAnalyticCurve V C' ∧ C ∩ V ⊆ C'

/-- Non-vacuity check for `BoundaryHalfDisc`: the linear map `ζ ↦ p + ζ • 1` is a valid
`BoundaryHalfDisc` at every `p ∈ (i ℝ)^m`. -/
def trivialBoundaryHalfDisc (m : ℕ) (p : Fin m → ℂ) (hp : p ∈ ImagSubspace m) :
    BoundaryHalfDisc m p where
  ζ0 := 0
  hζ0_re := rfl
  r := 1
  hr := one_pos
  f := fun ζ i => p i + ζ
  holo := fun i => (differentiableOn_const (p i)).add differentiableOn_id
  at_center := by ext i; simp
  imag_on_diam := fun ζ _ hre i => by simp [hp i, hre]
  deriv_pos_on_diam := fun ζ _ _ i => by
    have hderiv : deriv (fun w : ℂ => p i + w) ζ = 1 := by
      simpa using (hasDerivAt_id ζ).const_add (p i) |>.deriv
    rw [hderiv]; simp
  in_rhp := fun ζ _ hre i => by simp [hp i, hre]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
