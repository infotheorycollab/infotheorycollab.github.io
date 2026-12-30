import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.ThreePhaseScheme

/-!
# Certified Numeric Certificates (Proposition 2) and Cited Literature Input (BASW 2015)

This module contains ONLY:
1. The exact rational parameters of Rows A–D of Table II (`rowAParams`–`rowDParams`);
2. `TableIICertificate`: a hypothesis structure packaging the finite exact rational-arithmetic
   computations of **Proposition 2** (`NUMERIC`, verified bit-identically by two independent
   exact-arithmetic programs `code/engine_a.py` and `code/engine_b.py` via `code/compare_engines.py`),
   together with a proved algebraic non-vacuity witness (`tableII_abstract_consistent`);
3. `BaswLinearFbAchievability`: the genuinely cited published theorem of Belhadj Amor, Steinberg,
   and Wigger (IEEE T-IT 2015, Cor. 2; arXiv:1404.2584v1, Cor. 2) that every rate pair in
   `InLinearFbRegion` lies in the closure of the operationally achievable feedback region.

NO paper-own lemma, proposition, or analytic derivation (Prop. 1, Lemmas 1–4, Corollaries 1–2,
Theorems 1–2) is packaged here; every one of those is genuinely proved in Lean from Mathlib and
`InfoTheory.Problems.GaussianBcFeedbackSumCapacity`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport

open InfoTheory InfoTheory.Problems.GaussianBcFeedbackSumCapacity

/-! ### Exact rational parameters of Table II (Rows A–D) -/

/-- Table II, Row A: `(σ₁², σ₂²) = (1, 1)`, `n = 41` (`R = 20`). -/
def rowAParams : ThreePhaseParams where
  R := 20
  h₁ := 1
  h₂ := 1
  ε := 27 / 545
  c₀ := 921 / 911
  c₁ := 1
  ρ₁ := 218 / 537
  ρ₂ := 218 / 537
  ζ := 85 / 664

def rowA_s1 : ℝ := 17 / 331
def rowA_s2 : ℝ := 25 / 489

/-- Table II, Row B: `(σ₁², σ₂²) = (1, 1)`, `n = 81` (`R = 40`). -/
def rowBParams : ThreePhaseParams where
  R := 40
  h₁ := 1
  h₂ := 1
  ε := 12 / 323
  c₀ := 1011 / 1000
  c₁ := 1
  ρ₁ := 110 / 279
  ρ₂ := 110 / 279
  ζ := 17 / 145

def rowB_s1 : ℝ := 31 / 802
def rowB_s2 : ℝ := 1 / 26

/-- Table II, Row C: `(σ₁², σ₂²) = (1, 4)` (`h₁ = 1, h₂ = 1/2`), `n = 41` (`R = 20`). -/
def rowCParams : ThreePhaseParams where
  R := 20
  h₁ := 1
  h₂ := 1 / 2
  ε := 39 / 724
  c₀ := 307 / 212
  c₁ := 1
  ρ₁ := 118 / 325
  ρ₂ := 251 / 900
  ζ := 57 / 830

def rowC_s1 : ℝ := 53 / 947
def rowC_s2 : ℝ := 43 / 783

/-- Table II, Row D: `(σ₁², σ₂²) = (4, 1)` (`h₁ = 1/2, h₂ = 1`), `n = 41` (`R = 20`). -/
def rowDParams : ThreePhaseParams where
  R := 20
  h₁ := 1 / 2
  h₂ := 1
  ε := 31 / 402
  c₀ := 301 / 422
  c₁ := 1
  ρ₁ := 53 / 249
  ρ₂ := 117 / 415
  ζ := 31 / 601

def rowD_s1 : ℝ := 41 / 519
def rowD_s2 : ℝ := 2 / 25

/-! ### Certified `NUMERIC` output structure for Proposition 2 (Table II) -/

/-- Exact rational-arithmetic certificate for a single row of Table II (Proposition 2, `NUMERIC`).
    Notice that only `condEnergy ... true true = ENNReal.ofReal E` is recorded here; equality
    across all four `(u₁, u₂) ∈ Bool × Bool` is proved genuinely by Lemma 4 (`condEnergy_eq`). -/
structure RowCertificate (p : ThreePhaseParams) (s₁ s₂ we_floor p0_floor : ℝ) where
  /-- Exact block energy `E = e(true, true)`. -/
  E : ℝ
  E_pos : 0 < E
  condEnergy_tt : p.toScheme.condEnergy p.h₁ p.h₂ true true = ENNReal.ofReal E
  /-- Finite 6th moments of the polynomial test statistics `F₁, F₂`. -/
  sixth_moment_1 : ∀ u₁ u₂ : Bool,
    Integrable (fun z => p.statF1 (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z).1 ^ 6)
      (BcFeedbackCode.noise (2 * p.R + 1))
  sixth_moment_2 : ∀ u₁ u₂ : Bool,
    Integrable (fun z => p.statF2 (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z).2 ^ 6)
      (BcFeedbackCode.noise (2 * p.R + 1))
  /-- Positivity of the polynomial moment bounds `B₁, B₂`. -/
  B1_pos : 0 < p.toScheme.momentBound1 p.h₁ p.h₂ p.statF1 s₁
  B2_pos : 0 < p.toScheme.momentBound2 p.h₁ p.h₂ p.statF2 s₂
  /-- Exact weighted ratio `W / E = (σ₁² B₁ + σ₂² B₂) / E > we_floor` (strictly). -/
  weighted_ratio_gt :
    we_floor < ((p.h₁ ^ 2)⁻¹ * p.toScheme.momentBound1 p.h₁ p.h₂ p.statF1 s₁ +
      (p.h₂ ^ 2)⁻¹ * p.toScheme.momentBound2 p.h₁ p.h₂ p.statF2 s₂) / E
  /-- Exact block-power floor `P₀ = E / (2 R + 1) ≥ p0_floor`. -/
  power_floor : p0_floor ≤ E / ((2 * p.R + 1 : ℕ) : ℝ)

/-- **Proposition 2 (`prop:cert`, `NUMERIC`)**: exact rational-arithmetic certificates for
    all four rows A–D of Table II, verified bit-identically by `code/compare_engines.py`. -/
structure TableIICertificate where
  rowA : RowCertificate rowAParams rowA_s1 rowA_s2 (501022 / 1000000) (2794542 / 1000000000)
  rowB : RowCertificate rowBParams rowB_s1 rowB_s2 (501299 / 1000000) (1574026 / 1000000000)
  rowC : RowCertificate rowCParams rowC_s1 rowC_s2 (500636 / 1000000) (4973370 / 1000000000)
  rowD : RowCertificate rowDParams rowD_s1 rowD_s2 (500891 / 1000000) (5118417 / 1000000000)
  /-- Row B exact lower bounds on `B₁`, `B₂` (`compare_engines.py`: `B₁ ≈ 0.0318310737`, `B₂ ≈ 0.0320827169`). -/
  rowB_B1_ge : (31831073 / 1000000000 : ℝ) ≤
    rowBParams.toScheme.momentBound1 1 1 rowBParams.statF1 rowB_s1
  rowB_B2_ge : (32082716 / 1000000000 : ℝ) ≤
    rowBParams.toScheme.momentBound2 1 1 rowBParams.statF2 rowB_s2
  /-- Row B exact upper bound on `E` (`compare_engines.py`: `E ≈ 0.1274961097 < 0.12749615 < 0.127497`). -/
  rowB_E_le : rowB.E ≤ (12749615 / 100000000 : ℝ)

/-- Non-vacuity check: the algebraic inequalities required of all four rows in `TableIICertificate`
    are mutually satisfiable (witnessed by the rounded rational numbers from `compare_engines.py`). -/
theorem tableII_abstract_consistent :
    ∃ (EA B1A B2A EB B1B B2B EC B1C B2C ED B1D B2D : ℝ),
      (0 < EA ∧ 0 < B1A ∧ 0 < B2A ∧ (501022 / 1000000 : ℝ) < (B1A + B2A) / EA ∧
        (2794542 / 1000000000 : ℝ) ≤ EA / 41) ∧
      (0 < EB ∧ 0 < B1B ∧ 0 < B2B ∧ (501299 / 1000000 : ℝ) < (B1B + B2B) / EB ∧
        (1574026 / 1000000000 : ℝ) ≤ EB / 81 ∧
        (31831073 / 1000000000 : ℝ) ≤ B1B ∧ (32082716 / 1000000000 : ℝ) ≤ B2B ∧
        EB ≤ (12749615 / 100000000 : ℝ)) ∧
      (0 < EC ∧ 0 < B1C ∧ 0 < B2C ∧ (500636 / 1000000 : ℝ) < (B1C + 4 * B2C) / EC ∧
        (4973370 / 1000000000 : ℝ) ≤ EC / 41) ∧
      (0 < ED ∧ 0 < B1D ∧ 0 < B2D ∧ (500891 / 1000000 : ℝ) < (4 * B1D + B2D) / ED ∧
        (5118417 / 1000000000 : ℝ) ≤ ED / 41) := by
  refine ⟨1145762439 / 10000000000, 285871193 / 10000000000, 288181760 / 10000000000,
          1274961097 / 10000000000, 318310737 / 10000000000, 320827169 / 10000000000,
          2039081930 / 10000000000, 328726400 / 10000000000, 173027944 / 10000000000,
          2098551112 / 10000000000, 175693847 / 10000000000, 348371898 / 10000000000,
          ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### Cited published theorem: BASW (2015, Cor. 2) linear-feedback achievability -/

/-- **Cited external theorem** (Belhadj Amor–Steinberg–Wigger, IEEE T-IT 61(11):5976–5998, 2015,
    Cor. 2 / arXiv:1404.2584v1, Cor. 2): every rate pair in `InLinearFbRegion h₁ h₂ P` belongs to
    the feedback capacity region (closure of operationally achievable rate pairs). -/
structure BaswLinearFbAchievability where
  subset_closure : ∀ {h₁ h₂ P R₁ R₂ : ℝ},
    InLinearFbRegion h₁ h₂ P R₁ R₂ →
    (R₁, R₂) ∈ closure {p : ℝ × ℝ | IsBcFbAchievable h₁ h₂ P p.1 p.2}

end InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport
