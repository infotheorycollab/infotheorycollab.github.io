import InfoTheory.Problems.MultiterminalSourceCoding
import InfoTheory.Bridge.BergerTung
import InfoTheory.Bridge.MrsGerber
import InfoTheory.Known.Entropy
import InfoTheory.Known.Certificates.MultiterminalSourceCoding
import InfoTheory.PaperProofs.DsbsBergerTungSumRateGap

/-!
# Definitions for High-Resolution and Low-Rate Asymptotics of Berger–Tung Coding for DSBS(p)

Core paper definitions matching `paper/multiterminal-source-coding-high-res/main.tex`:
- DSBS(p) parameters: correlation `rho`, odds ratio `oddsRatio`, high-resolution constant `cBT`,
  Shannon lower bound `slb`, binary information functions `phiBits`, `phiNats`, `psiBits`,
  low-rate constants `kappa`, `kappaOut`, `gRho`, global gap functions `lowerLBits`, `gFunBits`, `gammaBits`.
- Operational, Berger–Tung inner closure, classical Berger–Tung outer bound (with time-sharing),
  Courtade–Weissman log-loss + Fano outer bound, and centralized joint rate–distortion minimum sum rates.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-! ### 1. Scalar Parameters and Information Functions -/

/-- DSBS(p) correlation `ρ = 1 - 2p`. -/
def rho (p : ℝ) : ℝ := 1 - 2 * p

/-- DSBS(p) odds ratio `r = (1 - p) / p`. -/
noncomputable def oddsRatio (p : ℝ) : ℝ := (1 - p) / p

/-- Log odds ratio `L = log₂((1 - p) / p)`. -/
noncomputable def logOdds (p : ℝ) : ℝ := log2 (oddsRatio p)

/-- High-resolution Berger–Tung first-order constant `c_BT(p) = (1 - 2p) log₂((1 - p) / p)`. -/
noncomputable def cBT (p : ℝ) : ℝ := (1 - 2 * p) * log2 ((1 - p) / p)

/-- Centralized Shannon lower bound `SLB(D₁, D₂) = 1 + h(p) - h(D₁) - h(D₂)` in bits. -/
noncomputable def slb (p D₁ D₂ : ℝ) : ℝ :=
  1 + binaryEntropy p - binaryEntropy D₁ - binaryEntropy D₂

/-- Binary capacity / information function `φ(x) = 1 - h((1 + x) / 2)` in bits. -/
noncomputable def phiBits (x : ℝ) : ℝ :=
  1 - binaryEntropy ((1 + x) / 2)

/-- Binary capacity / information function `ϕ(x) = (ln 2) φ(x)` in nats. -/
noncomputable def phiNats (x : ℝ) : ℝ :=
  Real.log 2 * phiBits x

/-- Auxiliary mutual information kernel `ψ(x) = (1 + x) log₂(1 + x)` for `x ≥ -1` (`0` at `x = -1`). -/
noncomputable def psiBits (x : ℝ) : ℝ :=
  if 1 + x ≤ 0 then 0 else (1 + x) * log2 (1 + x)

/-- Natural-log version `ψ_nats(x) = (1 + x) ln(1 + x)` for `x ≥ -1`. -/
noncomputable def psiNats (x : ℝ) : ℝ :=
  if 1 + x ≤ 0 then 0 else (1 + x) * Real.log (1 + x)

/-- Low-rate Berger–Tung sharp moment constant `κ(ρ) = max(1/2, (1 + ρ)² / 4)`. -/
noncomputable def kappa (ρ : ℝ) : ℝ :=
  max (1 / 2) ((1 + ρ) ^ 2 / 4)

/-- Low-rate outer-bound constant `κ_out(ρ) = (1 + ρ²) / 2`. -/
noncomputable def kappaOut (ρ : ℝ) : ℝ :=
  (1 + ρ ^ 2) / 2

/-- Moment inequality envelope `g_ρ = 2 √κ(ρ) = max(√2, 1 + ρ)`. -/
noncomputable def gRho (ρ : ℝ) : ℝ :=
  max (Real.sqrt 2) (1 + ρ)

/-- Critical correlation `ρ_* = √2 - 1`. -/
noncomputable def rhoStar : ℝ := Real.sqrt 2 - 1

/-- Critical crossover probability `p_* = 1 - 1 / √2`. -/
noncomputable def pStar : ℝ := 1 - 1 / Real.sqrt 2

/-- Global operational sum-rate lower bound `L_p(D₁, D₂) = max(1 - h(min(D₁, D₂)), SLB(D₁, D₂))` in bits. -/
noncomputable def lowerLBits (p D₁ D₂ : ℝ) : ℝ :=
  max (1 - binaryEntropy (min D₁ D₂)) (slb p D₁ D₂)

/-- Fine-regime gap function `g(p) = 2 p (1 - p) (1 - 2p) log₂((1 - p) / p)` in bits. -/
noncomputable def gFunBits (p : ℝ) : ℝ :=
  2 * p * (1 - p) * (1 - 2 * p) * log2 ((1 - p) / p)

/-- Uniform global gap bound `Γ(p) = max(min(h(p), 1 - h(p)), min(g(p), 1 - h(p)))` in bits. -/
noncomputable def gammaBits (p : ℝ) : ℝ :=
  max (min (binaryEntropy p) (1 - binaryEntropy p))
      (min (gFunBits p) (1 - binaryEntropy p))

/-- Mrs. Gerber gain function `G_p(r) = 1 - h(p ★ h⁻¹(1 - r))` for `r ∈ [0, 1]`. -/
noncomputable def mglGain (p r : ℝ) : ℝ :=
  1 - binaryEntropy (binaryConv p (invBinaryEntropy (1 - r)))

/-- Sign encoding `S(b) = (-1)^b ∈ {-1, +1}` for `b : Bool` (`false ↦ 1`, `true ↦ -1`). -/
def boolSign (b : Bool) : ℝ := if b then -1 else 1

/-! ### 2. Rate Regions and Minimum Sum Rates -/

/-- Minimum operational sum rate `R_sum^*(D₁, D₂)` for `DSBS(p)`. -/
noncomputable def minSumRateOp (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (D₁ D₂ : ℝ) : ℝ :=
  sInf { s : ℝ | ∃ R₁ R₂ : ℝ,
    IsBergerTungAchievable (dsbsDist p hp0 hp1) binHamming binHamming R₁ R₂ D₁ D₂ ∧
    s = R₁ + R₂ }

/-- Minimum Berger–Tung closure sum rate `R_sum^{BT}(D₁, D₂)` for `DSBS(p)`. -/
noncomputable def minSumRateBT (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (D₁ D₂ : ℝ) : ℝ :=
  sInf { s : ℝ | ∃ R₁ R₂ : ℝ,
    InBergerTungClosure (dsbsDist p hp0 hp1) binHamming binHamming R₁ R₂ D₁ D₂ ∧
    s = R₁ + R₂ }

/-- Classical Berger–Tung outer bound with finite time-sharing variable `Q ⊥ (X₁, X₂)`
    (Definition 1(2) of `main.tex`), built directly on `InfoTheory.Bridge.bergerTungOuterBound`. -/
def InBergerTungOuterRegion {X₁ X₂ Xh₁ Xh₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Xh₁] [Fintype Xh₂]
    (P : ProbDist (X₁ × X₂)) (d₁ : Distortion X₁ Xh₁) (d₂ : Distortion X₂ Xh₂)
    (R₁ R₂ D₁ D₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧
  ∃ (m : ℕ) (w r₁ r₂ δ₁ δ₂ : Fin m → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i : Fin m, w i = 1) ∧
    (∀ i, (r₁ i, r₂ i) ∈ bergerTungOuterBound P d₁ d₂ (δ₁ i) (δ₂ i)) ∧
    (∑ i : Fin m, w i * r₁ i) ≤ R₁ ∧
    (∑ i : Fin m, w i * r₂ i) ≤ R₂ ∧
    (∑ i : Fin m, w i * δ₁ i) ≤ D₁ ∧
    (∑ i : Fin m, w i * δ₂ i) ≤ D₂

/-- Minimum sum rate over the classical Berger–Tung short-Markov-chain outer bound. -/
noncomputable def minSumRateBTOut (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (D₁ D₂ : ℝ) : ℝ :=
  sInf { s : ℝ | ∃ R₁ R₂ : ℝ,
    InBergerTungOuterRegion (dsbsDist p hp0 hp1) binHamming binHamming R₁ R₂ D₁ D₂ ∧
    s = R₁ + R₂ }

/-- Single-letter Courtade–Weissman logarithmic-loss + Fano component for `DSBS(p)`:
    long Markov chain `U₁ - X₁ - X₂ - U₂`, `H(X_j | U₁, U₂) ≤ h(δ_j)`, and BT pentagon rates. -/
def cwFanoComponent (P : ProbDist (Bool × Bool)) (δ₁ δ₂ : ℝ) : Set (ℝ × ℝ) :=
  { r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
    ∃ (kU₁ kU₂ : ℕ) (Q : ProbDist (Bool × Bool × Fin kU₁ × Fin kU₂)),
      Q.map (fun t => (t.1, t.2.1)) = P ∧
      condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0 ∧
      condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0 ∧
      condEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) ≤ binaryEntropy δ₁ ∧
      condEntropy (Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) ≤ binaryEntropy δ₂ ∧
      r.1 ≥ condMutualInfo (Q.map (fun t => (t.1, t.2.2.1, t.2.2.2))) ∧
      r.2 ≥ condMutualInfo (Q.map (fun t => (t.2.1, t.2.2.2, t.2.2.1))) ∧
      r.1 + r.2 ≥ mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) }

/-- Courtade–Weissman log-loss + Fano outer bound region with finite time-sharing `Q ⊥ (X₁, X₂)`
    (Definition 1(3) of `main.tex`, requiring `H(X_j | U₁, U₂, Q) ≤ h(D_j)`). -/
def InCWFanoRegion (P : ProbDist (Bool × Bool)) (R₁ R₂ D₁ D₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧
  ∃ (m : ℕ) (w r₁ r₂ : Fin m → ℝ)
    (kU₁ kU₂ : Fin m → ℕ)
    (Q : ∀ i : Fin m, ProbDist (Bool × Bool × Fin (kU₁ i) × Fin (kU₂ i))),
    (∀ i, 0 ≤ w i) ∧ (∑ i : Fin m, w i = 1) ∧
    (∀ i, (Q i).map (fun t => (t.1, t.2.1)) = P) ∧
    (∀ i, condMutualInfo ((Q i).map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0) ∧
    (∀ i, condMutualInfo ((Q i).map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0) ∧
    (∑ i : Fin m, w i * condEntropy ((Q i).map (fun t => (t.1, (t.2.2.1, t.2.2.2))))) ≤
      binaryEntropy D₁ ∧
    (∑ i : Fin m, w i * condEntropy ((Q i).map (fun t => (t.2.1, (t.2.2.1, t.2.2.2))))) ≤
      binaryEntropy D₂ ∧
    (∀ i, r₁ i ≥ condMutualInfo ((Q i).map (fun t => (t.1, t.2.2.1, t.2.2.2)))) ∧
    (∀ i, r₂ i ≥ condMutualInfo ((Q i).map (fun t => (t.2.1, t.2.2.2, t.2.2.1)))) ∧
    (∀ i, r₁ i + r₂ i ≥ mutualInfo ((Q i).map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))))) ∧
    (∑ i : Fin m, w i * r₁ i) ≤ R₁ ∧
    (∑ i : Fin m, w i * r₂ i) ≤ R₂

/-- Minimum sum rate over the Courtade–Weissman log-loss + Fano outer bound. -/
noncomputable def minSumRateCWFano (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (D₁ D₂ : ℝ) : ℝ :=
  sInf { s : ℝ | ∃ R₁ R₂ : ℝ,
    InCWFanoRegion (dsbsDist p hp0 hp1) R₁ R₂ D₁ D₂ ∧ s = R₁ + R₂ }

/-- Centralized joint rate–distortion function `R_{X₁, X₂}(D₁, D₂)` for `DSBS(p)`
    under separate Hamming distortions. -/
noncomputable def centralizedRD (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (D₁ D₂ : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ Q : ProbDist ((Bool × Bool) × (Bool × Bool)),
    Q.fst = dsbsDist p hp0 hp1 ∧
    (∑ t : (Bool × Bool) × (Bool × Bool), Q.pmf t * binHamming.dist t.1.1 t.2.1) ≤ D₁ ∧
    (∑ t : (Bool × Bool) × (Bool × Bool), Q.pmf t * binHamming.dist t.1.2 t.2.2) ≤ D₂ ∧
    r = mutualInfo Q }

/-! ### 3. Basic Identities -/

theorem probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

theorem map_fst_eq_fst {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.map Prod.fst = P.fst := by
  classical
  refine probDist_ext fun a => ?_
  unfold ProbDist.map ProbDist.fst; dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem map_snd_eq_snd {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.map Prod.snd = P.snd := by
  classical
  refine probDist_ext fun b => ?_
  unfold ProbDist.map ProbDist.snd; dsimp only
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single b]
  · simp
  · intro b' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

theorem boolSign_abs (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

theorem dsbsDist_pmf_sign (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x₁ x₂ : Bool) :
    (dsbsDist p hp0 hp1).pmf (x₁, x₂) = (1 + rho p * boolSign x₁ * boolSign x₂) / 4 := by
  cases x₁ <;> cases x₂ <;> simp [dsbsDist, rho, boolSign] <;> ring

theorem shannonEntropy_dsbs (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    shannonEntropy (dsbsDist p hp0 hp1) = 1 + binaryEntropy p := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hhalf : ∀ q : ℝ, 0 ≤ q → negPLogP (q / 2) = q / 2 + negPLogP q / 2 := by
    intro q hq
    rcases hq.eq_or_lt with rfl | hqpos
    · simp [negPLogP]
    · have hq2 : 0 < q / 2 := by linarith
      simp only [negPLogP, not_le.mpr hq2, not_le.mpr hqpos, ↓reduceIte, log2]
      rw [Real.log_div hqpos.ne' two_ne_zero]
      field_simp [hlog2]
      ring
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, dsbsDist, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
  rw [hhalf (1 - p) (by linarith), hhalf p hp0]
  unfold binaryEntropy
  ring

theorem gRho_sq (ρ : ℝ) (hρ0 : 0 ≤ ρ) : gRho ρ ^ 2 = 4 * kappa ρ := by
  unfold gRho kappa
  rcases le_total (Real.sqrt 2) (1 + ρ) with h | h
  · rw [max_eq_right h]
    have hsq : 2 ≤ (1 + ρ) ^ 2 := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg 2) h
      rwa [Real.mul_self_sqrt (by norm_num), ← sq] at this
    rw [max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h]
    have hsq : (1 + ρ) ^ 2 ≤ 2 := by
      have := mul_self_le_mul_self (by linarith) h
      rwa [Real.mul_self_sqrt (by norm_num), ← sq] at this
    rw [max_eq_left (by linarith), Real.sq_sqrt (by norm_num)]
    ring

theorem gRho_eq_two_mul_sqrt_kappa (ρ : ℝ) (hρ0 : 0 ≤ ρ) :
    gRho ρ = 2 * Real.sqrt (kappa ρ) := by
  have hg : 0 ≤ gRho ρ := le_trans (Real.sqrt_nonneg 2) (le_max_left _ _)
  have hk : 0 ≤ kappa ρ := le_trans (by norm_num) (le_max_left _ _)
  rw [← Real.sqrt_sq hg, gRho_sq ρ hρ0, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem rhoStar_sq : rhoStar ^ 2 = 3 - 2 * Real.sqrt 2 := by
  unfold rhoStar
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem rhoStar_ident : 2 * rhoStar + rhoStar ^ 2 = 1 := by
  unfold rhoStar
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem one_add_rhoStar_sq : (1 + rhoStar) ^ 2 = 2 := by
  unfold rhoStar
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem rhoStar_pos : 0 < rhoStar := by
  unfold rhoStar
  have : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem rhoStar_lt_one : rhoStar < 1 := by
  unfold rhoStar
  have : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem rho_pStar : rho pStar = rhoStar := by
  unfold rho pStar rhoStar
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hne]
  linarith

theorem cBT_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : 0 < cBT p := by
  unfold cBT log2
  have h1 : 0 < 1 - 2 * p := by linarith
  have h2 : 1 < (1 - p) / p := by rw [one_lt_div hp0]; linarith
  exact mul_pos h1 (div_pos (Real.log_pos h2) (Real.log_pos one_lt_two))

theorem minSumRateOp_le_minSumRateBT {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {D₁ D₂ : ℝ} (hD₁0 : 0 ≤ D₁) (hD₁1 : D₁ ≤ 1 / 2) (hD₂0 : 0 ≤ D₂) (hD₂1 : D₂ ≤ 1 / 2) :
    minSumRateOp p hp0 hp1 D₁ D₂ ≤ minSumRateBT p hp0 hp1 D₁ D₂ := by
  unfold minSumRateOp minSumRateBT
  have hne_bt : { s : ℝ | ∃ R₁ R₂ : ℝ,
      InBergerTungClosure (dsbsDist p hp0 hp1) binHamming binHamming R₁ R₂ D₁ D₂ ∧
      s = R₁ + R₂ }.Nonempty := by
    refine ⟨2, 1, 1, ?_, by ring⟩
    intro ε hε
    have hsw := InfoTheory.Known.Certificates.MultiterminalSourceCoding.slepianWolf_subset_bergerTungInnerBound
      (dsbsDist p hp0 hp1) binHamming binHamming (fun _ => by simp [binHamming])
      (fun _ => by simp [binHamming])
    -- Use the (1/2, 1/2) or Slepian-Wolf lossless point; lossless point (1, 1) has D=0 ≤ D_i
    have hmem : (1, 1) ∈ bergerTungInnerBound (dsbsDist p hp0 hp1) binHamming binHamming 0 0 := by
      apply hsw
      refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
      · have := InfoTheory.Known.condEntropy_le_entropy_fst (dsbsDist p hp0 hp1)
        have hfst : shannonEntropy (dsbsDist p hp0 hp1).fst = 1 := by
          have : (dsbsDist p hp0 hp1).fst = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) :=
            probDist_ext fun b => by cases b <;> simp [ProbDist.fst, dsbsDist, ProbDist.bernoulli] <;> ring
          rw [this, InfoTheory.Known.shannonEntropy_bernoulli, InfoTheory.Known.binaryEntropy_half]
        linarith
      · have := InfoTheory.Known.condEntropy_le_entropy_fst ((dsbsDist p hp0 hp1).map Prod.swap)
        have hfst : shannonEntropy ((dsbsDist p hp0 hp1).map Prod.swap).fst = 1 := by
          have : ((dsbsDist p hp0 hp1).map Prod.swap).fst =
              ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) := by
            rw [← map_fst_eq_fst, map_comp_eq]
            have : (dsbsDist p hp0 hp1).map (Prod.fst ∘ Prod.swap) = (dsbsDist p hp0 hp1).snd := by
              rw [← map_snd_eq_snd]; rfl
            rw [this]
            exact probDist_ext fun b => by
              cases b <;> simp [ProbDist.snd, dsbsDist, ProbDist.bernoulli] <;> ring
          rw [this, InfoTheory.Known.shannonEntropy_bernoulli, InfoTheory.Known.binaryEntropy_half]
        linarith
      · rw [shannonEntropy_dsbs p hp0 hp1]
        have := InfoTheory.Known.binaryEntropy_le_one hp0 hp1
        linarith
    exact ⟨1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0,
      fun _ => zero_le_one, by simp, fun _ => hmem,
      by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
  have hbdd : BddBelow { s : ℝ | ∃ R₁ R₂ : ℝ,
      IsBergerTungAchievable (dsbsDist p hp0 hp1) binHamming binHamming R₁ R₂ D₁ D₂ ∧
      s = R₁ + R₂ } := by
    refine ⟨0, ?_⟩
    rintro s ⟨R₁, R₂, ⟨hR₁, hR₂, -⟩, rfl⟩
    linarith
  refine csInf_le_csInf hbdd hne_bt ?_
  rintro s ⟨R₁, R₂, hclos, rfl⟩
  -- Nonnegativity of R₁, R₂ from InBergerTungClosure
  have hR₁ : 0 ≤ R₁ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, w, r₁, _, _, _, hw0, _, hmem, hr₁, -, -, -⟩ := hclos ε hε
    have : 0 ≤ ∑ i : Fin m, w i * r₁ i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hmem i).1
    linarith
  have hR₂ : 0 ≤ R₂ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, w, _, r₂, _, _, hw0, _, hmem, -, hr₂, -, -⟩ := hclos ε hε
    have : 0 ≤ ∑ i : Fin m, w i * r₂ i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hmem i).2.1
    linarith
  exact ⟨R₁, R₂, bergerTung_inner_closure_achievability _ _ _ hR₁ hR₂ hclos, rfl⟩

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
