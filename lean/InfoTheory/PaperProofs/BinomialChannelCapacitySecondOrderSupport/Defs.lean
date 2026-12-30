import Mathlib

/-!
# The binomial channel and its Poisson boundary layer: definitions

All measures live on `ℝ`. A prior is a probability measure on `ℝ` that is null outside `[0,1]`.
Logarithms are natural.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-! ### The binomial channel -/

/-- Binomial probability `C(n,s) p^s (1-p)^(n-s)`; it is `0` for `s > n`. -/
noncomputable def binW (n : ℕ) (p : ℝ) (s : ℕ) : ℝ :=
  (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s)

/-- Output of the channel for an input measure `ν`: `W_n ν (s) = ∫ W_{n,p}(s) ν(dp)`. -/
noncomputable def out (n : ℕ) (ν : Measure ℝ) (s : ℕ) : ℝ := ∫ p, binW n p s ∂ν

/-- `D(Bin(n,p) ‖ Q) = ∑_{s ≤ n} W_{n,p}(s) ln (W_{n,p}(s)/Q(s))` (nats). -/
noncomputable def kl (n : ℕ) (p : ℝ) (Q : ℕ → ℝ) : ℝ :=
  ∑ s ∈ Finset.range (n + 1), binW n p s * Real.log (binW n p s / Q s)

/-- Mutual information `I_n(π) = ∫ D(W_{n,p} ‖ W_n π) π(dp)` (nats). -/
noncomputable def mi (n : ℕ) (π : Measure ℝ) : ℝ := ∫ p, kl n p (out n π) ∂π

/-- A finite nonnegative measure on `[0,1]`. -/
structure IsInput (ν : Measure ℝ) : Prop where
  finite : IsFiniteMeasure ν
  supp : ν (Icc 0 1)ᶜ = 0

/-- A prior: a probability measure on `[0,1]`. -/
structure IsPrior (π : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure π
  supp : π (Icc 0 1)ᶜ = 0

/-- The capacity `C_n` of the binomial channel (nats). It is a maximum: see `exists_isCapAch`. -/
noncomputable def Cap (n : ℕ) : ℝ := sSup {I : ℝ | ∃ π : Measure ℝ, IsPrior π ∧ I = mi n π}

/-- `π` is a capacity-achieving prior. -/
def IsCapAch (n : ℕ) (π : Measure ℝ) : Prop := IsPrior π ∧ mi n π = Cap n

/-! ### Harmonic weights -/

/-- Harmonic number `H_j` as a real number. -/
noncomputable def Hn (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, 1 / ((i : ℝ) + 1)

/-- `h_0 = 0`, `h_s = s H_{s-1}`. -/
noncomputable def hh (s : ℕ) : ℝ := (s : ℝ) * Hn (s - 1)

/-- `d_s = exp(h_s - (1+γ)s)/s!`. -/
noncomputable def dd (s : ℕ) : ℝ :=
  Real.exp (hh s - (1 + Real.eulerMascheroniConstant) * s) / (s.factorial : ℝ)

/-- `q_s = (2e)^{-1/2} 4^{-s} C(2s,s)`. -/
noncomputable def qq (s : ℕ) : ℝ :=
  1 / √(2 * Real.exp 1) * (((2 * s).choose s : ℝ) / 4 ^ s)

/-- `v_{n,s} = C(n,s) exp(h_s + h_{n-s} - h_n)`. -/
noncomputable def vv (n s : ℕ) : ℝ :=
  (n.choose s : ℝ) * Real.exp (hh s + hh (n - s) - hh n)

/-- `Z_n = ∑_{s ≤ n} v_{n,s}`. -/
noncomputable def ZZ (n : ℕ) : ℝ := ∑ s ∈ Finset.range (n + 1), vv n s

/-- `R_n^L(p) = n p ∫_p^1 (1-u)^{n-1} u^{-1} du` (which is `0` at `p = 0`). -/
noncomputable def RL (n : ℕ) (p : ℝ) : ℝ := n * p * ∫ u in p..1, (1 - u) ^ (n - 1) / u

/-- `R_n(p) = R_n^L(p) + R_n^L(1-p)`. -/
noncomputable def RR (n : ℕ) (p : ℝ) : ℝ := RL n p + RL n (1 - p)

/-- The relative-entropy integrand `H(a,b) = a ln(a/b) - a + b`. -/
noncomputable def Hent (a b : ℝ) : ℝ := a * Real.log (a / b) - a + b

/-- The convex functional `F_n(ν) = ∑_{s ≤ n} H(W_n ν(s), v_{n,s}) + ∫ R_n dν`. -/
noncomputable def Fn (n : ℕ) (ν : Measure ℝ) : ℝ :=
  ∑ s ∈ Finset.range (n + 1), Hent (out n ν s) (vv n s) + ∫ p, RR n p ∂ν

/-! ### Poisson objects -/

/-- Poisson kernel `k_s(x) = e^{-x} x^s / s!`. -/
noncomputable def kk (s : ℕ) (x : ℝ) : ℝ := Real.exp (-x) * x ^ s / (s.factorial : ℝ)

/-- `r(x) = x E_1(x) = x ∫_x^∞ e^{-t} t^{-1} dt` (which is `0` at `x = 0`). -/
noncomputable def rr (x : ℝ) : ℝ := x * ∫ t in Ioi x, Real.exp (-t) / t

/-- `K σ (s) = ∫ k_s dσ`. -/
noncomputable def Kop (σ : Measure ℝ) (s : ℕ) : ℝ := ∫ x, kk s x ∂σ

/-- `J_j = {x ≥ 0 : j ≤ √x < j + 1}`. -/
def JJ (j : ℕ) : Set ℝ := {x : ℝ | 0 ≤ x ∧ (j : ℝ) ≤ √x ∧ √x < j + 1}

/-- The class `𝓜` of measures on `[0,∞)` giving uniformly bounded mass to the sets `J_j`. -/
def MemM (σ : Measure ℝ) : Prop :=
  σ (Iio 0) = 0 ∧ ∃ C : ℝ, ∀ j : ℕ, σ (JJ j) ≤ ENNReal.ofReal C

/-- The Poisson functional `F(σ) = ∑_s H(Kσ(s), d_s) + ∫ r dσ`, with values in `[0,∞]`. -/
noncomputable def FF (σ : Measure ℝ) : ℝ≥0∞ :=
  ∑' s : ℕ, ENNReal.ofReal (Hent (Kop σ s) (dd s)) + ∫⁻ x, ENNReal.ofReal (rr x) ∂σ

/-- `B = inf_{σ ∈ 𝓜} F(σ)` in `[0,∞]`. -/
noncomputable def BB : ℝ≥0∞ := ⨅ σ : {σ : Measure ℝ // MemM σ}, FF σ.1

/-- `κ = √(8e/π) (∑_s (d_s - q_s) - B)`. -/
noncomputable def kappa : ℝ :=
  √(8 * Real.exp 1 / Real.pi) * (∑' s : ℕ, (dd s - qq s) - BB.toReal)

/-! ### Rescaled priors and vague convergence -/

/-- The scaled optimal measure `ν_n^* = e^{C_n} π`. -/
noncomputable def nuStar (n : ℕ) (π : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (Cap n)) • π

/-- Image of `ν` under `p ↦ n p`. -/
noncomputable def imL (n : ℕ) (ν : Measure ℝ) : Measure ℝ := ν.map (fun p => (n : ℝ) * p)

/-- Image of `ν` under `p ↦ n (1 - p)`. -/
noncomputable def imR (n : ℕ) (ν : Measure ℝ) : Measure ℝ := ν.map (fun p => (n : ℝ) * (1 - p))

/-- Vague convergence along a filter: convergence of integrals of continuous compactly supported
functions. For measures on `[0,∞)`, embedded in `ℝ`, this is vague convergence on `[0,∞)`. -/
def VagueTendsto {ι : Type*} (μ : ι → Measure ℝ) (l : Filter ι) (σ : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun i => ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂σ))

/-- Scaled optimal outputs `a_{n,s} = e^{C_n} Q_n^*(s)`. -/
noncomputable def aa (n : ℕ) (π : Measure ℝ) (s : ℕ) : ℝ := Real.exp (Cap n) * out n π s

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
