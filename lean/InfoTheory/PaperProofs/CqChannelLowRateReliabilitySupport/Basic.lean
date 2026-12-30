import Mathlib

/-!
# Classical–quantum channels, codes, reliability branches and pair energy

Basic objects of the manuscript "Exact Subcritical Reliability of Binary-Input
Classical–Quantum Channels" (Section II).

* `CQChannel X d`: a map `x ↦ ρ x` into density matrices on `ℂ^d`.
* `prodState W w`: the product output `ρ_{w 1} ⊗ ⋯ ⊗ ρ_{w n}`, a matrix indexed by
  `Fin n → Fin d` with entries `∏ t, ρ (w t) (a t) (b t)`.
* `Code W n M`: `M` codewords of length `n` and a POVM (`Λ i ≥ 0`, `∑ Λ i = 1`).
* `PeStar W n M`: infimum over all `(n, M)` codes of the maximal error probability.
* `Eminus`, `Eplus`: `liminf` / `limsup` of `-(1/n) ln P_e^*(n, ⌈e^{nR}⌉)` (valued in `EReal`;
  the exponent of a zero error probability is `+∞`).
* `affinity W x y = Tr(√ρx √ρy)`, the pair energy `S(L)` of a list, `SStar`, `Fminus`, `Fplus`.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Filter

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

/-! ## General matrix facts -/

section MatrixFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Tr(A B) ≥ 0` (as a complex number) for positive semidefinite `A`, `B`. -/
lemma trace_mul_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  have hs : CFC.sqrt B * CFC.sqrt B = B :=
    CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB)
  have hsH : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hP : ((CFC.sqrt B)ᴴ * A * CFC.sqrt B).PosSemidef := hA.conjTranspose_mul_mul_same _
  have := hP.trace_nonneg
  rw [hsH, Matrix.trace_mul_cycle, hs] at this
  rwa [Matrix.trace_mul_comm] at this

lemma trace_mul_re_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  have := trace_mul_nonneg hA hB
  exact (Complex.nonneg_iff.mp this).1

lemma trace_re_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).1

end MatrixFacts

/-! ## Channels and product states -/

/-- A classical–quantum channel with finite input alphabet `X` and output space `ℂ^d`. -/
structure CQChannel (X : Type*) (d : ℕ) where
  /-- Output state of input letter `x`. -/
  ρ : X → Matrix (Fin d) (Fin d) ℂ
  psd : ∀ x, (ρ x).PosSemidef
  trace_one : ∀ x, (ρ x).trace = 1

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}

/-- Product output state `σ(x^n) = ρ_{x_1} ⊗ ⋯ ⊗ ρ_{x_n}` on `(ℂ^d)^{⊗ n}`, indexed by
`Fin n → Fin d`. -/
def prodState (W : CQChannel X d) {n : ℕ} (w : Fin n → X) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of fun a b => ∏ t, W.ρ (w t) (a t) (b t)

/-! ## Codes, error probabilities and reliability branches -/

/-- An `(n, M)` code: an indexed list of codewords and a POVM on `(ℂ^d)^{⊗ n}`. -/
structure Code (W : CQChannel X d) (n M : ℕ) where
  word : Fin M → Fin n → X
  meas : Fin M → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ
  meas_psd : ∀ i, (meas i).PosSemidef
  meas_sum : ∑ i, meas i = 1

/-- Conditional error probability `p_e(i) = 1 - Tr(Λ_i σ_i)`. -/
noncomputable def Code.errProb {W : CQChannel X d} {n M : ℕ} (C : Code W n M) (i : Fin M) : ℝ :=
  1 - (C.meas i * prodState W (C.word i)).trace.re

/-- Maximal error probability of a code. -/
noncomputable def Code.maxErr {W : CQChannel X d} {n M : ℕ} (C : Code W n M) : ℝ :=
  ⨆ i, C.errProb i

/-- `P_e^*(n, M)`: infimum of the maximal error probability over all `(n, M)` codes. -/
noncomputable def PeStar (W : CQChannel X d) (n M : ℕ) : ℝ :=
  ⨅ C : Code W n M, C.maxErr

/-- The normalized exponent `-(1/n) ln p`, with value `+∞` when `p ≤ 0`. -/
noncomputable def expo (p : ℝ) (n : ℕ) : EReal :=
  if p ≤ 0 then ⊤ else ((-Real.log p / n : ℝ) : EReal)

/-- Message-set size `⌈e^{nR}⌉`. -/
noncomputable def msgSize (R : ℝ) (n : ℕ) : ℕ := ⌈Real.exp (n * R)⌉₊

/-- Lower reliability branch `E_-(R) = liminf -(1/n) ln P_e^*(n, ⌈e^{nR}⌉)`. -/
noncomputable def Eminus (W : CQChannel X d) (R : ℝ) : EReal :=
  liminf (fun n => expo (PeStar W n (msgSize R n)) n) atTop

/-- Upper reliability branch `E_+(R) = limsup -(1/n) ln P_e^*(n, ⌈e^{nR}⌉)`. -/
noncomputable def Eplus (W : CQChannel X d) (R : ℝ) : EReal :=
  limsup (fun n => expo (PeStar W n (msgSize R n)) n) atTop

/-! ## Bhattacharyya affinity and pair energy -/

/-- Quantum Bhattacharyya affinity `z_{xy} = Tr(√ρx √ρy)` (real part; it is real). -/
noncomputable def affinity (W : CQChannel X d) (x y : X) : ℝ :=
  (CFC.sqrt (W.ρ x) * CFC.sqrt (W.ρ y)).trace.re

/-- Product affinity `e^{-d_{ij}} = ∏_t z_{x_t(i) x_t(j)}` of two words (additive distance
`d_{ij} = ∑_t d_{x_t(i), x_t(j)}`). -/
noncomputable def affProd (W : CQChannel X d) {n : ℕ} (u v : Fin n → X) : ℝ :=
  ∏ t, affinity W (u t) (v t)

/-- Normalized pair energy `S(L) = (1/M) ∑_{i<j} e^{-d_{ij}}`. -/
noncomputable def pairEnergy (W : CQChannel X d) {n M : ℕ} (L : Fin M → Fin n → X) : ℝ :=
  (1 / (M : ℝ)) * ∑ i, ∑ j, if i < j then affProd W (L i) (L j) else 0

/-- Minimal pair energy over lists of size `M` (a minimum over a finite set). -/
noncomputable def SStar (W : CQChannel X d) (n M : ℕ) : ℝ :=
  ⨅ L : Fin M → Fin n → X, pairEnergy W L

/-- `F_-(R) = liminf -(1/n) ln min_{|L| = ⌈e^{nR}⌉} S(L)`. -/
noncomputable def Fminus (W : CQChannel X d) (R : ℝ) : EReal :=
  liminf (fun n => expo (SStar W n (msgSize R n)) n) atTop

/-- `F_+(R) = limsup -(1/n) ln min_{|L| = ⌈e^{nR}⌉} S(L)`. -/
noncomputable def Fplus (W : CQChannel X d) (R : ℝ) : EReal :=
  limsup (fun n => expo (SStar W n (msgSize R n)) n) atTop

/-! ## First properties -/

section Props

variable (W : CQChannel X d)


/-- The affinity is symmetric. -/
lemma affinity_symm (x y : X) : affinity W x y = affinity W y x := by
  unfold affinity; rw [Matrix.trace_mul_comm]

/-- `z_{xx} = Tr ρ_x = 1`. -/
lemma affinity_self (x : X) : affinity W x x = 1 := by
  unfold affinity
  rw [CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (W.psd x)), W.trace_one]
  simp

/-- `z_{xy} ≥ 0`. -/
lemma affinity_nonneg (x y : X) : 0 ≤ affinity W x y :=
  trace_mul_re_nonneg (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))

lemma affProd_nonneg {n : ℕ} (u v : Fin n → X) : 0 ≤ affProd W u v :=
  Finset.prod_nonneg fun t _ => affinity_nonneg W _ _

lemma affProd_symm {n : ℕ} (u v : Fin n → X) : affProd W u v = affProd W v u := by
  unfold affProd; exact Finset.prod_congr rfl fun t _ => affinity_symm W _ _

lemma pairEnergy_nonneg {n M : ℕ} (L : Fin M → Fin n → X) : 0 ≤ pairEnergy W L := by
  unfold pairEnergy
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs
  · exact affProd_nonneg W _ _
  · exact le_rfl

end Props

end InfoTheory.PaperProofs.CqChannelLowRateReliability
