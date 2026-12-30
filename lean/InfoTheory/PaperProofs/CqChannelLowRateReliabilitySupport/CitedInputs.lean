import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.BinaryPeeling

/-!
# Cited inputs (published theorems assumed, not formalized)

Every published theorem that the manuscript uses but that is not re-proved here is stated as a
named `Prop` in this file and enters the Lean theorems as an explicit hypothesis.  No `axiom` is
introduced.

* `HolevoSRMBound` — A. S. Holevo, "Reliability function of general classical-quantum channel",
  IEEE Trans. Inf. Theory 46(6):2256–2261, 2000, Lemma, eq. (7) (version read: arXiv
  quant-ph/9907087v2, 20 Jan 2000, p. 5).  Statement there: for a cq channel with finite input
  alphabet and finite-dimensional output space, and any collection of codewords
  `w¹, …, wᴹ`, there is a decision rule `X` (positive operators with `∑ⱼ Xⱼ ≤ I`) such that
  `Pⱼ(W, X) = 1 - Tr S_{wʲ} Xⱼ ≤ Tr √S_{wʲ} ∑_{l ≠ j} √S_{wˡ}` for `j = 1, …, M`.
  The statement below quantifies over every cq channel, block length and codebook (repetitions
  allowed, as in the source, where a codebook is any collection of codewords).

Sanity instances (non-vacuity): `holevoSRM_one` proves the statement for every codebook of size
one (the rule `X₁ = I` has zero error), and `holevoSRM_const` for every codebook that repeats a
single codeword `M` times (the rule `X_j = I/M`).
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

/-- Conclusion of Holevo's lemma for one channel and one codebook. -/
def HolevoSRMFor {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ} (W : CQChannel X d) (n M : ℕ)
    (L : Fin M → Fin n → X) : Prop :=
  ∃ Λ : Fin M → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ,
    (∀ j, (Λ j).PosSemidef) ∧ (1 - ∑ j, Λ j).PosSemidef ∧
    ∀ j, 1 - (Λ j * prodState W (L j)).trace.re ≤
      ∑ l ∈ Finset.univ.erase j,
        (CFC.sqrt (prodState W (L j)) * CFC.sqrt (prodState W (L l))).trace.re

/-- **Holevo (2000), Lemma, eq. (7)** (cited input).  For every cq channel with finite input
alphabet and output space `ℂ^d`, every block length `n` and every codebook `w¹, …, wᴹ`
there is a decision rule `{Λⱼ}` (`Λⱼ ≥ 0`, `∑ Λⱼ ≤ I`) with
`1 - Tr(Λⱼ S_{wʲ}) ≤ Tr √S_{wʲ} ∑_{l≠j} √S_{wˡ}`. -/
def HolevoSRMBound : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (d : ℕ) (W : CQChannel X d) (n M : ℕ)
    (L : Fin M → Fin n → X), HolevoSRMFor W n M L

/-- Non-vacuity check: Holevo's bound holds for every codebook of size one. -/
theorem holevoSRM_one {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ} (W : CQChannel X d)
    (n : ℕ) (L : Fin 1 → Fin n → X) : HolevoSRMFor W n 1 L := by
  refine ⟨fun _ => 1, fun _ => Matrix.PosSemidef.one, ?_, fun j => ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton, sub_self]
    exact Matrix.PosSemidef.zero
  · have : Finset.univ.erase j = ∅ := by
      ext l; simp [Fin.fin_one_eq_zero l, Fin.fin_one_eq_zero j]
    rw [this, Finset.sum_empty, Matrix.one_mul, prodState_eq_tensor, trace_tensorMat]
    simp [W.trace_one]

/-- Second non-vacuity check, with any number of messages: Holevo's bound holds for every codebook
that repeats one codeword `M` times (rule `Λ_j = I/M`; both sides are explicit). -/
theorem holevoSRM_const {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ} (W : CQChannel X d)
    (n M : ℕ) (w : Fin n → X) : HolevoSRMFor W n M (fun _ => w) := by
  have htr : (prodState W w).trace = 1 := prodState_trace W w
  have hsq : CFC.sqrt (prodState W w) * CFC.sqrt (prodState W w) = prodState W w :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (prodState_psd W w))
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨fun _ => 1, fun _ => Matrix.PosSemidef.one, by simpa using Matrix.PosSemidef.one,
      fun j => j.elim0⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨fun _ => ((M : ℝ)⁻¹) • 1, fun _ => Matrix.PosSemidef.one.smul (by positivity), ?_,
    fun j => ?_⟩
  · have h1 : ∑ _j : Fin M, ((M : ℝ)⁻¹) • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, mul_inv_cancel₀ hM'.ne', one_smul]
    rw [h1, sub_self]; exact Matrix.PosSemidef.zero
  · beta_reduce
    rw [hsq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, htr]
    have h2 : (((M : ℝ)⁻¹) • (1 : ℂ)).re = (M : ℝ)⁻¹ := by simp
    rw [h2, nsmul_eq_mul, Nat.cast_sub hM, Complex.one_re, mul_one, Nat.cast_one]
    have h3 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h4 : (M : ℝ)⁻¹ * M = 1 := inv_mul_cancel₀ hM'.ne'
    have h5 : (0 : ℝ) < (M : ℝ)⁻¹ := by positivity
    nlinarith [mul_nonneg h5.le (sub_nonneg.mpr h3), sq_nonneg ((M : ℝ) - 1),
      mul_nonneg h5.le (sq_nonneg ((M : ℝ) - 1))]

end InfoTheory.PaperProofs.CqChannelLowRateReliability
