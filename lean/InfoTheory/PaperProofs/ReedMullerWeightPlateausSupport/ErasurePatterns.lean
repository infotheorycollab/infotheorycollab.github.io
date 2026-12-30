import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.BinaryPartition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Finite erasure patterns and the canonical extrinsic EXIT functions. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set
open scoped Topology
open scoped BigOperators Classical
open CssStabilizerGvBarriers

/-- One means "erased" in a fixed pattern, independently in each coordinate. -/
noncomputable def erasureMass {ι : Type*} [Fintype ι] (p : ℝ) (e : ι → Bool) : ℝ :=
  ∏ i, if e i then p else 1 - p

theorem erasureMass_nonneg {ι : Type*} [Fintype ι] {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (e : ι → Bool) : 0 ≤ erasureMass p e := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith [hp.1, hp.2]

theorem erasureMass_pos {ι : Type*} [Fintype ι] {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (e : ι → Bool) : 0 < erasureMass p e := by
  apply Finset.prod_pos
  intro i _
  split_ifs <;> linarith [hp.1, hp.2]

theorem erasureMass_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ e : ι → Bool, erasureMass p e = 1 := by
  classical
  unfold erasureMass
  rw [← Fintype.prod_sum (fun _ : ι => fun b : Bool => if b then p else 1-p)]
  simp

theorem erasureMass_differentiable {ι : Type*} [Fintype ι] (e : ι → Bool) :
    Differentiable ℝ (fun p => erasureMass p e) := by
  unfold erasureMass
  apply Differentiable.fun_finsetProd
  intro i _
  cases h : e i
  · have hconst : Differentiable ℝ (fun _ : ℝ => (1:ℝ)) := differentiable_const 1
    have hd : Differentiable ℝ (fun p : ℝ => (1:ℝ) - p) := hconst.sub differentiable_id
    simpa only [h, Bool.false_eq_true, ite_false] using hd
  · simpa [h] using (differentiable_id : Differentiable ℝ (fun p : ℝ => p))

abbrev OtherCoord {n : ℕ} (i : Fin n) := {j : Fin n // j ≠ i}

/-- The extrinsic bit-MAP test fails precisely when a kernel word can flip
the missing coordinate while preserving all unerased observations. -/
def extrinsicFailure {n : ℕ} (C : BitSubspace n) (i : Fin n)
    (e : OtherCoord i → Bool) : Prop :=
  ∃ c : C, c.val i = 1 ∧ ∀ j : OtherCoord i, e j = false → c.val j.val = 0

theorem extrinsicFailure_mono {n : ℕ} (C : BitSubspace n) (i : Fin n)
    {e f : OtherCoord i → Bool} (h : ∀ j, f j = false → e j = false) :
    extrinsicFailure C i e → extrinsicFailure C i f := by
  rintro ⟨c, hi, hc⟩
  exact ⟨c, hi, fun j hj => hc j (h j hj)⟩

noncomputable def extrinsicExit {n : ℕ} (C : BitSubspace n) (i : Fin n) (p : ℝ) : ℝ := by
  classical
  exact ∑ e : OtherCoord i → Bool, if extrinsicFailure C i e then erasureMass p e else 0

theorem extrinsicExit_differentiable {n : ℕ} (C : BitSubspace n) (i : Fin n) :
    Differentiable ℝ (extrinsicExit C i) := by
  classical
  unfold extrinsicExit
  have hs (e : OtherCoord i → Bool) :
      Differentiable ℝ (fun p => if extrinsicFailure C i e then erasureMass p e else 0) := by
    by_cases h : extrinsicFailure C i e
    · simpa [h] using erasureMass_differentiable e
    · simpa [h] using (differentiable_const : Differentiable ℝ (fun _ : ℝ => (0:ℝ)))
  have he : (∑ e : OtherCoord i → Bool,
      (fun p => if extrinsicFailure C i e then erasureMass p e else (0:ℝ))) =
      fun p => ∑ e : OtherCoord i → Bool, if extrinsicFailure C i e then erasureMass p e else 0 := by
    funext p
    rw [Finset.sum_apply]
  rw [← he]
  exact Differentiable.sum (u := Finset.univ) (fun e _ => hs e)

theorem extrinsicExit_range {n : ℕ} (C : BitSubspace n) (i : Fin n)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) : extrinsicExit C i p ∈ Set.Icc 0 1 := by
  classical
  unfold extrinsicExit
  constructor
  · exact Finset.sum_nonneg fun e _ => by
      split_ifs
      · exact erasureMass_nonneg hp e
      · exact le_rfl
  · rw [← erasureMass_sum (ι := OtherCoord i) p]
    refine Finset.sum_le_sum
      (s := (Finset.univ : Finset (OtherCoord i → Bool)))
      (f := fun e => if extrinsicFailure C i e then erasureMass p e else 0)
      (g := fun e => erasureMass p e) ?_
    intro e _
    split_ifs
    · exact le_rfl
    · exact erasureMass_nonneg hp e

/-- Memorylessness gives the full-observation bit-MAP erasure rate as
the erasure probability times the average extrinsic rate. -/
noncomputable def bitMapErasure {n : ℕ} (C : BitSubspace n) (p : ℝ) : ℝ :=
  p * (∑ i : Fin n, extrinsicExit C i p) / n

noncomputable def codeRate {n : ℕ} (C : BitSubspace n) : ℝ :=
  (Module.finrank (ZMod 2) C : ℝ) / n

/-- Kernel of the observation map for a fixed erasure pattern. -/
def erasedSubcode {n : ℕ} (C : BitSubspace n) (e : Fin n → Bool) : BitSubspace n where
  carrier := {c | c ∈ C ∧ ∀ i, e i = false → c i = 0}
  add_mem' := by
    rintro c d ⟨hc, hce⟩ ⟨hd, hde⟩
    exact ⟨C.add_mem hc hd, fun i hi => by simp [hce i hi, hde i hi]⟩
  zero_mem' := ⟨C.zero_mem, fun _ _ => rfl⟩
  smul_mem' := by
    rintro a c ⟨hc, hce⟩
    exact ⟨C.smul_mem a hc, fun i hi => by simp [hce i hi]⟩

/-- Conditional entropy in bits under uniform input is the mean
dimension of the erasure kernel, since each posterior is uniform on a
coset of that kernel. -/
noncomputable def conditionalErasureEntropy {n : ℕ} (C : BitSubspace n) (p : ℝ) : ℝ :=
  ∑ e : Fin n → Bool, erasureMass p e * (Module.finrank (ZMod 2) (erasedSubcode C e) : ℝ)

/-- The binary q = 2 noisy-function bound in its erasure-kernel
formulation. See Abawonse--Hązła--O'Donnell, arXiv:2508.06940v1,
Theorem 39 and Eq. (147), or Samorodnitsky, arXiv:2010.02721v1,
Proposition 1.3 applied to the dual code. -/
def Q2ErasureBound : Prop :=
  ∀ (n : ℕ) (C : BitSubspace n) (p : ℝ), p ∈ Set.Icc 0 1 →
    Real.log (binWeightEnum C ((2:ℝ)^p - 1)) / Real.log 2 ≤ conditionalErasureEntropy C p

/-- The published area theorem for the average extrinsic bit-MAP EXIT curve. -/
def ExitAreaTheorem : Prop :=
  ∀ (n : ℕ) (C : BitSubspace n), 0 < n →
    (∫ p in (0:ℝ)..1, (∑ i : Fin n, extrinsicExit C i p) / n) = codeRate C

/-- A coordinate permutation acts by relabelling codeword entries. -/
def CodePermutation {n : ℕ} (C : BitSubspace n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ c : BitVector n, c ∈ C ↔ (fun i => c (σ.symm i)) ∈ C

def DoublyTransitive {n : ℕ} (C : BitSubspace n) : Prop :=
  ∀ (i j i' j' : Fin n), i ≠ j → i' ≠ j' →
    ∃ σ : Equiv.Perm (Fin n), CodePermutation C σ ∧ σ i = i' ∧ σ j = j'

/-- Equation (10) of Kudekar--Kumar--Mondelli--Pfister--Şaşoğlu--Urbanke
(author manuscript arXiv:1601.04689v1, Theorem 20 and Eq. (10), p. 8)
in the finite pattern notation above. -/
def PublishedErasureDecay : Prop :=
  ∀ (N : ℕ → ℕ) (C : ∀ m, BitSubspace (N m)) (R : ℝ), R ∈ Ioo 0 1 →
    Tendsto N atTop atTop → Tendsto (fun m => codeRate (C m)) atTop (𝓝 R) →
    (∀ m, DoublyTransitive (C m)) →
    ∀ p ∈ Ioo 0 (1-R), ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
      bitMapErasure (C m) p ≤ (N m : ℝ) ^ (-δ)

open Lean in
run_cmd do
  for name in #[``erasureMass_nonneg, ``erasureMass_pos, ``erasureMass_sum,
      ``erasureMass_differentiable, ``extrinsicFailure_mono,
      ``extrinsicExit_differentiable, ``extrinsicExit_range] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
