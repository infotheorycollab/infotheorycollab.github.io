import Mathlib

/-!
# Binary cyclic codes: basic definitions

A binary cyclic code of length `N` is an `𝔽₂`-subspace of `𝔽₂^{ℤ/N}` that is stable under the
cyclic shift.  We record its dimension, minimum distance, rate and relative minimum distance, and a
few elementary facts (translation invariance, closure under convolution, the averaging principle).
-/

open Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

noncomputable section
open Classical

/-- Hamming weight of a word. -/
def wt {ι K : Type*} [Fintype ι] [Zero K] (c : ι → K) : ℕ :=
  (univ.filter fun j => c j ≠ 0).card

lemma wt_pos {ι K : Type*} [Fintype ι] [Zero K] {c : ι → K} (hc : c ≠ 0) : 0 < wt c := by
  unfold wt
  rw [Finset.card_pos]
  by_contra h
  apply hc
  funext j
  by_contra hj
  exact h ⟨j, by simpa using hj⟩

lemma wt_le_card {ι K : Type*} [Fintype ι] [Zero K] (c : ι → K) : wt c ≤ Fintype.card ι := by
  unfold wt; exact (Finset.card_filter_le _ _).trans (by simp)

lemma wt_eq_zero_iff {ι K : Type*} [Fintype ι] [Zero K] {c : ι → K} : wt c = 0 ↔ c = 0 := by
  constructor
  · intro h; by_contra hc; exact (wt_pos hc).ne' h
  · rintro rfl; simp [wt]

/-- A binary cyclic code of length `N`. -/
structure CyclicCode (N : ℕ) where
  code : Submodule (ZMod 2) (ZMod N → ZMod 2)
  shift_mem : ∀ c ∈ code, (fun j => c (j + 1)) ∈ code

namespace CyclicCode

variable {N : ℕ}

/-- Dimension over `𝔽₂`. -/
def dim (C : CyclicCode N) : ℕ := Module.finrank (ZMod 2) C.code

/-- A code is nonzero if it contains a nonzero word. -/
def IsNonzero (C : CyclicCode N) : Prop := C.code ≠ ⊥

variable [NeZero N]

/-- Minimum Hamming distance (minimum weight of a nonzero codeword). -/
def minDist (C : CyclicCode N) : ℕ := sInf {w | ∃ c ∈ C.code, c ≠ 0 ∧ wt c = w}

/-- Rate `k/N`. -/
def rate (C : CyclicCode N) : ℝ := (C.dim : ℝ) / N

/-- Relative minimum distance `d/N`. -/
def relDist (C : CyclicCode N) : ℝ := (C.minDist : ℝ) / N

lemma minDist_le (C : CyclicCode N) {c : ZMod N → ZMod 2} (hc : c ∈ C.code) (h0 : c ≠ 0) :
    C.minDist ≤ wt c :=
  Nat.sInf_le ⟨c, hc, h0, rfl⟩

lemma exists_nonzero (C : CyclicCode N) (hC : C.IsNonzero) :
    ∃ c ∈ C.code, c ≠ 0 := by
  by_contra h
  push_neg at h
  apply hC
  rw [eq_bot_iff]
  intro c hc
  simp [h c hc]

lemma exists_minDist (C : CyclicCode N) (hC : C.IsNonzero) :
    ∃ c ∈ C.code, c ≠ 0 ∧ wt c = C.minDist := by
  obtain ⟨c, hc, h0⟩ := C.exists_nonzero hC
  have hne : ({w | ∃ c ∈ C.code, c ≠ 0 ∧ wt c = w} : Set ℕ).Nonempty := ⟨wt c, c, hc, h0, rfl⟩
  exact Nat.sInf_mem hne

lemma minDist_pos (C : CyclicCode N) (hC : C.IsNonzero) : 0 < C.minDist := by
  obtain ⟨c, _, h0, h⟩ := C.exists_minDist hC
  rw [← h]; exact wt_pos h0

lemma minDist_le_length (C : CyclicCode N) (hC : C.IsNonzero) : C.minDist ≤ N := by
  obtain ⟨c, _, _, h⟩ := C.exists_minDist hC
  rw [← h]; exact (wt_le_card c).trans (by simp)

lemma dim_le_length (C : CyclicCode N) : C.dim ≤ N := by
  unfold dim
  calc Module.finrank (ZMod 2) C.code ≤ Module.finrank (ZMod 2) (ZMod N → ZMod 2) :=
        Submodule.finrank_le _
    _ = N := by simp

lemma relDist_pos (C : CyclicCode N) (hC : C.IsNonzero) : 0 < C.relDist := by
  unfold relDist
  have := C.minDist_pos hC
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  positivity

lemma relDist_le_one (C : CyclicCode N) (hC : C.IsNonzero) : C.relDist ≤ 1 := by
  unfold relDist
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [div_le_one hN]; exact_mod_cast C.minDist_le_length hC

lemma rate_nonneg (C : CyclicCode N) : 0 ≤ C.rate := by unfold rate; positivity

lemma rate_le_one (C : CyclicCode N) : C.rate ≤ 1 := by
  unfold rate
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [div_le_one hN]; exact_mod_cast C.dim_le_length

lemma relDist_nonneg (C : CyclicCode N) : 0 ≤ C.relDist := by unfold relDist; positivity

/-- Translation invariance. -/
lemma translate_mem (C : CyclicCode N) {c : ZMod N → ZMod 2} (hc : c ∈ C.code) (t : ZMod N) :
    (fun j => c (j + t)) ∈ C.code := by
  have key : ∀ n : ℕ, (fun j => c (j + (n : ZMod N))) ∈ C.code := by
    intro n
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      have := C.shift_mem _ ih
      convert this using 2 with j
      push_cast; ring_nf
  have := key t.val
  simpa [ZMod.natCast_zmod_val] using this

/-- Closure under cyclic convolution with an arbitrary binary word. -/
lemma conv_mem (C : CyclicCode N) {c : ZMod N → ZMod 2} (hc : c ∈ C.code)
    (b : ZMod N → ZMod 2) : (fun j => ∑ i, b i * c (j - i)) ∈ C.code := by
  have : (fun j => ∑ i, b i * c (j - i)) = ∑ i, b i • (fun j => c (j + -i)) := by
    funext j; simp [Finset.sum_apply, sub_eq_add_neg]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (C.translate_mem hc _)

end CyclicCode

/-- Averaging principle: some element of a nonempty finite set has value at most the average. -/
lemma exists_le_average {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℕ) :
    ∃ x ∈ s, f x * s.card ≤ ∑ y ∈ s, f y := by
  by_contra h
  push_neg at h
  have h1 : ∑ y ∈ s, f y * s.card > ∑ y ∈ s, (∑ z ∈ s, f z) :=
    Finset.sum_lt_sum_of_nonempty hs fun y hy => h y hy
  rw [← Finset.sum_mul, Finset.sum_const, smul_eq_mul, mul_comm] at h1
  exact lt_irrefl _ h1

end

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
