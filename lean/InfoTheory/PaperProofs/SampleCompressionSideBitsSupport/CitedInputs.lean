import InfoTheory.Core.Entropy
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.Schemes

/-! Explicit hypothesis structure for the cited external unrefereed preprint
(Cai et al., arXiv:2611.25011, 2026) used solely in Corollary 1(b). -/

namespace InfoTheory.PaperProofs.SampleCompressionSideBits

/-- A binary concept class `C` on `X` has VC dimension at most `d` when no finite
subset of size strictly exceeding `d` is shattered by `C`. -/
def VCDimLe {X : Type*} (C : Set (X → Bool)) (d : ℕ) : Prop :=
  ∀ A : Finset X, (∀ f : A → Bool, ∃ c ∈ C, ∀ x : A, c x = f x) → A.card ≤ d

/-- Hypothesis structure packaging the `(O(d² log² d), O(d log² d))` labeled sample
compression scheme of Cai et al. (2026, unrefereed preprint, arXiv:2611.25011)
for a concept class `C` of VC dimension at most `d ≥ 2`. -/
structure CaiEtAlScheme {X : Type*} (C : Set (X → Bool)) (d : ℕ) where
  c₁ : ℝ
  c₂ : ℝ
  hc₁ : 0 < c₁
  hc₂ : 0 < c₂
  hd : 2 ≤ d
  admits :
    AdmitsCompression C
      ⌈c₁ * (d : ℝ) ^ 2 * (log2 (d : ℝ)) ^ 2⌉₊
      ⌈c₂ * (d : ℝ) * (log2 (d : ℝ)) ^ 2⌉₊

/-- Non-vacuity check: `CaiEtAlScheme` is inhabited on a concrete VC-bounded class. -/
theorem caiEtAlScheme_nonvacuous (X : Type*) (d : ℕ) (hd : 2 ≤ d) :
    Nonempty (CaiEtAlScheme ({fun _ : X => false} : Set (X → Bool)) d) := by
  refine ⟨⟨1, 1, by positivity, by positivity, hd, ?_⟩⟩
  refine ⟨fun _ _ _ => false, ?_⟩
  intro S hS
  obtain ⟨c, hc, hcons⟩ := hS
  have hc' : c = fun _ => false := hc
  let T : Sample X := ⟨∅, fun x => (Finset.notMem_empty x.1 x.2).elim⟩
  refine ⟨⟨T, by simp [T]⟩, ⟨0, Nat.pos_of_ne_zero (by positivity)⟩, ?_, ?_⟩
  · exact ⟨Finset.empty_subset _, fun x => (Finset.notMem_empty x.1 x.2).elim⟩
  · intro x
    have := hcons x
    rw [hc'] at this
    exact this

end InfoTheory.PaperProofs.SampleCompressionSideBits
