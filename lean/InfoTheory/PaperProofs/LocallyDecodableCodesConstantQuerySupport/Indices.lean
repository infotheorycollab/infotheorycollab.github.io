import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Decoder

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Code (k n : ℕ) := Word k → Word n

/-- The finite minimum is strictly above s precisely when every admissible
input has success probability strictly above s. -/
def good (C : Code k n) (D : RandAdaptiveDecoder k n q) (δ s : ℝ) :=
  univ.filter (fun i : Fin k => ∀ x : Word k, ∀ y : Word n,
    (hammingDist y (C x) : ℝ) ≤ δ * n → s < D.successProb i y (x i))

lemma success_pair (D : RandAdaptiveDecoder k n q) (i : Fin k) (y : Word n)
    {a b : Bool} (h : a ≠ b) : D.successProb i y a + D.successProb i y b = 1 := by
  unfold RandAdaptiveDecoder.successProb
  rw [← sum_add_distrib]
  apply Eq.trans _ (D.weight_sum i)
  apply sum_congr rfl
  intro ω _
  cases a <;> cases b <;> cases (D.tree i ω).eval y <;> simp_all

/-- Lemma 1. Vary only the reliably decoded bits. -/
theorem perIndex (C : Code k n) (D : RandAdaptiveDecoder k n q)
    {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 1 / 2 ≤ s) :
    (good C D δ s).card ≤ n := by
  let I := good C D δ s
  let ext : (↥I → Bool) → Word k := fun x i => if h : i ∈ I then x ⟨i,h⟩ else false
  have hi : Function.Injective (fun x => C (ext x)) := by
    intro x z e
    change C (ext x) = C (ext z) at e
    funext i
    have hp := (mem_filter.mp i.property).2
    have hx := hp (ext x) (C (ext x)) (by rw [hammingDist_self]; positivity)
    have hz := hp (ext z) (C (ext x)) (by rw [e,hammingDist_self]; positivity)
    simp only [ext, dif_pos i.property, Subtype.coe_eta] at hx hz
    by_contra h
    linarith [success_pair D i (C (ext x)) h]
  have hc := Fintype.card_le_of_injective _ hi
  simp only [Word, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

theorem allIndices {C : Code k n} {D : RandAdaptiveDecoder k n q}
    {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 1 / 2 < s) (h : AdaptiveLDC C D δ s) :
    k ≤ n := by
  have he : good C D δ (1/2) = univ := by
    ext i
    simp only [good, mem_filter, mem_univ, true_and, iff_true]
    exact fun x y hy => hs.trans_le (h i x y hy)
  simpa only [he,card_univ,Fintype.card_fin] using perIndex C D hδ (le_refl (1/2))

open Lean in
run_cmd do
  for nm in #[``success_pair, ``perIndex, ``allIndices] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
