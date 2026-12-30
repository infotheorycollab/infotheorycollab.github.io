import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonRow
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ShellIntersection

/-! Translate a binary codebook through every constant-weight slice.
Indices are retained even when several codewords coincide. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Finset Spectrum
variable {n w M : ℕ} (C : Fin M → Word n)

def active (w : ℕ) (y : Word n) :=
  (univ : Finset (Fin M)).filter fun i => wordDistance (C i) y = w

def translate (w : ℕ) (y : Word n) (i : ↥(active C w y)) : Slice n w :=
  ⟨positions (C i) y, mem_powersetCard.mpr ⟨subset_univ _, (positions_card _ _).trans
    (mem_filter.mp i.property).2⟩⟩

theorem translate_distance (w : ℕ) (y : Word n) (i j : ↥(active C w y)) :
    wordDistance (C i) (C j) =
      2*(w-((translate C w y i).val ∩ (translate C w y j).val).card) := by
  have hi : wordDistance (C i) y = w := (mem_filter.mp i.property).2
  have hj : wordDistance (C j) y = w := (mem_filter.mp j.property).2
  have hs (z : Word n) : positions y z = positions z y := by
    ext k
    simp [positions,ne_comm]
  have h (z : Word n) : wordDistance y z = wordDistance z y := by
    rw [← positions_card,hs,positions_card]
  have hh := distance_parts y (C i) (C j)
  dsimp only at hh
  rw [hs (C i),hs (C j),h (C j),inter_comm,positions_card (C i) y] at hh
  have h₁ : (positions (C i) y ∩ positions (C j) y).card ≤ w :=
    (card_le_card inter_subset_left).trans_eq ((positions_card _ _).trans hi)
  change _ = 2*(w-(positions (C i) y ∩ positions (C j) y).card)
  omega

theorem translate_test (a : ℝ) (w : ℕ) (y : Word n) (i j : ↥(active C w y)) :
    test a (translate C w y i) (translate C w y j) = 1-a*wordDistance (C i) (C j)/2 := by
  have h₁ : ((translate C w y i).val ∩ (translate C w y j).val).card ≤ w :=
    (card_le_card inter_subset_left).trans_eq (card_word _)
  rw [translate_distance C w y i j,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h₁,test]
  ring

theorem pairs_count (w : ℕ) (f : Fin M → Fin M → ℝ) :
    (∑ y : Word n, ∑ i : ↥(active C w y), ∑ j : ↥(active C w y), f i j) =
    ∑ i, ∑ j, (commonCount n w (wordDistance (C i) (C j)):ℝ)*f i j := by
  have he (y : Word n) :
      (∑ i : ↥(active C w y), ∑ j : ↥(active C w y), f i j) =
      ∑ i, ∑ j, if wordDistance (C i) y=w ∧ wordDistance (C j) y=w then f i j else 0 := by
    simp only [Finset.univ_eq_attach,Finset.sum_attach]
    rw [Finset.sum_attach (active C w y) (fun i => ∑ x ∈ active C w y, f i x),active,Finset.sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
    by_cases h : wordDistance (C i) y = w <;> simp [h]
  simp_rw [he,Finset.sum_comm (s:=univ (α:=Word n)) (t:=univ (α:=Fin M))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← common_count]
  rfl

theorem active_count (w : ℕ) :
    (∑ y : Word n, ((active C w y).card:ℝ)) = M*(n.choose w:ℝ) := by
  have he (i : Fin M) : wordDistance (C i) (C i) = 0 := by simp [wordDistance]
  have hh := pairs_count C w (fun i j => if i=j then 1 else 0)
  simpa [Subtype.val_inj,mul_ite,he,commonCount] using hh

theorem active_square (w : ℕ) :
    (M*(n.choose w:ℝ))^2 ≤ (2:ℝ)^n * ∑ y : Word n, ((active C w y).card:ℝ)^2 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Word n)) (fun _ => (1:ℝ))
    (fun y => ((active C w y).card:ℝ))
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,active_count] at hh
  simpa [Word,Fintype.card_fun] using hh

end
open Lean Elab Command in
run_cmd do
  for result in #[``translate_distance,``translate_test,``pairs_count,``active_count,``active_square] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
