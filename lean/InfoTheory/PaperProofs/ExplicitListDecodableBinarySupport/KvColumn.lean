import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Entropy

/-! Integer multiplicity cost versus normalized squared reliability. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.KV
open Finset
variable {A : Type} [Fintype A]

def square (m : A → ℕ) : ℝ := ∑ a, (m a:ℝ)^2
def score (m : A → ℕ) (x : A) : ℝ := (m x:ℝ)^2/square m
def cost (m : A → ℕ) : ℝ := (∑ a, (m a:ℝ)*(m a+1))/2

lemma square_ge (m : A → ℕ) (x : A) : (m x:ℝ)^2 ≤ square m :=
  single_le_sum (f:=fun a => (m a:ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ x)

lemma score_nonneg (m : A → ℕ) (x : A) : 0 ≤ score m x := by
  unfold score square
  positivity

lemma score_sum (m : A → ℕ) : ∑ x, score m x ≤ 1 := by
  unfold score
  rw [← sum_div]
  change square m / square m ≤ 1
  exact div_self_le_one _

lemma score_le (m : A → ℕ) (x : A) : score m x ≤ 1 :=
  (single_le_sum (f:=score m) (fun a _ => score_nonneg m a) (mem_univ x)).trans (score_sum m)

lemma cost_eq (m : A → ℕ) : 2*cost m = square m + ∑ a, (m a:ℝ) := by
  rw [cost,square,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma integer_gap (w j : ℕ) : 0 ≤ ((w:ℝ)-j)*(w-j-1) := by
  rcases le_or_gt w j with h|h
  · have hi : (w:ℝ) ≤ j := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hi : (j:ℝ)+1 ≤ w := by exact_mod_cast (show j+1 ≤ w from h)
    exact mul_nonneg (by linarith) (by linarith)

lemma spare (m : A → ℕ) (x : A) (h : (m x:ℝ)^2 < square m) :
    (m x:ℝ)+1 ≤ ∑ a, (m a:ℝ) := by
  classical
  have hy : ∃ y, y ≠ x ∧ m y ≠ 0 := by
    by_contra! hn
    have he : square m = (m x:ℝ)^2 := Finset.sum_eq_single_of_mem x (mem_univ _)
      (fun y _ hne => by simp [hn y hne])
    exact h.ne he.symm
  obtain ⟨y,hy,hz⟩ := hy
  have ht : 1 ≤ (m y:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  rw [← add_sum_erase _ _ (mem_univ x)]
  exact add_le_add_right (ht.trans (single_le_sum (f:=fun a => (m a:ℝ))
    (fun _ _ => by positivity) (mem_erase.mpr ⟨hy,mem_univ _⟩))) _

theorem column (m : A → ℕ) (x : A) (j : ℕ) :
    (j+1:ℝ)*m x-j*(j+1)*score m x/2 ≤ cost m := by
  have hz : 0 ≤ (m x:ℝ) := by positivity
  have hn : 0 ≤ cost m := by unfold cost;positivity
  rcases hz.eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact (sub_nonpos.mpr (by have := score_nonneg m x;positivity)).trans hn
  rcases (square_ge m x).eq_or_lt with he|he
  · have hs : score m x = 1 := by rw [score,← he,div_self (sq_pos_of_pos h).ne']
    rw [hs]
    have hi : (m x:ℝ) ≤ ∑ a, (m a:ℝ) :=
      single_le_sum (f:=fun a => (m a:ℝ)) (fun _ _ => by positivity) (mem_univ _)
    linarith only [cost_eq m,he,integer_gap (m x) j,hi]
  · have ha := (sq_pos_of_pos h).trans he
    have hs : score m x*square m = (m x:ℝ)^2 := div_mul_cancel₀ _ ha.ne'
    apply le_of_mul_le_mul_right _ ha
    linarith only [congrArg (fun z => z*square m) (cost_eq m),
      mul_le_mul_of_nonneg_right (spare m x he) ha.le,
      sq_nonneg (2*square m-(2*j+1)*m x),he,ha,congrArg (fun z => (j:ℝ)*(j+1)*z) hs]

open Lean in
run_cmd do
  for n in #[``square, ``score, ``cost, ``square_ge, ``score_nonneg,
      ``score_sum, ``score_le, ``cost_eq, ``integer_gap, ``spare,
      ``column] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.KV
end
