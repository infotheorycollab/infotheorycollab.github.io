import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Depth

/-! Equivalence with the finite tuple maximization written in the paper. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Set

def rightSum (p : ℝ) (x : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (x (i+1)-x i)*f p (x (i+1))

variable {p e z : ℝ} {n : ℕ} {x : ℕ → ℝ}

theorem sum_depth (hx : x 0 = 0) (hn : ∀ i < n, x i ≤ x (i+1)) (p : ℝ) :
    DepthSum p n (x n) (rightSum p x n) := by
  induction n with
  | zero => rw [hx,rightSum,Finset.range_zero,Finset.sum_empty];exact .zero
  | succ n ih =>
    rw [rightSum,Finset.sum_range_succ]
    exact (ih fun i hi => hn i (by omega)).next (hn _ (by omega))

lemma DepthSum.grid (hs : DepthSum p n e z) :
    ∃ x : ℕ → ℝ, x 0 = 0 ∧ (∀ i < n, x i ≤ x (i+1)) ∧ x n = e ∧ rightSum p x n = z := by
  induction hs with
  | zero => exact ⟨fun _ => 0,by simp [rightSum]⟩
  | @next n b e z h he ih =>
    obtain ⟨x,h₀,h₁,h₂,h₃⟩ := ih
    let y (i : ℕ) := if i ≤ n then x i else e
    have hy (i) (hi : i ≤ n) : y i = x i := if_pos hi
    have hy' : y (n+1) = e := if_neg (by omega)
    have hy₀ : y n = b := (hy n le_rfl).trans h₂
    refine ⟨y,(hy 0 (Nat.zero_le _)).trans h₀,?_,hy',?_⟩
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with hi'|hi'
      · rw [hi',hy₀,hy'];exact he
      · rw [hy _ hi'.le,hy (i+1) (show i+1 ≤ n by omega)];exact h₁ _ hi'
    · rw [rightSum,Finset.sum_range_succ,hy',hy₀,← h₃,rightSum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [hy _ hi'.le,hy (i+1) (show i+1 ≤ n by omega)]

theorem depth_grid (hp : p ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    IsGreatest {r | ∃ x : ℕ → ℝ, x 0 = 0 ∧ (∀ i < n, x i ≤ x (i+1)) ∧ x n ≤ c p ∧
      rightSum p x n = r} (depth p n) := by
  constructor
  · obtain ⟨e,he,hs⟩ := depth_attained hp n
    obtain ⟨x,h₀,h₁,h₂,h₃⟩ := hs.grid
    exact ⟨x,h₀,h₁,h₂.le.trans he.2,h₃⟩
  · rintro r ⟨x,h₀,h₁,h₂,rfl⟩
    exact (sum_depth h₀ h₁ p).le hp h₂

open Lean in
run_cmd do
  for n in #[``rightSum, ``sum_depth, ``DepthSum.grid, ``depth_grid] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
