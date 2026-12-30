import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RivalWitness

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {M K : ℕ} {τ : ℝ}

def rivalDirection (τ : ℝ) (j : Fin M) (w : RivalVector M) : RivalVector M :=
  fun k => if k = j then
    (if rivalEnergy w ≤ 5/4 then rivalDeficit τ (w j) else 0) else w k

theorem direction_energy (τ : ℝ) (j : Fin M) (w : RivalVector M) :
    rivalEnergy (rivalDirection τ j w) = rivalInterference j w +
      (if rivalEnergy w ≤ 5/4 then rivalDeficit τ (w j) else 0)^2 := by
  let D := if rivalEnergy w ≤ 5/4 then rivalDeficit τ (w j) else 0
  have he (k) : (rivalDirection τ j w k)^2 =
      (w k)^2 - (if k=j then (w j)^2 else 0) + (if k=j then D^2 else 0) := by
    by_cases h : k=j <;> simp [rivalDirection,D,h]
  change (∑ k, (rivalDirection τ j w k)^2) = (∑ k, (w k)^2) - (w j)^2 + D^2
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem direction_cost (ht : RivalGrid K τ) (j : Fin M) (v : RivalDigits M K) :
    rivalCost τ j (resetWeights (rivalScale τ v)) ≤
      rivalEnergy (rivalDirection τ j (rivalScale τ v)) := by
  rw [direction_energy,resetWeights]
  split
  · unfold rivalCost
    exact le_of_eq (add_comm _ _)
  · rename_i h
    have he := digit_range ht v j
    have hl : rivalInterference j (rivalScale τ v) ≥ 1 := by
      unfold rivalInterference
      nlinarith [he.1,he.2]
    norm_num [rivalCost,rivalDeficit,rivalInterference,rivalEnergy] at ⊢
    unfold rivalInterference rivalEnergy at hl
    nlinarith [ht.pos,ht.small]

theorem direction_score (ht : RivalGrid K τ) {i j : Fin M} (hij : i ≠ j)
    {z : RivalVector M} {v : SparseDigits M K (rivalBudget τ)}
    (hv : ScoreWitness K τ i z v) :
    let b := rivalDirection τ j (rivalScale τ v.val)
    b i = 0 ∧ rivalEnergy b ≤ ∑ k, b k * (z k - if k = j then 1 else 0) := by
  intro b
  constructor
  · simp only [b,rivalDirection,ite_eq_right hij,rivalScale]
    rcases hv.kept i with h|h <;> simp [h,scoreDigits]
  · apply Finset.sum_le_sum
    intro k _
    by_cases hk : k=j
    · subst k
      simp only [b,rivalDirection,ite_true]
      by_cases he : rivalEnergy (rivalScale τ v.val) ≤ 5/4
      · rw [ite_eq_left he,hv.normal he,rivalDeficit]
        split
        · rename_i h
          have ha := digit_below ht hij.symm z h
          rw [sq]
          apply mul_le_mul_of_nonpos_left (by linarith)
          linarith [ht.small]
        · simp
      · simp [he]
    · simp only [b,rivalDirection,ite_eq_right hk,sub_zero]
      rcases hv.kept k with h|h
      · simp [rivalScale,h]
      · by_cases hne : scoreDigits K τ i z k = 0
        · simp [rivalScale,h,hne]
        · have he : rivalScale τ v.val k = rivalScale τ (scoreDigits K τ i z) k := by
            simp [rivalScale,h]
          rw [he,sq]
          exact mul_le_mul_of_nonneg_left (digit_positive ht i k z hne)
            (digit_range ht _ k).1

end
open Lean Elab Command in
run_cmd do
  for result in #[``direction_energy,``direction_cost,``direction_score] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {M K : ℕ} {τ : ℝ}

def rivalNorm (b : RivalVector M) := ∑ k, |b k|
def normBudget (τ : ℝ) := 1 + (3/2)/τ

theorem direction_norm (ht : RivalGrid K τ) (j : Fin M) (v : RivalDigits M K)
    (hE : rivalEnergy (rivalScale τ v) ≤ 3/2) :
    rivalNorm (rivalDirection τ j (rivalScale τ v)) ≤ normBudget τ := by
  let w := rivalScale τ v
  have hτ := ht.pos
  have h₀ (k) : w k ≤ (w k)^2/τ := by
    rw [le_div_iff₀ hτ]
    by_cases hk : v k = 0
    · simp [w,rivalScale,hk]
    · have hv : 1 ≤ ((v k).val:ℝ) := by exact_mod_cast (show 1 ≤ (v k).val from Nat.pos_of_ne_zero (fun hz => hk (Fin.ext hz)))
      rw [sq]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hτ.le hv) (digit_range ht v k).1
  have h₁ (k) : |rivalDirection τ j w k| ≤ (if k = j then 1 else 0) + (w k)^2/τ := by
    have hr : 0 ≤ w k ∧ w k ≤ 1/2 := digit_range ht v k
    by_cases h : k = j
    · subst k
      refine le_trans (b:=(1:ℝ)) ?_ (by simp; positivity)
      unfold rivalDirection rivalDeficit
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hr.1,hr.2,ht.small]
    · rw [rivalDirection,ite_eq_right h,ite_eq_right h,abs_of_nonneg hr.1,zero_add]
      exact h₀ k
  refine (Finset.sum_le_sum (s:=Finset.univ) fun k _ => h₁ k).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_div]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,normBudget]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hE hτ.le)

theorem direction_package (ht : RivalGrid K τ) {i j : Fin M} (hij : i ≠ j)
    {z : RivalVector M} {v : SparseDigits M K (rivalBudget τ)}
    (hv : ScoreWitness K τ i z v) :
    let w := rivalScale τ v.val
    let b := rivalDirection τ j w
    ValidRival i (resetWeights w) ∧ b i = 0 ∧ rivalNorm b ≤ normBudget τ ∧
    rivalCost τ j (resetWeights w) ≤ rivalEnergy b ∧
    rivalEnergy b ≤ ∑ k, b k * (z k - if k = j then 1 else 0) :=
  ⟨valid_reset ht hv,(direction_score ht hij hv).1,direction_norm ht j _ hv.energy,
    direction_cost ht j _,(direction_score ht hij hv).2⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``direction_norm,``direction_package] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
