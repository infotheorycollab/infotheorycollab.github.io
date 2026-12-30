import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.ExponentSup
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Topsoe

/-! The capacity-achieving output in Theorem 1(c) is independent of which
maximizing input is used. -/
namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]

theorem capacity_output_unique (W : DMC X Y) (A B : ProbDist X)
    (ha : W.mutualInfo A = W.capacity) (hb : W.mutualInfo B = W.capacity) :
    (W.joint A).snd = (W.joint B).snd := by
  obtain ⟨P,_,hs,hr⟩ := capacity_output_radius W
  let Q := (W.joint P).snd
  have hq (x) : AbsCont (dmcRow W x) Q := by
    intro y hy
    exact le_antisymm (le_of_not_gt (fun hp => (hs x y hp).ne' hy)) (W.nonneg x y)
  have hr' (x) : klDivergence (dmcRow W x) Q ≤ W.capacity := by
    rw [row_kl_sum]
    simp only [log2,← mul_div_assoc,← Finset.sum_div]
    exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr (hr x)
  have unique (Z : ProbDist X) (hz : W.mutualInfo Z = W.capacity) :
      (W.joint Z).snd = Q := by
    have hac := output_absCont W Z Q hq
    apply (klDivergence_eq_zero_iff _ _ hac).mp
    have hK : (∑ x, Z.pmf x * klDivergence (dmcRow W x) Q) ≤ W.capacity := by
      calc
        _ ≤ ∑ x, Z.pmf x * W.capacity :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hr' x) (Z.nonneg x)
        _ = W.capacity := by rw [← Finset.sum_mul,Z.sum_one,one_mul]
    rw [topsoe W Z Q hq] at hz
    exact le_antisymm (by linarith) (klDivergence_nonneg _ _ hac)
  exact (unique A ha).trans (unique B hb).symm

theorem positive_exponent_any_maximizer (W : DMC X Y) {m : ℕ} (hm : 0 < m)
    {R : ℝ} (hR : W.capacity / m < R) (A : ProbDist X) (ha : W.mutualInfo A = W.capacity) :
    (∀ x y, 0 < W.trans x y → 0 < (W.joint A).snd.pmf y) ∧
    0 < sSup {E : ℝ | ∃ α : ℝ, 1 < α ∧
        E = (α-1)/α * (R - renyiMaximum W (W.joint A).snd α / m)} := by
  obtain ⟨P,hP,hs,he⟩ := positive_exponent_sup W hm hR
  rw [capacity_output_unique W A P ha hP]
  exact ⟨hs,he⟩

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``capacity_output_unique,``positive_exponent_any_maximizer] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
