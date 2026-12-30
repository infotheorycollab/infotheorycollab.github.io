import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Entropy
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A weighted blockwise pass. The multiplicative test-function identity
is uniform independence on each projection of the specified size. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Finset
variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype I] [DecidableEq I]

def Uniform (X : C → I → A) (d : ℕ) : Prop :=
  ∀ J : Finset I, J.card ≤ d → ∀ g : I → A → ℝ,
    ∑ x, ∏ i ∈ J, g i (X x i) =
      (Fintype.card C:ℝ) * ∏ i ∈ J, ((∑ a, g i a)/Fintype.card A)

structure Channel (I A B : Type) [Fintype B] where
  W : I → A → B → ℝ
  nonneg : ∀ i a b, 0 ≤ W i a b
  total : ∀ i a, ∑ b, W i a b = 1

structure Rule (I A B : Type) [Fintype A] where
  z : I → B → A → ℝ
  nonneg : ∀ i b a, 0 ≤ z i b a
  le_one : ∀ i b a, z i b a ≤ 1
  size : ℝ
  lists : ∀ i b, ∑ a, z i b a ≤ size
  cut : ℝ

variable (W : Channel I A B) (Z : Rule I A B)

def Channel.prob (x : I → A) (y : I → B) := ∏ i, W.W i (x i) (y i)
def Channel.localMean (i : I) (a : A) := ∑ b, W.W i a b * Z.z i b a
def Channel.mean (i : I) := (∑ a, W.localMean Z i a)/(Fintype.card A:ℝ)

lemma Channel.prob_nonneg (x : I → A) (y : I → B) : 0 ≤ W.prob x y :=
  prod_nonneg fun _ _ => W.nonneg _ _ _

lemma Channel.prob_total (x : I → A) : ∑ y, W.prob x y = 1 := by
  unfold Channel.prob
  rw [← Fintype.prod_sum (fun i b => W.W i (x i) b)]
  simp [W.total]

lemma Channel.mean_nonneg (i : I) : 0 ≤ W.mean Z i :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (W.nonneg _ _ _) (Z.nonneg _ _ _)) (by positivity)

lemma Channel.mean_bound {i : I} {w : ℝ} (hw : 0 ≤ w) (ha : ∀ a b, W.W i a b ≤ w) :
    W.mean Z i ≤ Fintype.card B*w*Z.size/Fintype.card A := by
  unfold Channel.mean Channel.localMean
  rw [sum_comm]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ ∑ _b : B, w*Z.size := by
      refine sum_le_sum fun b _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Z.lists i b) hw)
      rw [mul_sum]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (ha a b) (Z.nonneg _ _ _)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

lemma Channel.factor (x : I → A) (J : Finset I) :
    ∑ y, W.prob x y * ∏ i ∈ J, Z.z i (y i) (x i) = ∏ i ∈ J, W.localMean Z i (x i) := by
  classical
  let F (i : I) (b : B) := W.W i (x i) b * if i ∈ J then Z.z i b (x i) else 1
  have hf (i : I) : ∑ b, F i b = if i ∈ J then W.localMean Z i (x i) else 1 := by
    by_cases h : i ∈ J <;> simp [F,h,W.total,Channel.localMean]
  have h := Fintype.prod_sum F
  simp only [hf,F,Fintype.prod_ite_mem,prod_mul_distrib] at h
  exact h.symm

lemma Channel.moments {X : C → I → A} {d : ℕ} (hX : Uniform X d)
    (J : Finset I) (hJ : J.card ≤ d) :
    ∑ x, ∑ y, W.prob (X x) y * ∏ i ∈ J, Z.z i (y i) (X x i) =
      (Fintype.card C:ℝ) * ∏ i ∈ J, W.mean Z i := by
  simp only [W.factor Z]
  exact hX J hJ (W.localMean Z)

open Lean in
run_cmd do
  for n in #[``Uniform, ``Channel, ``Rule, ``Channel.prob, ``Channel.localMean,
      ``Channel.mean, ``Channel.prob_nonneg, ``Channel.prob_total, ``Channel.mean_nonneg, ``Channel.mean_bound,
      ``Channel.factor, ``Channel.moments] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
