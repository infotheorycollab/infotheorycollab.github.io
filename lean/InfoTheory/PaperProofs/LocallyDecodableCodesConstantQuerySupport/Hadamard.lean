import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Indices

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

def flipBit (i : Fin k) : Equiv.Perm (Word k) :=
  Function.Involutive.toPerm (fun x : Word k => Function.update x i (!x i))
    (by intro x; funext j; by_cases h : j = i <;> simp [h])

def index (k : ℕ) : Word k ≃ Fin (2^k) :=
  Fintype.equivFinOfCardEq (by simp [Word])

def hadamard (k : ℕ) : Code k (2^k) := fun x j =>
  decide ((∏ i, if ((index k).symm j) i then bitSign (x i) else 1) = -1)

def pair (i : Fin k) : Equiv.Perm (Fin (2^k)) :=
  (index k).symm.trans ((flipBit i).trans (index k))

def readPair (u v : Fin n) : DecisionTree n :=
  .query u (.query v (.leaf false) (.leaf true)) (.query v (.leaf true) (.leaf false))

lemma readPair_eval (y : Word n) (u v : Fin n) :
    (readPair u v).eval y = xor (y u) (y v) := by
  simp only [readPair,DecisionTree.eval]
  cases y u <;> cases y v <;> rfl

lemma parity_sign (x z : Word k) :
    bitSign (hadamard k x (index k z)) =
      ∏ i, if z i then bitSign (x i) else 1 := by
  simp only [hadamard,Equiv.symm_apply_apply]
  have hp : |∏ i, if z i then bitSign (x i) else 1| = 1 := by
    rw [Finset.abs_prod]
    apply prod_eq_one
    intro i _
    split <;> simp [abs_bitSign]
  rcases eq_or_eq_neg_of_abs_eq hp with h | h <;> rw [h] <;> norm_num [bitSign]

lemma pair_reads (x : Word k) (j : Fin (2^k)) (i : Fin k) :
    (readPair j (pair i j)).eval (hadamard k x) = x i := by
  obtain ⟨z,rfl⟩ := (index k).surjective j
  rw [readPair_eval]
  suffices h : bitSign (xor (hadamard k x (index k z))
      (hadamard k x (pair i (index k z)))) = bitSign (x i) by
    revert h
    generalize xor _ _ = a
    generalize x i = b
    cases a <;> cases b <;> norm_num [bitSign]
  simp only [bitSign_xor, pair,Equiv.trans_apply,Equiv.symm_apply_apply,parity_sign]
  rw [← prod_mul_distrib, prod_eq_single i]
  · change (if z i then bitSign (x i) else 1) *
      (if Function.update z i (!z i) i then bitSign (x i) else 1) = _
    rw [Function.update_self]
    cases z i <;> simp
  · intro a _ ha
    have ha' : flipBit i z a = z a := Function.update_of_ne ha _ _
    rw [ha']; split <;> simp [bitSign_mul_self]
  · simp

def pairDecoder (k : ℕ) : RandAdaptiveDecoder k (2^k) 2 where
  Ω := Fin (2^k)
  weight := fun _ _ => 1 / ((2^k : ℕ) : ℝ)
  weight_nonneg := by intros; positivity
  weight_sum := by intros; simp
  tree := fun i j => readPair j (pair i j)
  depth_le := by intros; simp [readPair,DecisionTree.depth]

def fair (k n : ℕ) : RandAdaptiveDecoder k n 2 where
  Ω := Bool
  weight := fun _ _ => 1/2
  weight_nonneg := by intros; norm_num
  weight_sum := by intros; norm_num [Fintype.sum_bool]
  tree := fun _ b => .leaf b
  depth_le := by intros; simp [DecisionTree.depth]

lemma hadamard_pair (δ : ℝ) (k : ℕ) :
    AdaptiveLDC (hadamard k) (pairDecoder k) δ (1-2*δ) := by
  intro i x y hy
  let e : Fin (2^k) → ℝ := fun j => if y j ≠ hadamard k x j then 1 else 0
  have he : ∑ j, e j = (hammingDist y (hadamard k x) : ℝ) := by
    unfold e hammingDist
    rw [← sum_filter]; simp
  have h : ∀ j : Fin (2^k), 1-e j-e (pair i j) ≤
      if (readPair j (pair i j)).eval y = x i then (1:ℝ) else 0 := by
    intro j
    have hclean := pair_reads x j i
    rw [readPair_eval] at hclean ⊢
    unfold e
    split_ifs <;> first | norm_num | assumption
    all_goals grind
  have hs := sum_le_sum (s := univ) (fun j _ => h j)
  rw [sum_sub_distrib,sum_sub_distrib,Equiv.sum_comp (pair i) e, he] at hs
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  change 1 - 2 * δ ≤ ∑ j : Fin (2^k), 1 / ((2^k:ℕ):ℝ) *
    (if (readPair j (pair i j)).eval y = x i then 1 else 0)
  rw [← mul_sum, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

theorem hadamard_tight (δ : ℝ) (k : ℕ) :
    ∃ D : RandAdaptiveDecoder k (2^k) 2,
      AdaptiveLDC (hadamard k) D δ (max (1/2) (1-2*δ)) := by
  rcases le_total (1/2:ℝ) (1-2*δ) with h|h
  · rw [max_eq_right h]; exact ⟨_,hadamard_pair δ k⟩
  · rw [max_eq_left h]
    refine ⟨fair k _, ?_⟩
    intro i x y _
    change 1 / 2 ≤ ∑ b : Bool, (1/2:ℝ) * if b = x i then 1 else 0
    cases x i <;> norm_num [Fintype.sum_bool]

open Lean in
run_cmd do
  for nm in #[``readPair_eval, ``parity_sign, ``pair_reads, ``hadamard_pair, ``hadamard_tight] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
