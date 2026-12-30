import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.TreeDistribution
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.FlatEntropy

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

private theorem joint_pmf {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (P : ProbDist A) (Q : ProbDist B) (f : A → B → C) (z : C) (y : B) :
    ((P.prod Q).map (fun ab => (f ab.1 ab.2, ab.2))).pmf (z,y) =
      (P.map (fun x => f x y)).pmf z * Q.pmf y := by
  simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type_right, Prod.mk.injEq]
  rw [Finset.sum_eq_single y]
  · simp only [and_true, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp
  · intro y' _ h
    simp [h]
  · simp

private theorem probDist_eq_of_pmf {A : Type*} [Fintype A] (P Q : ProbDist A)
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

private theorem swapped_prod_map {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (P : ProbDist A) (Q : ProbDist B) (f : A → B → C) :
    (Q.prod P).map (fun yx => f yx.2 yx.1) = (P.prod Q).map (fun xy => f xy.1 xy.2) := by
  apply probDist_eq_of_pmf
  intro v
  simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

private theorem entropy_from_conditional_atoms {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] (P : ProbDist A) (Q : ProbDist B)
    (f : A → B → C) (c : ℝ) (hc : 0 < c)
    (h : ∀ z y, (P.map (fun x => f x y)).pmf z = 0 ∨ (P.map (fun x => f x y)).pmf z = c) :
    condEntropy ((P.prod Q).map (fun ab => (f ab.1 ab.2, ab.2))) = -log2 c := by
  let J := (P.prod Q).map (fun ab => (f ab.1 ab.2, ab.2))
  have hf (z : C) (y : B) : J.pmf (z,y) = (P.map (fun x => f x y)).pmf z * Q.pmf y :=
    joint_pmf P Q f z y
  have hy (y : B) : J.snd.pmf y = Q.pmf y := by
    unfold ProbDist.snd
    simp only [hf, ← Finset.sum_mul, ProbDist.sum_one, one_mul]
  apply condEntropy_flat J c hc
  intro z y
  rw [hf, hy]
  rcases h z y with h0 | hc'
  · exact Or.inl (by rw [h0, zero_mul])
  · exact Or.inr (by rw [hc'])

private theorem neg_log2_half_pow (k : ℕ) : -log2 ((1/2 : ℝ)^k) = k := by
  unfold log2
  rw [Real.log_pow, one_div, Real.log_inv, mul_neg, neg_div,
    mul_div_assoc, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', mul_one, neg_neg]

theorem tree_path_entropy_given_bob (T : ℕ) :
    condEntropy ((treeLaw T).map (fun xy => ((treeProtocol T).transcript xy.1 xy.2, xy.2))) =
      Fintype.card {t : Fin T // t.val % 2 = 0} := by
  let c := (1/2 : ℝ) ^ Fintype.card {t : Fin T // t.val % 2 = 0}
  rw [show (Fintype.card {t : Fin T // t.val % 2 = 0} : ℝ) = -log2 c from
    (neg_log2_half_pow _).symm]
  unfold treeLaw
  apply entropy_from_conditional_atoms _ _ _ c (by positivity)
  intro z y
  rw [tree_transcript_given_bob]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem tree_path_entropy_given_alice (T : ℕ) :
    condEntropy ((treeLaw T).map (fun xy => ((treeProtocol T).transcript xy.1 xy.2, xy.1))) =
      Fintype.card {t : Fin T // t.val % 2 = 1} := by
  let c := (1/2 : ℝ) ^ Fintype.card {t : Fin T // t.val % 2 = 1}
  rw [show (Fintype.card {t : Fin T // t.val % 2 = 1} : ℝ) = -log2 c from
    (neg_log2_half_pow _).symm]
  have hs : ((ProbDist.uniform : ProbDist (TreeInput T 1)).prod
      (ProbDist.uniform : ProbDist (TreeInput T 0))).map
        (fun yx => ((treeProtocol T).transcript yx.2 yx.1, yx.2)) =
      (treeLaw T).map (fun xy => ((treeProtocol T).transcript xy.1 xy.2, xy.1)) := by
    exact swapped_prod_map ProbDist.uniform ProbDist.uniform
      (fun x y => ((treeProtocol T).transcript x y, x))
  rw [← hs]
  apply entropy_from_conditional_atoms (ProbDist.uniform : ProbDist (TreeInput T 1))
    (ProbDist.uniform : ProbDist (TreeInput T 0)) (fun y x => (treeProtocol T).transcript x y)
    c (by positivity)
  intro z x
  rw [tree_transcript_given_alice]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem tree_path_entropy_sum (T : ℕ) :
    condEntropy ((treeLaw T).map (fun xy => ((treeProtocol T).transcript xy.1 xy.2, xy.1))) +
    condEntropy ((treeLaw T).map (fun xy => ((treeProtocol T).transcript xy.1 xy.2, xy.2))) = T := by
  rw [tree_path_entropy_given_alice, tree_path_entropy_given_bob]
  rw [add_comm]
  exact_mod_cast parity_card T

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
