import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs

/-!
# Basic `ProbDist` Marginal & Product Lemmas

Short helper lemmas for `ProbDist.map`, `ProbDist.fst`, `ProbDist.snd`, and `ProbDist.prod`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

lemma probDist_map_fst {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.map Prod.fst = P.fst := by
  classical
  unfold ProbDist.map ProbDist.fst
  congr; funext a
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a' _ ha; refine Finset.sum_eq_zero fun b _ => by simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma probDist_map_snd {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.map Prod.snd = P.snd := by
  classical
  unfold ProbDist.map ProbDist.snd
  congr; funext b
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma probDist_prod_fst {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (Q : ProbDist β) : (P.prod Q).fst = P := by
  unfold ProbDist.fst ProbDist.prod
  congr; funext a; dsimp only
  rw [← Finset.mul_sum, Q.sum_one, mul_one]

lemma probDist_prod_snd {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (Q : ProbDist β) : (P.prod Q).snd = Q := by
  unfold ProbDist.snd ProbDist.prod
  congr; funext b; dsimp only
  rw [← Finset.sum_mul, P.sum_one, one_mul]

lemma probDist_prod_map_prod {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : ProbDist α) (Q : ProbDist β) (f : α → γ) (g : β → δ) :
    (P.prod Q).map (fun ab => (f ab.1, g ab.2)) = (P.map f).prod (Q.map g) := by
  classical
  unfold ProbDist.map ProbDist.prod
  congr; funext ⟨c, d⟩; dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : f a = c <;> by_cases hb : g b = d <;> simp [ha, hb]

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
