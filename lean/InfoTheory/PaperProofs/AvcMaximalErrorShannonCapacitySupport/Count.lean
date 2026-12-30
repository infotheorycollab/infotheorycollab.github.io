import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.GraphCap
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.InfoBounds

/-! # Counting lemmas independent of the chosen decidability instances -/

open scoped BigOperators
open Classical InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

lemma card_filter_eq {α : Type*} [Fintype α] (c : α) (d : DecidablePred fun a : α => a = c) :
    (@Finset.filter α (fun a => a = c) d Finset.univ).card = 1 := by
  rw [Finset.card_eq_one]
  exact ⟨c, by ext a; simp⟩

lemma typeCount_filter {X : Type*} [Fintype X] {n : ℕ} (x : Fin n → X) (a : X)
    (d : DecidablePred fun i => x i = a) :
    typeCount x a = (@Finset.filter (Fin n) (fun i => x i = a) d Finset.univ).card := by
  rw [typeCount_eq_filter]
  congr

lemma typeCount_sum {X : Type*} [Fintype X] {n : ℕ} (x : Fin n → X) (a : X)
    (d : DecidablePred fun i => x i = a) :
    (typeCount x a : ℝ) = ∑ i, @ite ℝ (x i = a) (d i) 1 0 := by
  rw [typeCount_filter x a d, Finset.card_filter]
  push_cast
  rfl

lemma exists_image_indep {X : Type*} [Fintype X] {G : SimpleGraph X} {n : ℕ} {I : Type*} [Fintype I]
    (w : I → Fin n → X)
    (h : ∀ a a', a ≠ a' → ∃ i, w a i ≠ w a' i ∧ ¬ G.Adj (w a i) (w a' i)) :
    ∃ C : Finset (Fin n → X), (∀ x ∈ C, ∃ a, w a = x) ∧ IsIndepSet (strongPower G n) C ∧
      C.card = Fintype.card I := by
  obtain ⟨h1, h2⟩ := image_indep w h
  refine ⟨_, fun x hx => ?_, h1, h2⟩
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
  exact ⟨a, ha⟩

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
