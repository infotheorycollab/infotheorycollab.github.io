import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Process

/-! Pad finite input words with zeros to obtain right-consistent cylinders. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block

def initial (f : ℕ → Bool) (n : ℕ) := List.ofFn (fun i : Fin n => f i.val)
def point (f : ℕ → Bool) (w : List Bool) : ℝ := if initial f w.length = w then 1 else 0

theorem point_process (f : ℕ → Bool) : Process (point f) := by
  have he (k : ℕ) : initial f (k+1) = initial f k ++ [f k] := by
    rw [initial,List.ofFn_succ',List.concat_eq_append]
    rfl
  refine ⟨by simp [point,initial],fun w => by unfold point; split <;> norm_num,?_⟩
  intro w
  have ht (a : Bool) : initial f w.length ++ [f w.length] = w ++ [a] ↔
      initial f w.length = w ∧ f w.length = a := by
    constructor
    · intro h
      obtain ⟨hx,hy⟩ := List.append_inj h (by simp [initial])
      exact ⟨hx,by simpa using hy⟩
    · rintro ⟨hx,hy⟩
      rw [hx,hy]
  simp only [point,List.length_append,List.length_singleton,he,ht]
  cases f w.length <;> simp

variable {n : ℕ}

def pad (x : Word n) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else false

def extend (P : ProbDist (Word n)) (w : List Bool) :=
  ∑ x, P.pmf x * point (pad x) w

theorem extend_process (P : ProbDist (Word n)) : Process (extend P) := by
  constructor
  · simp [extend,fun f => (point_process f).start,P.sum_one]
  · intro w
    exact sum_nonneg fun x _ => mul_nonneg (P.nonneg x) ((point_process _).nn _)
  · intro w
    simp only [extend,← sum_add_distrib,← mul_add,fun f v => (point_process f).right v]

theorem extend_word (P : ProbDist (Word n)) (x : Word n) :
    extend P (List.ofFn x) = P.pmf x := by
  have hh (y : Word n) : initial (pad y) n = List.ofFn y := by
    unfold initial
    congr 1
    funext i
    simp [pad]
  simp [extend,point,hh]

theorem dist_extend (P : ProbDist (Word n)) :
    dist ((extend_process P).good n) = P := by
  cases P with
  | mk p hp hn =>
    unfold dist
    congr 1
    exact funext (extend_word ⟨p,hp,hn⟩)

open Lean in
run_cmd do
  for nm in #[``point_process,``extend_process,``extend_word,``dist_extend] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block
end
