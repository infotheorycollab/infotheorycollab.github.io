import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Hybrid

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace CQ
variable {L X Y : Type} {d : ℕ} [Fintype L] [Fintype Y]
variable (N : Channel X Y d) (p : ProbDist L)

lemma EntropyLaws.right {p : ProbDist L} (h : EntropyLaws p) (a : Wire L) :
    S p (a.pair (empty L)) = S p a := by rw [h.swap,h.unit]

lemma EntropyLaws.drop {p : ProbDist L} (h : EntropyLaws p) (q a b : Wire L) :
    cond p b (q.pair a) ≤ cond p b q := by
  have hb := h.ssa a q b
  rw [← h.assoc,h.perm a q b,h.swap a (b.pair q),h.swap a q] at hb
  have he : S p ((q.pair a).pair b) = S p ((b.pair q).pair a) := by
    rw [h.swap (q.pair a) b,h.assoc b q a]
  unfold cond
  linarith

lemma EntropyLaws.info_step {p : ProbDist L} (h : EntropyLaws p) (q a b c : Wire L) :
    info p q (b.pair c) ≤ info p (q.pair a) b + info p (q.pair b) c := by
  unfold info
  have hc : cond p (b.pair c) q = cond p b q + cond p c (q.pair b) := by
    unfold cond
    rw [h.assoc]
    ring
  linarith only [hc,h.subadd b c,h.drop q a b]

def col₁ (z : Step L X) := S p (first N z.1)
def col₂ (z : Step L X) := info p z.2 (second N z.1)
def col₁₂ (z : Step L X) := S p (second N z.1) + gap N p z.1 z.2

/-- Conditioned hybrid telescoping eliminates the need to expand
the quantum Csiszár identity separately. -/
theorem singleLetter (h : EntropyLaws p) (q : Wire L) (xs : List (Input L X)) :
    S p (block (first N) xs) ≤ ((steps N q xs).map (col₁ N p)).sum ∧
    info p q (block (second N) xs) ≤ ((steps N q xs).map (col₂ N p)).sum ∧
    cond p (block (first N) xs) q + info p q (block (second N) xs) ≤
      ((steps N q xs).map (col₁₂ N p)).sum := by
  induction xs generalizing q with
  | nil => simp [block,steps,h.empty_zero,info,cond,h.right]
  | cons x xs ih =>
    obtain ⟨ha,hb,hc⟩ := ih (q.pair (second N x))
    simp only [block,steps,List.map_cons,List.sum_cons]
    refine ⟨(h.subadd _ _).trans (add_le_add le_rfl ha),?_,?_⟩
    · exact (h.info_step q (block (first N) xs) _ _).trans (add_le_add le_rfl hb)
    unfold info cond at hc ⊢
    simp only [col₁₂,gap] at hc ⊢
    linarith only [hc,h.subadd (second N x) (block (second N) xs),
      h.rotate q (first N x) (block (first N) xs),
      h.rotate q (second N x) (block (first N) xs),
      h.assoc q (second N x) (block (first N) xs),
      h.assoc q (second N x) (block (second N) xs)]

end CQ

open Lean in
run_cmd do
  for n in #[``CQ.singleLetter] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
