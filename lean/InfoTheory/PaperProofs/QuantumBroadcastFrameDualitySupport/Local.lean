import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Hybrid

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace CQ
variable {L X Y : Type} {d : ℕ} [Fintype L] [Fintype Y]
variable (N : Channel X Y d) (p : ProbDist L)

def sourceGap (x : Input L X) := S p (first N x) - S p (second N x)

def localInput (x : Input L X) :=
  ∃ g : Y → X, (∀ y, N.f (g y) = y) ∧ ∀ l, g (N.f (x l)) = x l

/-- Data processing for a classical register followed by state preparation. -/
def preparation : Prop := ∀ (a : L → Y) (g : Y → X) (q : Wire L),
  info p q (second N (g ∘ a)) ≤ info p q (label a)

theorem localStep (h : preparation N p) (x : Input L X) (hx : localInput N x)
    (q : Wire L) : gap N p x q ≤ sourceGap N p x := by
  obtain ⟨g,_,he⟩ := hx
  have hd := h (N.f ∘ x) g q
  rw [show g ∘ (N.f ∘ x) = x from funext he] at hd
  change info p q (second N x) ≤ info p q (first N x) at hd
  unfold info cond at hd
  unfold sourceGap gap
  linarith

theorem local_bound (h : preparation N p) (e : EntropyLaws p)
    (xs : List (Input L X)) (hx : ∀ x ∈ xs, localInput N x)
    (Γ : ℝ) (hg : ∀ x, sourceGap N p x ≤ Γ) :
    S p (block (first N) xs) - S p (block (second N) xs) ≤ (xs.map (sourceGap N p)).sum ∧
    (xs.map (sourceGap N p)).sum ≤ xs.length * Γ := by
  rw [telescoping N p e]
  generalize empty L = q
  induction xs generalizing q with
  | nil => simp [steps]
  | cons x xs ih =>
    obtain ⟨ha,hb⟩ := ih (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      (q.pair (second N x))
    simp only [steps,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_*Γ) Γ]
    exact ⟨add_le_add (localStep N p h x (hx x List.mem_cons_self) _) ha,add_le_add (hg x) hb⟩

end CQ

open Lean in
run_cmd do
  for n in #[``CQ.local_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
