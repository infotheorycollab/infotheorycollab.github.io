import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunCylinders

/-! A proportionality between cylinder probabilities survives summation over arbitrary geometric gaps. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

variable {X : StationaryLaw} {p : RunLaw} {μ d : ℝ} {u v : List Bool} {c : ℝ}

theorem future_ratio (h : ∀ w, X.prob (u ++ w) = c * X.prob (v ++ w))
    (d : ℝ) (w : List Bool) : future X.prob d w u = c * future X.prob d w v := by
  induction w generalizing u v with
  | nil => simpa [future] using h []
  | cons b w ih =>
    simp only [future]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [mul_left_comm c]
    congr 1
    induction k generalizing u v with
    | zero =>
      apply ih
      intro z
      simpa using h (b::z)
    | succ k ht =>
      rw [skip,skip,mul_add]
      congr 1
      · apply ht
        intro z
        simpa using h (false::z)
      · apply ht
        intro z
        simpa using h (true::z)

def start (X : StationaryLaw) (d : ℝ) (a : Bool) (k : ℕ) (w : List Bool) :=
  future X.prob d w ((!a)::runPrefix a k)

def rest (X : StationaryLaw) (d : ℝ) (a : Bool) (k : ℕ) (w : List Bool) :=
  future X.prob d w (runPrefix a k)

theorem Residual.rest_change (h : Residual X p μ) (a : Bool) (k : ℕ) (w : List Bool) :
    future X.prob d w (runPrefix a k ++ [!a]) = p.tail k * start X d (!a) 0 w := by
  apply future_ratio
  intro z
  obtain ⟨f,hf,he⟩ := h.factor
  simp only [List.append_assoc,List.singleton_append,Bool.not_not,he]
  change _ = _ * X.prob (runPrefix a 0 ++ ((!a)::z))
  rw [he,p.tail_zero,one_mul]

theorem Residual.start_change (h : Residual X p μ) (a : Bool) (k : ℕ) (w : List Bool) :
    future X.prob d w (((!a)::runPrefix a k) ++ [!a]) = p.mass k * start X d (!a) 0 w := by
  apply future_ratio
  intro z
  obtain ⟨f,hf,he⟩ := h.factor
  simp only [List.cons_append,List.append_assoc,List.nil_append,Bool.not_not]
  change _ = _ * X.prob (runPrefix a 0 ++ ((!a)::z))
  rw [he,p.tail_zero,one_mul]
  have ht := he a (k+1) z
  rw [runPrefix_step,List.cons_append] at ht
  have hl := (X.consistent.2 (runPrefix a k ++ ((!a)::z))).1
  rw [he a k z,p.tail_step k,add_mul] at hl
  cases a <;> simp only [Bool.not_false,Bool.not_true] at * <;> linarith

open Lean in
run_cmd do
  for nm in #[``future_ratio,``Residual.rest_change,``Residual.start_change] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
