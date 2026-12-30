import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseSide

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {s N q m : ℕ} {Ω γ : Type} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ArrayRows s N q) (W : Ω → γ)

def symb (j : Fin s) (i : Fin N) (w : Ω) := X w j i

def surprise (j : Fin s) (i : Fin N) :=
  z (side X W j.val) (symb X j i)

def after (Y : Ω → Block m) (j : Fin s) (i : Fin N) :=
  z (pair (pair (past X j.val) Y) W) (symb X j i)

def inc (Y : Ω → Block m) (j : Fin s) (w : Ω) :=
  z (side X W j.val) Y w - z (side X W (j.val+1)) Y w

def deficit (Y : Ω → Block m) (j : Fin s) (i : Fin N) (w : Ω) :=
  max (z (side X W (j.val+1)) Y w - z (pair (side X W j.val) (symb X j i)) Y w) 0 +
  max (-inc X W Y j w) 0

lemma deficit_pos (Y : Ω → Block m) (j : Fin s) (i : Fin N) (w : Ω) :
    0 ≤ deficit X W Y j i w := add_nonneg (le_max_right _ _) (le_max_right _ _)

lemma deficit_mean (Y : Ω → Block m) (j : Fin s) (i : Fin N) :
    av (deficit X W Y j i) ≤ 2 := by
  unfold deficit inc
  simp only [neg_sub]
  rw [av_add]
  have h₁ : refines (side X W (j.val+1)) (pair (side X W j.val) (symb X j i)) := by
    intro x w h
    obtain ⟨he,hx⟩ := next_refines X W j h
    exact Prod.ext he (congrFun hx i)
  have h₂ : refines (side X W (j.val+1)) (side X W j.val) :=
    fun _ _ h => (next_refines X W j h).1
  apply le_trans (add_le_add (positive_log (refined_ratio _ _ Y h₁))
    (positive_log (refined_ratio _ _ Y h₂)))
  norm_num

lemma bayes (Y : Ω → Block m) (j : Fin s) (i : Fin N) (w : Ω) :
    surprise X W j i w = after X W Y j i w + z (side X W j.val) Y w -
      z (pair (side X W j.val) (symb X j i)) Y w := by
  let V := side X W j.val
  let B := symb X j i
  have he : size (pair V (pair B Y)) w = size (pair V (pair Y B)) w :=
    size_eq _ (fun x => by simp [pair,and_comm])
  have h : z V (pair B Y) w = z V (pair Y B) w := by rw [z,z,he]
  rw [z_pair,z_pair] at h
  have hh : after X W Y j i = z (pair V Y) B :=
    z_congr _ (by intros; simp [V,side,pair,and_assoc,and_comm,and_left_comm])
  rw [hh]
  change z V B w = z (pair V Y) B w + z V Y w - z (pair V B) Y w
  linarith

lemma survive_one (Y : Ω → Block m) (j : Fin s) (i : Fin N) (w : Ω)
    {b : ℝ} (hb : 0 ≤ b) (S : Finset (Fin s)) (hs : j ∈ S → after X W Y j i w ≤ b) :
    (if j ∈ S then surprise X W j i w else 0) ≤ b + inc X W Y j w + deficit X W Y j i w := by
  unfold deficit
  split
  · rename_i hj

    rw [bayes]
    have hd := le_max_left
      (z (side X W (j.val+1)) Y w - z (pair (side X W j.val) (symb X j i)) Y w) 0
    have hn := le_max_right (-inc X W Y j w) 0
    unfold inc at *
    linarith [hs hj]
  · have hd := le_max_right
      (z (side X W (j.val+1)) Y w - z (pair (side X W j.val) (symb X j i)) Y w) 0
    linarith [le_max_left (-inc X W Y j w) 0]


open Lean in
run_cmd do
  for n in #[``deficit_pos, ``deficit_mean, ``bayes, ``survive_one] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
