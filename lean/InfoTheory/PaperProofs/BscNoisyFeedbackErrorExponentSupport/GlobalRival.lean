import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ConditionPair
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ShellIdentification
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RivalSuffix

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section
variable {m k K : ℕ}

abbrev RivalRule (m K : ℕ) := (Fin K → Word m) → Rival K m

def allowedRival (d lo hi : ℝ) (Y : Fin K → Word m) (i j : Fin K) :=
  j ≠ i ∧ shell d lo hi (mismatch (Y i) (Y j))

def GlobalML (a d lo hi : ℝ) (G : RivalRule m K) :=
  ∀ Y i z, G Y i z ≠ i ∧ ∀ j, allowedRival d lo hi Y i j →
    allowedRival d lo hi Y i (G Y i z) ∧
    idKernel a (mismatch (Y i) (Y j)) (matchEcho (Y i) z) ≤
      idKernel a (mismatch (Y i) (Y (G Y i z))) (matchEcho (Y i) z)

theorem global_ml_exists (m k : ℕ) (a d lo hi : ℝ) :
    ∃ G : RivalRule m (k+2), GlobalML a d lo hi G := by
  classical
  have h (Y : Fin (k+2) → Word m) (i : Fin (k+2)) (z : Word m) :
      ∃ t, t ≠ i ∧ ∀ j, allowedRival d lo hi Y i j →
        allowedRival d lo hi Y i t ∧
        idKernel a (mismatch (Y i) (Y j)) (matchEcho (Y i) z) ≤
          idKernel a (mismatch (Y i) (Y t)) (matchEcho (Y i) z) := by
    let S := Finset.univ.filter (allowedRival d lo hi Y i)
    by_cases hs : S.Nonempty
    · obtain ⟨t,ht,hm⟩ := Finset.exists_max_image S
        (fun j => idKernel a (mismatch (Y i) (Y j)) (matchEcho (Y i) z)) hs
      have ha := (Finset.mem_filter.mp ht).2
      exact ⟨t,ha.1,fun j hj => ⟨ha,hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩⟩
    · exact ⟨i.succAbove 0,Fin.succAbove_ne _ _,fun j hj =>
        (hs ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩).elim⟩
  choose G hG using h
  exact ⟨G,hG⟩

theorem pair_candidate (i : Fin (k+2)) (j : Fin (k+1)) (x y : Word m)
    (X : Fin k → Word m) (r : Option (Fin k)) :
    mismatch x (fixPair i j x y X (rivalLabel i j r)) = shellCandidate x y X r := by
  cases r <;> simp [fixPair,rivalLabel,shellCandidate]

theorem global_to_shell {a d lo hi : ℝ} {x y : Word m}
    (hu : shell d lo hi (mismatch x y)) {G : RivalRule m (k+2)} (hG : GlobalML a d lo hi G)
    (i : Fin (k+2)) (j : Fin (k+1)) :
    ∃ g : ShellDecoder m k, IsShellML a d lo hi x y g ∧
      ∀ X z, rivalLabel i j (g X (matchEcho x z)) = G (fixPair i j x y X) i z := by
  have hm (z : Word m) : matchEcho x (matchEcho x z) = z := (echoEquiv x).left_inv z
  have h (X : Fin k → Word m) (z : Word m) :=
    label_surjective i j (hG (fixPair i j x y X) i (matchEcho x z)).1
  choose g hg using h
  refine ⟨g,?_,fun X z => by rw [hg,hm]⟩
  intro X z
  have hbest (r : Option (Fin k)) (hr : shell d lo hi (shellCandidate x y X r)) :=
    (hG (fixPair i j x y X) i (matchEcho x z)).2 (rivalLabel i j r)
      ⟨label_ne _ _ _,by rw [fixPair_left,pair_candidate]; exact hr⟩
  simp only [← hg X z,allowedRival,fixPair_left,pair_candidate,hm] at hbest
  exact ⟨(hbest none hu).1.2,fun r hr => (hbest r hr).2⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``global_ml_exists,``global_to_shell] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
