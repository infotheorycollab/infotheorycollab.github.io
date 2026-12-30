import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ShellUnion
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.IdentificationEcho

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {m k : ℕ}

/-- The true rival has label none. The other k messages have labels some i. -/
abbrev ShellDecoder (m k : ℕ) := (Fin k → Word m) → Word m → Option (Fin k)

def shellCandidate (x y : Word m) (X : Fin k → Word m) : Option (Fin k) → Word m
  | none => mismatch x y
  | some i => mismatch x (X i)

/-- Only winner feasibility and likelihood maximality are required. -/
def IsShellML (a d lo hi : ℝ) (x y : Word m) (g : ShellDecoder m k) :=
  ∀ X z, let u := shellCandidate x y X (g X z)
         shell d lo hi u ∧ ∀ i, shell d lo hi (shellCandidate x y X i) →
           idKernel a (shellCandidate x y X i) z ≤ idKernel a u z

theorem exists_shell_ml (k : ℕ) (a : ℝ) {d lo hi : ℝ} {x y : Word m}
    (hu : shell d lo hi (mismatch x y)) :
    ∃ g : ShellDecoder m k, IsShellML a d lo hi x y g := by
  classical
  let S := fun X : Fin k → Word m =>
    Finset.univ.filter (fun i => shell d lo hi (shellCandidate x y X i))
  have hs (X : Fin k → Word m) : (S X).Nonempty :=
    ⟨none,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
  have h (X : Fin k → Word m) (z : Word m) :=
    Finset.exists_max_image (S X) (fun i => idKernel a (shellCandidate x y X i) z) (hs X)
  choose g hg hm using h
  exact ⟨g,fun X z => ⟨(Finset.mem_filter.mp (hg X z)).2,fun i hi' =>
    hm X z i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩)⟩⟩

def shellMiss (g : ShellDecoder m k) (X : Fin k → Word m) (z : Word m) : ℝ :=
  if g X z = none then 0 else 1

theorem shell_conditional {a d lo hi ρ : ℝ} (ha : 0 < a ∧ a < 1)
    (hd : 0 < d ∧ d < 1/2) (hr : 0 < ρ ∧ ρ ≤ 1)
    {x y : Word m} (hu : shell d lo hi (mismatch x y))
    {g : ShellDecoder m k} (hg : IsShellML a d lo hi x y g) (z : Word m) :
    idKernel a (mismatch x y) z * (∑ X, listMass m k * shellMiss g X z) ≤
      (((k:ℝ)+2)*shellFactor m d hi)^ρ *
        (idKernel a (mismatch x y) z ^ (1/(1+ρ)) * idAverage a d ρ z ^ ρ) := by
  let L := fun u => idKernel a u z ^ (1/(1+ρ))
  let e := fun X => shellMiss g X z
  have he (X) : 0 ≤ e X ∧ e X ≤ 1 := by unfold e shellMiss; split <;> norm_num
  have ht (X) (hX : 0 < e X) : ∃ i : Fin k, shell d lo hi (mismatch x (X i)) ∧
      L (mismatch x y) ≤ L (mismatch x (X i)) := by
    have h := hg X z
    cases hG : g X z with
    | none => simp [e,shellMiss,hG] at hX
    | some i =>
      simp only [hG,shellCandidate] at h
      exact ⟨i,h.1,rpow_le_rpow (idKernel_pos ha _ _).le (h.2 none hu)
        (by have := hr.1; positivity)⟩
  obtain ⟨h₁,h₂,h₃⟩ := union_weight hd x L
    (fun u => (rpow_pos_of_pos (idKernel_pos ha _ _) _).le) e he ht
  have h := gallager_fraction (idKernel_pos ha (mismatch x y) z) hr ⟨h₁,h₂⟩ h₃
  have hA : 0 ≤ idAverage a d ρ z := Finset.sum_nonneg fun u _ =>
    mul_nonneg (row_pos (show 0 < 1-d by linarith [hd.2]) hd.1 u).le
      (rpow_pos_of_pos (idKernel_pos ha _ _) _).le
  have hB : 0 ≤ ((k:ℝ)+2)*shellFactor m d hi := by unfold shellFactor; positivity
  refine h.trans_eq ?_
  erw [mul_rpow hB hA,mul_left_comm]

end
open Lean Elab Command in
run_cmd do
  for result in #[``exists_shell_ml,``shell_conditional] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
