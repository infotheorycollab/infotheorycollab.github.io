import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Count
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Fair

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {δ γ η : ℝ}

def cap (γ η : ℝ) := (32 / (γ^2*η^4) + 5)*(1/η^2+1/η^3)

lemma cap_small (hg : 0 < γ) (hg' : γ ≤ 1) (he : 0 < η) (he' : η ≤ 1) :
    4/(γ*η^2) < cap γ η := by
  have hc : γ*η^4 ≤ 1 := mul_le_one₀ hg' (by positivity) (pow_le_one₀ he.le he')
  calc
    _ < (32 / (γ^2*η^4))*(1/η^2) := by
      field_simp
      nlinarith
    _ ≤ _ := by
      unfold cap
      exact mul_le_mul (le_add_of_nonneg_right (by norm_num))
        (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)

lemma cap_large (hg : 0 < γ) (he : 0 < η) (hn : 0 < n)
    (h : 4/(γ*η^2) ≤ (n:ℝ)) :
    2*(1/(n:ℝ) + Real.sqrt ((γ*η^2/4)^2))/η^2 ≤ γ := by
  have ht := (div_le_iff₀ (by positivity : 0 < γ*η^2)).mp h
  have hs : 1/(n:ℝ) ≤ γ*η^2/4 :=
    (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr (by linarith)
  rw [Real.sqrt_sq (by positivity)]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

lemma outside_bad {A : Finset (Word k)} {C : Code k n} {i : Fin k}
    (h : i ∉ badIndices A C η) :
    ((badCoords A C η i).card : ℝ) < η*n ∧ Quiet A C i (badCoords A C η i) 1 η := by
  have hh : |corr A (fun _ => 1) i| ≤ η ∧
      ((badCoords A C η i).card : ℝ) < η*n := by
    by_contra h'
    exact h (mem_filter.mpr ⟨mem_univ _,h'⟩)
  refine ⟨hh.2, ?_⟩
  intro U hd hu
  rcases (show U.card = 0 ∨ U.card = 1 by omega) with h0|h1
  · rw [card_eq_zero.mp h0]; simpa [monoSign] using hh.1
  · obtain ⟨j,rfl⟩ := card_eq_one.mp h1
    have hj : j ∉ badCoords A C η i := by simpa using hd
    have ht : |corr A (fun x => signs C x j) i| ≤ η := by
      exact le_of_not_gt (fun h' => hj (mem_filter.mpr ⟨mem_univ _,h'⟩))
    simpa [monoSign,signs] using ht

lemma cap_bad {A : Finset (Word k)} (C : Code k n) (ha : A.Nonempty) (hn : 0 < n)
    (hg : 0 < γ) (he : 0 < η) (hD : divKL A ≤ 1 / (γ*η^2/4)^2) :
    ((badIndices A C η).card:ℝ) < cap γ η := by
  apply (singletonCount A ha C hn he).trans_le
  have ht : 2 * (1/(γ*η^2/4)^2) = 32/(γ^2*η^4) := by field_simp; ring
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma ceiling_of_count (C : Code k n) (D : RandAdaptiveDecoder k n q) {p M : ℝ}
    (hs : ((good C D δ p).card : ℝ) < M) (hk : M ≤ k) :
    ∃ i x y, (hammingDist y (C x):ℝ) ≤ δ*n ∧ D.successProb i y (x i) ≤ p := by
  by_contra! h
  have hu : good C D δ p = univ := by
    ext i
    exact iff_of_true (mem_filter.mpr ⟨mem_univ _, h i⟩) (mem_univ _)
  rw [hu,card_univ,Fintype.card_fin] at hs
  exact (not_lt_of_ge hk) hs

open Lean in
run_cmd do
  for nm in #[``cap_small, ``cap_large, ``outside_bad, ``cap_bad, ``ceiling_of_count] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
