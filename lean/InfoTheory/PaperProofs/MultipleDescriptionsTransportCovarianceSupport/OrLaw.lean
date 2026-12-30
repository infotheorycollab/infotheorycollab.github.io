import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.OrLawBase

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Structure OrLaw
open scoped Classical

variable {p d : ℝ}

/-- A binary common bit exactly symmetrizes the OR and complementary slices. -/
theorem or_zb (h : Params p d) :
    Realizes dHam fair (sym (orRate p d) 0 d) 2 (fun _ => 1/2)
      ![row h, push flip (row h)] := by
  refine ⟨⟨fun _ => by norm_num,by norm_num [Fin.sum_univ_two]⟩,?_,?_⟩
  · intro x
    rw [Fin.sum_univ_two]
    change 1/2 * ((law (row h)).map src).pmf x +
      1/2 * ((law (push flip (row h))).map src).pmf x = fair.pmf x
    rw [marginal_flip,fair_pmf]
    have hs := ((law (row h)).map src).sum_one
    rw [Fintype.sum_bool] at hs
    cases x <;> simp only [Bool.not_true,Bool.not_false] <;> linarith only [hs]
  intro k
  rw [Fin.sum_univ_two]
  change 1/2*costs dHam fair (row h) k + 1/2*costs dHam fair (push flip (row h)) k ≤ _
  rw [flip_cost]
  linarith only [feasible h k]

/-- A single slice suffices for EGC at the fair source marginal. -/
theorem or_eg (h : Params p d) (he : p = 1/2) :
    Realizes dHam fair (sym (orRate p d) 0 d) 1 (fun _ => 1) (fun _ => row h) ∧
      row h ∈ fixed fair Bool Bool Bool := by
  refine ⟨⟨⟨fun _ => by norm_num,by simp⟩,?_,?_⟩,fair_row h he⟩
  · intro x
    simp [fair_row h he x]
  intro k
  simpa using feasible h k

theorem or_achieve {p d : ℝ} (hp : 2*d ≤ p) (hp' : p ≤ 1/2) (hd : 0 ≤ d)
    (eg : Bool) (he : eg = true → p = 1/2) :
    sym (2 - binaryEntropy p + 2 * binaryEntropy (p-d) -
      (negPLogP (1-p) + negPLogP d + negPLogP d + negPLogP (p-2*d))) 0 d ∈
      raw dHam fair eg := by
  have h : Params p d := ⟨hp,hp',hd⟩
  cases eg
  · exact ⟨_,_,_,or_zb h,by simp⟩
  obtain ⟨hr,hf⟩ := or_eg h (he rfl)
  exact ⟨_,_,_,hr,fun _ _ => hf⟩

open Lean in
run_cmd do
  for n in #[``or_zb, ``or_eg, ``or_achieve] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
