import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.AllLengths
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Filter Topology Thinning
namespace Strategy

def fits (r : ℝ) (n m : ℕ) := count r n ≤ m ∧ (r = 0 → m = 1)

def broad (E : Experiment) (n : ℕ) (x : Point) (B δ : ℝ) :=
  ∃ (m l : ℕ) (C : MatrixCode E (Fin m) (Fin l)),
    fits x.1 n m ∧ fits x.2.1 n l ∧
    (∀ i a b, C.costs i a b ∈ Set.Icc 0 B) ∧
    matrix C.err ≤ δ ∧ matrix C.left ≤ x.2.2.1 + δ ∧ matrix C.right ≤ x.2.2.2 + δ

theorem slack_count {r δ : ℝ} (hr : 0 ≤ r) (hd : 0 < δ) (B : ℝ) :
    ∀ᶠ n in atTop, ∀ m, fits r n m → count r n = m ∨ 3*B^2 ≤ count r n*δ^2 := by
  rcases hr.eq_or_lt with h|h
  · exact Eventually.of_forall fun n m hm => Or.inl (by simp [hm.2 h.symm,← h,count])
  filter_upwards [(growth h).eventually (eventually_ge_atTop (3*B^2/δ^2))] with n hn
  exact fun _ _ => Or.inr ((div_le_iff₀ (by positivity : 0 < δ^2)).mp hn)

theorem broad_attains (E : ℕ → Experiment) (x : Point) (B : ℝ)
    (hr : 0 ≤ x.1) (hs : 0 ≤ x.2.1) (hd : 0 ≤ x.2.2.1) (he : 0 ≤ x.2.2.2)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, broad (E n) n x B δ) :
    attainable E x := by
  refine ⟨hr,hs,hd,he,fun δ hδ => ?_⟩
  have ha : 0 < δ/3 := by positivity
  filter_upwards [h _ ha,slack_count hr ha B,slack_count hs ha B] with n hn h₁ h₂
  obtain ⟨m,l,C,hm,hl,hb,hu,hv,hw⟩ := hn
  obtain ⟨e,herr,hc⟩ := C.realize_subset (n:=n) (r:=x.1) (s:=x.2.1)
    (by simpa using hm.1) (by simpa using hl.1) hb ha.le
    (by simpa using h₁ m hm) (by simpa using h₂ l hl)
  exact ⟨hδ.le,e,by linarith only [hu,herr],
    MatrixCode.loosen hc (by linarith only [hv]) (by linarith only [hw])⟩
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.fits, ``Strategy.broad, ``Strategy.slack_count, ``Strategy.broad_attains] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
