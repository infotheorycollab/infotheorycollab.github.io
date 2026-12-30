import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.FiniteSlice
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Restrict
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Size
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

theorem construction {T : Finset (ι → ℤ)} (ht : T.Nonempty) {D : ℤ}
    (hq : 2*D^2 < (q:ℤ)) (hD : 2*D < (q:ℤ)) (hd : 0 ≤ D)
    (hb : ∀ x ∈ T, Box D x) (he : ∀ x ∈ T, ∀ y ∈ T, energy x = energy y)
    (s : Bool) (good : Finset (WordPair ι)) {L : ℝ} (hl : 0 ≤ L)
    (hc : ∀ p ∈ good, ((rivals T s p).card:ℝ) ≤ L)
    (B F : Finset (ι → ℤ)) (hf : (T ×ˢ T).image (label (!s)) ⊆ F)
    (hty : ∀ p ∈ good, label (!s) p ∈ B)
    (hB : ∀ z ∈ B, ∀ i, |z i| < (q:ℤ)) (hF : ∀ z ∈ F, ∀ i, |z i| < (q:ℤ))
    {m t : ℝ} (hm : 16 ≤ m) (ht' : 8 ≤ t) (hdef : T.card*(1/(q:ℝ)) = m)
    (hd' : 2*(D:ℝ) ≤ m^2*t^5) (herr : 4*pairError q T good L ≤ m^2/t^5)
    {N : ℕ} (hn : 0 < N) (hn' : (N:ℝ) ≤ m/4) :
    ∃ p : ℕ, ∃ C : Clean s p (m/t^2), C.A.card = N ∧ (p:ℝ) ≤ 2*(m^2*t^5) ∧
      (C.B.card:ℝ) ≤ 8*labelCost q B ∧
      ((oppositeSet C.A s).card:ℝ) ≤ 8*labelCost q F := by
  obtain ⟨X,hsub,hx,he',hb',hf'⟩ := finite_slice ht hq hD hd hb he s good hl hc B F hf hty hB hF
  rw [hdef] at hx
  obtain ⟨hx₁,hx₂⟩ := size_window hm hx
  have hs : 0 < (X.S.card:ℝ) := by linarith
  have hs' := projection_scale hm ht' hs.le hx₂
  have hn₁ : 1 ≤ (X.S.card:ℝ) := by linarith
  obtain ⟨p,hp,hp₁,hp₂⟩ := find_prime (m^2*t^5) (by nlinarith)
  letI : Fact p.Prime := ⟨hp⟩
  have hp₃ : 2*D < (p:ℤ) := by exact_mod_cast hd'.trans_lt hp₁
  obtain ⟨C,hu,h₁,h₂⟩ := finite_short X hp₃ (fun x h => hb x (hsub h))
    (hs'.trans_lt hp₁) (Finset.card_pos.mp (by exact_mod_cast hs)) (m/t^2)
  have hh := hn'.trans (compression_budget hm ht' hx₁ hx₂ hp₁ (he'.trans herr) hu)
  obtain ⟨R,hr,hr₁,hr₂⟩ := restrict_clean C N hn (by exact_mod_cast hh)
  refine ⟨p,R,hr,hp₂,?_,?_⟩
  · have h : (R.B.card:ℝ) ≤ 2*X.B.card := by exact_mod_cast hr₁.trans h₁
    linarith only [h,hb']
  have h : ((oppositeSet R.A s).card:ℝ) ≤ 2*X.F.card := by exact_mod_cast hr₂.trans h₂
  linarith only [h,hf']

open Lean in
run_cmd do
  for n in #[``construction] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
