import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RandomFinite
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RandomExponential
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.AchievableLimit

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Filter
noncomputable section

/-- The random-coding gain in Theorem 6(2), including noiseless echo. -/
theorem random_rate_gain {p q R : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 0 ≤ q ∧ q < 1/2) (hR : 0 < R)
    (hI : R < expurgatedRate p + identificationInfo p q (shellDistance p)) :
    randomIntercept p - R <
      liminf (fun n => blockExponent p q n (rateMessages R n)) atTop := by
  let d := shellDistance p
  let a := idPlus p q
  obtain ⟨hd,hd',hJ,hB⟩ := random_parameters hp
  have hD : 0 < d ∧ d < 1 := ⟨hd,by unfold d; linarith⟩
  obtain ⟨ρ,hr,hgap⟩ := positive_shell_gap hp hq hD
    (show R-expurgatedRate p < identificationInfo p q d by unfold d; linarith)
  let c := log ((1-d)/d)
  let b := |log (ccRow a d (1/2) ρ / ccRow a d a ρ)|
  let T := ccExponent a d ρ
  have h : ρ*R < ρ*expurgatedRate p+T := by unfold T a; linarith only [hgap]
  obtain ⟨ε,he,hl,hu,hε⟩ := select_shell (L:=ρ*c+b) hD h
  let H := expurgatedRate p-ε*c
  let T' := T-ε*b
  have hA : ρ*R < ρ*H+T' := by unfold H T'; linarith only [hε]
  obtain ⟨α,E,hα,hα',hE,h₁,h₂,h₃⟩ := select_split hB hA he
  refine hE.trans_le (achieve_limit hp hq hR (C:=randomPrefactor (bscB p) ρ)
    (by unfold randomPrefactor; positivity) ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨hm,hc⟩ := rate_count hR hn
  obtain ⟨k,hk⟩ : ∃ k : ℕ, rateMessages R n = k+2 := ⟨rateMessages R n - 2,by omega⟩
  obtain ⟨m,l,hn',hm',hl'⟩ := integer_split ⟨hα,hα'⟩ n
  rw [hk] at hc ⊢
  push_cast at hc
  have hf := random_finite hp hq he hl hu hr m l k
  rw [hn'] at hf
  refine hf.trans ?_
  have ht := random_exponential hJ hB ((mul_pos hr.1 hR).trans hA) h₁ h₂ h₃
    (show 0 < (k:ℝ)+2 by positivity) hc hr.1 (by positivity) hm' hl'
  simpa only [shellBound,shellFactor,max_self,H,T',T,expurgatedRate,c,b,a,d] using ht

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``random_rate_gain
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "random_rate_gain depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
