import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonFinite
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonMargins
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonRounded

/-! From a finite window in the dual chain to an ordered off-diagonal
pair-energy bound for every indexed codebook. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real Filter Topology
variable {n k w r t M l L : ℕ} {a u z e b c R H D : ℝ}

theorem bias_match (hn : 2*w ≤ n) (hr : r ≤ w)
    (ha : n*a = (w:ℝ)) (he : n*e = ((2*r:ℕ):ℝ)) (he' : e < 1) :
    ((n-2*r:ℕ):ℝ)*conditionalBias a e = ((w-r:ℕ):ℝ) := by
  have h : 0 < 1-e := by linarith
  rw [conditionalBias,Nat.cast_sub (by omega : 2*r ≤ n),Nat.cast_sub hr,
    ← he,← ha]
  have h₁ : (r:ℝ) = n*e/2 := by push_cast at he; linarith
  rw [h₁]
  field_simp

theorem target_of_bound {Q : ℝ} (hn : 0 < n) (hz : 0 < z ∧ z < 1)
    (hM : 0 < (M:ℝ)) (hm : n*R-log 4 ≤ log M)
    (h : log 2-log (1+z)-R+D+overhead z n/n ≤ H)
    (hq : (M:ℝ)^2*mainTerm n z D ≤ 2*(2:ℝ)^n*Q) :
    (M:ℝ)*exp (-(n:ℝ)*H) ≤ Q := by
  have hi := target_margin hn hz hM hm h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*(2:ℝ)^n by positivity)
  linarith only [hq,mul_le_mul_of_nonneg_left hi hM.le]

set_option maxHeartbeats 550000 in
theorem operational (h₀ : 0 < n) (hn : 2*w ≤ n) (hk : k ≤ w) (hr : r ≤ w)
    (hl : 0 < l) (hL : l+L < k)
    (hb : ∀ i, l ≤ i → i ≤ l+L → b ≤ step hn (scale n) i i)
    (hc : ∀ i, l ≤ i → i < l+L →
      c ≤ sqrt (step hn (scale n) i (i+1)*step hn (scale n) (i+1) i))
    (hloss : ((L:ℝ)+1)*(1-scale n*r) < (L+1:ℝ)*b+L*(2*c))
    (hz : 0 < z ∧ z < 1) (ha : 0 < a ∧ a < 1) (hu : 0 < u ∧ u < 1)
    (he : 0 < e ∧ e < 1)
    (hwa : n*a = (w:ℝ)) (hku : n*u = (k:ℝ)) (hre : n*e = ((2*r:ℕ):ℝ))
    (hβ : 0 < conditionalBias a e ∧ conditionalBias a e < 1) (hβ' : z < shellFactor a e)
    (hM : 0 < (M:ℝ)) (hm : n*R-log 4 ≤ log M)
    (hs : log 2-binEntropy a+binEntropy u+bernCost e (z/(1+z))+overhead z n/n ≤ R)
    (ht : log 2-log (1+z)-R+bernCost e (z/(1+z))+overhead z n/n ≤ H)
    (x : Slice n w) (C : Fin M → Word n) :
    (M:ℝ)*exp (-(n:ℝ)*H) ≤ pairs C z := by
  let v := conditionalBias a e
  change z < affinity v at hβ'
  have hf := And.intro hβ'.le (affinity_range hβ).2
  have h₁ := bias_match hn hr hwa hre he.2
  have h₂ := steps_bounds h₀ hz.1 hβ'.le
  have h₃ := steps_log hz hf n
  have h₄ : 0 ≤ shellWeight n w v :=
    mul_nonneg (pow_nonneg hβ.1.le _) (pow_nonneg (sub_nonneg.mpr hβ.2.le) _)
  apply target_of_bound h₀ hz hM hm ht
  exact finite_energy hn C x (scale_pos h₀).1.le (scale_small h₀ hn).1 hk hr hl hL hb hc hloss
    hz.1.le h₄ (weight_hi h₀ hn hβ hz.1 h₂.1)
    (main_lower h₀ hn hr hβ h₁ hz.1 h₂.2 he hre)
    (diagonal_margin h₀ (by omega) (by omega) hz.1 ha hu hwa hku hM hm h₃ hs)

end
open Lean Elab Command in
run_cmd do
  for result in #[``bias_match,``target_of_bound,``operational] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
