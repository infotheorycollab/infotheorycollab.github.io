import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.SparseShell
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BurnashevLine

/-! A sufficient condition for the Burnashev endpoint, purely in terms of
binary codebooks and pair counts. Its universal validity is left open. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Filter Set InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
noncomputable section
namespace Spectrum
variable {M n : ℕ} {p R B : ℝ}

def meetsBound (p B : ℝ) (C : Fin M → Word n) : Prop :=
  (∃ (r : ℕ) (b : ℝ), 0 < radiusCost n r b ∧
    2*radiusCost n r b * (M*B) ≤ pairSum C (charge n r b) * weight p n r) ∨
  (∃ (r : ℕ) (L : ℝ) (A : Finset (Word n)), 0 < L ∧
    (∀ y ∈ A, ((sphere C y r).card:ℝ) ≤ L) ∧
    L * (M*B) ≤ (pairSum C (fun d => (commonCount n r d : ℝ)) -
      ∑ y ∈ Aᶜ, pairMass C r y) * weight p n r)

theorem min_error_of_meetsBound (hp : 0 ≤ p ∧ p ≤ 1) (hM : 0 < M)
    (h : ∀ C : Fin M → Word n, meetsBound p B C) :
    B ≤ noisyMinError p (1/2) n M := by
  rw [noisyMinError_half hM hp.1 hp.2]
  apply le_csInf
  · exact ⟨_,fun _ _ _ => false,fun _ => false,fun _ => ⟨0,hM⟩,rfl⟩
  rintro _ ⟨enc,z,dec,rfl⟩
  let C : Fin M → Word n := fun i t => enc t i (prefixOf z t)
  rw [avgErrorProb,Finset.sum_comm,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
  change M*B ≤ ∑ y, errorAt p C y (dec y)
  rcases h C with ⟨r,b,hb,hs⟩ | ⟨r,L,A,hL,hl,hs⟩
  · rw [← score_eq_pairSum] at hs
    exact le_of_mul_le_mul_left (hs.trans (sphere_charge hp C dec r b hb.le)) (by positivity)
  · exact le_of_mul_le_mul_left (hs.trans (sparse_charge hp C dec r L hL.le A hl)) hL

def endpointCounts (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ C : Fin (rateMessages (burnashevRate p) n) → Word n,
    meetsBound p (exp (-(n:ℝ)*(randomIntercept p - burnashevRate p + ε))) C

theorem endpoint_of_counts (hp : 0 < p ∧ p < 1/2) (h : endpointCounts p) :
    upperExponent p (1/2) (rateMessages (burnashevRate p)) ≤
      randomIntercept p - burnashevRate p := by
  have hM := eventually_rate_two (burnashev_positive hp)
  have hb := (closed_bounded hp (by norm_num : 0 ≤ (1:ℝ)/2 ∧ (1:ℝ)/2 ≤ 1/2) hM).1
  have H (ε : ℝ) (he : 0 < ε) :
      upperExponent p (1/2) (rateMessages (burnashevRate p)) ≤
        randomIntercept p - burnashevRate p + ε := by
    refine limsup_le_of_le hb.isCoboundedUnder_le ?_
    filter_upwards [hM,eventually_gt_atTop 0,h ε he] with n hm hn hc
    have h₀ := min_error_of_meetsBound ⟨hp.1.le,by linarith [hp.2]⟩
      ((by decide : 0 < 2).trans_le hm) hc
    have h₁ := log_le_log (exp_pos _) h₀
    rw [log_exp] at h₁
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    linarith
  by_contra! ht
  obtain ⟨u,hu,hv⟩ := exists_between ht
  linarith [H (u-(randomIntercept p-burnashevRate p)) (by linarith)]

theorem threshold_of_counts (hp : 0 < p ∧ p < 1/2)
    (hR : R ∈ Ico (burnashevRate p) (criticalRate p)) (h : endpointCounts p) :
    ∃ q ∈ Ioc (0:ℝ) (1/2), identificationInfo p q (shellDistance p) = R-expurgatedRate p ∧
      q ≤ strictThreshold p R ∧ strictThreshold p R ≤ 1/2 ∧
      (R = expurgatedRate p → strictThreshold p R = 1/2) :=
  threshold_from_endpoint hp hR (endpoint_of_counts hp h)

end Spectrum
end
open Lean Elab Command Spectrum in
run_cmd do
  for result in #[``min_error_of_meetsBound,``endpoint_of_counts,``threshold_of_counts] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
