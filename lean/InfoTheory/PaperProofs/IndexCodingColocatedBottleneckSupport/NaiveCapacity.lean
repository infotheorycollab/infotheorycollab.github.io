import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.NaiveCut
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.FiniteRate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
variable {V K t M b k m : ℕ} {N : MultiSourceDAG V K}

open InfoTheory.Known.Certificates.IndexCodingSingleLetter

theorem naive_upper : dagAsympCapacity naive ≤ 3/2 := by
  apply csSup_le ⟨0,zero_achievable naive⟩
  intro R hr
  obtain ⟨L,hL,h⟩ := reliable_half hr
  apply slope_bound (c := 2) L
  intro t ht
  obtain ⟨F,S,hf,hs⟩ := h t ht
  have hu : msgCount t R ^ 2 ≤ 2^(3*t+1) := by
    rw [pow_succ 2 (3*t),mul_comm (2^(3*t)) 2]
    exact hs.trans (Nat.mul_le_mul_left _ (naive_cut hf))
  have hm := msg_pos t R
  have hz : (msgCount t R : ℝ)^2 ≤ (2:ℝ)^(3*t+1) := by exact_mod_cast hu
  have hh := log2_le_log2 (by positivity) hz
  rw [bits_power,log2_two_pow] at hh
  push_cast at hh
  linarith [msg_lower t R]

theorem naive_lower : 3/2 ≤ dagZeroErrorCapacity naive := by
  have he : (3:ℝ)/2 = log2 (↑(8:ℕ)) / (↑(2:ℕ):ℝ) := by
    have hh := log2_two_pow 3
    norm_num at hh ⊢
    rw [hh]
  exact finite_rate_le naive_nonlocal ⟨2,8,by decide,by decide,naive_exact,he⟩

theorem smuggling (G : IndexCodingInstance 2) (h : ∀ i j, i ≠ j → G.sideInfo i j) :
    dagZeroErrorCapacity naive = 3/2 ∧ dagAsympCapacity naive = 3/2 ∧
    1/indexCodingBroadcastRate G = 1 ∧ 1/indexCodingBroadcastRate G < dagZeroErrorCapacity naive := by
  have hc := dagZeroErrorCapacity_le_dagAsympCapacity naive naive_nonlocal
  have he := le_antisymm (hc.trans naive_upper) naive_lower
  rw [he,beta_complete G (by decide) h]
  exact ⟨rfl,le_antisymm naive_upper (naive_lower.trans hc),by norm_num,by norm_num⟩

open Lean in
run_cmd do
  for n in #[``naive_upper, ``naive_lower, ``smuggling] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
