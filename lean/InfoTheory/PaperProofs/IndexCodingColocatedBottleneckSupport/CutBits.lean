import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.BinaryBound
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.AuditCut
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Pipe
variable {n t M : ℕ} (G : IndexCodingInstance n) (p q : ℕ)

open InfoTheory.Known.Certificates.IndexCodingSingleLetter

theorem signal_bits {n m t p q M s a : ℕ} (hm : m ≤ n) (ha : 0 < a) (hM : 0 < M)
    (hs : M^n ≤ 2*s)
    (hb : (s:ℝ)^2 ≤ (((2:ℝ)^t)^q)^m * (M:ℝ)^(n-m) * ((a:ℝ) * ((2:ℝ)^t)^p)) :
    ((n:ℝ)+m)*log2 M ≤ 2 + (m:ℝ)*(q*t) + log2 a + (p:ℝ)*t := by
  have hh : ((M:ℝ)^n)^2 ≤ 2^2 * ((((2:ℝ)^t)^q)^m * (M:ℝ)^(n-m) *
      ((a:ℝ) * ((2:ℝ)^t)^p)) := by
    calc
      _ ≤ ((2:ℝ)*s)^2 := by
        apply pow_le_pow_left₀ (by positivity) _ 2
        exact_mod_cast hs
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hw := log2_le_log2 (by positivity) hh
  have htwo : log2 2 = 1 := by simpa using log2_two_pow 1
  repeat rw [bits_mul (by positivity) (by positivity)] at hw
  simp only [real_bits_pow,htwo,Nat.cast_ofNat,Nat.cast_sub hm] at hw
  linarith

theorem capacity_bits {R : ℝ} (h : IsAsympAchievable (dag G p q) R) :
    (indexCodingBroadcastRate G + (used G).card)*R ≤
      p + ((used G).card:ℝ)*q := by
  obtain ⟨L,_,hh⟩ := reliable_half h
  let m := (used G).card
  have hm : m ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  apply slope_bound (c := 2 + n + m + (n - indexCodingBroadcastRate G)) L
  intro t ht
  obtain ⟨F,S,hf,hs⟩ := hh t ht
  have hM := msg_pos t R
  letI : NeZero (msgCount t R) := ⟨hM.ne'⟩
  have h1 := signal_bits hm (independence_pos G (Fin (msgCount t R))) hM hs (selector_cut hf)
  have h2 := independence_bits G t h.1
  have h3 := mul_le_mul_of_nonneg_left (msg_lower t R).le
    (by positivity : 0 ≤ (n:ℝ) + m)
  unfold m at *
  linarith

theorem capacity_private (hn : 0 < n) {R : ℝ} (h : IsAsympAchievable (dag G p q) R) :
    R ≤ q := by
  obtain ⟨L,_,hh⟩ := reliable_half h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  apply slope_bound (c := 1 + (n:ℝ)) L
  intro t ht
  obtain ⟨F,S,hf,hs⟩ := hh t ht
  have hm := msg_pos t R
  have hc : (msgCount t R:ℝ)^n ≤ (2:ℝ)^(t*(q*n)+1) := by
    rw [pow_succ,mul_comm, pow_mul]
    exact_mod_cast hs.trans (Nat.mul_le_mul_left _ (audit_cut hf))
  have he := log2_le_log2 (by positivity) hc
  rw [bits_power,log2_two_pow] at he
  push_cast at he
  linarith [mul_le_mul_of_nonneg_left (msg_lower t R).le (Nat.cast_nonneg (α := ℝ) n)]
end Pipe

open Lean in
run_cmd do
  for n in #[``Pipe.signal_bits, ``Pipe.capacity_bits, ``Pipe.capacity_private] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
