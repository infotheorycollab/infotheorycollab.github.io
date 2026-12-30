import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonEdges
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonOperational

/-! The exponential-scale pair-energy inequality for any fixed strict
choice of auxiliary parameters. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real Filter Topology
variable {n : ℕ} {a u z e R H : ℝ}

theorem freq_mul (hn : 0 < n) (a : ℝ) : n*freq a n = (index a n:ℝ) := by
  unfold freq
  field_simp

theorem dist_mul (hn : 0 < n) (e : ℝ) : n*dist e n = ((2*index (e/2) n:ℕ):ℝ) := by
  rw [dist,mul_left_comm,freq_mul hn,Nat.cast_mul,Nat.cast_ofNat]

set_option maxHeartbeats 650000 in
theorem eventual_energy (hR : 0 < R) (hz : 0 < z ∧ z < 1)
    (ha : 0 < a ∧ a ≤ 1/2) (hu : 0 < u ∧ u < a) (he : 0 < e ∧ e < 1/2)
    (hg : lpDistance a u < e) (h₀ : 0 < conditionalBias a e)
    (h₁ : conditionalBias a e < 1) (h₂ : z < shellFactor a e)
    (hs : log 2-binEntropy a+binEntropy u+bernCost e (z/(1+z)) < R)
    (ht : log 2-log (1+z)-R+bernCost e (z/(1+z)) < H) :
    ∀ᶠ n in atTop, ∀ C : Fin (rateMessages R n / 2) → Word n,
      ((rateMessages R n / 2:ℕ):ℝ)*exp (-(n:ℝ)*H) ≤ pairs C z := by
  obtain ⟨U,V,L,hU,hV,hL⟩ := parameters hu ha.2 hg
  have he' := edges ha.1.le ⟨hu.1,hu.2.trans_le ha.2⟩ hU hV L
  filter_upwards [eventually_gt_atTop 0,rounded_frequencies ha hu he h₀,
    margin_limit ha.1 hu.1 he.1 hs ht,tilt_limit ha.1 he h₀ h₁ h₂,
    message_log hR,(index_grows hu.1).eventually (eventually_gt_atTop (L+1)),
    he',witness_loss he.1 hL] with n hn hf hm hb hM hk hedge hloss
  intro C
  obtain ⟨hw,hkw,hr,hA,hB,hD⟩ := hf
  obtain ⟨hβ,hβ',hβ''⟩ := hb
  have hcard : 0 < Fintype.card (Slice n (index a n)) := by
    rw [card_level]
    exact Nat.choose_pos (by omega)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hcard
  let l := index u n-(L+1)
  have hl : 0 < l := Nat.sub_pos_of_lt hk
  have hk' : l+L < index u n := by unfold l; omega
  have hh (i : ℕ) (hi : l ≤ i) (hi' : i ≤ l+L) :=
    edge_rows (a:=a) (u:=u) (i:=i) hw hn x hkw (hl.trans_le hi) (hi'.trans_lt hk')
      (show index u n-i ≤ L+1 by unfold l at hi; omega) hedge
  exact operational hn hw hkw hr hl hk' (fun i hi hi' => (hh i hi hi').1)
    (fun i hi hi' => (hh i hi hi'.le).2) hloss hz hA hB hD
    (freq_mul hn a) (freq_mul hn u) (dist_mul hn e) ⟨hβ,hβ'⟩ hβ'' hM.1 hM.2 hm.1 hm.2 x C

end
open Lean Elab Command in
run_cmd do
  for result in #[``freq_mul,``dist_mul,``eventual_energy] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
