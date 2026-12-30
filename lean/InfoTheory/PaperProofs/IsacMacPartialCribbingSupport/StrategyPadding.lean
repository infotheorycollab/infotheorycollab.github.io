import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.RateSlack
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Filter Topology Thinning
namespace Strategy

/-- Physical codes for lengths k*m+u, with the message counts at length m
and rates k*x. The bound B includes the unit error cost. See Adaptive.scaled_blocks
for the construction from an adaptive superchannel code. -/
def blocks (E : ℕ → Experiment) (x : Point) (k : ℕ) (B : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ u : ℕ, u < k →
    ∃ C : MatrixCode (E (k*m+u)) (Mail (k*x.1) m) (Mail (k*x.2.1) m),
      (∀ i a b, C.costs i a b ∈ Set.Icc 0 B) ∧
      matrix C.err ≤ ε ∧
      matrix C.left ≤ x.2.2.1 + ε + B*k/(k*m+u:ℕ) ∧
      matrix C.right ≤ x.2.2.2 + ε + B*k/(k*m+u:ℕ)

theorem padded_operational {E : ℕ → Experiment} {x : Point} {k : ℕ} {B : ℝ}
    (hne : ∀ n, 0 < n → Nonempty (E n).K ∧ Nonempty (E n).L)
    (hk : 0 < k) (hr : 0 ≤ x.1) (hs : 0 ≤ x.2.1) (hd : 0 ≤ x.2.2.1)
    (he : 0 ≤ x.2.2.2) (h : blocks E x k B) : x ∈ operational E := by
  refine scaled_mem fun a ha => attainable_mem (broad_attains _ _ B
    (mul_nonneg ha.1.le hr) (mul_nonneg ha.1.le hs) hd he ?_) hne
  intro δ hδ
  have ht : Tendsto (fun n : ℕ => B*k/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun n : ℕ => n/k) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b*k)] with n hn
    exact (Nat.le_div_iff_mul_le hk).mpr hn
  have hp : 0 < δ/2 := by positivity
  filter_upwards [fits_padding hr ha k hk,fits_padding hs ha k hk,
    ht.eventually (gt_mem_nhds hp),hv.eventually (h _ hp)] with n h₁ h₂ h₃ h₄
  have hz := h₄ (n%k) (Nat.mod_lt n hk)
  rw [Nat.div_add_mod n k] at hz
  obtain ⟨C,hc,hu,hl,hw⟩ := hz
  refine ⟨_,_,C,h₁,h₂,hc,by linarith,?_,?_⟩ <;> simp only [scaledRates] <;> linarith
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.blocks, ``Strategy.padded_operational] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
