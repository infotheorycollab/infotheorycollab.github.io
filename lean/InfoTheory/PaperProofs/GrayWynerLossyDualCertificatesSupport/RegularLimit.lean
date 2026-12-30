import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.CodeConverse
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.RateMix
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Filter Bridge
namespace Operational
variable {X Z T Y U : Type} [Fintype X] [Fintype Z] [Fintype T]
    [Fintype Y] [Fintype U] [Nonempty Y] [Nonempty U]
    (p : ProbDist X) (W : X → ProbDist Z) (V : X → ProbDist T)
    (d : X → Y → ℝ) (e : X → U → ℝ)

def interiorPair (D F : ℝ) :=
  ∃ δ > 0, 0 ≤ D-δ ∧ 0 ≤ F-δ ∧ (rates p W V d e (D-δ) (F-δ)).Nonempty

def perSymbol (D F : ℝ) (n : ℕ) := sInf (Block.feasible n p W V d e D F) / n

theorem scaled {D F R : ℝ} {n : ℕ} (hn : 0 < n)
    (h : (n:ℝ)*R ∈ Block.feasible n p W V d e D F) :
    perSymbol p W V d e D F n ≤ R := by
  unfold perSymbol
  rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n),mul_comm R]
  rw [Block.rates_eq] at h ⊢
  exact (Broadcast.attained _ _ _ ⟨_,h⟩).2 h

theorem upper {D F R : ℝ} (hi : interiorPair p W V d e D F)
    (hr : R ∈ rates p W V d e D F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, perSymbol p W V d e D F n < R+ε := by
  obtain ⟨δ,hd,hD,hF,T,hT⟩ := hi
  obtain ⟨t,ht,hb,hu⟩ := weight hT.1 hr.1 hd hε
  filter_upwards [eventually_gt_atTop (0:ℕ),code_converse p W V d e (by linarith)
    (by linarith) hr hb,code_converse p W V d e hD hF hT hb] with n hn h k
  exact (scaled p W V d e hn (mix_point p W V d e ht rfl h k)).trans_lt hu

theorem limit_of_lower {D F : ℝ} (hi : interiorPair p W V d e D F)
    (hne : (rates p W V d e D F).Nonempty)
    (hl : ∀ n, 0 < n → sInf (rates p W V d e D F) ≤ perSymbol p W V d e D F n) :
    Tendsto (perSymbol p W V d e D F) atTop (nhds (sInf (rates p W V d e D F))) ∧
    IsGLB (perSymbol p W V d e D F '' Set.Ioi 0) (sInf (rates p W V d e D F)) := by
  have hu (r : ℝ) (hr : sInf (rates p W V d e D F) < r) :
      ∀ᶠ n in atTop, perSymbol p W V d e D F n < r := by
    obtain ⟨R,hR,ht⟩ := exists_lt_of_csInf_lt hne hr
    simpa using upper p W V d e hi hR (sub_pos.mpr ht)
  constructor
  · apply tendsto_order.2
    exact ⟨fun r hr => (eventually_gt_atTop 0).mono fun n hn => hr.trans_le (hl n hn),hu⟩
  · constructor
    · rintro _ ⟨n,hn,rfl⟩
      exact hl n hn
    · intro r hr
      by_contra! ht
      obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and (hu r ht)).exists
      exact h.not_ge (hr ⟨n,hn,rfl⟩)

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.scaled, ``Operational.upper, ``Operational.limit_of_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
