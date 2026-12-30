import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexChainAverage
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexGroupTail
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexFixDesign
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexLayerBudget

/-! Deterministic matrix and decoder for every finite set of admissible dimensions. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.ChainConfig

open Finset
open scoped Classical
variable {θ p x β : ℝ} (K : ChainConfig θ p x β) {n J R B k m budget : ℕ}

theorem select (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hx : 0 < x)
    (hk : k ≤ n) (hJ : 0 < J) (hb : 1 < B) {r t : ℝ} (ht : 0 < t)
    (hm : (m:ℝ)/(B-1:ℝ) ≤ (x+K.z)/K.s) (hl : (k:ℝ)*r/(J*K.s:ℕ) ≤ m+1)
    (he : ∀ g : Fin n → Fin (J*K.s), weight (fun a : Fin n → Fin (R*K.s) → Fin B =>
      ¬Expands (K.design g a) univ (R*K.s) budget K.η) ≤
      (Fintype.card (Fin n → Fin (R*K.s) → Fin B):ℝ)*(2/(n+1:ℝ))) :
    ∃ (g : Fin n → Fin (J*K.s)) (a : Fin n → Fin (R*K.s) → Fin B),
      1-K.risk (R*K.s) n k budget-
        ((J*K.s:ℕ):ℝ)*Real.exp (-(k:ℝ)*((t*r-(Real.exp t-1))/(J*K.s:ℕ))) ≤
      originalDecoderSuccess p (K.design g a) k
        (fun U b => if U = K.decoder g a b then 1 else 0) := by
  have hL := Nat.mul_pos hJ K.hs
  letI : NeZero (J*K.s) := ⟨hL.ne'⟩
  letI : NeZero B := ⟨by omega⟩
  refine fix_design hk (fun g a S => K.success (J := J) (B := B) (R := R) g a S) ?_
  intro S hS
  have hsk : S.card = k := (mem_powersetCard.mp hS).2
  have hu := unbalanced_le hL ht S (m := m) (r := r) (by rw [hsk]; exact hl)
  rw [hsk] at hu
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.1.le,by linarith [hp.2]⟩
  refine assignment_average (fun g => Balanced g S m) (fun g a => K.success g a S)
    (by unfold risk; positivity) hu (fun g a => K.success_nonneg hp' g a S) ?_
  intro g hg
  simpa only [hsk] using K.balanced_success hp hx hb hm hg (he g)

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.ChainConfig

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.ChainConfig in
run_cmd do
  let axs ← collectAxioms ``select
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
