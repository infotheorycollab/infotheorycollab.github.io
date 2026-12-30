import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ForecastBsc
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenRate

/-! Finite renewal loss bounds for the two physical channel laws. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section

def rateEnvelope (F : ℝ → ℝ) (m : ℕ) (t θ d : ℝ) (u : ℕ → ℝ) :=
  t/(1-m*θ)*(d^2/2+d^4+t*(∑ j ∈ range m, F (u (j+1)))+(m:ℝ)^2*t^2+t)

structure WindowReady (n L K : ℕ) (ρ : ℝ) : Prop where
  pos : 0 < L
  nn : 0 ≤ ρ
  small : ρ+renewalDelta n L ≤ 1/8
  mix : ∀ y j, K ≤ j → tvDistance ((renewalBlocks n L).chain.evolve j y)
      (renewalBlocks n L).stationary ≤ ρ

variable {n L K : ℕ} {ρ : ℝ}

theorem bec_renewal_finite (h : WindowReady n L K ρ) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    t*Real.log 2-stationaryNats (erasureDmc t ht hu) (renewalSource n L) ≤
    rateEnvelope deficit (2*K) t 0 ((renewalSource n L).bias+2*ρ) (renewalEnvelope n L ρ) := by
  obtain ⟨hb,hd,_⟩ := renewal_delta_le n h.pos
  have hr := h.nn
  have ha : 0 ≤ 4/(renewalBlocks n L).mean := div_nonneg (by norm_num) (Blocks.mean_pos _).le
  rw [rateEnvelope,mul_zero,sub_zero,div_one]
  apply HiddenBinary.bec_bound (renewalBlocks n L).chain (k := 2*K) t ht hu
  intro x
  exact (WindowControl.bec t ht hu (renewal_window n h.pos hr h.small h.mix x)
    (by positivity) (by linarith [h.small]) (renewalEnvelope_mem n L hr)).trans
      (le_add_of_nonneg_right ht)

lemma symmetric_envelope (m : ℕ) (t θ d : ℝ) (u : ℕ → ℝ)
    (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hs : m*θ < 1) :
    t/(2*(1-m*θ))*(d^2+t*(∑ i ∈ range m, (u (i+1))^2)+(m:ℝ)^2*t^2)+t^2 ≤
      rateEnvelope (fun x => x^2/2) m t θ d u := by
  rw [rateEnvelope,← sum_div]
  have hc := sub_pos.mpr hs
  have he : 0 ≤ t^2*((m:ℝ)*θ) := by positivity
  have hf : 0 ≤ t*((m:ℝ)^2*t^2) := by positivity
  have hg : 0 ≤ t*d^4 := by positivity
  field_simp
  linarith only [he,hf,hg]

theorem bsc_renewal_finite (h : WindowReady n L K ρ) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (ha : |1-2*p| ≤ 1/2) (hs : ((2*K:ℕ):ℝ)*|1-2*p| < 1) :
    Real.log 2-Real.binEntropy p-stationaryNats (bsc p hp hu) (renewalSource n L) ≤
    rateEnvelope (fun x => x^2/2) (2*K) ((1-2*p)^2) |1-2*p|
      ((renewalSource n L).bias+2*ρ) (renewalEnvelope n L ρ) := by
  apply HiddenBinary.bsc_bound (renewalBlocks n L).chain (k := 2*K) p hp hu
  intro x
  exact (WindowControl.bsc p hp hu (renewal_window n h.pos h.nn h.small h.mix x)
    ha hs).trans (symmetric_envelope _ _ _ _ _ (sq_nonneg _) (abs_nonneg _) hs)

end
run_cmd do
  for result in #[``bec_renewal_finite, ``symmetric_envelope, ``bsc_renewal_finite] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
