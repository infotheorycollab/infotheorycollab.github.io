import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalLower
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenRate

/-! Theorem 4, lower bound for both actual renewal channel losses. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {L : ι → ℕ} {t p : ι → ℝ} {r ε : ℝ}

theorem bec_renewal_lower (n : ℕ) (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ 1)
    (h : Tendsto t l (𝓝[>] 0)) (hr : 0 < r)
    (hl : Tendsto (fun i => (L i:ℝ)/corrScale (t i)) l (𝓝 r)) (he : 0 < ε) :
    ∀ᶠ i in l, renewalCost deficit (n+1) r-ε ≤
      (t i*Real.log 2-stationaryNats (erasureDmc (t i) (ht i) (hu i))
        (renewalSource n (L i)))/(t i)^(5/3:ℝ) := by
  refine renewal_lower short_bec n h hr hl ?_ he
  intro i
  obtain ⟨R,hR,_⟩ := bec_gap_limit (renewalSource n (L i)) (t i) (ht i) (hu i)
  rw [rate_nats hR]
  exact bec_witness _ _ _ _ hR

theorem bsc_renewal_lower (n : ℕ) (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (h : Tendsto (fun i => (1-2*p i)^2) l (𝓝[>] 0)) (hr : 0 < r)
    (hl : Tendsto (fun i => (L i:ℝ)/corrScale ((1-2*p i)^2)) l (𝓝 r)) (he : 0 < ε) :
    ∀ᶠ i in l, renewalCost (fun x => x^2/2) (n+1) r-ε ≤
      (Real.log 2-Real.binEntropy (p i)-stationaryNats (bsc (p i) (hp i) (hu i))
        (renewalSource n (L i)))/((1-2*p i)^2)^(5/3:ℝ) := by
  refine renewal_lower short_bsc n h hr hl ?_ he
  intro i
  obtain ⟨R,hR,_⟩ := bsc_gap_limit (renewalSource n (L i)) (p i) (hp i) (hu i)
  rw [rate_nats hR]
  exact bsc_witness _ _ _ _ hR

end
run_cmd do
  for result in #[``bec_renewal_lower, ``bsc_renewal_lower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
