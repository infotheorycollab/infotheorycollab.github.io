import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Window

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory Filter Topology
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {ρ q u T : ℝ} {n H L : ℕ}

theorem raw_bound (P : ProbDist (Word n)) (hr : ρ ∈ Interior) (hq : q ∈ Interior)
    (hu : 0 < u) (hu' : u^2 ≤ 1/2) (hT : 2 ≤ T)
    (ht : scale (1-q) ρ ≤ u^4) (hM : 1 ≤ u^4*block (1-q) ρ)
    (hw : 4 ≤ u*displacement (1-q) ρ)
    (hf : T*block (1-q) ρ ≤ (n:ℝ)*q)
    (hL : (L:ℝ) ≤ 2*u^5*runLength (1-q) ρ)
    (hg : blockLoss hr hq P ≤ 100*T) :
    rawVariation hq P L ≤ 40000*u^2*(n*q) := by
  let M := block (1-q) ρ
  let w := displacement (1-q) ρ
  let p := ⌈u^2*M/q⌉₊
  let H := ⌊u*w/2⌋₊
  have hd := sub_pos.mpr hq.2
  have hp := hr.1
  have hq' := hq.1
  have hc : 0 < M := by unfold M block scale; positivity
  have hi : 0 < w := by unfold w displacement; positivity
  have he : w^2 = (1-q)*M := sq_sqrt (by positivity)
  have h1 : 2*M ≤ (n:ℝ)*q := (mul_le_mul_of_nonneg_right hT hc.le).trans hf
  obtain ⟨hp',hh,hn,hH,hl,hr',h2,h3⟩ := window_size hq hu hi he hM hu' h1 hw
  have hb := whole_variation hr hq P L h2 h3 hp' hh hn
  obtain ⟨hs,h4⟩ := short_bound hr hq hu (by nlinarith) ht hM hH hL

  have h5 : (n:ℝ)/p * (shortCost ρ H L + 1 + L) ≤ 12*u^2*(n*q) := by
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp'
    apply le_trans (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [div_mul_eq_mul_div,div_le_iff₀ hp0]
    change n * (12*u^4*M) ≤ _
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 12*u^2*n)]
  have h6 : 192*(p*q)*blockLoss hr hq P ≤ 38400*u^2*(n*q) := by
    have htp : 0 < T := by linarith
    apply le_trans (mul_le_mul_of_nonneg_left hg (by positivity))
    change T*M ≤ _ at hf
    linarith [mul_le_mul_of_nonneg_right hr' htp.le,
      mul_le_mul_of_nonneg_left hf (sq_nonneg u)]
  have h7 : 3*(p*q) + L ≤ 8*u^2*(n*q) := by
    have h8 : u^4 ≤ u^2 := by nlinarith [sq_nonneg (u^2)]
    change (L:ℝ) ≤ 2*u^4*M at h4
    linarith [mul_le_mul_of_nonneg_right h8 hc.le,mul_le_mul_of_nonneg_left h1 (sq_nonneg u),
      show 0 ≤ u^2*M by positivity]
  exact hb.trans (by linarith [show 0 ≤ u^2*(n*q) by positivity])

theorem raw_eventually (p : Path) (hu : 0 < u) (hu' : u^2 ≤ 1/2) (hT : 2 ≤ T) :
    ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior)
      (P : ProbDist (Word (sites p T j))) (L : ℕ),
      (L:ℝ) ≤ 2*u^5*runLength (1-p.q j) (p.ρ j) →
      blockLoss hr hq P ≤ 100*T →
      rawVariation hq P L ≤ 40000*u^2*((sites p T j:ℝ)*p.q j) := by
  have h := scales_tendsto (d := fun j => 1-p.q j) (ρ := p.ρ)
    (by
      filter_upwards [p.survival,p.bias.eventually self_mem_nhdsWithin] with j hj hr
      exact ⟨sub_pos.mpr hj.2,sub_lt_self _ hj.1,hr⟩)
    (p.bias.mono_right nhdsWithin_le_nhds) p.regime
  filter_upwards [h.1.eventually (gt_mem_nhds (by positivity : 0 < u^4)),
    (physical_scales p).1.eventually (eventually_ge_atTop (4/u)),
    (physical_scales p).2.eventually (eventually_ge_atTop (1/u^4))] with j ht hw hm
  intro hr hq P L hL hg
  apply raw_bound P hr hq hu hu' hT (le_of_lt ht) _ _ _ hL hg
  · exact (div_le_iff₀' (by positivity)).mp hm
  · exact (div_le_iff₀' hu).mp hw
  · exact (div_le_iff₀ hq.1).mp (Nat.le_ceil _)

run_cmd do
  for result in #[``raw_bound, ``raw_eventually] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
