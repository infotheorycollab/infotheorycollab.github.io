import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderLimit

/-! The BSC upper bounds in Lemma 7 and Theorem 3, uniformly in all
positive orders. Rates use the original two-sided legal path laws. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

lemma rate_le_markov {B : Type} [Fintype B] {W : DMC Bool B}
    (hw : StationaryReduction W) {m : ℕ} {R : ℝ} (hR : R ∈ markovRates W m) :
    R ≤ markovCapacity W m := by
  apply le_csSup _ hR
  refine ⟨constrainedCapacity W,?_⟩
  rintro r ⟨μ,hs,hl,_,hr⟩
  exact (integer_capacity W hw).1.1 ⟨μ,hs,hl,hr⟩

theorem first_order_bsc {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1), (1-2*p)^2 = t →
      ∃ R, RateLimit (bsc p hp hu) (firstOrderAt a t).source R ∧
        (∀ m : ℕ, 1 ≤ m → R ∈ markovRates (bsc p hp hu) m) ∧
        (Real.log 2 - Real.binEntropy p - R)/t^(5/3:ℝ) ≤ a^2/2+1/(8*a)+ε := by
  have h := (first_order_envelope_limit ha).eventually
    (gt_mem_nhds (show a^2/2+1/(8*a) < a^2/2+1/(8*a)+ε by linarith))
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [first_order_parameter ha,h,self_mem_nhdsWithin,ht.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with t hq he' ht' hu'
  intro p hp hu hpt
  obtain ⟨R,hR,hm,hl⟩ := (firstOrderAt a t).bsc_loss p hp hu hq.2.2.1
    (hpt.trans_le (show t < 1/4 from hu').le)
  rw [hpt] at hl
  refine ⟨R,hR,hm,?_⟩
  exact (div_le_div_of_nonneg_right hl (Real.rpow_pos_of_pos ht' _).le).trans
    (le_of_lt he')

theorem bsc_short_upper {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1), (1-2*p)^2 = t →
      ∀ m : ℕ, 1 ≤ m →
        (Real.log 2 - Real.binEntropy p - markovCapacity (bsc p hp hu) m)/t^(5/3:ℝ)
          ≤ profileC (1/4)+ε := by
  have heq : profileC (1/4) = (1/2:ℝ)^2/2 + 1/(8*(1/2)) := by
    obtain ⟨ha,_,hc,hd⟩ := biasOpt_bounds (1/4) (by norm_num) le_rfl
    have hb : biasOpt (1/4) = 1/2 := by
      apply (Odd.strictMono_pow (show Odd 3 from ⟨1,rfl⟩)).injective
      change biasOpt (1/4)^3 = (1/2:ℝ)^3
      rw [hc]
      norm_num
    rw [hd,hb]
    norm_num
  rw [heq]
  filter_upwards [first_order_bsc (by norm_num : (0:ℝ) < 1/2) he,self_mem_nhdsWithin]
    with t h ht
  intro p hp hu hpt m hm
  obtain ⟨R,_,hm',hl⟩ := h p hp hu hpt
  exact (div_le_div_of_nonneg_right (sub_le_sub_left
      (rate_le_markov (bsc_stationary_reduction p hp hu) (hm' m hm)) _)
      (Real.rpow_pos_of_pos ht _).le).trans hl

end
run_cmd do
  for result in #[``rate_le_markov, ``first_order_bsc, ``bsc_short_upper] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
