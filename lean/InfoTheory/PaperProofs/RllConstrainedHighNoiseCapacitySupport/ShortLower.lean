import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortUniform
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.OrderPenalty

/-! Specialize the uniform converse to the capacity supremum and to
the particular first-order source, in nats. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter MeasureTheory
open scoped Topology
noncomputable section

variable {F : ℝ → ℝ} {J ε a : ℝ}

theorem short_capacity_threshold (hF : ShortProfile F J) (hj : 0 < J) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ShortLower F (profileC J-ε) (fun _ => 0) η := by
  apply short_uniform hF _ continuous_const
  intro b hb _
  by_contra! h
  have hu := (short_minimum hj hb h).2.2
  linarith

theorem short_capacity_lower {B : Type} [Fintype B] (W : DMC Bool B)
    (hw : StationaryReduction W) {η t C L : ℝ}
    (h : ShortLower F L (fun _ => 0) η) (ht : 0 < t)
    (hp : ∀ S R, RateLimit W S R → PairWitness S F t (C-R))
    {m : ℕ} (hm : 1 ≤ m) (hm' : m*t^(1/3:ℝ) ≤ η) :
    L ≤ (C-markovCapacity W m)/t^(5/3:ℝ) := by
  let x := t^(1/3:ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos ht _
  obtain ⟨h3,h5⟩ := first_order_scale ht
  have hx' : x ≤ η := (le_mul_of_one_le_left hx.le
    (show (1:ℝ) ≤ m by exact_mod_cast hm)).trans hm'
  rw [le_div_iff₀ (Real.rpow_pos_of_pos ht _),le_sub_comm]
  apply csSup_le (markov_rates_nonempty W hw m)
  rintro R ⟨μ,hs,hl,hmem,hR⟩
  have he := hp (fromPaths μ hs) R hR
  rw [← h3] at he
  rw [le_sub_comm,← h5]
  exact h x (C-R) (m-1) μ hs hx hx'
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m 1)) hx.le).trans hm') hl
    (by rwa [Nat.sub_add_cancel hm]) he (by simpa using hx.le.trans hx')

theorem first_order_threshold (hF : ShortProfile F J) (hj : 0 < J) (he : 0 < ε)
    (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ Δ : ℝ, PairWitness (firstOrderAt a t).source F t Δ →
      a^2/2+J/(2*a)-ε ≤ Δ/t^(5/3:ℝ) := by
  let G := fun z : ℝ => z-a
  let L := a^2/2+J/(2*a)-ε
  have h : ∀ b, 0 ≤ b → G b = 0 → 2*b*(L-b^2/2) < J := by
    intro b hb hg
    have heq : b = a := sub_eq_zero.mp hg
    subst b
    by_contra! hn
    have hu := (short_minimum hj hb hn).2.1
    unfold L at hu
    linarith
  obtain ⟨η,hη,hη'⟩ := short_uniform hF G (by unfold G; fun_prop) h
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hx := ht.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 1/3)
  filter_upwards [self_mem_nhdsWithin,hx.eventually (gt_mem_nhds hη),
    (Metric.tendsto_nhds.mp (first_order_bias_limit ha)) η hη] with t ht' hs hd
  intro Δ hΔ
  have ht0 : 0 < t := ht'
  obtain ⟨μ,hstat,hl,hm,hwin,_⟩ := (firstOrderAt a t).integer_source
  have heq : fromPaths μ hstat = (firstOrderAt a t).source := by
    have he (S T : StationaryInput) (h : S.law = T.law) : S = T := by
      cases S; cases T
      congr
    exact he _ _ hwin
  obtain ⟨h3,h5⟩ := first_order_scale ht0
  have he := hη' (t^(1/3:ℝ)) Δ 0 μ hstat (Real.rpow_pos_of_pos ht0 _)
    (le_of_lt hs) (by simpa using hη.le) hl (hm 1 le_rfl)
  rw [heq,h3,h5] at he
  rw [le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)]
  apply he hΔ
  rw [Real.dist_eq,corrScale,Real.rpow_neg ht0.le] at hd
  exact hd.le

end
run_cmd do
  for result in #[``short_capacity_threshold, ``short_capacity_lower, ``first_order_threshold] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
