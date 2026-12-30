import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortRates
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.OrderGap

/-! The entire set of limits in Theorem 3. Their normalization by
t^(5/3) gives the expansion coefficients in nats. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

variable {ι : Type*} {B : Type} [Fintype B] {l : Filter ι}

structure ShortLimits (l : Filter ι) (W : ι → DMC Bool B) (t C : ι → ℝ)
    (m : ι → ℕ) (J Jstar : ℝ) : Prop where
  capacity : Tendsto (fun i => (C i-markovCapacity (W i) (m i))/(t i)^(5/3:ℝ))
    l (𝓝 (profileC J))
  first : ∀ a : ℝ, 0 < a → Tendsto (fun i =>
    (C i-stationaryNats (W i) (firstOrderAt a (t i)).source)/(t i)^(5/3:ℝ))
    l (𝓝 (a^2/2+J/(2*a)))
  optimal : Tendsto (fun i =>
    (C i-stationaryNats (W i) (firstOrderAt (biasOpt J) (t i)).source)/(t i)^(5/3:ℝ))
    l (𝓝 (profileC J))
  gain : Tendsto (fun i =>
    (markovCapacity (W i) (m i)-markovCapacity (W i) 1)/(t i)^(5/3:ℝ)) l (𝓝 0)
  gap : Tendsto (fun i =>
    (constrainedCapacity (W i)-markovCapacity (W i) (m i))/(t i)^(5/3:ℝ))
    l (𝓝 (profileC J-profileC Jstar))

lemma sandwich_limit {t Δ : ι → ℝ} {J : ℝ} (ht : Tendsto t l (𝓝[>] 0))
    (h : ∀ i, 0 < t i → t i ≤ (1/6:ℝ)^6 → CapacitySandwich J (t i) (Δ i)) :
    Tendsto (fun i => Δ i/(t i)^(5/3:ℝ)) l (𝓝 (profileC J)) := by
  apply tends_sandwich
  intro ε he
  have hx := ht.mono_right nhdsWithin_le_nhds
  filter_upwards [ht.eventually self_mem_nhdsWithin,
    hx.eventually (gt_mem_nhds (by positivity : (0:ℝ) < (1/6)^6)),
    hx.eventually (gt_mem_nhds (by positivity : (0:ℝ) < (ε/4507)^6))] with i hp hu hv
  have hp' : 0 < t i := hp
  have hu' : t i ≤ (1/6:ℝ)^6 := le_of_lt hu
  obtain ⟨hl,hh⟩ := h i hp' hu'
  have he' := upper_remainder hp' he hu' (le_of_lt hv)
  have he2 : 7*(t i)^2 ≤ 4507*(t i)^(11/6:ℝ) := by
    obtain ⟨r,hr,hr',ht',_,h11⟩ := sixth_scale hp' hu'
    rw [h11,ht']
    linarith only [mul_le_mul_of_nonneg_right hr' (show 0 ≤ r^11 by positivity),
      show 0 ≤ r^11 by positivity]
  have hn := Real.rpow_pos_of_pos hp' (5/3:ℝ)
  rw [le_div_iff₀ hn,div_le_iff₀ hn]
  constructor <;> linarith only [hl,hh,he',he2]

theorem ShortLaws.limits {t C : ι → ℝ} {W : ι → DMC Bool B} {m : ι → ℕ}
    {F : ℝ → ℝ} {J Jstar : ℝ} (h : ShortLaws l W t C F J)
    (hm : ∀ᶠ i in l, 1 ≤ m i)
    (hmem : Tendsto (fun i => (m i:ℝ)/corrScale (t i)) l (𝓝 0))
    (hcap : ∀ i, 0 < t i → t i ≤ (1/6:ℝ)^6 →
      CapacitySandwich Jstar (t i) (C i-constrainedCapacity (W i))) :
    ShortLimits l W t C m J Jstar := by
  have hx := (h.small.mono_right nhdsWithin_le_nhds).rpow_const_nhds_zero
    (by norm_num : (0:ℝ) < 1/3)
  have hu : Tendsto (fun i => (m i:ℝ)*(t i)^(1/3:ℝ)) l (𝓝 0) := by
    refine hmem.congr' ?_
    filter_upwards [h.small.eventually self_mem_nhdsWithin] with i hi
    rw [corrScale,Real.rpow_neg (show 0 < t i from hi).le,div_inv_eq_mul]
  have hk := h.capacity hm hu
  have h1 := h.capacity (m := fun _ => 1) (Eventually.of_forall fun _ => le_rfl)
    (by simpa using hx)
  have hl := sandwich_limit h.small hcap
  obtain ⟨ha,he⟩ := short_optimum h.positive
  refine ⟨hk,fun _ hp => h.first_order hp,?_,?_,?_⟩
  · rw [he]
    exact h.first_order ha
  · have h2 := h1.sub hk
    rw [sub_self] at h2
    simpa only [← sub_div,sub_sub_sub_cancel_left] using h2
  simpa only [← sub_div,sub_sub_sub_cancel_left] using hk.sub hl

end
run_cmd do
  for result in #[``sandwich_limit, ``ShortLaws.limits] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
