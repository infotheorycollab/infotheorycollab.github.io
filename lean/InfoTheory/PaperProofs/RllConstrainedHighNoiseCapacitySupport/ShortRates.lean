import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortLower

/-! From the upper bounds for the actual first-order family and the
uniform lower bound to the matching information-rate and capacity limits. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

variable {ι : Type*} {B : Type} [Fintype B]

def stationaryNats (W : DMC Bool B) (S : StationaryInput) :=
  limUnder atTop (fun n : ℕ => blockNats W (S.law n) / n)

lemma rate_nats {W : DMC Bool B} {S : StationaryInput} {R : ℝ}
    (h : RateLimit W S R) : stationaryNats W S = R := Tendsto.limUnder_eq h

lemma tends_sandwich {l : Filter ι} {f : ι → ℝ} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, a-ε ≤ f i ∧ f i ≤ a+ε) :
    Tendsto f l (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h (ε/2) (by positivity)] with i hi
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hi.1,hi.2]

structure ShortLaws (l : Filter ι) (W : ι → DMC Bool B) (t C : ι → ℝ)
    (F : ℝ → ℝ) (J : ℝ) : Prop where
  profile : ShortProfile F J
  positive : 0 < J
  small : Tendsto t l (𝓝[>] 0)
  reduction : ∀ i, StationaryReduction (W i)
  witness : ∀ i S R, RateLimit (W i) S R → PairWitness S F (t i) (C i-R)
  family : ∀ a ε : ℝ, 0 < a → 0 < ε → ∀ᶠ i in l, ∃ R,
    RateLimit (W i) (firstOrderAt a (t i)).source R ∧
      (C i-R)/(t i)^(5/3:ℝ) ≤ a^2/2+J/(2*a)+ε

variable {l : Filter ι} {W : ι → DMC Bool B} {t C : ι → ℝ} {F : ℝ → ℝ} {J : ℝ}
    (h : ShortLaws l W t C F J)

include h

theorem ShortLaws.first_order {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => (C i-stationaryNats (W i) (firstOrderAt a (t i)).source)/
      (t i)^(5/3:ℝ)) l (𝓝 (a^2/2+J/(2*a))) := by
  apply tends_sandwich
  intro ε he
  filter_upwards [h.small.eventually (first_order_threshold h.profile h.positive he ha),
    h.family a ε ha he] with i hlo hup
  obtain ⟨R,hR,hu⟩ := hup
  rw [rate_nats hR]
  exact ⟨hlo _ (h.witness i _ R hR),hu⟩

theorem ShortLaws.capacity {m : ι → ℕ} (hm : ∀ᶠ i in l, 1 ≤ m i)
    (hmem : Tendsto (fun i => (m i:ℝ)*(t i)^(1/3:ℝ)) l (𝓝 0)) :
    Tendsto (fun i => (C i-markovCapacity (W i) (m i))/(t i)^(5/3:ℝ)) l
      (𝓝 (profileC J)) := by
  obtain ⟨ha,heq⟩ := short_optimum h.positive
  apply tends_sandwich
  intro ε he
  obtain ⟨η,hη,hs⟩ := short_capacity_threshold h.profile h.positive he
  filter_upwards [h.small.eventually self_mem_nhdsWithin,hm,hmem.eventually (gt_mem_nhds hη),
    h.family _ ε ha he] with i hi hmi hηi hup
  obtain ⟨R,hR,hu⟩ := hup
  have ht : 0 < t i := hi
  refine ⟨short_capacity_lower _ (h.reduction i) hs ht (h.witness i) hmi (le_of_lt hηi),?_⟩
  rw [heq]
  have hr := rate_le_markov (h.reduction i) ((firstOrderAt _ _).rate_mem _ hmi hR)
  exact (div_le_div_of_nonneg_right (sub_le_sub_left hr _) (Real.rpow_pos_of_pos ht _).le).trans hu

end
run_cmd do
  for result in #[``rate_nats, ``tends_sandwich, ``ShortLaws.first_order, ``ShortLaws.capacity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
