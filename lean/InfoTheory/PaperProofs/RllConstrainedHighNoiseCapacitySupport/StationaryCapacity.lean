import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PaddedRate
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BlockMaximum

/-! Constrained block capacity equals the supremum of stationary legal
information rates. The padded-source lower bound also proves convergence. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open InfoTheory.Bridge Filter
open scoped Topology
noncomputable section

variable {B : Type} [Fintype B] (W : DMC Bool B)

def RateLimit (S : StationaryInput) (R : ℝ) :=
  Tendsto (fun n : ℕ => blockNats W (S.law n) / n) atTop (𝓝 R)

def stationaryRates : Set ℝ :=
  {r | ∃ S : StationaryInput, S.Legal ∧ RateLimit W S r}

def constrainedCapacity := sSup (stationaryRates W)

lemma stationaryRates_bdd : BddAbove (stationaryRates W) := by
  refine ⟨Real.log 2 * W.capacity, ?_⟩
  rintro R ⟨S,_,hr⟩
  unfold RateLimit at hr
  apply le_of_tendsto hr
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply (div_le_iff₀ (by positivity)).mpr
  have h := dmcPower_mutualInfo_le_mul_capacity W n (S.law n)
  unfold blockNats DMC.mutualInfo
  linarith only [mul_le_mul_of_nonneg_left h (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]

variable (hr : ∀ S : StationaryInput, S.Legal → ∃ R, RateLimit W S R)
include hr

lemma stationarize_block {n : ℕ} (P : ProbDist (Words n)) (hp : LegalLaw P) :
    ∃ R ∈ stationaryRates W, blockNats W P / (n+1:ℝ) ≤ R := by
  have h := padded_legal P hp
  obtain ⟨R,hR⟩ := hr _ h
  exact ⟨R,⟨_,h,hR⟩,padded_rate_lower W P R hR⟩

lemma stationaryRates_nonempty : (stationaryRates W).Nonempty := by
  obtain ⟨P,hp,_⟩ := block_attained W 0
  obtain ⟨r,hm,_⟩ := stationarize_block W hr P hp
  exact ⟨r,hm⟩

lemma block_capacity_lower {n : ℕ} (P : ProbDist (Words n)) (hp : LegalLaw P) :
    blockNats W P / (n+1:ℝ) ≤ constrainedCapacity W := by
  obtain ⟨R,hm,h⟩ := stationarize_block W hr P hp
  exact h.trans (le_csSup (stationaryRates_bdd W) hm)

theorem block_capacity_limit :
    Tendsto (fun n : ℕ => blockMax W n / n) atTop (𝓝 (constrainedCapacity W)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨R,⟨S,hS,hR⟩,hlt⟩ := exists_lt_of_lt_csSup (stationaryRates_nonempty W hr) ha
    unfold RateLimit at hR
    filter_upwards [hR.eventually (lt_mem_nhds hlt)] with n hn
    exact lt_of_lt_of_le hn (div_le_div_of_nonneg_right
      ((block_maximum W n).2 ⟨_,hS n,rfl⟩) (by positivity))
  · intro b hb
    let C := constrainedCapacity W
    have ht : Tendsto (fun n : ℕ => C+C/n) atTop (𝓝 C) := by
      simpa using (tendsto_const_nhds (x := C)).add
        ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [ht.eventually (gt_mem_nhds hb), eventually_gt_atTop 0] with n hn hn'
    refine lt_of_le_of_lt ?_ hn
    obtain ⟨P,hp,he⟩ := (block_maximum W n).1
    have h : blockNats W P ≤ C * (n+1:ℝ) :=
      (div_le_iff₀ (by positivity)).mp (block_capacity_lower W hr P hp)
    rw [he]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [add_mul, div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    linarith only [h]

omit hr in
lemma stationary_rate_upper (S : StationaryInput) (hS : S.Legal) (R : ℝ)
    (hR : RateLimit W S R) : R ≤ constrainedCapacity W :=
  le_csSup (stationaryRates_bdd W) ⟨S,hS,hR⟩

/-- Transfer a uniform rate upper bound to the limit of legal block maxima. -/
theorem capacity_of_rate_bound {U : ℝ}
    (h : ∀ S : StationaryInput, S.Legal → ∃ R, RateLimit W S R ∧ R ≤ U) :
    constrainedCapacity W ≤ U := by
  apply csSup_le (stationaryRates_nonempty W hr)
  rintro R ⟨S,hS,hR⟩
  obtain ⟨r,hr',hu⟩ := h S hS
  exact (tendsto_nhds_unique hR hr').trans_le hu

end
run_cmd do
  for result in #[``stationaryRates_bdd, ``stationarize_block, ``stationaryRates_nonempty,
      ``block_capacity_lower, ``block_capacity_limit, ``stationary_rate_upper,
      ``capacity_of_rate_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
