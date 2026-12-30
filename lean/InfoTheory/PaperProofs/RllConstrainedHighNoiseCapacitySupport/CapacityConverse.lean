import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.StationaryCapacity

/-! Stationary characterization and lower half of Theorem 1, including
complete noise, for the original DMC powers. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

variable {B : Type} [Fintype B]

def StationaryReduction (W : DMC Bool B) : Prop :=
  Tendsto (fun n : ℕ => blockMax W n / n) atTop (𝓝 (constrainedCapacity W)) ∧
  (∀ n (P : ProbDist (Words n)), LegalLaw P →
    blockNats W P / (n+1:ℝ) ≤ constrainedCapacity W) ∧
  (∀ S : StationaryInput, S.Legal → ∃ R, RateLimit W S R ∧ R ≤ constrainedCapacity W) ∧
  IsLUB (stationaryRates W) (constrainedCapacity W)

theorem stationary_reduction (W : DMC Bool B)
    (hr : ∀ S : StationaryInput, S.Legal → ∃ R, RateLimit W S R) :
    StationaryReduction W := by
  refine ⟨block_capacity_limit W hr, fun _ => block_capacity_lower W hr, ?_,
    isLUB_csSup (stationaryRates_nonempty W hr) (stationaryRates_bdd W)⟩
  intro S hs
  obtain ⟨R,hR⟩ := hr S hs
  exact ⟨R,hR,stationary_rate_upper W S hs R hR⟩

def erasureDmc (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :=
  InfoTheory.bec (1-t) (by linarith) (by linarith)

lemma bec_rate_transfer (S : StationaryInput) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (R : ℝ)
    (h : Tendsto (fun n : ℕ => Real.log 2 * (bec t ht hu n).mutualInfo (S.law n) / n)
      atTop (𝓝 R)) : RateLimit (erasureDmc t ht hu) S R := by
  simp only [bec_power_info] at h
  exact h

theorem bec_stationary_reduction (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    StationaryReduction (erasureDmc t ht hu) := by
  apply stationary_reduction
  intro S _
  obtain ⟨R,h⟩ := bec_rate_exists S ht hu
  exact ⟨R,bec_rate_transfer S t ht hu R h⟩

theorem bsc_stationary_reduction (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    StationaryReduction (bsc p hp hu) := by
  apply stationary_reduction
  intro S _
  obtain ⟨R,h,_⟩ := bsc_rate_gap p hp hu S
  exact ⟨R,h⟩

lemma capacity_loss_lower (W : DMC Bool B) (hs : StationaryReduction W) (C L : ℝ)
    (h : ∀ S : StationaryInput, S.Legal → ∃ R, RateLimit W S R ∧ L ≤ C-R) :
    L ≤ C - constrainedCapacity W := by
  have hr : ∀ S : StationaryInput, S.Legal → ∃ R, RateLimit W S R := by
    intro S hS
    obtain ⟨R,hR,_⟩ := hs.2.2.1 S hS
    exact ⟨R,hR⟩
  rw [le_sub_comm]
  apply capacity_of_rate_bound W hr
  intro S hS
  obtain ⟨R,hR,hL⟩ := h S hS
  exact ⟨R,hR,le_sub_comm.mp hL⟩

theorem bec_capacity_converse (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1/8) :
    profileC (Real.log 2 - 1/2)*t^(5/3:ℝ) - 7*t^2 ≤
      t*Real.log 2 - constrainedCapacity (erasureDmc t ht (by linarith)) := by
  have ht1 : t ≤ 1 := by linarith
  apply capacity_loss_lower _ (bec_stationary_reduction t ht ht1)
  intro S hS
  rcases ht.eq_or_lt with h|h
  · obtain ⟨R,hr,hb,_⟩ := bec_pair_converse S ht ht1
    refine ⟨R,bec_rate_transfer S t ht ht1 R hr,?_⟩
    rw [← h, Real.zero_rpow (by norm_num : (5/3:ℝ) ≠ 0)]
    rw [← h] at hb
    linarith only [hb]
  obtain ⟨R,hr,hb⟩ := stationary_bec_converse S hS h hu
  exact ⟨R,bec_rate_transfer S t ht ht1 R hr,hb⟩

theorem bsc_capacity_converse (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (ht : (1-2*p)^2 ≤ 1/8) :
    let t := (1-2*p)^2
    profileC (1/6)*t^(5/3:ℝ) - 7*t^2 ≤
      Real.log 2-Real.binEntropy p - constrainedCapacity (bsc p hp hu) := by
  intro t
  apply capacity_loss_lower _ (bsc_stationary_reduction p hp hu)
  intro S hS
  rcases (sq_nonneg (1-2*p)).eq_or_lt with h|h
  · obtain ⟨R,hr,hb,_⟩ := bsc_pair_converse p hp hu S
    refine ⟨R,hr,?_⟩
    unfold t
    rw [← h, Real.zero_rpow (by norm_num : (5/3:ℝ) ≠ 0)]
    rw [← h] at hb
    linarith only [hb]
  exact stationary_bsc_converse S hS p hp hu h ht

end
run_cmd do
  for result in #[``stationary_reduction, ``bec_rate_transfer, ``bec_stationary_reduction,
      ``bsc_stationary_reduction, ``capacity_loss_lower,
      ``bec_capacity_converse, ``bsc_capacity_converse] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
