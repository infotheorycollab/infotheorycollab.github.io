import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaRectangleStationaryContinuity
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaArrivalMomentContinuity
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaPoissonArrivalMoments
import Lean.Util.CollectAxioms

/-! Stationary continuity for independent Bernoulli, geometric and Poisson arrivals. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- An arrival family indexed by its mean, with continuous atom masses
and a common envelope on the unit mean interval. -/
structure AlohaArrivalFamily where
  law : unitInterval → PMF ℕ
  mean : ∀ lam, (∫ n : ℕ, (n : ℝ) ∂(law lam).toMeasure) = (lam : ℝ)
  atomsContinuous : ∀ n, Continuous (fun lam => (law lam n).toReal)
  envelope : ∀ lam n, (law lam n).toReal ≤ 2*(1/2 : ℝ)^n

def alohaBernoulliFamily : AlohaArrivalFamily where
  law lam := alohaBernoulliArrivals lam lam.2.1 lam.2.2
  mean lam := (aloha_bernoulli_arrival_moments lam lam.2.1 lam.2.2).2.1
  atomsContinuous n := continuous_iff_continuousAt.2 fun lam =>
    aloha_bernoulli_atoms_tendsto id lam (continuous_subtype_val.continuousAt (x := lam)) n
  envelope lam := aloha_bernoulli_atom_envelope lam lam.2.1 lam.2.2

private def unitIntervalArrivalMean (lam : unitInterval) : ℝ≥0 := ⟨lam,lam.2.1⟩

private theorem unitIntervalArrivalMean_coe (lam : unitInterval) :
    (unitIntervalArrivalMean lam : ℝ) = (lam : ℝ) := rfl

def alohaGeometricFamily : AlohaArrivalFamily where
  law lam := alohaGeometricArrivals (unitIntervalArrivalMean lam)
  mean lam := aloha_geometric_arrival_mean (unitIntervalArrivalMean lam)
  atomsContinuous n := continuous_iff_continuousAt.2 fun lam =>
    aloha_geometric_atoms_tendsto unitIntervalArrivalMean (unitIntervalArrivalMean lam)
      (continuous_subtype_val.continuousAt (x := lam)) n
  envelope lam := aloha_geometric_atom_envelope (unitIntervalArrivalMean lam) lam.2.2

def alohaPoissonFamily : AlohaArrivalFamily where
  law lam := alohaPoissonArrivals (unitIntervalArrivalMean lam)
  mean lam := aloha_poisson_arrival_mean (unitIntervalArrivalMean lam)
  atomsContinuous n := by
    simp only [aloha_poisson_arrival_atom, unitIntervalArrivalMean_coe]
    exact ((Real.continuous_exp.comp continuous_subtype_val.neg).mul
      (continuous_subtype_val.pow n)).div_const _
  envelope lam n := by
    rw [aloha_poisson_arrival_atom]
    exact aloha_poisson_atom_value_envelope (unitIntervalArrivalMean lam) lam.2.2 n

def alohaArrivalRate2 (P : Params3) (h : P.lam2 < P.s2) : unitInterval :=
  ⟨P.lam2, P.hlam2_pos.le, by linarith [P.s2_add_s3_lt_one,P.s3_pos]⟩

def alohaArrivalRate3 (P : Params3) (h : P.lam3 < P.s3) : unitInterval :=
  ⟨P.lam3, P.hlam3_pos.le, by linarith [P.s2_add_s3_lt_one,P.s2_pos]⟩

private theorem arrival_family_cubic (A : AlohaArrivalFamily) (lam : unitInterval) :
    Integrable (fun n : ℕ => (n : ℝ)^3) (A.law lam).toMeasure :=
  (aloha_arrival_moments_of_envelope (A.law lam) (A.envelope lam) 3).1

private theorem arrival_family_second_bound (A : AlohaArrivalFamily) (lam : unitInterval) :
    (∫ n : ℕ, (n : ℝ)^2 ∂(A.law lam).toMeasure) ≤ alohaArrivalMomentEnvelope 2 :=
  (aloha_arrival_moments_of_envelope (A.law lam) (A.envelope lam) 2).2

private theorem canonical_invariant_exists (P : Params3) (F2 F3 : AlohaArrivalFamily)
    (hs2 : P.lam2 < P.s2) (hs3 : P.lam3 < P.s3) :
    ∃ π : PMF (ℕ × ℕ), π.bind
      (alohaAccessBitSlotLaw P (F2.law (alohaArrivalRate2 P hs2)) (F3.law (alohaArrivalRate3 P hs3))) = π := by
  let l2 := alohaArrivalRate2 P hs2
  let l3 := alohaArrivalRate3 P hs3
  obtain ⟨π,hπ,_,_⟩ := aloha_invariant_from_empty P (F2.law l2) (F3.law l3)
    (arrival_family_cubic F2 l2) (arrival_family_cubic F3 l3) (F2.mean l2) (F3.mean l3)
    (Or.inl (aloha_persistent_rectangle_branch_one P hs2 hs3))
  exact ⟨π,hπ⟩

/-- The actual invariant queue law in the persistent-service rectangle
for two independent arrival laws from the indicated families. -/
def alohaCanonicalStationaryLaw (P : Params3) (F2 F3 : AlohaArrivalFamily)
    (hs2 : P.lam2 < P.s2) (hs3 : P.lam3 < P.s3) : PMF (ℕ × ℕ) :=
  (canonical_invariant_exists P F2 F3 hs2 hs3).choose

theorem aloha_canonical_stationary_invariant (P : Params3) (F2 F3 : AlohaArrivalFamily)
    (hs2 : P.lam2 < P.s2) (hs3 : P.lam3 < P.s3) :
    (alohaCanonicalStationaryLaw P F2 F3 hs2 hs3).bind
      (alohaAccessBitSlotLaw P (F2.law (alohaArrivalRate2 P hs2)) (F3.law (alohaArrivalRate3 P hs3))) =
      alohaCanonicalStationaryLaw P F2 F3 hs2 hs3 :=
  (canonical_invariant_exists P F2 F3 hs2 hs3).choose_spec

theorem aloha_canonical_stationary_unique (P : Params3) (F2 F3 : AlohaArrivalFamily)
    (hs2 : P.lam2 < P.s2) (hs3 : P.lam3 < P.s3) (π : PMF (ℕ × ℕ))
    (hπ : π.bind
      (alohaAccessBitSlotLaw P (F2.law (alohaArrivalRate2 P hs2)) (F3.law (alohaArrivalRate3 P hs3))) = π) :
    π = alohaCanonicalStationaryLaw P F2 F3 hs2 hs3 :=
  aloha_branch_invariant_unique P _ _ (arrival_family_cubic F2 _) (arrival_family_cubic F3 _)
    (F2.mean _) (F3.mean _) (Or.inl (aloha_persistent_rectangle_branch_one P hs2 hs3))
    π _ hπ (aloha_canonical_stationary_invariant P F2 F3 hs2 hs3)

/-- Under joint variation of the three attempt probabilities and the two
arrival means, the canonical stationary PMF converges weakly and in total
variation throughout the strict persistent-service rectangle. -/
theorem aloha_canonical_stationary_law_tendsto {ι : Type*} {F : Filter ι} [F.IsCountablyGenerated]
    (F2 F3 : AlohaArrivalFamily) (P : ι → Params3) (P₀ : Params3)
    (hs2 : ∀ i, (P i).lam2 < (P i).s2) (hs3 : ∀ i, (P i).lam3 < (P i).s3)
    (hs2₀ : P₀.lam2 < P₀.s2) (hs3₀ : P₀.lam3 < P₀.s3)
    (hp1 : Tendsto (fun i => (P i).p1) F (𝓝 P₀.p1))
    (hp2 : Tendsto (fun i => (P i).p2) F (𝓝 P₀.p2))
    (hp3 : Tendsto (fun i => (P i).p3) F (𝓝 P₀.p3))
    (hl2 : Tendsto (fun i => (P i).lam2) F (𝓝 P₀.lam2))
    (hl3 : Tendsto (fun i => (P i).lam3) F (𝓝 P₀.lam3)) :
    let π (i : ι) := alohaCanonicalStationaryLaw (P i) F2 F3 (hs2 i) (hs3 i)
    let π₀ := alohaCanonicalStationaryLaw P₀ F2 F3 hs2₀ hs3₀
    Tendsto (fun i => alohaQueueProbability (π i)) F (𝓝 (alohaQueueProbability π₀)) ∧
      Tendsto (fun i => ∑' q, |(π i q).toReal - (π₀ q).toReal|) F (𝓝 0) := by
  let l2 (i : ι) := alohaArrivalRate2 (P i) (hs2 i)
  let l3 (i : ι) := alohaArrivalRate3 (P i) (hs3 i)
  let l2₀ := alohaArrivalRate2 P₀ hs2₀
  let l3₀ := alohaArrivalRate3 P₀ hs3₀
  have hl2' : Tendsto l2 F (𝓝 l2₀) := tendsto_subtype_rng.2 hl2
  have hl3' : Tendsto l3 F (𝓝 l3₀) := tendsto_subtype_rng.2 hl3
  exact aloha_rectangle_stationary_law_tendsto P P₀ (fun i => F2.law (l2 i)) (fun i => F3.law (l3 i))
    (F2.law l2₀) (F3.law l3₀) _ _
    (fun i => aloha_canonical_stationary_invariant (P i) F2 F3 (hs2 i) (hs3 i))
    (aloha_canonical_stationary_invariant P₀ F2 F3 hs2₀ hs3₀)
    (fun i => arrival_family_cubic F2 (l2 i)) (fun i => arrival_family_cubic F3 (l3 i))
    (arrival_family_cubic F2 l2₀) (arrival_family_cubic F3 l3₀)
    (fun i => F2.mean (l2 i)) (fun i => F3.mean (l3 i)) (F2.mean l2₀) (F3.mean l3₀)
    hs2₀ hs3₀ hp1 hp2 hp3 hl2 hl3
    (fun n => ((F2.atomsContinuous n).tendsto l2₀).comp hl2')
    (fun n => ((F3.atomsContinuous n).tendsto l3₀).comp hl3')
    (Eventually.of_forall fun i => ⟨arrival_family_second_bound F2 (l2 i),
      arrival_family_second_bound F3 (l3 i)⟩)

open Lean Elab Command in
run_cmd do
  for n in [``alohaBernoulliFamily, ``alohaGeometricFamily, ``alohaPoissonFamily, ``alohaArrivalRate2,
      ``alohaArrivalRate3, ``alohaCanonicalStationaryLaw, ``aloha_canonical_stationary_invariant,
      ``aloha_canonical_stationary_unique, ``aloha_canonical_stationary_law_tendsto] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
