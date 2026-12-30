import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.NearOptimalMemory
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.JointCapacity

/-! Corollary 2. The strict loss for orders below the memory threshold
is uniform over all stationary legal Markov sources. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {F : ℝ → ℝ} {J q : ℝ}

def OrderPenalty (F : ℝ → ℝ) (J q ε : ℝ) : Prop :=
  ∀ (t Δ : ℝ) (m : ℕ) (μ : ProbabilityMeasure Paths) (hs : ShiftStationary μ),
    0 < t → t ≤ ε → (m:ℝ) ≤ q*idealLength J t → LegalPaths μ → MarkovOrder μ m →
    PairWitness (fromPaths μ hs) F t Δ → profileC J*t^(5/3:ℝ)*(1+ε) ≤ Δ

theorem order_penalty (hF : StableProfile F J) (hq : 0 ≤ q) (hu : q < 1) :
    ∃ ε : ℝ, 0 < ε ∧ OrderPenalty F J q ε := by
  unfold OrderPenalty
  by_contra! h
  let e := fun n : ℕ => (1:ℝ)/(n+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < e n := by unfold e; positivity
  choose t Δ m μ hs ht using fun n : ℕ => h (e n) (hp n)
  have hne : NearOptimal atTop t Δ J := by
    have hl : Tendsto t atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
        (fun n => (ht n).1.le) (fun n => (ht n).2.1)
    exact ⟨hl,Eventually.of_forall fun n => (ht n).1,e,he,
      Eventually.of_forall fun n => (ht n).2.2.2.2.2.2.le⟩
  have hlim := memory_threshold (m := m) hs hF hne
    (Eventually.of_forall fun n => ⟨(ht n).2.2.2.1,(ht n).2.2.2.2.2.1⟩)
    (Eventually.of_forall fun n => (ht n).2.2.2.2.1) hq hu
  obtain ⟨n,hn⟩ := hlim.exists
  exact hn.not_ge ((div_le_iff₀ (idealLength_pos hF (ht n).1)).mpr (ht n).2.2.1)

lemma markov_rates_nonempty {B : Type} [Fintype B] (W : DMC Bool B)
    (hw : StationaryReduction W) (m : ℕ) : (markovRates W m).Nonempty := by
  have hs : ShiftStationary allZero := by
    intro a n
    change (Measure.dirac (fun _ : ℤ => false)).map (readWindow a n) =
      (Measure.dirac (fun _ : ℤ => false)).map (readWindow 0 n)
    rw [Measure.map_dirac' (continuous_readWindow a n).measurable,
      Measure.map_dirac' (continuous_readWindow 0 n).measurable]
    rfl
  have hl : LegalPaths allZero := by
    unfold LegalPaths allZero
    simp [ae_dirac_eq]
  obtain ⟨R,hR,_⟩ := (integer_capacity W hw).2 allZero hs hl
  exact ⟨R,allZero,hs,hl,zero_order m,hR⟩

theorem markov_loss_bound {B : Type} [Fintype B] (W : DMC Bool B)
    (hw : StationaryReduction W) {ε t C : ℝ}
    (he : OrderPenalty F J q ε) (ht : 0 < t) (ht' : t ≤ ε)
    {m : ℕ} (hm : (m:ℝ) ≤ q*idealLength J t)
    (hp : ∀ S R, RateLimit W S R → PairWitness S F t (C-R)) :
    profileC J*t^(5/3:ℝ)*(1+ε) ≤ C-markovCapacity W m := by
  rw [le_sub_comm]
  apply csSup_le (markov_rates_nonempty W hw m)
  rintro R ⟨μ,hs,hl,hmem,hR⟩
  exact le_sub_comm.mp (he t (C-R) m μ hs ht ht' hm hl hmem (hp _ _ hR))

end
run_cmd do
  for result in #[``order_penalty, ``markov_rates_nonempty, ``markov_loss_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
