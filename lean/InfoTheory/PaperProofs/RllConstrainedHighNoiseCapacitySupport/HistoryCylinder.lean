import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderPast
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.AlternatingMemory

/-! Conditional mass of a one-bit extension of a full finite history.
All cylinders end at time zero. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
noncomputable section

variable {μ : ProbabilityMeasure Paths} {n m : ℕ}

def historyAtom (w : Words (n+1)) := readWindow (-(n:ℤ)) (n+1) ⁻¹' {w}

lemma historyAtom_meas (w : Words (n+1)) : MeasurableSet[historySigma 0] (historyAtom w) := by
  let g := fun z : ℕ → Bool => fun i : Fin (n+1) => z (n-i.val)
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  refine ⟨g ⁻¹' {w},hg (measurableSet_singleton _),?_⟩
  have he : g ∘ (fun x : Paths => fun j : ℕ => x (0-j)) = readWindow (-(n:ℤ)) (n+1) := by
    funext x i
    change x (0-↑(n-i.val:ℕ)) = x (-↑n+i.val)
    congr 1
    omega
  unfold historyAtom
  rw [← Set.preimage_comp,he]

lemma historyAtom_extension (w : Words (n+1)) (b : Bool) :
    readWindow (-(n:ℤ)) (n+2) ⁻¹' {Fin.snoc w b} =
      historyAtom w ∩ {x | x 1 = b} := by
  ext x
  change readWindow _ _ _ = _ ↔ readWindow _ _ _ = _ ∧ x 1 = _
  constructor
  · intro h
    constructor
    · funext i
      have hh := congrFun h i.castSucc
      rw [Fin.snoc_castSucc] at hh
      exact hh
    have hh := congrFun h (Fin.last (n+1))
    simpa [readWindow] using hh
  rintro ⟨h,hb⟩
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [readWindow] using hb
  rw [Fin.snoc_castSucc]
  exact congrFun h j

lemma stationary_word_mass (hs : ShiftStationary μ) (a : ℤ) (w : Words n) :
    (windowLaw μ n).pmf w = (μ : Measure Paths).real (readWindow a n ⁻¹' {w}) := by
  unfold windowLaw Measure.real
  dsimp only
  rw [← Measure.map_apply (continuous_readWindow a _).measurable
    (measurableSet_singleton _),hs a n]

def lastBits (m : ℕ) (x : Paths) := fun j : Fin m => x (0-j.val)

lemma historyAtom_recent (w : Words (n+1)) (h : m ≤ n+1)
    {x y : Paths} (hx : x ∈ historyAtom w) (hy : y ∈ historyAtom w) :
    lastBits m x = lastBits m y := by
  funext j
  change readWindow _ _ x = w at hx
  change readWindow _ _ y = w at hy
  have hh := congrFun (hx.trans hy.symm) ⟨n-j.val,by omega⟩
  change x (-↑n+↑(n-j.val:ℕ)) = y (-↑n+↑(n-j.val:ℕ)) at hh
  rw [show -↑n+↑(n-j.val:ℕ) = (0:ℤ)-j.val by omega] at hh
  exact hh

lemma history_extension (hs : ShiftStationary μ) (hm : MarkovOrder μ m)
    (w : Words (n+1)) (b : Bool) (h : m ≤ n+1) {x : Paths} (hx : x ∈ historyAtom w) :
    (windowLaw μ (n+2)).pmf (Fin.snoc w b) = (windowLaw μ (n+1)).pmf w *
      ((μ : Measure Paths)[nextEvent 0 b | recentSigma 0 m]) x := by
  let g := (μ : Measure Paths)[nextEvent 0 b | recentSigma 0 m]
  have hg : StronglyMeasurable[MeasurableSpace.comap (lastBits m) inferInstance] g :=
    stronglyMeasurable_condExp
  have he : Function.FactorsThrough g (lastBits m) := hg.factorsThrough
  let D := {z : Paths | z 1 = b}
  have hd : MeasurableSet D := (measurable_pi_apply 1) (measurableSet_singleton _)
  have hn : nextEvent 0 b = D.indicator (fun _ => (1:ℝ)) := by
    funext z
    simp [nextEvent,Set.indicator,D]
  have hi : Integrable (nextEvent 0 b) (μ : Measure Paths) := by
    rw [hn]
    exact (integrable_const _).indicator hd
  rw [stationary_word_mass hs (-(n:ℤ)),historyAtom_extension,stationary_word_mass hs (-(n:ℤ))]
  calc
    _ = ∫ z in historyAtom w, nextEvent 0 b z ∂(μ : Measure Paths) := by
      rw [hn,setIntegral_indicator hd,setIntegral_const,smul_eq_mul,mul_one]
    _ = ∫ z in historyAtom w, ((μ : Measure Paths)[nextEvent 0 b | historySigma 0]) z
        ∂(μ : Measure Paths) := (setIntegral_condExp (history_le 0) hi (historyAtom_meas w)).symm
    _ = ∫ _z in historyAtom w, g x ∂(μ : Measure Paths) := by
      apply setIntegral_congr_ae (history_le 0 _ (historyAtom_meas w))
      filter_upwards [hm 0 b] with z hz
      intro hy
      exact hz.trans (he (historyAtom_recent w h hy hx))
    _ = _ := by rw [setIntegral_const,smul_eq_mul]; rfl

end
run_cmd do
  for result in #[``historyAtom_meas, ``historyAtom_extension, ``stationary_word_mass, ``historyAtom_recent,
      ``history_extension] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
