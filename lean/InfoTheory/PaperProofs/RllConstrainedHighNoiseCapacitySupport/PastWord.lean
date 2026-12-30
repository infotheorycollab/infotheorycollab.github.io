import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SharpLag

/-! Conditioning on a context at an arbitrary time and on an
additional event from its whole past. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
noncomputable section

variable {μ : ProbabilityMeasure Paths} {m : ℕ}

def pastWord (a : ℤ) (w : Words (m+1)) := readWindow (a-m) (m+1) ⁻¹' {w}

lemma pastWord_meas (a : ℤ) (w : Words (m+1)) :
    MeasurableSet[historySigma a] (pastWord a w) := by
  let g := fun z : ℕ → Bool => fun i : Fin (m+1) => z (m-i.val)
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  refine ⟨g ⁻¹' {w},hg (measurableSet_singleton _),?_⟩
  have he : g ∘ (fun x : Paths => fun j : ℕ => x (a-j)) = readWindow (a-m) (m+1) := by
    funext x i
    change x (a-↑(m-i.val:ℕ)) = x (a-m+i.val)
    congr 1
    omega
  unfold pastWord
  rw [← Set.preimage_comp,he]

lemma pastWord_snoc (a : ℤ) (w : Words (m+1)) (b : Bool) :
    readWindow (a-m) (m+2) ⁻¹' {Fin.snoc w b} =
      pastWord a w ∩ {x | x (a+1) = b} := by
  ext x
  change readWindow _ _ _ = _ ↔ readWindow _ _ _ = _ ∧ x (a+1) = _
  have he : a-m+↑(m+1:ℕ) = a+1 := by omega
  constructor
  · intro h
    constructor
    · funext i
      have hh := congrFun h i.castSucc
      rw [Fin.snoc_castSucc] at hh
      exact hh
    have hh := congrFun h (Fin.last (m+1))
    rw [Fin.snoc_last] at hh
    exact (congrArg x he).symm.trans hh
  rintro ⟨h,hb⟩
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    exact (congrArg x he).trans hb
  rw [Fin.snoc_castSucc]
  exact congrFun h j

lemma pastWord_step (hm : MarkovOrder μ (m+1)) (a : ℤ) (w : Words (m+1)) (b : Bool)
    {P : Set Paths} (hp : MeasurableSet[historySigma a] P) (hs : P ⊆ pastWord a w)
    {x : Paths} (hx : x ∈ pastWord a w) :
    (μ : Measure Paths).real (P ∩ {z | z (a+1) = b}) = (μ : Measure Paths).real P *
      ((μ : Measure Paths)[nextEvent a b | recentSigma a (m+1)]) x := by
  let g := (μ : Measure Paths)[nextEvent a b | recentSigma a (m+1)]
  let f := fun z : Paths => fun j : Fin (m+1) => z (a-j.val)
  have hg : StronglyMeasurable[MeasurableSpace.comap f inferInstance] g :=
    stronglyMeasurable_condExp
  have he : Function.FactorsThrough g f := hg.factorsThrough
  let D := {z : Paths | z (a+1) = b}
  have hd : MeasurableSet D := (measurable_pi_apply _) (measurableSet_singleton _)
  have hn : nextEvent a b = D.indicator (fun _ => (1:ℝ)) := by
    funext z
    simp [nextEvent,Set.indicator,D]
  have hi : Integrable (nextEvent a b) (μ : Measure Paths) := by
    rw [hn]
    exact (integrable_const _).indicator hd
  calc
    _ = ∫ z in P, nextEvent a b z ∂(μ : Measure Paths) := by
      rw [hn,setIntegral_indicator hd,setIntegral_const,smul_eq_mul,mul_one]
    _ = ∫ z in P, ((μ : Measure Paths)[nextEvent a b | historySigma a]) z
        ∂(μ : Measure Paths) := (setIntegral_condExp (history_le a) hi hp).symm
    _ = ∫ _z in P, g x ∂(μ : Measure Paths) := by
      apply setIntegral_congr_ae (history_le a _ hp)
      filter_upwards [hm a b] with z hz
      intro hy
      apply hz.trans
      apply he
      have hh : readWindow (a-m) (m+1) z = readWindow (a-m) (m+1) x :=
        (show readWindow _ _ z = w from hs hy).trans (show readWindow _ _ x = w from hx).symm
      funext j
      have h := congrFun hh ⟨m-j.val,by omega⟩
      change z (a-m+↑(m-j.val:ℕ)) = x (a-m+↑(m-j.val:ℕ)) at h
      rwa [show a-m+↑(m-j.val:ℕ) = a-j.val by omega] at h
    _ = _ := by rw [setIntegral_const,smul_eq_mul]

end
run_cmd do
  for result in #[``pastWord_meas, ``pastWord_snoc, ``pastWord_step] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
