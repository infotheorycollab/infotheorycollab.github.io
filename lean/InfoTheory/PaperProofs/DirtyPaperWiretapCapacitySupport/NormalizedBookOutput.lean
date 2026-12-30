import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BookPrimitiveLaw
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.PosteriorWaveform
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BookSeedLaw

/-! The normalized receiver observations of the operational Gaussian encoder. -/

open MeasureTheory ProbabilityTheory Function unitInterval InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev Pack (M J : Type) (n : ℕ) := ((M × V n) × J) × (V n × V n)

/-- The physical observations in normalized receiver units, after applying
the encoder's peak-power truncation to the selected waveform. -/
def clippedBookObservations {M J : Type} {n : ℕ} (P Q ℓ A B : ℝ)
    (w : M × J → V n) (p : Pack M J n) : M × V n × V n :=
  let m := p.1.1.1
  let g := p.1.1.2
  let x := w (m,p.1.2) + (ℓ - Real.sqrt Q) • g
  let u := peakClip ((n:ℝ)*P) x + Real.sqrt Q • g
  (m,(Real.sqrt A)⁻¹ • u+p.2.1,(Real.sqrt B)⁻¹ • u+p.2.2)

theorem clippedBookObservations_measurable {M J : Type} [Fintype M] [Fintype J]
    [MeasurableSpace M] [MeasurableSpace J] [MeasurableSingletonClass M]
    [MeasurableSingletonClass J] {n : ℕ} (P Q ℓ A B : ℝ)
    (w : M × J → V n) : Measurable (clippedBookObservations P Q ℓ A B w) := by
  let g : Pack M J n → V n := fun p => p.1.1.2
  have hg : Measurable g := by unfold g; fun_prop
  have hm : Measurable (fun p : Pack M J n => p.1.1.1) := by fun_prop
  have hw : Measurable (fun p : Pack M J n => w (p.1.1.1,p.1.2)) :=
    (measurable_of_countable w).comp (by fun_prop)
  have hx : Measurable (fun p => w (p.1.1.1,p.1.2) + (ℓ-Real.sqrt Q) • g p) :=
    hw.add (hg.const_smul (ℓ-Real.sqrt Q))
  have hu := ((measurable_peakClip ((n:ℝ)*P)).comp hx).add (hg.const_smul (Real.sqrt Q))
  exact hm.prodMk (((hu.const_smul (Real.sqrt A)⁻¹).add (by fun_prop)).prodMk
    ((hu.const_smul (Real.sqrt B)⁻¹).add (by fun_prop)))

/-- Normalizing the actual received signals of the operational code gives
the clipped intermediate experiment with independent unit noise. -/
theorem posteriorBookCode_observations {n m l : ℕ}
    {P Q A B : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 < A) (hB : 0 < B)
    (ν : Measure (Fin (l+1))) [IsProbabilityMeasure ν]
    (hν : ∀ j, ν {j} = ((l+1 : ℕ) : ℝ≥0∞)⁻¹)
    (ℓ a b ρ c bBob ρBob cBob t : ℝ) (w : Fin (m+1) × Fin (l+1) → V n)
    (draw : BookState (Fin (m+1)) (Fin (l+1)) n → I → Fin (l+1))
    (hd : Measurable (uncurry draw))
    (hdraw : ∀ z, volume.map (draw z) = bookPosteriorKernel ν a b ρ c z) :
    let code := posteriorBookCode (Q := Q) (A := A) (B := B) hP ℓ a bBob ρBob cBob t w draw hd
    let U := toMeasure (ProbDist.uniform (α := Fin (m+1)))
    let K := (bookPosteriorKernel (M := Fin (m+1)) (n := n) ν a b ρ c).comap
      (fun z : Fin (m+1) × V n => (w,z)) (by fun_prop)
    code.law.toMeasure.map (fun z =>
      let T := code.signal z + code.state z
      (code.msg z,(Real.sqrt A)⁻¹ • (T+code.noiseY z),(Real.sqrt B)⁻¹ • (T+code.noiseZ z))) =
      (((U.prod (heatNoise n 1)) ⊗ₘ K).prod ((heatNoise n 1).prod (heatNoise n 1))).map
        (clippedBookObservations P Q ℓ A B w) := by
  intro code U K
  let d := fun p : Fin (m+1) × V n => draw (w,p)
  let F := clippedBookObservations P Q ℓ A B w
  let D := bookPrimitives Q A B d
  have hh : ∀ j, ν {j} = (Fintype.card (Fin (l+1)) : ℝ≥0∞)⁻¹ := by simpa using hν
  have : IsMarkovKernel (bookPosteriorKernel (M := Fin (m+1)) (n := n) ν a b ρ c) :=
    bookPosteriorKernel_markov ν hh a b ρ c
  have : IsMarkovKernel K := inferInstanceAs
    (IsMarkovKernel ((bookPosteriorKernel (M := Fin (m+1)) (n := n) ν a b ρ c).comap
      (fun z : Fin (m+1) × V n => (w,z)) (by fun_prop)))
  have hd' : Measurable (uncurry d) := by
    let ins := fun z : (Fin (m+1) × V n) × I => ((w,z.1),z.2)
    have hi : Measurable ins := by unfold ins; fun_prop
    exact hd.comp hi
  have hPush : code.law.toMeasure.map D =
      ((U.prod (heatNoise n 1)) ⊗ₘ K).prod ((heatNoise n 1).prod (heatNoise n 1)) :=
    bookPrimitives_law hQ hA hB U K d hd' (fun p => hdraw (w,p))
  let dummy : code.Sample → V n := fun z => z.1.1.2
  have hState := restore_normalized_state (G := dummy) code.state_measurable hQ code.state_gaussian
  have hF : Measurable F := clippedBookObservations_measurable P Q ℓ A B w
  have hD : Measurable D := measurable_bookPrimitives Q A B hd'
  calc
    _ = code.law.toMeasure.map (F ∘ D) := by
      apply Measure.map_congr
      filter_upwards [hState] with z hz
      let g := normalizeState Q (code.state z) (dummy z)
      let x := code.signal z
      change (code.msg z,(Real.sqrt A)⁻¹ • (x+code.state z+code.noiseY z),
          (Real.sqrt B)⁻¹ • (x+code.state z+code.noiseZ z)) =
        (code.msg z,(Real.sqrt A)⁻¹ • (x+Real.sqrt Q • g)+(Real.sqrt A)⁻¹ • code.noiseY z,
          (Real.sqrt B)⁻¹ • (x+Real.sqrt Q • g)+(Real.sqrt B)⁻¹ • code.noiseZ z)
      simp only [show Real.sqrt Q • g = code.state z from hz, smul_add]
    _ = (code.law.toMeasure.map D).map F := (Measure.map_map hF hD).symm
    _ = _ := congrArg (Measure.map F) hPush

open Lean in
run_cmd do
  for decl in #[``clippedBookObservations, ``clippedBookObservations_measurable,
      ``posteriorBookCode_observations] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
