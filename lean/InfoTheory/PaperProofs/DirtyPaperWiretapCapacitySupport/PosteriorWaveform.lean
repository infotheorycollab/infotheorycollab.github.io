import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BookPosteriorKernel
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.NormalizedStateSeed
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.PeakClipping
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapPackingDecoder

/-! The physical waveform and threshold decoder of a fixed Gaussian book. -/

open MeasureTheory ProbabilityTheory Function unitInterval
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev EncInput (n m : ℕ) := Fin (m+1) × V n × (I × V n)

/-- The posterior-selected row and the affine normalized state give the
unclipped waveform, including a dummy state when the actual state is zero. -/
def posteriorWaveform {n m l : ℕ} (Q ℓ : ℝ) (w : Fin (m+1) × Fin (l+1) → V n)
    (draw : (Fin (m+1) × V n) → I → Fin (l+1)) (p : EncInput n m) : V n :=
  let g := normalizeState Q p.2.1 p.2.2.2
  w (p.1,draw (p.1,g) p.2.2.1) + (ℓ - Real.sqrt Q) • g

theorem posteriorWaveform_measurable {n m l : ℕ} (Q ℓ : ℝ)
    (w : Fin (m+1) × Fin (l+1) → V n)
    {draw : (Fin (m+1) × V n) → I → Fin (l+1)} (hd : Measurable (uncurry draw)) :
    Measurable (posteriorWaveform Q ℓ w draw) := by
  let g : EncInput n m → V n := fun p => normalizeState Q p.2.1 p.2.2.2
  have hp' : Measurable (fun p : EncInput n m => (p.2.1,p.2.2.2)) := by fun_prop
  have hg : Measurable g := (normalizeState_measurable Q).comp hp'
  have hp : Measurable (fun (p : EncInput n m) => ((p.1,g p),p.2.2.1)) :=
    (measurable_fst.prodMk hg).prodMk (by fun_prop)
  exact ((measurable_of_countable w).comp (measurable_fst.prodMk (hd.comp hp))).add
    (hg.const_smul (ℓ - Real.sqrt Q))

/-- A deterministic default on a threshold erasure gives a total decoder. -/
def bookDecoder {n m l : ℕ} (a b ρ c t A : ℝ)
    (w : Fin (m+1) × Fin (l+1) → V n) (y : V n) : Fin (m+1) :=
  (packingDecoder (blockLog (gaussianIota a b ρ c)) t (((Real.sqrt A)⁻¹ • y),w)).getD 0

theorem bookDecoder_measurable {n m l : ℕ} (a b ρ c t A : ℝ)
    (w : Fin (m+1) × Fin (l+1) → V n) :
    Measurable (bookDecoder a b ρ c t A w) := by
  let : MeasurableSpace (Option (Fin (m+1))) := ⊤
  have hf : Measurable (blockLog (n := n) (gaussianIota a b ρ c)) := by
    unfold blockLog gaussianIota
    fun_prop
  have hd := packingDecoder_measurable (M := Fin (m+1)) (J := Fin (l+1)) hf t
  exact (measurable_of_countable (fun j : Option (Fin (m+1)) => j.getD 0)).comp
    (hd.comp (by fun_prop))

/-- The operational Gaussian code with the shared measurable sampler
restricted to a fixed deterministic book. -/
def posteriorBookCode {n m l : ℕ} {P Q A B : ℝ} (hP : 0 ≤ P)
    (ℓ a b ρ c t : ℝ) (w : Fin (m+1) × Fin (l+1) → V n)
    (draw : BookState (Fin (m+1)) (Fin (l+1)) n → I → Fin (l+1))
    (hd : Measurable (uncurry draw)) :
    GaussianWiretapBlockCode n P Q A B := by
  let ins := fun p : (Fin (m+1) × V n) × I => ((w,p.1),p.2)
  have hi : Measurable ins := by unfold ins; fun_prop
  have hdraw : Measurable (uncurry (fun p => draw (w,p))) := hd.comp hi
  exact clippedWiretapCode (volume.prod (heatNoise n 1)) hP
    (posteriorWaveform Q ℓ w (fun p => draw (w,p)))
    (posteriorWaveform_measurable Q ℓ w hdraw)
    (bookDecoder a b ρ c t A w) (bookDecoder_measurable a b ρ c t A w)

/-- The selected book code has the specified integer message count and
obeys the peak-power condition at every primitive sample. -/
theorem posteriorBookCode_constraints {n m l : ℕ} {P Q A B : ℝ} (hP : 0 ≤ P)
    (ℓ a b ρ c t : ℝ) (w : Fin (m+1) × Fin (l+1) → V n)
    (draw : BookState (Fin (m+1)) (Fin (l+1)) n → I → Fin (l+1))
    (hd : Measurable (uncurry draw)) :
    let code := posteriorBookCode (Q := Q) (A := A) (B := B) hP ℓ a b ρ c t w draw hd
    code.extraMessages + 1 = m + 1 ∧
      ∀ z : code.Sample, blockPower (code.signal z) ≤ (n:ℝ)*P := by
  intro code
  refine ⟨rfl, fun z => ?_⟩
  exact peakClip_power (by positivity) _

open Lean in
run_cmd do
  for decl in #[``posteriorWaveform, ``posteriorWaveform_measurable, ``bookDecoder,
      ``bookDecoder_measurable, ``posteriorBookCode, ``posteriorBookCode_constraints] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
