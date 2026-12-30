import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReferenceShells
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.RmExactLimit
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.RmMovingRadius
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.VaryingDimension

/-! The interior Reed–Muller limits along arbitrary diverging dimensions. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set ReedMullerGeneralDmc
open scoped Topology

theorem reedMuller_exact_shell_limit_along_dimensions
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {m r w : ℕ → ℕ} {R x : ℝ} (hR : R ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1)
    (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun i => binomialRate (m i) (r i)) atTop (𝓝 R))
    (hw : Tendsto (fun i => (w i:ℝ)/(2:ℝ)^(m i)) atTop (𝓝 x))
    (hD : ∀ᶠ i in atTop, reedMullerLatticeStep (m i) (r i) ∣ w i) :
    Tendsto (fun i =>
      binaryLog (weightCount (indexedReedMuller (m i) (r i)) (w i))/(2:ℝ)^(m i))
      atTop (𝓝 (spectrumProfile R x)) := by
  obtain ⟨r₀,w₀,hR₀,hW₀,hD₀⟩ := exists_reference_reedMuller_shells hR hx.1
  let f (n : ℕ) (a : ℕ × ℕ) :=
    binaryLog (weightCount (indexedReedMuller n a.1) a.2)/(2:ℝ)^n
  let g (n : ℕ) (a : ℕ × ℕ) : ℝ × ℝ × Prop :=
    (binomialRate n a.1,(a.2:ℝ)/(2:ℝ)^n,reedMullerLatticeStep n a.1 ∣ a.2)
  let L : Filter (ℝ × ℝ × Prop) := 𝓝 R ×ˢ (𝓝 x ×ˢ 𝓟 {p : Prop | p})
  have hLaw (a : ℕ → ℕ × ℕ) (ha : Tendsto (fun n => g n (a n)) atTop L) :
      Tendsto (fun n => f n (a n)) atTop (𝓝 (spectrumProfile R x)) :=
    reedMuller_exact_shell_limit hQ2 hPublished hR hx ha.fst ha.snd.fst
      (tendsto_principal.1 ha.snd.snd)
  exact tendsto_varying_dimension (f := f) (g := g)
    (baseline := fun n => (r₀ n,w₀ n)) (sample := fun i => (r i,w i)) hLaw
    (hR₀.prodMk (hW₀.prodMk (tendsto_principal.2 hD₀))) hm
    (hr.prodMk (hw.prodMk (tendsto_principal.2 hD)))

theorem reedMuller_cumulative_and_list_limit_along_dimensions
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {m r w : ℕ → ℕ} {R x : ℝ} (hR : R ∈ Ioo 0 1) (hx : x ∈ Ioo 0 (1/2))
    (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun i => binomialRate (m i) (r i)) atTop (𝓝 R))
    (hw : Tendsto (fun i => (w i:ℝ)/(2:ℝ)^(m i)) atTop (𝓝 x)) :
    Tendsto (fun i => binaryLog (rmLowWeightCount (m i) (r i) (w i))/(2:ℝ)^(m i))
      atTop (𝓝 (spectrumProfile R x)) ∧
    Tendsto (fun i => binaryLog (maximalListCount (indexedReedMuller (m i) (r i)) (w i))/(2:ℝ)^(m i))
      atTop (𝓝 (spectrumProfile R x)) := by
  obtain ⟨r₀,w₀,hR₀,hW₀,_⟩ := exists_reference_reedMuller_shells hR hx.1
  let f (n : ℕ) (a : ℕ × ℕ) : ℝ × ℝ :=
    (binaryLog (rmLowWeightCount n a.1 a.2)/(2:ℝ)^n,
      binaryLog (maximalListCount (indexedReedMuller n a.1) a.2)/(2:ℝ)^n)
  let g (n : ℕ) (a : ℕ × ℕ) : ℝ × ℝ := (binomialRate n a.1,(a.2:ℝ)/(2:ℝ)^n)
  let K := 𝓝 (spectrumProfile R x) ×ˢ 𝓝 (spectrumProfile R x)
  have hLaw (a : ℕ → ℕ × ℕ) (ha : Tendsto (fun n => g n (a n)) atTop (𝓝 R ×ˢ 𝓝 x)) :
      Tendsto (fun n => f n (a n)) atTop K := by
    obtain ⟨hA,hB⟩ := reedMuller_moving_cumulative_and_list_limit hQ2 hPublished hR hx ha.fst ha.snd
    exact hA.prodMk hB
  have h := tendsto_varying_dimension (f := f) (g := g)
    (baseline := fun n => (r₀ n,w₀ n)) (sample := fun i => (r i,w i))
    hLaw (hR₀.prodMk hW₀) hm (hr.prodMk hw)
  exact ⟨h.fst,h.snd⟩

open Lean in
run_cmd do
  for name in #[``reedMuller_exact_shell_limit_along_dimensions,
      ``reedMuller_cumulative_and_list_limit_along_dimensions] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
