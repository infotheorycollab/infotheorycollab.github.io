import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageShellLimit

/-! The positive-divergence converse, in its uniform eventual form over all
message and key sizes and all deterministic encoders and decoders. -/
open InfoTheory InfoTheory.Bridge Finset Real Filter
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
universe u

set_option maxHeartbeats 800000 in
theorem average_kl_converse {Z : Type u} [Fintype Z] {Y : Type*} [Fintype Y] [DecidableEq Y]
    (hBE : PetrovBerryEsseenFiniteIID.{u}) (B : DMC Bool Y) (W : DMC Bool Z)
    (hB : ∀ y, 0 < B.trans false y) (h₀ : ∀ z, 0 < W.trans false z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false))
    {ε δ L : ℝ} (hε : ε ∈ Set.Ioo (0:ℝ) 1) (hδ : 0 < δ)
    (hL : klNats (dmcRow B true) (dmcRow B false) /
      √(chiSqDivergence (dmcRow W true) (dmcRow W false)) * phiRoot (1-ε) δ < L) :
    ∀ᶠ n : ℕ in atTop, ∀ {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
      (enc : Fin K → Fin M → Fin n → Bool) (dec : Fin K → (Fin n → Y) → Fin M),
      (∑ k, dmcAvgError B n M (enc k) (dec k)) / K ≤ ε →
      letI : Nonempty (Fin K × Fin M) := ⟨⟨⟨0,hK⟩,⟨0,hM⟩⟩⟩
      let R := codebookWardenLaw W ProbDist.uniform (fun i : Fin K × Fin M => enc i.1 i.2)
      klNats R (iidDist (dmcRow W false) n) ≤ δ → log M < L * √n := by
  obtain ⟨a, t, ha, hagap, ht, ht', hm, hv⟩ := averageConverse_gap hD hχ hε hδ hL
  let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
  let μ := 1-ε/(1-t)-t
  have hlim := averageRoundedShell_kl hBE W h₀ ha hm rfl hχ (fun _ => μ)
    (fun _ => ⟨hm.1.le, hm.2.le⟩) tendsto_const_nhds
  have hcode := average_code_paddedShell B W hB h₀ hD rfl hχ ha ht ht' ht hm (ε := ε) rfl hagap
  filter_upwards [hlim.eventually (lt_mem_nhds hv), hcode, averageRoundedWeight_spec ha hχ]
    with n hkl hc hs
  intro M K hM hK enc dec herr
  dsimp only
  intro hcover
  by_contra! hbad
  have hw : averageRoundedWeight a χ n ≤ n := min_le_left _ _
  exact (not_le_of_gt hkl) ((hc hM hK enc dec hw hs.2.2.2.2 herr hbad).trans hcover)

open Lean in
run_cmd do
  let decl := ``average_kl_converse
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
