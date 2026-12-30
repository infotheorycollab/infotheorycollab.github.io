import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageShellLimit

/-! The padded-shell KL limit controls vanishing neighborhoods of the
desired active fraction, so the integer message count may be chosen freely. -/

open InfoTheory InfoTheory.Bridge Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

universe u

variable {Z : Type u} [Fintype Z]

/-- The strict KL budget holds eventually for all active fractions within a
prescribed vanishing distance of the limiting active fraction. -/
theorem average_rounded_shell_uniform (hBE : PetrovBerryEsseenFiniteIID.{u})
    (W : DMC Bool Z) (hW : ∀ z, 0 < W.trans false z)
    {a χ μ δ : ℝ} (ha : 0 < a) (hm : μ ∈ Ioo (0 : ℝ) 1)
    (hχe : χ = chiSqDivergence (dmcRow W true) (dmcRow W false)) (hχ : 0 < χ)
    (hδ : phiMu μ a < δ) (r : ℕ → ℝ) (hr₀ : ∀ n, 0 ≤ r n)
    (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1), |v-μ| ≤ r n →
      klNats (paddedLaw (iidDist (dmcRow W false) n)
        (binaryShell (dmcRow W false) (dmcRow W true)
          (show averageRoundedWeight a χ n ≤ n from min_le_left _ _)) hv)
          (iidDist (dmcRow W false) n) ≤ δ := by
  classical
  let cost := fun n (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) =>
    klNats (paddedLaw (iidDist (dmcRow W false) n)
      (binaryShell (dmcRow W false) (dmcRow W true)
        (show averageRoundedWeight a χ n ≤ n from min_le_left _ _)) hv)
      (iidDist (dmcRow W false) n)
  let Bad := fun n => ∃ (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1), |v-μ| ≤ r n ∧ δ < cost n v hv
  let ν := fun n => if h : Bad n then Classical.choose h else μ
  have hν (n : ℕ) : ν n ∈ Icc (0 : ℝ) 1 := by
    dsimp [ν]
    split_ifs with h
    · exact Classical.choose (Classical.choose_spec h)
    · exact ⟨hm.1.le, hm.2.le⟩
  have hclose (n : ℕ) : |ν n-μ| ≤ r n := by
    dsimp [ν]
    split_ifs with h
    · exact (Classical.choose_spec (Classical.choose_spec h)).1
    · simpa using hr₀ n
  have hlim : Tendsto ν atTop (𝓝 μ) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ hr
    simpa only [Real.dist_eq] using hclose
  have h := (averageRoundedShell_kl hBE W hW ha hm hχe hχ ν hν hlim).eventually_lt_const hδ
  filter_upwards [h] with n hn v hv hclose'
  change cost n v hv ≤ δ
  by_contra! hf
  have hbad : Bad n := ⟨v,hv,hclose',hf⟩
  have hn' : cost n (ν n) (hν n) < δ := hn
  have hν' : (⟨ν n, hν n⟩ : Icc (0 : ℝ) 1) =
      ⟨Classical.choose hbad, Classical.choose (Classical.choose_spec hbad)⟩ :=
    Subtype.ext (dif_pos hbad)
  have he := congrArg (fun x : Icc (0 : ℝ) 1 => cost n x.1 x.2) hν'
  exact (not_lt_of_ge hn'.le) (he.symm ▸ (Classical.choose_spec (Classical.choose_spec hbad)).2)

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``average_rounded_shell_uniform
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "average_rounded_shell_uniform depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
