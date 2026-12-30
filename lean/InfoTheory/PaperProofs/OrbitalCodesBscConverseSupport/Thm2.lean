import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.OneBit
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Thm3Support
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Iso5
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! **Theorem 2** (large displacement), combinatorial form, for every crossover `0 < p ≤ 1/2`.

`thm2_reduction`: by strong induction on the orbit mass `μ(G)`, every orbit code of success at
least `1/2` whose moves all have displacement more than `2 (log₂ n)²` satisfies
`log₂ |vG| ≤ Φ_H(G) + Φ_T(G) + n (1 - θ) + C₁`, `θ = 1/320`. Each step (H1), (H2), (T) or the
isolation step passes to a block kernel and is paid by the potentials (`PaidStep`); when no
orbit is big, all orbits have size at most `S²` and Theorem 3 applies.

`exists_largeDistBound`: choosing `S` so that both potentials are at most `2⁻¹³ n`, Theorem 2
holds with rate loss `a = 1/400` (the form `LargeDistBound` used by Theorem 5). -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv Real Filter Topology
open scoped BigOperators

universe u

/-- **The reduction of Theorem 2.** -/
theorem thm2_reduction (hD : DixonSolvableBound.{u}) (hP : PalfyPrimitiveBound.{u})
    (hH : HLMBaseBound.{u}) (hI : AltIndexStab.{u}) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hp2 : p ≤ 1 / 2) {S : ℕ} (hS : 65536 ≤ S) :
    ∃ C₁ : ℝ, ∀ (α : Type u) [Fintype α] [DecidableEq α] (v : α → Bool)
      (G : Subgroup (Perm α)),
      (∀ σ ∈ G, v ∘ σ ≠ v →
        2 * (logb 2 (Fintype.card α : ℝ)) ^ 2 < (hammingDist v (v ∘ σ) : ℝ)) →
      1 / 2 ≤ succ p hp.le hp1 α (orb v G) →
      logb 2 ((orb v G).card : ℝ) ≤
        potH S G + potT S G + Fintype.card α * (1 - 1 / 160 / 2) + C₁ := by
  have hS' : 1024 ≤ S := by omega
  obtain ⟨C₁, hC⟩ := thm3_support hD hP p hp hp1 hp2
    (S ^ 2) (1 / 2) (by norm_num)
  refine ⟨C₁, fun α _ _ v => ?_⟩
  suffices H : ∀ n, ∀ G : Subgroup (Perm α), mu G = n →
      (∀ σ ∈ G, v ∘ σ ≠ v →
        2 * (logb 2 (Fintype.card α : ℝ)) ^ 2 < (hammingDist v (v ∘ σ) : ℝ)) →
      1 / 2 ≤ succ p hp.le hp1 α (orb v G) →
      logb 2 ((orb v G).card : ℝ) ≤
        potH S G + potT S G + Fintype.card α * (1 - 1 / 160 / 2) + C₁ from
    fun G => H _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn hdist hsucc
  have viaStep : ∀ K, PaidStep S v G K → logb 2 ((orb v G).card : ℝ) ≤
      potH S G + potT S G + Fintype.card α * (1 - 1 / 160 / 2) + C₁ := by
    intro K hK
    obtain ⟨hKG, hmu, hpay⟩ := hK
    have hb := ih (mu K) (hn ▸ hmu) K rfl (fun σ hσ => hdist σ (hKG hσ))
      (hsucc.trans (succ_orb_mono p hp.le hp1 v hKG))
    linarith
  by_cases hbig : ∃ y, Big S G y
  · by_cases h1 : ∃ y, Big S G y ∧ deg G y ≤ wid G y ^ 2
    · obtain ⟨y, hy, hle⟩ := h1
      exact viaStep _ (step_H1 hS' v hy hle)
    · push_neg at h1
      by_cases h2 : ∃ y, Big S G y ∧ ¬ IsAltTop (bsys G y)
      · obtain ⟨y, hy, hA⟩ := h2
        exact viaStep _ (step_H2 hH hS' v hy (h1 y hy) hA)
      · push_neg at h2
        obtain ⟨y₁, hiso⟩ := exists_isoCase hbig (fun y hy => ⟨h1 y hy, h2 y hy⟩)
        by_cases hB : (deg G y₁ : ℝ) * (logb 2 (deg G y₁ : ℝ)) ^ 2 ≤ (cls S G y₁).card
        · exact viaStep _ (hiso.step_T hS' v hB)
        · push_neg at hB
          exact viaStep _ (hiso.step_one hI hS v hdist hB)
  · push_neg at hbig
    have hb := hC α Finset.univ G (fun σ _ i hi => absurd (Finset.mem_univ i) hi) v
      (fun i => by rw [natCard_orbit]; exact card_orbitF_le_of_not_big (by omega) (hbig i))
      hsucc
    rw [Finset.card_univ] at hb
    have := potH_nonneg hS' G
    have := potT_nonneg (S := S) (by omega) G
    linarith

/-- A choice of the threshold `S ≥ M` making both potentials small. -/
theorem exists_threshold_ge {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ S : ℕ, M ≤ S ∧ 7 * logb 2 S / (S : ℝ) ^ ((1 : ℝ) / 3) ≤ ε ∧ 2 / logb 2 S ≤ ε := by
  have h1 : Tendsto (fun x : ℝ => log x / x ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have h1' : Tendsto (fun x : ℝ => 7 * logb 2 x / x ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    have := h1.const_mul (7 / log 2)
    rw [mul_zero] at this
    refine this.congr fun x => ?_
    rw [logb]; ring
  have h2 : Tendsto (fun x : ℝ => 2 / logb 2 x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_logb_atTop (by norm_num))
  have hR : ∀ᶠ x : ℝ in atTop,
      7 * logb 2 x / x ^ ((1 : ℝ) / 3) ≤ ε ∧ 2 / logb 2 x ≤ ε :=
    (h1'.eventually (Iic_mem_nhds hε)).and (h2.eventually (Iic_mem_nhds hε))
  have hN := (tendsto_natCast_atTop_atTop.eventually hR).and (eventually_ge_atTop M)
  obtain ⟨S, ⟨hA, hB⟩, hC⟩ := hN.exists
  exact ⟨S, hC, hA, hB⟩

/-- A choice of the threshold `S` making both potentials small. -/
theorem exists_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℕ, 65536 ≤ S ∧ 7 * logb 2 S / (S : ℝ) ^ ((1 : ℝ) / 3) ≤ ε ∧ 2 / logb 2 S ≤ ε :=
  exists_threshold_ge hε 65536

/-- **Theorem 2**, in the form used by Theorem 5. -/
theorem exists_largeDistBound (hD : DixonSolvableBound.{0}) (hP : PalfyPrimitiveBound.{0})
    (hH : HLMBaseBound.{0}) (hI : AltIndexStab.{0}) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hp2 : p ≤ 1 / 2) :
    ∃ N₁ : ℕ, LargeDistBound p hp.le hp1 (1 / 400) N₁ := by
  obtain ⟨S, hS, hSH, hST⟩ := exists_threshold (ε := 1 / 2 ^ 13) (by norm_num)
  obtain ⟨C₁, hC⟩ := thm2_reduction hD hP hH hI p hp hp1 hp2 hS
  refine ⟨⌈C₁ * 2 ^ 13⌉₊, fun B hB N u hsucc hdist => ?_⟩
  have hb := hC (Fin B) u N (fun σ hσ hne => by rw [Fintype.card_fin]; exact hdist σ hσ hne)
    hsucc
  rw [Fintype.card_fin] at hb
  have hGA : N ≤ outsideFix (Finset.univ : Finset (Fin B)) :=
    fun σ _ i hi => absurd (Finset.mem_univ i) hi
  have hH := potH_le_support (by omega : 1024 ≤ S) hGA
  have hT := potT_le_support (by omega : 2 ≤ S) hGA
  rw [Finset.card_univ, Fintype.card_fin] at hH hT
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hC₁ : C₁ ≤ B / 2 ^ 13 := by
    have : C₁ * 2 ^ 13 ≤ B := (Nat.le_ceil _).trans (by exact_mod_cast hB)
    rw [le_div_iff₀ (by norm_num)]; exact this
  have hH' : (B : ℝ) * (7 * logb 2 S / (S : ℝ) ^ ((1 : ℝ) / 3)) ≤ B * (1 / 2 ^ 13) :=
    mul_le_mul_of_nonneg_left hSH hB0
  have hT' : (B : ℝ) * (2 / logb 2 S) ≤ B * (1 / 2 ^ 13) := mul_le_mul_of_nonneg_left hST hB0
  nlinarith

/-- **Theorem 5 (combinatorial form) from the cited inputs alone**: Theorem 2 discharges the
hypothesis `LargeDistBound` of `isolated_rate`. -/
theorem isolated_rate_cited (hD : DixonSolvableBound.{0}) (hP : PalfyPrimitiveBound.{0})
    (hH : HLMBaseBound.{0}) (hI : AltIndexStab.{0}) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hp2 : p ≤ 1 / 2) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓp : (1 / 2 : ℝ) ^ ℓ ≤ p) {c : ℝ} (hc : 0 < c) :
    ∃ m₀ : ℕ, IsoRate p hp.le hp1 c (1 / (2 ^ 10 * ℓ)) m₀ := by
  obtain ⟨N₁, hN₁⟩ := exists_largeDistBound hD hP hH hI p hp hp1 hp2
  exact isolated_rate hp.le hp1 hp2 hℓ hℓp hc le_rfl (by norm_num) hN₁

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
