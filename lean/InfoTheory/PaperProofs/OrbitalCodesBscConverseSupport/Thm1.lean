import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Removal
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Thm2

/-! **Theorem 1**: the reduction.

`thm1_reduction`: by strong induction on the orbit mass, every orbit code supported on a set `A`
of coordinates with success at least `c` satisfies
`log₂ |vG| ≤ Φ_H(G) + Φ_T(G) + |A| (1 - θ) + C₁`, provided full wreath products satisfy the
rate bound `IsoRate p c θ m₀` (Theorem 5) and `θ ≤ 1/320`. Steps (H1), (H2) and (T) are paid
by the potentials; a small diagonal class is removed (`IsoCase.step_remove`); when no orbit is
big, Theorem 3 applies.

`thm1_rate`: with `S` large the potentials cost at most `n θ/2`, so orbit codes with success at
least `c` have at most `2^{n (1 - θ/2) + C}` words. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv Real
open scoped BigOperators

universe u

/-- **The reduction of Theorem 1.** -/
theorem thm1_reduction (hD : DixonSolvableBound.{u}) (hP : PalfyPrimitiveBound.{u})
    (hH : HLMBaseBound.{u}) (hI : AltIndexStab.{u}) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hp2 : p ≤ 1 / 2) {c θ : ℝ} (hc : 0 < c) (hθ : θ ≤ 1 / 160 / 2) {m₀ : ℕ}
    (hIso : IsoRate p hp.le hp1 c θ m₀) {S : ℕ} (hS : 65536 ≤ S) (hm₀ : m₀ ≤ S) :
    ∃ C₁ : ℝ, ∀ (α : Type u) [Fintype α] [DecidableEq α] (v : α → Bool) (A : Finset α)
      (G : Subgroup (Perm α)), G ≤ outsideFix A →
      c ≤ succ p hp.le hp1 α (orb v G) →
      logb 2 ((orb v G).card : ℝ) ≤ potH S G + potT S G + A.card * (1 - θ) + C₁ := by
  have hS' : 1024 ≤ S := by omega
  obtain ⟨C₁, hC⟩ := thm3_support hD hP p hp hp1 hp2 (S ^ 2) c hc
  refine ⟨C₁, fun α _ _ v => ?_⟩
  suffices H : ∀ n, ∀ (A : Finset α) (G : Subgroup (Perm α)), mu G = n → G ≤ outsideFix A →
      c ≤ succ p hp.le hp1 α (orb v G) →
      logb 2 ((orb v G).card : ℝ) ≤ potH S G + potT S G + A.card * (1 - θ) + C₁ from
    fun A G => H _ A G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A G hn hGA hsucc
  have viaStep : ∀ K, PaidStep S v G K → logb 2 ((orb v G).card : ℝ) ≤
      potH S G + potT S G + A.card * (1 - θ) + C₁ := by
    intro K hK
    obtain ⟨hKG, hmu, hpay⟩ := hK
    have hb := ih (mu K) (hn ▸ hmu) A K rfl (hKG.trans hGA)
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
          obtain ⟨K, hKA, hsub, hmu, hpH, hpT, hKs, hcount⟩ :=
            hiso.step_remove hI hS v p hp.le hp1 hm₀ hIso hGA hsucc hB
          have hb := ih (mu K) (hn ▸ hmu) (A \ cls S G y₁) K rfl hKA hKs
          have hcard : ((A \ cls S G y₁).card : ℝ) = A.card - (cls S G y₁).card := by
            rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
          rw [hcard] at hb
          nlinarith
  · push_neg at hbig
    have hb := hC α A G hGA v
      (fun i => by rw [natCard_orbit]; exact card_orbitF_le_of_not_big (by omega) (hbig i))
      hsucc
    have h1 := potH_nonneg hS' G
    have h2 := potT_nonneg (S := S) (by omega) G
    have h3 : (A.card : ℝ) * (1 - 1 / 160 / 2) ≤ A.card * (1 - θ) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith

/-- **Theorem 1, rate form.** -/
theorem thm1_rate (hD : DixonSolvableBound.{u}) (hP : PalfyPrimitiveBound.{u})
    (hH : HLMBaseBound.{u}) (hI : AltIndexStab.{u}) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hp2 : p ≤ 1 / 2) {c θ : ℝ} (hc : 0 < c) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 160 / 2) {m₀ : ℕ}
    (hIso : IsoRate p hp.le hp1 c θ m₀) :
    ∃ C : ℝ, ∀ (α : Type u) [Fintype α] [DecidableEq α] (v : α → Bool)
      (G : Subgroup (Perm α)), c ≤ succ p hp.le hp1 α (orb v G) →
      logb 2 ((orb v G).card : ℝ) ≤ Fintype.card α * (1 - θ / 2) + C := by
  obtain ⟨S, hS, hSH, hST⟩ := exists_threshold_ge (ε := θ / 4) (by positivity) (max 65536 m₀)
  obtain ⟨C₁, hC⟩ := thm1_reduction hD hP hH hI p hp hp1 hp2 hc hθ hIso
    ((le_max_left _ _).trans hS) ((le_max_right _ _).trans hS)
  have hS1 : 65536 ≤ S := (le_max_left _ _).trans hS
  refine ⟨C₁, fun α _ _ v G hsucc => ?_⟩
  have hGA : G ≤ outsideFix (Finset.univ : Finset α) :=
    fun σ _ i hi => absurd (Finset.mem_univ i) hi
  have hb := hC α v Finset.univ G hGA hsucc
  have hH := potH_le_support (by omega : 1024 ≤ S) hGA
  have hT := potT_le_support (by omega : 2 ≤ S) hGA
  rw [Finset.card_univ] at hb hH hT
  have hn0 : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
  have hH' := mul_le_mul_of_nonneg_left hSH hn0
  have hT' := mul_le_mul_of_nonneg_left hST hn0
  linarith

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
