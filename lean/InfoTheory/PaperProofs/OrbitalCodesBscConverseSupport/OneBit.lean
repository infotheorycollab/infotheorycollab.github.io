import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.SimulBlocks
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.LocalThree
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The isolation step of Theorem 2 (Section V).

In the situation `IsoCase S G y₁` with a small class (`|class| < m (log₂ m)²`), suppose every
element of `G` that moves the word `v` moves it by more than `2 (log₂ n)²` bits. The class
carries a simultaneous top action with blocks of `B < (log₂ m)²` coordinates
(`IsoCase.card_fiber`), the pure part has an alternating block image (`IsoCase.alt_pure`), so
the stabilizer of `v` has block image containing `Alt(m)` (`SimTop.alt_le_map_stab`). Then
`|vG| ≤ 2 |vK|` for the block kernel `K` (`card_orb_le_two_mul`), and the one bit is paid by
`Φ_T`, which drops by `|class| / log₂ m ≥ 1` (`IsoCase.step_one`). -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv Real
open scoped BigOperators

universe u

theorem four_logb_sq_le {x : ℝ} (hx : 65536 ≤ x) : 4 * (logb 2 x) ^ 2 ≤ x := by
  have hx0 : 0 ≤ x := by linarith
  set t := x ^ ((1 : ℝ) / 4) with ht
  have ht0 : 0 ≤ t := rpow_nonneg hx0 _
  have ht4 : t ^ 4 = x := by
    rw [ht, ← rpow_natCast, ← rpow_mul hx0]; norm_num
  have hlog : log x ≤ 4 * t := by
    have := log_le_rpow_div hx0 (show (0 : ℝ) < 1 / 4 by norm_num)
    rw [← ht] at this
    linarith [show t / (1 / 4) = 4 * t by ring]
  have hl2 : (2 : ℝ) / 3 < log 2 := by have := log_two_gt_d9; linarith
  have hlogb : logb 2 x ≤ 6 * t := by
    rw [logb, div_le_iff₀ (by linarith)]
    nlinarith
  have hlogb0 : 0 ≤ logb 2 x := logb_nonneg (by norm_num) (by linarith)
  have hsq : (logb 2 x) ^ 2 ≤ 36 * t ^ 2 := by nlinarith
  have ht12 : 12 ≤ t := by
    by_contra hlt
    push_neg at hlt
    have : t ^ 4 < 12 ^ 4 := by
      have := pow_lt_pow_left₀ hlt ht0 (by norm_num : (4 : ℕ) ≠ 0)
      exact this
    rw [ht4] at this
    norm_num at this
    linarith
  have : 144 * t ^ 2 ≤ t ^ 4 := by nlinarith
  nlinarith

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- **The one-bit bound.** If the stabilizer of `v` has block image containing `Alt(Δ)` and
`K` contains the block kernel, then `|vG| ≤ 2 |vK|`. -/
theorem card_orb_le_two_mul {Δ : Type*} [Fintype Δ] [DecidableEq Δ] (v : α → Bool)
    {K G : Subgroup (Perm α)} (ρ : G →* Perm Δ)
    (hker : ∀ g : G, ρ g = 1 → (g : Perm α) ∈ K)
    (hA : alternatingGroup Δ ≤ (vStab G v).map ρ) :
    (orb v G).card ≤ 2 * (orb v K).card := by
  classical
  have key : ∀ g : G, Perm.sign (ρ g) = 1 → v ∘ (g : Perm α) ∈ orb v K := by
    intro g hg
    obtain ⟨s, hs, hse⟩ := hA (Perm.mem_alternatingGroup.mpr hg)
    have hk : ρ (s⁻¹ * g) = 1 := by rw [map_mul, map_inv, hse, inv_mul_cancel]
    refine mem_orb.mpr ⟨_, hker _ hk, ?_⟩
    have hs' : v ∘ (s : Perm α) = v := hs
    funext x
    have := congrFun hs' ((s : Perm α)⁻¹ ((g : Perm α) x))
    simp only [Function.comp_apply, perm_apply_inv] at this
    simp only [Function.comp_apply, Subgroup.coe_mul, Subgroup.coe_inv, Perm.coe_mul]
    exact this
  by_cases hall : ∀ g : G, Perm.sign (ρ g) = 1
  · calc (orb v G).card ≤ (orb v K).card := Finset.card_le_card (fun w hw => by
          obtain ⟨σ, hσ, rfl⟩ := mem_orb.mp hw
          exact key ⟨σ, hσ⟩ (hall _))
      _ ≤ 2 * (orb v K).card := by omega
  · push_neg at hall
    obtain ⟨t, ht⟩ := hall
    have ht' : Perm.sign (ρ t) = -1 := (Int.units_eq_one_or _).resolve_left ht
    have hsub : orb v G ⊆ orb v K ∪ (orb v K).image (fun w => w ∘ (t : Perm α)) := by
      intro w hw
      obtain ⟨σ, hσ, rfl⟩ := mem_orb.mp hw
      by_cases hs : Perm.sign (ρ ⟨σ, hσ⟩) = 1
      · exact Finset.mem_union_left _ (key ⟨σ, hσ⟩ hs)
      · have hs' : Perm.sign (ρ ⟨σ, hσ⟩) = -1 := (Int.units_eq_one_or _).resolve_left hs
        refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨v ∘ (((⟨σ, hσ⟩ : G) * t⁻¹ : G) : Perm α), key _ ?_, ?_⟩)
        · rw [map_mul, map_inv, map_mul, map_inv, hs', ht']
          decide
        · funext x
          simp only [Function.comp_apply, Subgroup.coe_mul, Subgroup.coe_inv, Perm.coe_mul,
            perm_inv_apply]
    calc (orb v G).card ≤ (orb v K ∪ (orb v K).image (fun w => w ∘ (t : Perm α))).card :=
          Finset.card_le_card hsub
      _ ≤ (orb v K).card + ((orb v K).image (fun w => w ∘ (t : Perm α))).card :=
          Finset.card_union_le _ _
      _ ≤ (orb v K).card + (orb v K).card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * (orb v K).card := by ring

section Iso

open Classical

variable {S : ℕ} {G : Subgroup (Perm α)} {y₁ : α}

/-- **The isolation step (Theorem 2).** -/
theorem IsoCase.step_one (hI : AltIndexStab.{u}) (h : IsoCase S G y₁) (hS : 65536 ≤ S)
    (v : α → Bool)
    (hdist : ∀ σ ∈ G, v ∘ σ ≠ v →
      2 * (logb 2 (Fintype.card α : ℝ)) ^ 2 < (hammingDist v (v ∘ σ) : ℝ))
    (hB : ((cls S G y₁).card : ℝ) < (deg G y₁ : ℝ) * (logb 2 (deg G y₁ : ℝ)) ^ 2) :
    PaidStep S v G (kerP G y₁) := by
  have hS' : 1024 ≤ S := by omega
  set m := deg G y₁ with hm
  have hSm : S < m := h.deg_gt h.big1
  letI : Fintype (G ⧸ bsys G y₁) := Fintype.ofFinite _
  set ρ := MulAction.toPermHom G (G ⧸ bsys G y₁)
  have hcard : Fintype.card (G ⧸ bsys G y₁) = m := by rw [Fintype.card_eq_nat_card]; rfl
  have hT : SimTop ρ (cls S G y₁) (lab S G y₁) :=
    ⟨fun g z hz => apply_mem_cls g hz, fun g z hz => by rw [h.lab_smul hI hS' g hz]; rfl⟩
  set B' := (cls S G y₁).card / m
  have hm0 : 0 < m := by omega
  have hfib : ∀ c, ((cls S G y₁).filter fun z => lab S G y₁ z = c).card ≤ B' := by
    intro c
    have := h.card_fiber hI hS' c
    exact (Nat.div_eq_of_eq_mul_left hm0 (by rw [← this]; ring)).ge
  have hJ : ∀ g ∈ (outsideFix (cls S G y₁)).comap G.subtype, ∀ z ∉ cls S G y₁,
      (g : Perm α) z = z := fun g hg z hz => hg z hz
  have hA := (altIn_iff _ _).mp (h.alt_pure hS')
  -- real bounds
  have hmR : (65536 : ℝ) ≤ m := by exact_mod_cast (by omega : 65536 ≤ m)
  have h4 := four_logb_sq_le hmR
  have hL1 : 1 ≤ logb 2 (m : ℝ) := by
    rw [le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; linarith
  have hB'R : (B' : ℝ) < (logb 2 (m : ℝ)) ^ 2 := by
    have h1 : (B' : ℝ) ≤ ((cls S G y₁).card : ℝ) / m := Nat.cast_div_le
    have hmpos : (0 : ℝ) < m := by linarith
    have h2 : ((cls S G y₁).card : ℝ) / m < (logb 2 (m : ℝ)) ^ 2 := by
      rw [div_lt_iff₀ hmpos]; linarith
    linarith
  have hm4 : 4 * max B' 2 ≤ Fintype.card (G ⧸ bsys G y₁) := by
    rw [hcard]
    rcases le_total B' 2 with hb | hb
    · rw [max_eq_right hb]; omega
    · rw [max_eq_left hb]
      have : (4 * B' : ℝ) < m := by nlinarith
      exact_mod_cast this.le
  have hmα : m ≤ Fintype.card α :=
    ((h.cls_data h.mem_cls_self).2.2.2).trans (Finset.card_le_univ _)
  have hlogα : (logb 2 (m : ℝ)) ^ 2 ≤ (logb 2 (Fintype.card α : ℝ)) ^ 2 := by
    have h0 : 0 ≤ logb 2 (m : ℝ) := by linarith
    have : logb 2 (m : ℝ) ≤ logb 2 (Fintype.card α : ℝ) :=
      logb_le_logb_of_le (by norm_num) (by linarith) (by exact_mod_cast hmα)
    nlinarith
  have hdist' : ∀ g : G, v ∘ (g : Perm α) ≠ v → 2 * B' < hammingDist v (v ∘ (g : Perm α)) := by
    intro g hg
    have := hdist g g.2 hg
    have : (2 * B' : ℝ) < hammingDist v (v ∘ (g : Perm α)) := by linarith
    exact_mod_cast this
  have hStab := hT.alt_le_map_stab hfib hJ hA hm4 v hdist'
  have hker : ∀ g : G, ρ g = 1 → (g : Perm α) ∈ kerP G y₁ := by
    intro g hg
    refine ⟨g, ?_, rfl⟩
    rw [Subgroup.normalCore_eq_ker]
    exact hg
  have h2 := card_orb_le_two_mul v ρ hker hStab
  -- the payment
  refine ⟨kerP_le y₁, mu_kerP_lt h.big1, ?_⟩
  have hTstep := potT_step (S := S) (by omega) (kerP_le (G := G) y₁) (cls S G y₁) (m := m)
    hSm.le (fun z hz => by
      obtain ⟨_, hk, hw, hc⟩ := h.cls_data hz
      refine ⟨hc, ?_⟩
      rw [← hk]
      exact lt_of_le_of_lt (Nat.pow_le_pow_left (card_orbitF_kerP_le (self_mem_orbitF G z)) 2) hw)
  have hH := potH_mono (S := S) (by omega) (kerP_le (G := G) y₁)
  have hclsm : (m : ℝ) ≤ (cls S G y₁).card := by
    have : m ≤ (cls S G y₁).card :=
      ((h.cls_data h.mem_cls_self).2.2.2).trans
        (Finset.card_le_card fun z hz => cls_invariant hz h.mem_cls_self)
    exact_mod_cast this
  have hpay : 1 ≤ ((cls S G y₁).card : ℝ) / logb 2 m := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hK : (0 : ℝ) < (orb v (kerP G y₁)).card := by
    exact_mod_cast (orb_nonempty v _).card_pos
  have hlog2 : logb 2 ((orb v G).card : ℝ) ≤ 1 + logb 2 ((orb v (kerP G y₁)).card : ℝ) := by
    have : ((orb v G).card : ℝ) ≤ 2 * (orb v (kerP G y₁)).card := by exact_mod_cast h2
    calc logb 2 ((orb v G).card : ℝ) ≤ logb 2 (2 * (orb v (kerP G y₁)).card : ℝ) :=
          logb_le_logb_of_le (by norm_num) (by exact_mod_cast (orb_nonempty v G).card_pos) this
      _ = 1 + logb 2 ((orb v (kerP G y₁)).card : ℝ) := by
          rw [logb_mul (by norm_num) hK.ne', logb_self_eq_one (by norm_num)]
  linarith

end Iso

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
