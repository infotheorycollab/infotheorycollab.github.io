import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.ClassData

/-! Paid reduction steps (Section V and Lemma 3).

`PaidStep S v G K` says that `K ≤ G`, the orbit mass drops, and the loss
`log₂ |vG| - log₂ |vK|` is paid by the drop of the potential `Φ_H + Φ_T`. Steps (H1) and
(H2) pass to the kernel of the block action of a big orbit (`step_H1`, `step_H2`, the latter
with the cited Halasi–Liebeck–Maróti bound). A coordinate is *big* if its block system has
`max(m, b) > S`; when no coordinate is big, every orbit has at most `S²` points
(`card_orbitF_le_of_not_big`). -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv Real
open scoped BigOperators

universe u

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- A coordinate whose block system has `max(m, b) > S`. -/
def Big (S : ℕ) (G : Subgroup (Perm α)) (y : α) : Prop :=
  2 ≤ (orbitF G y).card ∧ S < max (deg G y) (wid G y)

theorem big_eq_of_mem {S : ℕ} {G : Subgroup (Perm α)} {y z : α} (hz : z ∈ orbitF G y) :
    Big S G z ↔ Big S G y := by
  unfold Big; rw [orbitF_eq_of_mem hz, deg_eq_of_mem hz, wid_eq_of_mem hz]

theorem card_orbitF_le_of_not_big {S : ℕ} (hS : 1 ≤ S) {G : Subgroup (Perm α)} {y : α}
    (h : ¬ Big S G y) :
    (orbitF G y).card ≤ S ^ 2 := by
  unfold Big at h
  push_neg at h
  by_cases h2 : 2 ≤ (orbitF G y).card
  · have h3 := h h2
    rw [card_orbitF_eq, sq]
    exact Nat.mul_le_mul (le_of_max_le_left h3) (le_of_max_le_right h3)
  · push_neg at h2
    have : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ hS
    omega

/-- A reduction step from `G` to `K ≤ G` paid by the potentials. -/
def PaidStep (S : ℕ) (v : α → Bool) (G K : Subgroup (Perm α)) : Prop :=
  K ≤ G ∧ mu K < mu G ∧
    logb 2 ((orb v G).card : ℝ) + (potH S K + potT S K) ≤
      logb 2 ((orb v K).card : ℝ) + (potH S G + potT S G)

theorem logb_card_orb_le (v : α → Bool) {K G : Subgroup (Perm α)} (hKG : K ≤ G) :
    logb 2 ((orb v G).card : ℝ) ≤ logb 2 (K.relIndex G : ℝ) + logb 2 ((orb v K).card : ℝ) := by
  have h := card_orb_le_relIndex_mul v hKG
  have hK : (0 : ℝ) < (orb v K).card := by exact_mod_cast (orb_nonempty v K).card_pos
  have hr : (0 : ℝ) < K.relIndex G := by
    exact_mod_cast Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rw [← logb_mul hr.ne' hK.ne']
  exact logb_le_logb_of_le (by norm_num) (by exact_mod_cast (orb_nonempty v G).card_pos)
    (by exact_mod_cast h)

theorem paidStep_of_index {S : ℕ} (v : α → Bool) {G K : Subgroup (Perm α)} (hKG : K ≤ G)
    (hmu : mu K < mu G)
    (hpay : potH S K + potT S K + logb 2 (K.relIndex G : ℝ) ≤ potH S G + potT S G) :
    PaidStep S v G K :=
  ⟨hKG, hmu, by linarith [logb_card_orb_le v hKG]⟩

theorem mu_kerP_lt {S : ℕ} {G : Subgroup (Perm α)} {y : α} (hy : Big S G y) :
    mu (kerP G y) < mu G := by
  have hm := two_le_deg (G := G) hy.1
  have hw := wid_pos (G := G) y
  refine mu_lt (kerP_le y) (x := y) ?_
  calc (orbitF (kerP G y) y).card ≤ wid G y := card_orbitF_kerP_le (self_mem_orbitF G y)
    _ < deg G y * wid G y := by nlinarith
    _ = (orbitF G y).card := (card_orbitF_eq y).symm

theorem S_lt_card_of_big {S : ℕ} {G : Subgroup (Perm α)} {y : α} (hy : Big S G y) :
    S < (orbitF G (rep G y)).card := by
  rw [orbitF_rep, card_orbitF_eq]
  have hm := deg_pos (G := G) y
  have hw := wid_pos (G := G) y
  rcases le_total (deg G y) (wid G y) with h | h
  · have : S < wid G y := by have := hy.2; rw [max_eq_right h] at this; exact this
    nlinarith
  · have : S < deg G y := by have := hy.2; rw [max_eq_left h] at this; exact this
    nlinarith

/-- Shared part of (H1) and (H2): a block-kernel step costing at most `u · chargeF u`. -/
theorem step_kerP {S : ℕ} (hS : 1024 ≤ S) (v : α → Bool) {G : Subgroup (Perm α)} {y : α}
    (hy : Big S G y)
    (hcost : logb 2 ((bsys G y).normalCore.index : ℝ) ≤
      ((deg G y * wid G y : ℕ) : ℝ) * chargeF ((deg G y * wid G y : ℕ) : ℝ)) :
    PaidStep S v G (kerP G y) := by
  refine paidStep_of_index v (kerP_le y) (mu_kerP_lt hy) ?_
  have hne : bsys G y ≠ ⊤ := (isCoatom_bsys hy.1).1
  have hcard : (orbitF G (rep G y)).card = deg G y * wid G y := by
    rw [orbitF_rep, card_orbitF_eq]
  have h := potH_step hS (bsys G y) (pstab_le_bsys y) hne (S_lt_card_of_big hy)
    (by rw [hcard]; exact hcost)
  have hT := potT_mono (S := S) (by omega) (kerP_le (G := G) y)
  rw [relIndex_kerP]
  unfold kerP at hT ⊢
  linarith

/-- **Step (H1).** A big orbit with `m ≤ b²`: pass to the kernel of its block action. -/
theorem step_H1 {S : ℕ} (hS : 1024 ≤ S) (v : α → Bool) {G : Subgroup (Perm α)} {y : α}
    (hy : Big S G y) (h1 : deg G y ≤ wid G y ^ 2) : PaidStep S v G (kerP G y) := by
  refine step_kerP hS v hy ?_
  have hm := deg_pos (G := G) y
  have hw := wid_pos (G := G) y
  have hc := cost_H1 hm hw h1
  have hidx : ((bsys G y).normalCore.index : ℝ) ≤ ((deg G y).factorial : ℝ) := by
    exact_mod_cast index_normalCore_le_factorial (bsys G y)
  have hpos : (0 : ℝ) < (bsys G y).normalCore.index := by
    exact_mod_cast Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hmb : (0 : ℝ) < (deg G y : ℝ) * wid G y := by positivity
  calc logb 2 ((bsys G y).normalCore.index : ℝ) ≤ logb 2 ((deg G y).factorial : ℝ) :=
        logb_le_logb_of_le (by norm_num) hpos hidx
    _ = ((deg G y : ℝ) * wid G y) * (logb 2 ((deg G y).factorial : ℝ) / (deg G y * wid G y)) := by
        field_simp
    _ ≤ ((deg G y : ℝ) * wid G y) * chargeF ((deg G y * wid G y : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hc hmb.le
    _ = _ := by push_cast; ring

/-- **Step (H2).** A big orbit with `m > b²` whose block action omits `Alt(m)`: pass to the
kernel of its block action (cited Halasi–Liebeck–Maróti bound). -/
theorem step_H2 (hH : HLMBaseBound.{u}) {S : ℕ} (hS : 1024 ≤ S) (v : α → Bool)
    {G : Subgroup (Perm α)} {y : α} (hy : Big S G y) (h2 : wid G y ^ 2 < deg G y)
    (hA : ¬ IsAltTop (bsys G y)) : PaidStep S v G (kerP G y) := by
  refine step_kerP hS v hy ?_
  have hm := deg_pos (G := G) y
  have hw := wid_pos (G := G) y
  have hwd : wid G y < deg G y := lt_of_le_of_lt (Nat.le_self_pow (by norm_num) _) h2
  have hSm : S < deg G y := by
    have := hy.2; rw [max_eq_left hwd.le] at this; exact this
  have hl := logb_index_core_le_HLM hH (bsys G y) (isCoatom_bsys hy.1) hA
    (show 625 ≤ (bsys G y).index from by unfold deg at hSm; omega)
  have hc := cost_H2 hm hw hl
  have hmb : (0 : ℝ) < (deg G y : ℝ) * wid G y := by positivity
  calc logb 2 ((bsys G y).normalCore.index : ℝ) =
        ((deg G y : ℝ) * wid G y) *
          (logb 2 ((bsys G y).normalCore.index : ℝ) / (deg G y * wid G y)) := by field_simp
    _ ≤ ((deg G y : ℝ) * wid G y) * chargeF ((deg G y * wid G y : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hc hmb.le
    _ = _ := by push_cast; ring

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
