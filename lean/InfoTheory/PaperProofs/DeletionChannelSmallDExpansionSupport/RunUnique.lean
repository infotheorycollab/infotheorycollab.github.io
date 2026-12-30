import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunPower

/-! Uniqueness of proportional bounded probability sequences from their transforms on the positive unit interval. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

variable {f g : ℕ → ℝ} {a b : ℝ}

theorem unit_constant (hf : UnitSeq f) (hg : UnitSeq g) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : ∀ s : ℝ, 0 < s → s < 1 → a * transform s f = b * transform s g) :
    a*f 0 = b*g 0 := by
  by_contra hn
  let r := |a*f 0 - b*g 0|
  have hr : 0 < r := abs_pos.mpr (sub_ne_zero.mpr hn)
  let s := min (1/2:ℝ) (r/(4*(a+b+1)))
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hu : s ≤ 1/2 := min_le_left _ _
  have hv : s < 1 := by linarith
  have hh : s*(4*(a+b+1)) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hw : (1-s)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-s)]; linarith
  have hx := he s hs hv
  rw [hf.restart hs.le hv,hg.restart hs.le hv] at hx
  obtain ⟨hl,hk⟩ := hf.shift.interval hs.le hv
  obtain ⟨hm,hn'⟩ := hg.shift.interval hs.le hv
  have hc : r ≤ 2*s*(a+b) := by
    apply abs_le.mpr
    constructor <;> linarith [mul_le_mul_of_nonneg_left (hk.trans hw) (mul_nonneg ha hs.le),
      mul_le_mul_of_nonneg_left (hn'.trans hw) (mul_nonneg hb hs.le),
      mul_nonneg (mul_nonneg ha hs.le) hl,mul_nonneg (mul_nonneg hb hs.le) hm]
  linarith

theorem unit_unique (hf : UnitSeq f) (hg : UnitSeq g) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : ∀ s : ℝ, 0 < s → s < 1 → a * transform s f = b * transform s g) (n : ℕ) :
    a*f n = b*g n := by
  induction n generalizing f g with
  | zero => exact unit_constant hf hg ha hb he
  | succ n ih =>
    apply ih hf.shift hg.shift
    intro s hs hv
    have ht := unit_constant hf hg ha hb he
    have hx := he s hs hv
    rw [hf.restart hs.le hv,hg.restart hs.le hv] at hx
    apply mul_left_cancel₀ hs.ne'
    linarith

open Lean in
run_cmd do
  for nm in #[``unit_constant,``unit_unique] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
