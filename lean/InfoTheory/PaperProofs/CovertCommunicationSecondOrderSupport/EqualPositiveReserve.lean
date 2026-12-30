import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualPositiveSlack

/-! Blocklength reserve from backing off by a constant times 1 + n^a / √(log n). -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalPositive_reserve (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false))
    {g : FixedKeyMetric} {δ a C : ℝ} (hg : g.valid δ) (ha : 0 ≤ a) (hC : 0 < C) :
    let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
    let A := g.shift δ/√χ
    ∃ H > 0, ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, ∀ hwn : w ≤ n,
      A/2*√n ≤ (w:ℝ) → (w:ℝ) + H*equalPositiveGap a n ≤ A*√n →
      equalPositiveReserve g δ a C w (iidDist (dmcRow W false) n)
        (binaryShell (dmcRow W false) (dmcRow W true) hwn) := by
  intro χ A
  have hχ' : 0 < χ := hχ
  have hs := (FixedKeyMetric.parameters hg).1
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨B,hB,p,hp,hsl⟩ := equalPositive_slack W hw hχ hg
  obtain ⟨L,hL,hcost⟩ := equalPositive_cost_bound ha hA hC
  let H := (B+3*L)/(p*√χ)
  have hH : 0 < H := by unfold H; positivity
  refine ⟨H,hH,?_⟩
  filter_upwards [hsl,hcost,eventually_gt_atTop 0] with n hb hc hn w hwn hlow hgap
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n:ℝ) := by positivity
  have hw' : 0 < w := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hlow)
  have hg' : 1 ≤ equalPositiveGap a n := by unfold equalPositiveGap; exact le_add_of_nonneg_right (by positivity)
  have hpos := mul_pos hH (zero_lt_one.trans_le hg')
  have hhi := (le_add_of_nonneg_right hpos.le).trans hgap
  obtain ⟨he,hp'⟩ := hc w hlow hhi
  have heq : (g.shift δ - w*√(χ/n))*√n = (A*√n-w)*√χ := by
    unfold A
    rw [sqrt_div hχ'.le]
    field_simp
    <;> ring
  have hdiff : H*equalPositiveGap a n ≤ A*√n-w := by linarith only [hgap]
  have hshift : w*√(χ/n) ≤ g.shift δ := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ hsn
    rw [heq]
    exact mul_nonneg (hpos.le.trans hdiff) (sqrt_nonneg _)
  refine hb w hwn hw' hhi hshift hp' a C hC ?_
  apply (mul_le_mul_iff_left₀ hsn).mp
  rw [add_mul,div_mul_cancel₀ _ hsn.ne',mul_assoc p,heq]
  have he' : H*(p*√χ) = B+3*L := div_mul_cancel₀ _ (by positivity)
  have hx : H*(p*√χ)*equalPositiveGap a n = (B+3*L)*equalPositiveGap a n := by rw [he']
  linarith only [he,mul_le_mul_of_nonneg_right hdiff (show 0 ≤ p*√χ by positivity),
    mul_le_mul_of_nonneg_left hg' hB.le,hx]

end
open Lean in
run_cmd do
  for decl in [``equalPositive_reserve] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
