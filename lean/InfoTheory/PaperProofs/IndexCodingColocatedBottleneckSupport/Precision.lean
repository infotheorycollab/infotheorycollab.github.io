import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.SandwichMath
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

namespace Precision

def scale (n k : ℕ) := 4*n*k

/-- The two index promises force opposite capacity answers even at equality. -/
theorem transfer {β m c : ℝ} {n p q k : ℕ}
    (h : RangeBound β n m p q c) (hn : 0 < n) (hq : 0 < q) (hk : 0 < k) :
    (β ≤ (p:ℝ)/q - 1/k →
      (↑(q*(scale n k-1)):ℝ)/scale n k + 1/scale n k ≤ c) ∧
    ((p:ℝ)/q + 1/k ≤ β →
      c ≤ (↑(q*(scale n k-1)):ℝ)/scale n k - 1/scale n k) := by
  have hd : 1 ≤ scale n k := Nat.succ_le_of_lt (by unfold scale; positivity)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hn' : 0 < (n:ℝ) := by positivity
  have hk' : 0 < (k:ℝ) := by positivity
  have hl : 0 < (1:ℝ)/k := by positivity
  rw [Nat.cast_mul,Nat.cast_sub hd,Nat.cast_one]
  unfold scale
  push_cast
  constructor
  · intro ha
    rw [h.saturation.mpr (by linarith)]
    field_simp
    linarith
  intro ha
  have hg := h.deficit (by linarith)
  have hx : (q:ℝ)/k ≤ q*β-p := by
    have he : (p:ℝ)/q ≤ β - 1/k := by linarith
    have hh := (div_le_iff₀ h.pos).mp he
    rw [div_eq_mul_one_div]
    linarith
  have hb := (div_le_div_of_nonneg_right hx (by positivity : 0 ≤ 2*(n:ℝ))).trans
    (hg.1.trans hg.2)
  field_simp at hb ⊢
  linarith

end Precision

open Lean in
run_cmd do
  for n in #[``Precision.scale, ``Precision.transfer] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
