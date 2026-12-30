import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.Ratio
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.BisoChannels

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
open Set
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

namespace Numeric
open Biso

lemma curvature {a u v x : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (h : v ≤ a + (1-a)*u) (hx : x ∈ Ico (0:ℝ) 1) :
    v/(1-v*x) ≤ a/(1-x)+(1-a)*u/(1-u*x) := by
  have hd (w : ℝ) (hw : w ≤ 1) : 0 < 1-w*x :=
    sub_pos.mpr ((mul_le_of_le_one_left hx.1 hw).trans_lt hx.2)
  have hd' := hd u hu.2
  have hd'' := hd v hv.2
  have hd₁ := sub_pos.mpr hx.2
  rw [div_add_div _ _ hd₁.ne' hd'.ne',div_le_div_iff₀ hd'' (mul_pos hd₁ hd')]
  linarith only [mul_nonneg hd₁.le (sub_nonneg.mpr h),
    mul_nonneg hx.1 (mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr hu.2))
      (sub_nonneg.mpr hv.2))]

variable {A : DMC Bool Y} {B : DMC Bool Z} {V : DMC Bool T}
    {L M : Law} {a u v : ℝ}

theorem virtual_ln (ha : a ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (h : v ≤ a + (1-a)*u)
    (hV : Rep V L) (hB : Rep B M)
    (hk : ∀ q, L.K q = a/(1-bias q) + (1-a)*u/(1-u*bias q))
    (hm : ∀ q, M.K q = v/(1-v*bias q)) : LN V B := by
  apply ln_of_K hV hB
  intro q hq
  rw [hk,hm]
  exact curvature ha hu hv h ⟨sq_nonneg _,by unfold bias; nlinarith [hq.1,hq.2]⟩

/-- A positive contribution from an output with full support cannot
increase the sharp uniform scaling relative to the noiseless input. -/
theorem virtual_scale (ha : a ∈ Ico (0:ℝ) 1)
    (he : ∀ P, V.mutualInfo P = a*A.mutualInfo P+(1-a)*B.mutualInfo P)
    (hB : ∀ i z, 0 < B.trans i z)
    (hA : ∃ y, A.trans false y = 0 ∧ A.trans true y ≠ 0)
    (k : ℝ) : (∀ P, k*A.mutualInfo P ≤ V.mutualInfo P) ↔ k ≤ a := by
  constructor
  · intro h
    by_contra! hn
    have hg : ∀ P, (k-a)/(1-a)*A.mutualInfo P ≤ B.mutualInfo P := by
      intro P
      rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr ha.2)]
      linarith only [h P,he P]
    have hu := (Ratio.necessary A B (div_pos (sub_pos.mpr hn) (sub_pos.mpr ha.2)) hg).2
    obtain ⟨y,hy,hz⟩ := hA
    exact hz (hu false true (fun z e => False.elim ((hB _ z).ne' e)) y hy)
  intro h P
  rw [he]
  exact (mul_le_mul_of_nonneg_right h (Known.dmc_mutualInfo_nonneg _ _)).trans
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha.2.le)
      (Known.dmc_mutualInfo_nonneg _ _)))

end Numeric

open Lean in
run_cmd do
  for n in #[``Numeric.virtual_ln, ``Numeric.virtual_scale] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
end
