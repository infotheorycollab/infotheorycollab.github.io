import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.CubicReflection

/-! Tests on opposite sides of zero eliminate a linear coefficient and, when the quadratic coefficient vanishes, the cubic coefficient. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular

variable {n : ℕ}

open Filter
open scoped Topology

structure OddTests (a b c : ℝ) : Prop where
  scales : ∃ K : ℝ, ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, 0 < R n ∧
      -K*(R n)^16 ≤ cubicEval 0 a b c ((R n)^5) ∧
      -K*(R n)^16 ≤ cubicEval 0 a b c (-((R n)^5))

theorem OddTests.vanish {a b c : ℝ} (h : OddTests a b c) :
    a = 0 ∧ 0 ≤ b ∧ (b = 0 → c = 0) := by
  obtain ⟨K,R,ht,he⟩ := h.scales
  have h0 : Tendsto (fun n => K*(R n)^11 + b*(R n)^5) atTop (𝓝 0) := by
    simpa using ((ht.pow 11).const_mul K).add ((ht.pow 5).const_mul b)
  have ha : Tendsto (fun n => |a + c*(R n)^10|) atTop (𝓝 |a|) := by
    simpa using (((ht.pow 10).const_mul c).const_add a).abs
  have hx : |a| ≤ 0 := by
    refine le_of_tendsto_of_tendsto ha h0 ?_
    filter_upwards [he] with n hn
    obtain ⟨hp,hu,hv⟩ := hn
    unfold cubicEval at hu hv
    exact abs_le.mpr ⟨(mul_le_mul_iff_of_pos_right (pow_pos hp 5)).mp (by linarith),
      (mul_le_mul_iff_of_pos_right (pow_pos hp 5)).mp (by linarith)⟩
  have hz := abs_nonpos_iff.mp hx
  subst a
  have hb : Tendsto (fun n => K*(R n)^6 + b) atTop (𝓝 b) := by
    simpa using ((ht.pow 6).const_mul K).add_const b
  have hc : Tendsto (fun n => |c| * (R n)^5) atTop (𝓝 0) := by
    simpa using (ht.pow 5).const_mul |c|
  have hh : 0 ≤ b := by
    refine le_of_tendsto_of_tendsto hc hb ?_
    filter_upwards [he] with n hn
    obtain ⟨hp,hu,hv⟩ := hn
    unfold cubicEval at hu hv
    rw [← abs_of_pos (pow_pos hp 5),← abs_mul]
    exact abs_le.mpr ⟨(mul_le_mul_iff_of_pos_right (pow_pos hp 10)).mp (by linarith),
      (mul_le_mul_iff_of_pos_right (pow_pos hp 10)).mp (by linarith)⟩
  refine ⟨rfl,hh,fun hb' => ?_⟩
  subst b
  have hu : Tendsto (fun n => K*R n) atTop (𝓝 0) := by simpa using ht.const_mul K
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=|c|)) hu ?_
  filter_upwards [he] with n hn
  obtain ⟨hp,hx,hy⟩ := hn
  unfold cubicEval at hx hy
  exact abs_le.mpr ⟨(mul_le_mul_iff_of_pos_right (pow_pos hp 15)).mp (by linarith),
    (mul_le_mul_iff_of_pos_right (pow_pos hp 15)).mp (by linarith)⟩

open Lean in
run_cmd do
  for nm in #[``OddTests.vanish] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
