import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ConvexityAndSync
import Lean.Util.CollectAxioms

/-! Closing the strict independent-service region at all boundary rates. -/

open Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- The rates with strict autonomous-load and user-zero service slack. -/
def channelIStrictRates (q eps : ℝ) : Set (Fin 3 → ℝ) :=
  {lam | (∀ i, 0 ≤ lam i) ∧ lam 1 < q ∧ lam 2 < q ∧
    lam 0 < eps + (1 - eps) * (1 - lam 1 / q) * (1 - lam 2 / q)}

theorem channel_i_strict_coordinates_lt_one {q eps : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hε : eps ≤ 1) {lam : Fin 3 → ℝ} (hl : lam ∈ channelIStrictRates q eps) :
    ∀ i, lam i < 1 := by
  have hleft (j : Fin 3) (hj : lam j ≤ q) : 1 - lam j / q ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hq).mpr hj), sub_le_self 1 (div_nonneg (hl.1 j) hq.le)⟩
  have h₂ := hleft 1 hl.2.1.le
  have h₃ := hleft 2 hl.2.2.1.le
  have hb : (1 - eps) * (1 - lam 1 / q) * (1 - lam 2 / q) ≤ 1 - eps :=
    (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hε) h₂.1) h₃.2).trans
      (mul_le_of_le_one_right (sub_nonneg.mpr hε) h₂.2)
  intro i
  fin_cases i
  · exact hl.2.2.2.trans_le (by linarith)
  · exact hl.2.1.trans_le hq₁
  · exact hl.2.2.1.trans_le hq₁

theorem channel_i_region_closed (q eps : ℝ) : IsClosed (channelIStabSet q eps) := by
  have h₀ : IsClosed {lam : Fin 3 → ℝ | ∀ i, 0 ≤ lam i} := by
    rw [show {lam : Fin 3 → ℝ | ∀ i, 0 ≤ lam i} =
      ⋂ i : Fin 3, {lam : Fin 3 → ℝ | 0 ≤ lam i} by ext lam; simp]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h₁ : IsClosed {lam : Fin 3 → ℝ | lam 1 ≤ q} :=
    isClosed_le (continuous_apply 1) continuous_const
  have h₂ : IsClosed {lam : Fin 3 → ℝ | lam 2 ≤ q} :=
    isClosed_le (continuous_apply 2) continuous_const
  have h₃ : IsClosed {lam : Fin 3 → ℝ |
      lam 0 ≤ eps + (1 - eps) * (1 - lam 1 / q) * (1 - lam 2 / q)} :=
    isClosed_le (continuous_apply 0) (by fun_prop)
  exact h₀.inter (h₁.inter (h₂.inter h₃))

/-- Strict slack has the full closed region as its closure, even when
the boundary service is zero. -/
theorem channel_i_closure_strict {q eps : ℝ} (hq : 0 < q) (he₀ : 0 ≤ eps) (he₁ : eps < 1) :
    closure (channelIStrictRates q eps) = channelIStabSet q eps := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ h => ⟨h.1, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩)
      (channel_i_region_closed q eps)
  · intro lam hlam
    let c := fun t : ℕ => 1 - (1 : ℝ) / ((t : ℝ) + 2)
    let x := fun t : ℕ => fun i : Fin 3 => c t * lam i
    have hc (n : ℕ) : 0 ≤ c n ∧ c n < 1 := by
      have hn : 1 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨sub_nonneg.mpr ((div_lt_one (by positivity : 0 < (n : ℝ) + 2)).mpr hn).le,
        sub_lt_self 1 (by positivity)⟩
    have ht : Tendsto c atTop (𝓝 1) := by
      have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have htwo : (1 : ℝ) + 1 = 2 := by norm_num
      simpa [c, Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc, htwo] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub hh
    have hx : Tendsto x atTop (𝓝 lam) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      simpa only [x, one_mul] using ht.mul (tendsto_const_nhds (x := lam i))
    refine mem_closure_of_tendsto hx (Eventually.of_forall fun n => ?_)
    have hnn (i : Fin 3) : 0 ≤ x n i := mul_nonneg (hc n).1 (hlam.1 i)
    have hle (i : Fin 3) : x n i ≤ lam i := by
      have h := mul_le_mul_of_nonneg_right (hc n).2.le (hlam.1 i)
      simpa only [x, one_mul] using h
    have hlo₁ : x n 1 < q :=
      (mul_le_mul_of_nonneg_left hlam.2.1 (hc n).1).trans_lt
        (by simpa only [one_mul] using mul_lt_mul_of_pos_right (hc n).2 hq)
    have hlo₂ : x n 2 < q :=
      (mul_le_mul_of_nonneg_left hlam.2.2.1 (hc n).1).trans_lt
        (by simpa only [one_mul] using mul_lt_mul_of_pos_right (hc n).2 hq)
    have hmono : eps + (1 - eps) * (1 - lam 1 / q) * (1 - lam 2 / q) ≤
        eps + (1 - eps) * (1 - x n 1 / q) * (1 - x n 2 / q) := by
      apply add_le_add le_rfl
      rw [mul_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr he₁.le)
      exact mul_le_mul (sub_le_sub_left (div_le_div_of_nonneg_right (hle 1) hq.le) 1)
        (sub_le_sub_left (div_le_div_of_nonneg_right (hle 2) hq.le) 1)
        (sub_nonneg.mpr ((div_le_one hq).mpr hlam.2.2.1))
        (sub_nonneg.mpr ((div_le_one hq).mpr hlo₁.le))
    refine ⟨hnn, hlo₁, hlo₂, ?_⟩
    by_cases hzero : lam 0 = 0
    · have h₁ := sub_pos.mpr ((div_lt_one hq).mpr hlo₁)
      have h₂ := sub_pos.mpr ((div_lt_one hq).mpr hlo₂)
      simpa only [x, hzero, mul_zero] using
        add_pos_of_nonneg_of_pos he₀ (mul_pos (mul_pos (sub_pos.mpr he₁) h₁) h₂)
    · have hpos : 0 < lam 0 := lt_of_le_of_ne (hlam.1 0) (Ne.symm hzero)
      have hlt : x n 0 < lam 0 := by
        simpa only [x, one_mul] using mul_lt_mul_of_pos_right (hc n).2 hpos
      exact hlt.trans_le (hlam.2.2.2.trans hmono)

/-- Positive ordinary loads are dense in the strict channel region, so
the recurrence argument for interior loads also reaches the axes. -/
theorem channel_i_strict_closure_positive (q eps : ℝ) :
    channelIStrictRates q eps ⊆ closure
      {lam ∈ channelIStrictRates q eps | 0 < lam 1 ∧ 0 < lam 2} := by
  intro lam h
  let a (n : ℕ) := (1 : ℝ) / ((n : ℝ) + 1)
  let x (n : ℕ) (i : Fin 3) := lam i + if i = 0 then 0 else a n
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hxn : Tendsto x atTop (𝓝 lam) := by
    rw [tendsto_pi_nhds]
    intro i
    by_cases hi : i = 0
    · simp [x, hi]
    · simpa [x, hi] using (tendsto_const_nhds (x := lam i)).add ha
  have hx₂ := (continuous_apply 1).continuousAt.tendsto.comp hxn
  have hx₃ := (continuous_apply 2).continuousAt.tendsto.comp hxn
  have hslack : Continuous (fun z : Fin 3 → ℝ =>
      eps + (1 - eps) * (1 - z 1 / q) * (1 - z 2 / q) - z 0) := by fun_prop
  have hgap := hslack.continuousAt.tendsto.comp hxn
  refine isClosed_closure.mem_of_tendsto hxn ?_
  filter_upwards [hx₂.eventually (Iio_mem_nhds h.2.1),
    hx₃.eventually (Iio_mem_nhds h.2.2.1),
    hgap.eventually (Ioi_mem_nhds (sub_pos.mpr h.2.2.2))] with n hn₂ hn₃ hn
  have hn₀ : 0 < a n := by dsimp [a]; positivity
  apply subset_closure
  refine ⟨⟨fun i => ?_, hn₂, hn₃, sub_pos.mp hn⟩, ?_, ?_⟩
  · exact add_nonneg (h.1 i) (by split <;> positivity)
  · simpa [x] using add_pos_of_nonneg_of_pos (h.1 1) hn₀
  · simpa [x] using add_pos_of_nonneg_of_pos (h.1 2) hn₀

/-- A strict persistent inner bound and a uniform fixed-control converse
identify both stability regions with the independent-service region. -/
theorem channel_i_region_from_bounds {q eps : ℝ} (hq : 0 < q) (he₀ : 0 ≤ eps) (he₁ : eps < 1)
    (S : (Fin 3 → ℝ) → Set (Fin 3 → ℝ))
    (hclosed : IsClosed (S (fun _ => 1)))
    (hinner : channelIStrictRates q eps ⊆ S (fun _ => 1))
    (houter : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → S p ⊆ channelIStabSet q eps) :
    S (fun _ => 1) = channelIStabSet q eps ∧
      closure (⋃ p ∈ {p : Fin 3 → ℝ | ∀ i, p i ∈ Icc (0 : ℝ) 1}, S p) = channelIStabSet q eps := by
  have h₁ : ∀ i : Fin 3, (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by intro i; exact right_mem_Icc.mpr zero_le_one
  have hfix : S (fun _ => 1) = channelIStabSet q eps := by
    apply Subset.antisymm (houter _ h₁)
    rw [← channel_i_closure_strict hq he₀ he₁]
    exact closure_minimal hinner hclosed
  refine ⟨hfix, Subset.antisymm ?_ ?_⟩
  · refine closure_minimal (iUnion₂_subset fun p hp => houter p hp) (channel_i_region_closed q eps)
  · rw [← hfix]
    intro x hx
    exact subset_closure (mem_iUnion₂.mpr ⟨fun _ => 1, h₁, hx⟩)

open Lean Elab Command in
run_cmd do
  for n in [``channel_i_strict_coordinates_lt_one, ``channel_i_region_closed, ``channel_i_closure_strict,
      ``channel_i_strict_closure_positive, ``channel_i_region_from_bounds] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
