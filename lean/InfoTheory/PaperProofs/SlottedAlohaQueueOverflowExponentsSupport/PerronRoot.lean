import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.TiltedBox

/-! A direct Perron root argument. Strict row variation gives uniqueness by
the same power inequality that provides the stationary upper bound. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Box.Killed
open Set Real Filter Topology Finset Function
variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] {x y b r : ℝ}
variable (K : Killed ι Ω) {v : ι → ℝ}
def ratio (x : ℝ) (v : ι → ℝ) (i : ι) (o : Ω) :=
  x^(K.inc i o)*ext v (K.next i o)/v i
def loops := ∀ i, ∃ o, 0 < K.p i o ∧ K.next i o = some i ∧ K.inc i o = -1
def exit := ∃ i o, 0 < K.p i o ∧ K.next i o = none

lemma self (h : K.loops) (i : ι) : K.edge i i := by
  obtain ⟨o,ho,he,_⟩ := h i
  exact ⟨o,ho,he⟩

lemma unit : K.FiniteAt 1 := fun i => by simpa using (K.total i).summable

lemma left (h : K.exit) : K.T 1 1 ≤ 1 ∧ ∃ i, K.T 1 1 i < 1 := by
  have hl (i : ι) (o : Ω) : K.p i o*1^(K.inc i o)*ext 1 (K.next i o) ≤ K.p i o := by
    cases K.next i o <;> simp [ext,K.nn]
  refine ⟨fun i => hasSum_le (hl i) (K.sum one_pos K.unit 1 i) (K.total i),?_⟩
  obtain ⟨i,o,ho,he⟩ := h
  refine ⟨i,?_⟩
  exact ((K.sum one_pos K.unit 1 i).summable.tsum_lt_tsum (hl i) (i:=o)
    (by simp [he,ext,ho]) (K.total i).summable).trans_eq (K.total i).tsum_eq

lemma ratio_nn (hx : 0 < x) (hv : Pos v) (i : ι) (o : Ω) : 0 ≤ K.ratio x v i o := by
  refine div_nonneg (mul_nonneg (zpow_pos hx _).le ?_) (hv _).le
  cases K.next i o with
  | none => exact le_rfl
  | some j => exact (hv j).le

lemma variation (hx : 1 < x) (hv : Pos v) (hl : K.loops) (i : ι) :
    ∃ o, 0 < K.p i o ∧ K.ratio x v i o ≠ 1 := by
  obtain ⟨o,ho,he,hz⟩ := hl i
  refine ⟨o,ho,?_⟩
  rw [ratio,he,hz,zpow_neg_one]
  change x⁻¹*v i/v i ≠ 1
  rw [mul_div_cancel_right₀ _ (hv _).ne']
  exact (inv_lt_one_of_one_lt₀ hx).ne

lemma ratio_sum (hx : 0 < x) (hf : K.FiniteAt x) (v : ι → ℝ) (i : ι) :
    HasSum (fun o => K.p i o*K.ratio x v i o) (K.T x v i/v i) := by
  convert (K.sum hx hf v i).div_const (v i) using 1
  funext o
  unfold ratio;ring

lemma ratio_power (hx : 0 < x) (hv : Pos v) (hr : 1 < r) (i : ι) (o : Ω) :
    (K.ratio x v i o)^r = K.ratio (x^r) (fun j => (v j)^r) i o := by
  have ha : 0 ≤ ext v (K.next i o) := by
    cases K.next i o with
    | none => exact le_rfl
    | some j => exact (hv j).le
  have he : (ext v (K.next i o))^r = ext (fun j => (v j)^r) (K.next i o) := by
    cases K.next i o <;> simp [ext,zero_rpow (one_pos.trans hr).ne']
  rw [ratio,div_rpow (mul_nonneg (zpow_pos hx _).le ha) (hv _).le,
    mul_rpow (zpow_pos hx _).le ha,he,← rpow_intCast_mul hx.le,mul_comm (_:ℝ) r,
    rpow_mul_intCast hx.le,ratio]

lemma sub_strict (hx : 1 < x) (hf : K.FiniteAt x) (hy : x < y) (hf' : K.FiniteAt y)
    (hv : Pos v) (hh : v ≤ K.T x v) (hl : K.loops) :
    ∃ w, Pos w ∧ Strict w (K.T y w) := by
  let t := log y / log x
  have hx' := one_pos.trans hx
  have hy' := hx'.trans hy
  have ht : 1 < t := (one_lt_div (log_pos hx)).mpr (log_lt_log hx' hy)
  have he : x^t = y := by
    rw [rpow_def_of_pos hx',show log x * t = log y by unfold t;field_simp [(log_pos hx).ne'],
      exp_log hy']
  let w := fun i => (v i)^t
  have hw (i) : 0 < w i := rpow_pos_of_pos (hv _) _
  refine ⟨w,hw,fun i => ?_⟩
  obtain ⟨F,hF⟩ := Drift.power_strict (K.nn i) (K.total i) (K.ratio_nn hx' hv i)
    ⟨_,(one_le_div (hv i)).mpr (hh i),K.ratio_sum hx' hf v i⟩ (K.variation hx hv hl i) ht
  simp only [K.ratio_power hx' hv ht,he] at hF
  have hu := K.ratio_sum hy' hf' w i
  apply (one_lt_div (hw i)).mp
  refine hF.trans_le ?_
  exact (hu.summable.sum_le_tsum F (fun o _ =>
    mul_nonneg (K.nn i o) (K.ratio_nn hy' hw i o))).trans_eq hu.tsum_eq

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Box.Killed
end
