module
public import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FunProp

/-! A positive scalar root for arbitrary steep batch arrivals and nontrivial
Bernoulli service. The pgf secant has a continuous extension to one. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.ArrivalLaw

open Set Filter Topology

variable (B : ArrivalLaw)

def slopeTerm (n : ℕ) (x : ℝ) := B.pmf n * ∑ j ∈ Finset.range n, x^j

def slope (x : ℝ) := ∑' n, B.slopeTerm n x

lemma slopeTerm_mono {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) (n : ℕ) :
    B.slopeTerm n x ≤ B.slopeTerm n y := by
  apply mul_le_mul_of_nonneg_left _ (B.pmf_nonneg n)
  exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (zero_le_one.trans hx) h j

lemma slopeTerm_bound {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    ‖B.slopeTerm n x‖ ≤ n * B.pmf n * x^(n-1) := by
  have hp := B.pmf_nonneg n
  have hx' := zero_lt_one.trans_le hx
  unfold slopeTerm
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ B.pmf n * ∑ _j ∈ Finset.range n, x^(n-1) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
        pow_le_pow_right₀ hx (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))) hp
    _ = _ := by simp; ring

lemma slope_summable {x : ℝ} (hx : 1 ≤ x) (hr : ↑x < B.radius) :
    Summable (fun n => B.slopeTerm n x) :=
  (B.summable_mgfDeriv x (zero_le_one.trans hx) hr).of_norm_bounded (B.slopeTerm_bound hx)

lemma slope_continuous {z : ℝ} (hz : 1 ≤ z) (hr : ↑z < B.radius) :
    ContinuousOn B.slope (Icc 1 z) := by
  apply continuousOn_tsum (f := B.slopeTerm)
    (fun n => by unfold slopeTerm; fun_prop)
    (B.summable_mgfDeriv z (zero_le_one.trans hz) hr)
  rintro n x ⟨hx,hxz⟩
  have hp := B.pmf_nonneg n
  exact (B.slopeTerm_bound hx n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hx) hxz _) (by positivity))

lemma slope_one : B.slope 1 = B.mean := by
  simp [slope,slopeTerm,mul_comm _ (_ : ℝ),← B.mean_eq]

lemma slope_mono {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) (hr : ↑y < B.radius) :
    B.slope x ≤ B.slope y :=
  Summable.tsum_le_tsum (B.slopeTerm_mono hx h)
    (B.slope_summable hx ((WithTop.coe_le_coe.mpr h).trans_lt hr))
    (B.slope_summable (hx.trans h) hr)

lemma slope_mul {x : ℝ} (hx : 1 ≤ x) (hr : ↑x < B.radius) :
    B.slope x * (x-1) = B.mgf x - 1 := by
  have hs : Summable B.pmf := by simpa using B.summable_mgf 1 zero_le_one B.one_lt_radius
  have ht := B.summable_mgf x (zero_le_one.trans hx) hr
  rw [slope,← tsum_mul_right,mgf]
  convert (ht.tsum_sub hs) using 1
  · apply tsum_congr
    intro n
    rw [slopeTerm, mul_assoc, geom_sum_mul, mul_sub, mul_one]
  · rw [B.pmf_tsum_one]

lemma steep_large (hs : B.IsSteep) (c : ℝ) :
    ∃ y : ℝ, 1 < y ∧ ↑y < B.radius ∧ c < B.mgf y := by
  unfold IsSteep at hs
  cases h : B.radius with
  | top =>
    rw [h] at hs
    change Tendsto B.mgf atTop atTop at hs
    obtain ⟨y,hy,ht⟩ := ((eventually_gt_atTop 1).and (hs.eventually (eventually_gt_atTop c))).exists
    exact ⟨y,hy,WithTop.coe_lt_top _,ht⟩
  | coe r =>
    rw [h] at hs
    change Tendsto B.mgf (𝓝[<] r) atTop at hs
    have hr := B.one_lt_radius
    rw [h,WithTop.coe_lt_coe] at hr
    have hl : ∀ᶠ y in 𝓝[<] r, 1 < y := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)
    have hu : ∀ᶠ y in 𝓝[<] r, y < r := self_mem_nhdsWithin
    obtain ⟨y,hy,hy',ht⟩ := (hl.and (hu.and (hs.eventually (eventually_gt_atTop c)))).exists
    exact ⟨y,hy,WithTop.coe_lt_coe.mpr hy',ht⟩

def score (c x : ℝ) := B.slope x * (x*(1-c)+c)

lemma score_strict {x y c : ℝ} (hc : c < 1) (hx : 1 ≤ x) (h : x < y) (hr : ↑y < B.radius) :
    B.score c x < B.score c y := by
  have hm := B.slope_mono hx h.le hr
  have hp := B.slope_mono le_rfl hx ((WithTop.coe_le_coe.mpr h.le).trans_lt hr)
  rw [B.slope_one] at hp
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hm
    (show 0 ≤ y*(1-c)+c by nlinarith))
  exact mul_lt_mul_of_pos_left (by nlinarith) (B.mean_pos.trans_le hp)

lemma score_identity {x : ℝ} (c : ℝ) (hx : 1 < x) (hr : ↑x < B.radius) :
    (B.score c x - c)*(x-1) = (B.mgf x*(1-c*(1-x⁻¹))-1)*x := by
  have hp := zero_lt_one.trans hx
  have he := B.slope_mul hx.le hr
  rw [show B.mgf x = B.slope x*(x-1)+1 by linarith,score]
  field_simp; ring

theorem service_root (hs : B.IsSteep) {c : ℝ} (hl : B.mean < c) (hc : c < 1) :
    ∃ r : ℝ, 1 < r ∧ ↑r < B.radius ∧ B.mgf r*(1-c*(1-r⁻¹)) = 1 ∧
      ∀ x : ℝ, 1 < x → ↑x < B.radius →
        (B.mgf x*(1-c*(1-x⁻¹)) < 1 ↔ x < r) ∧
        (1 < B.mgf x*(1-c*(1-x⁻¹)) ↔ r < x) := by
  have hp := B.mean_pos.trans hl
  obtain ⟨z,hz,hr,ht⟩ := B.steep_large hs (1/(1-c))
  rw [div_lt_iff₀ (sub_pos.mpr hc)] at ht
  have hz' := zero_lt_one.trans hz
  have hg : c < B.score c z := by
    have h : 1 < B.mgf z*(1-c*(1-z⁻¹)) := by
      have := mul_pos (B.mgf_pos hz' hr) (mul_pos hp (inv_pos.mpr hz'))
      linarith
    have := (B.score_identity c hz hr).symm ▸ mul_pos (sub_pos.mpr h) hz'
    exact sub_pos.mp (pos_of_mul_pos_left this (sub_nonneg.mpr hz.le))
  have h1 : B.score c 1 < c := by simpa [score,slope_one] using hl
  have hcon : ContinuousOn (B.score c) (Icc 1 z) :=
    (B.slope_continuous hz.le hr).mul (by fun_prop)
  obtain ⟨r,⟨hr1,hrz⟩,he⟩ := intermediate_value_Icc hz.le hcon
    (show c ∈ Icc (B.score c 1) (B.score c z) from ⟨h1.le,hg.le⟩)
  have hr' : ↑r < B.radius := (WithTop.coe_le_coe.mpr hrz).trans_lt hr
  have hr1' : 1 < r := hr1.lt_of_ne (by intro e; rw [← e] at he; exact h1.ne he)
  have heq := B.score_identity c hr1' hr'
  rw [he,sub_self,zero_mul] at heq
  refine ⟨r,hr1',hr',sub_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_right
    (zero_lt_one.trans hr1').ne'),?_⟩
  intro x hx hx'
  have hid := B.score_identity c hx hx'
  have hxp := zero_lt_one.trans hx
  have hxd := sub_pos.mpr hx
  rcases lt_trichotomy x r with h|h|h
  · have hu := B.score_strict hc hx.le h hr'
    rw [he] at hu
    have hn := mul_neg_of_neg_of_pos (sub_neg.mpr hu) hxd
    rw [hid] at hn
    have := sub_neg.mp (neg_of_mul_neg_left hn hxp.le)
    exact ⟨iff_of_true this h,iff_of_false this.not_gt h.not_gt⟩
  · subst x
    rw [he,sub_self,zero_mul] at hid
    have := sub_eq_zero.mp ((mul_eq_zero.mp hid.symm).resolve_right hxp.ne')
    simp [this]
  · have hu := B.score_strict hc hr1'.le h hx'
    rw [he] at hu
    have hn := mul_pos (sub_pos.mpr hu) hxd
    rw [hid] at hn
    have := sub_pos.mp (pos_of_mul_pos_left hn hxp.le)
    exact ⟨iff_of_false this.not_gt h.not_gt,iff_of_true this h⟩

/-- Positive probability of a batch of at least two packets. -/
def batch : Prop := ∃ k : ℕ, 2 ≤ k ∧ 0 < B.pmf k

lemma score_one_strict (hb : B.batch) {x y : ℝ} (hx : 1 ≤ x) (h : x < y) (hr : ↑y < B.radius) :
    B.score 1 x < B.score 1 y := by
  obtain ⟨k,hk,hp⟩ := hb
  simp only [score,sub_self,mul_zero,zero_add,mul_one]
  apply Summable.tsum_lt_tsum (B.slopeTerm_mono hx h.le) (i := k) _
    (B.slope_summable hx ((WithTop.coe_le_coe.mpr h.le).trans_lt hr))
    (B.slope_summable (hx.trans h.le) hr)
  apply mul_lt_mul_of_pos_left _ hp
  apply Finset.sum_lt_sum (fun j _ => pow_le_pow_left₀ (zero_le_one.trans hx) h.le _)
  exact ⟨1,Finset.mem_range.mpr hk,by simpa using h⟩

theorem service_root_one (hs : B.IsSteep) (hl : B.mean < 1) (hb : B.batch) :
    ∃ r : ℝ, 1 < r ∧ ↑r < B.radius ∧ B.mgf r*(1-1*(1-r⁻¹)) = 1 := by
  obtain ⟨z,hz,hr,ht⟩ : ∃ z : ℝ, 1 < z ∧ ↑z < B.radius ∧ z < B.mgf z := by
    cases h : B.radius with
    | coe r =>
      obtain ⟨z,hz,hr,ht⟩ := B.steep_large hs r
      rw [h,WithTop.coe_lt_coe] at hr
      exact ⟨z,hz,WithTop.coe_lt_coe.mpr hr,hr.trans ht⟩
    | top =>
      obtain ⟨k,hk,hp⟩ := hb
      obtain ⟨z,hz⟩ := exists_gt (max 1 (1/B.pmf k))
      have hz' := (le_max_left _ _).trans_lt hz
      have ht := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hz)
      have hzp := zero_lt_one.trans hz'
      have hr : ↑z < B.radius := h.symm ▸ WithTop.coe_lt_top z
      have hu := (B.summable_mgf z hzp.le hr).le_tsum k
        (fun j _ => mul_nonneg (B.pmf_nonneg j) (pow_nonneg hzp.le j))
      refine ⟨z,hz',WithTop.coe_lt_top _,?_⟩
      refine lt_of_lt_of_le ?_ hu
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz'.le hk) hp.le)
      linarith [mul_lt_mul_of_pos_right ht hzp]
  have h1 : B.score 1 1 < 1 := by simpa [score,slope_one] using hl
  have hg : 1 < B.score 1 z := by
    simp only [score,sub_self,mul_zero,zero_add,mul_one]
    have he := B.slope_mul hz.le hr
    exact lt_of_mul_lt_mul_right (by linarith : 1*(z-1) < B.slope z*(z-1)) (sub_nonneg.mpr hz.le)
  have hcon : ContinuousOn (B.score 1) (Icc 1 z) :=
    (B.slope_continuous hz.le hr).mul (by fun_prop)
  obtain ⟨r,⟨hr1,hrz⟩,he⟩ := intermediate_value_Icc hz.le hcon
    (show (1:ℝ) ∈ Icc (B.score 1 1) (B.score 1 z) from ⟨h1.le,hg.le⟩)
  have hr' : ↑r < B.radius := (WithTop.coe_le_coe.mpr hrz).trans_lt hr
  have hr1' : 1 < r := hr1.lt_of_ne (by intro e; rw [← e] at he; exact h1.ne he)
  have heq := B.score_identity 1 hr1' hr'
  rw [he,sub_self,zero_mul] at heq
  exact ⟨r,hr1',hr',sub_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_right
    (zero_lt_one.trans hr1').ne')⟩

lemma score_strict_cases {c x y : ℝ} (hc : c ≤ 1) (hb : c < 1 ∨ B.batch)
    (hx : 1 ≤ x) (h : x < y) (hr : ↑y < B.radius) : B.score c x < B.score c y := by
  rcases hc.lt_or_eq with h'|rfl
  · exact B.score_strict h' hx h hr
  · exact B.score_one_strict (hb.resolve_left (lt_irrefl _)) hx h hr

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.ArrivalLaw
