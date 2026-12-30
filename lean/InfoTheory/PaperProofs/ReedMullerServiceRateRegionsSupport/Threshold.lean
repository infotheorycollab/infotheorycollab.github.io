module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.FlatPrices
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Symmetric uniform and parity certificates

For sufficiency, normalize the origin and top-order constraints, and
bound the intermediate orders by averaging over hyperplanes containing
their coordinate subspace. This avoids a polynomial-division construction.
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {r m : ℕ}
noncomputable section

def volume (r m : ℕ) : ℝ :=
  ∑ l ∈ range (r+1), (2^(r+1) - (2:ℝ)^l) * m.choose l

def uniformRate (r m : ℕ) : ℝ := (2^m + 2^(r+1) - 2) / volume r m

/-- Both numerator and denominator are doubled compared with the
parity-hyperplane cut. -/
def parityRate (r m : ℕ) : ℝ := (2^m + 2^(r+1) - 4) / (volume r m - 1)

theorem sum_degrees (r m : ℕ) (f : ℕ → ℝ) :
    ∑ I : Object r m, f I.val.card = ∑ l ∈ range (r+1), f l * m.choose l := by
  rw [← sum_orders]
  refine sum_congr rfl fun l hl => ?_
  refine (sum_congr rfl (g := fun _ => f l) (fun I hi => by rw [(mem_filter.mp hi).2])).trans ?_
  rw [sum_const,nsmul_eq_mul,orders_card _ (Nat.le_of_lt_succ (mem_range.mp hl)),mul_comm]

theorem volume_min (r m : ℕ) : 2^(r+1) - 1 ≤ volume r m := by
  have h : (2^(r+1) - (2:ℝ)^0) * m.choose 0 ≤ volume r m :=
    single_le_sum (f := fun l => (2^(r+1) - (2:ℝ)^l) * m.choose l)
      (fun l hl => mul_nonneg (pow_step (Nat.le_of_lt_succ (mem_range.mp hl))).le
        (Nat.cast_nonneg _)) (mem_range.mpr (Nat.zero_lt_succ _))
  simpa using h

theorem volume_pos (r m : ℕ) : 0 < volume r m :=
  (pow_step (Nat.zero_le r) |>.trans_le (by simpa only [pow_zero] using volume_min r m))

theorem volume_gt_one (hr : 1 ≤ r) (m : ℕ) : 1 < volume r m := by
  have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 ≤ r+1 by omega)
  norm_num at h
  linarith [volume_min r m]

theorem rate_iff (hr : 1 ≤ r) (m : ℕ) :
    2 ≤ uniformRate r m ↔ uniformRate r m ≤ parityRate r m := by
  unfold uniformRate parityRate
  rw [le_div_iff₀ (volume_pos r m),div_le_div_iff₀ (volume_pos r m)
    (sub_pos.mpr (volume_gt_one hr m))]
  constructor <;> intro h <;> linarith

theorem symmetric_bounds (hr : r < m) (h1 : 1 ≤ r)
    {z : ℝ} (hz : z ∈ Symmetric (monomial r m) (fun _ => 1)) :
    z ≤ uniformRate r m ∧ z ≤ parityRate r m := by
  have he : (∑ I : Object r m, (2^(r+1) - (2:ℝ)^I.val.card) * z) = z * volume r m := by
    rw [← sum_mul,mul_comm,sum_degrees r m (fun l => 2^(r+1) - (2:ℝ)^l)]
    rfl
  have hh := uniform_weighted hr (a := fun _ => z) hz
  have hp := parity_weighted hr h1 (a := fun _ => z) hz
  rw [he] at hh hp
  exact ⟨(le_div_iff₀ (volume_pos _ _)).mpr hh,
    (le_div_iff₀ (sub_pos.mpr (volume_gt_one h1 m))).mpr (by linarith)⟩

theorem gap_lower (hr : r+2 ≤ m) {w : Cube m → ℝ} {p : ℕ → ℝ}
    (hp : Dual (monomial r m) w (fun I => p I.val.card))
    {J : Cube m} (hj : J.card = r+1) :
    (2^m - 2^(r+1)) * p r ≤ 2^r * ((∑ x,w x) - p 0 - w ∅) := by
  obtain ⟨K,hk,hK⟩ := exists_subset_card_eq (show r ≤ J.card by omega)
  have h := top_budget (I := ⟨K,hK.le⟩) hK hk hp
  change (2^m - 2^J.card) * p K.card ≤ _ at h
  rw [hK,hj] at h
  have h0 := hp _ _ (complement_route (by omega) (origin r m) (empty_subset J) hj)
  rw [sum_sdiff_eq_sub (show (origin r m).val.powerset ⊆ J.powerset from
    fun _ h => mem_powerset.mpr ((mem_powerset.mp h).trans (empty_subset J)))] at h0
  simp [origin] at h0
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem partial_cost {N D v W V H X Y b : ℝ}
    (hn : D < N) (hv : 0 < v) (hd : v ≤ D) (hy : Y ≤ X)
    (hb : (N-v) * b ≤ (D-v) * (W-V))
    (hh : (N-D) * (W-H) ≥ (N-2*D)*Y)
    (hp : (2*D-v) * (W-X) ≤ D*V + (D-v)*H) :
    (N-D) * b ≤ (D-v) * (2*X-Y) := by
  have hd0 := hv.trans_le hd
  have h1 : D * (N-D) * (W-V) ≤ (2*D-v) * (N-D) * X - (D-v)*(N-2*D)*Y := by
    linear_combination (N-D)*hp + (D-v)*hh
  have h2 : (2*D-v) * (N-D) * X - (D-v)*(N-2*D)*Y ≤ D * (N-v) * (2*X-Y) := by
    linear_combination (v * (N-D) + 2*D*(D-v)) * hy
  apply le_of_mul_le_mul_left _ (show 0 < D * (N-v) from mul_pos
    (hv.trans_le hd) (sub_pos.mpr (hd.trans_lt hn)))
  linear_combination D*(N-D)*hb + (D-v)*(h1.trans h2)

theorem intermediate_budget (hr : r+2 ≤ m) {w : Cube m → ℝ} {p : ℕ → ℝ}
    (hp : Dual (monomial r m) w (fun I => p I.val.card))
    {l : ℕ} (hl : l < r) :
    let X := (∑ x,w x) - p 0 - w ∅
    let Y := (2^m - 2^(r+1)) * p r / 2^r
    (2^m - 2^(r+1)) * p l ≤ (2^(r+1)-2^l)*(2*X-Y) := by
  obtain ⟨I,_,hi⟩ := exists_subset_card_eq (show l ≤ (univ : Cube m).card by
    rw [card_univ,Fintype.card_fin];omega)
  obtain ⟨J,hij,_,hj⟩ := exists_subsuperset_card_eq (subset_univ I)
    (show I.card ≤ r+2 by omega) (by rw [card_univ,Fintype.card_fin];omega)
  obtain ⟨K,hkj,hk⟩ := exists_subset_card_eq (show r ≤ J.card by omega)
  obtain ⟨L,_,hl'⟩ := exists_subset_card_eq (show r+1 ≤ (univ : Cube m).card by
    rw [card_univ,Fintype.card_fin];omega)
  have htop := top_budget (I := ⟨K,hk.le⟩) hk hkj hp
  have hmid := outside_budget (I := ⟨I,by omega⟩) (by omega) (by exact hi.trans_lt hl) hp
  have hplane := plane_budget hr hj I hij hp
  simp only [origin,card_empty,hi,hk,hj] at htop hmid hplane
  have hq : (0:ℝ) < 2^r := by positivity
  dsimp only
  refine partial_cost (W := ∑ x,w x) (H := ∑ x ∈ J.powerset,w x)
    (V := ∑ x ∈ I.powerset,w x)
    (pow_lt_pow_right₀ (by norm_num) (by omega)) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega)) ?_ hmid ?_ ?_
  · rw [div_le_iff₀ hq,mul_comm _ (2^r)]
    exact gap_lower hr hp hl'
  · rw [ge_iff_le,← mul_div_assoc,div_le_iff₀ hq]
    rw [pow_succ _ (r+1)] at htop
    have hn : (2:ℝ)^(r+1) ≤ 2^m := pow_le_pow_right₀ (by norm_num) (by omega)
    linear_combination (2^m - (2:ℝ)^(r+1))*htop
  · linarith

theorem choose_buildup (hm : 4*r ≤ m) :
    2 * (∑ i ∈ range r,m.choose i) ≤ m.choose r := by
  have h (i : ℕ) (hi : i ∈ range r) : 3*m.choose i ≤ m.choose (i+1) := by
    have h := mem_range.mp hi
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
    rw [Nat.choose_succ_right_eq,mul_comm 3,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hs := sum_le_sum h
  rw [← mul_sum] at hs
  have he := sum_range_succ' (fun i => m.choose i) r
  rw [sum_range_succ] at he
  omega

theorem split_orders (hr : 0 < r) (f : ℕ → ℝ) :
    ∑ l ∈ range (r+1),f l = f 0 + (∑ l ∈ (range r).erase 0,f l) + f r := by
  rw [sum_range_succ,add_comm (f 0),sum_erase_add _ _ (mem_range.mpr hr)]

theorem mid_mass (hm : 4*r ≤ m) :
    ∑ l ∈ (range r).erase 0, (2^(r+1) - (2:ℝ)^l) * m.choose l ≤ 2^r * m.choose r := by
  have h : 2 * (∑ i ∈ (range r).erase 0,(m.choose i : ℝ)) ≤ m.choose r := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (sum_le_sum_of_subset
      (f := fun i => m.choose i) (erase_subset 0 (range r)))).trans (choose_buildup hm)
  rw [pow_succ]
  refine le_trans (sum_le_sum (fun l _ => mul_le_mul_of_nonneg_right
    (sub_le_self _ (show (0:ℝ) ≤ 2^l by positivity)) (Nat.cast_nonneg _))) ?_
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem all_order_cost (hm : 4*r ≤ m) (hr : r+2 ≤ m) (hr0 : 0 < r)
    {w : Cube m → ℝ} {p : ℕ → ℝ} (hp : Dual (monomial r m) w (fun I => p I.val.card)) :
    let X := (∑ x,w x) - p 0 - w ∅
    (2^m - 2^(r+1)) * ((∑ l ∈ range (r+1),p l * m.choose l) - p 0) ≤
      (volume r m - (2^(r+1)-1)) * X := by
  let X := (∑ x,w x) - p 0 - w ∅
  let Y := (2^m - 2^(r+1)) * p r / 2^r
  let M := ∑ l ∈ (range r).erase 0, (2^(r+1) - (2:ℝ)^l) * m.choose l
  have htop : Y ≤ X := by
    obtain ⟨J,_,hj⟩ := exists_subset_card_eq (show r+1 ≤ (univ : Cube m).card by
      rw [card_univ,Fintype.card_fin];omega)
    exact (div_le_iff₀ (by positivity : (0:ℝ)<2^r)).mpr
      ((gap_lower hr hp hj).trans_eq (mul_comm _ _))
  have hmid : (2^m - (2:ℝ)^(r+1)) * (∑ l ∈ (range r).erase 0,p l * m.choose l)
      ≤ M * (2*X-Y) := by
    unfold M
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun l hl => ?_
    rw [← mul_assoc,mul_right_comm (2^(r+1) - (2:ℝ)^l)]
    exact mul_le_mul_of_nonneg_right (intermediate_budget hr hp
      (mem_range.mp (mem_erase.mp hl).2)) (Nat.cast_nonneg _)
  have hq : (2:ℝ)^r * Y = (2^m - (2:ℝ)^(r+1)) * p r :=
    mul_div_cancel₀ _ (by positivity)
  have hm' : M ≤ 2^r * m.choose r := mid_mass hm
  unfold volume
  rw [split_orders hr0, split_orders hr0 (fun l => (2^(r+1) - (2:ℝ)^l) * m.choose l)]
  simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one]
  rw [show (2:ℝ)^(r+1) - 2^r = 2^r by rw [pow_succ];ring]
  linear_combination hmid - (m.choose r : ℝ) * hq + (2^r * (m.choose r : ℝ) - M)*htop

theorem symmetric_sufficient (hm : 4*r ≤ m) (hr : r+2 ≤ m) (hr0 : 0 < r)
    (hz : 2 ≤ uniformRate r m) :
    uniformRate r m ∈ Symmetric (monomial r m) (fun _ => 1) := by
  let z := uniformRate r m
  let b (l : ℕ) := z * m.choose l
  have hz0 : 0 ≤ z := le_trans (by norm_num) hz
  have hb (l) (_ : l ≤ r) : 0 ≤ b l := mul_nonneg hz0 (Nat.cast_nonneg _)
  have he : balanced r m b = fun _ => z := by
    funext I
    have h : (0:ℝ) < m.choose I.val.card :=
      Nat.cast_pos.mpr (Nat.choose_pos (I.property.trans (by omega)))
    exact mul_div_cancel_right₀ _ h.ne'
  obtain ⟨rep,hrep⟩ := representatives (r := r) (m := m) (by omega)
  have hred := layer_reduction (by omega : r ≤ m) hb hrep
  change Serves _ _ (fun _ => z)
  rw [← he,← hred.2.2,hred.1]
  intro w p _ hp
  let W (x : Cube m) := w x.card
  have hd : Dual (monomial r m) W (fun I => p I.val.card) := by
    intro I R hR
    obtain ⟨T,hT,hcost⟩ := price_transfer (w := W)
      (fun _ _ hh => congrArg w hh) (hrep _ I.property).symm hR
    have hh := hp _ I.property _ hT
    rw [← layer_sum] at hh
    exact hh.trans_eq hcost
  have h0 : p 0 ≤ W ∅ := by
    simpa [origin] using hd _ _ (standard_recovery (origin r m))
  have hx := all_order_cost hm hr hr0 hd
  have hy := outside_budget (I := origin r m) (by omega) (by simpa [origin]) hd
  simp only [origin,card_empty,pow_zero,powerset_empty,sum_singleton] at hy
  have hn : (2:ℝ)^(r+1) < 2^m := pow_lt_pow_right₀ (by norm_num) (by omega)
  have heq : z * volume r m = 2^m + 2^(r+1) - 2 :=
    div_mul_cancel₀ _ (volume_pos _ _).ne'
  have hz' : 2 ≤ z := hz
  have hh : z * (∑ l ∈ range (r+1),p l * m.choose l) ≤ ∑ x,W x := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
    linear_combination z * hx + (z-2)*hy +
      ((∑ x,W x) - p 0 - W ∅)*heq + (2^m - (2:ℝ)^(r+1))*h0
  rw [← budget_sum]
  simpa only [b,mul_sum,mul_left_comm] using hh

end
end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
